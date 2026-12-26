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
  peanis_table% "v n9
v n5
+ 0 1
v n7
v n3
+ 3 4
+ 2 5
z
s 7
s 8
s 9
v n1
* 10 11
+ 6 12
v n8
v n4
+ 14 15
v n6
v n2
+ 17 18
+ 16 19
+ 20 7
v n0
* 10 22
+ 21 23
= 13 24
bot
imp 25 26
all 27
imp 28 26
imp 29 26
all 30
imp 31 26
* 7 4
* 8 18
+ 33 34
* 7 11
* 8 22
+ 36 37
+ 35 38
+ 39 17
* 8 4
* 7 18
+ 41 42
* 8 11
* 7 22
+ 44 45
+ 43 46
+ 47 3
= 40 48
+ 38 43
+ 50 38
+ 51 15
+ 46 35
+ 53 46
+ 54 1
= 52 55
imp 56 26
imp 49 57
imp 58 26
imp 59 26
all 60
imp 61 26
imp 62 26
all 63
imp 64 26
imp 65 26
all 66
imp 67 26
imp 68 26
all 69
imp 70 26
imp 71 26
+ 33 42
+ 12 45
+ 73 74
v n10
+ 76 17
+ 75 77
+ 36 23
+ 73 79
v n11
+ 81 3
+ 80 82
= 78 83
+ 36 45
* 10 18
+ 33 86
+ 85 87
+ 88 74
+ 89 16
* 10 4
+ 91 42
+ 85 92
+ 93 79
+ 94 2
= 90 95
imp 96 26
imp 84 97
imp 98 26
imp 99 26
all 100
imp 101 26
imp 102 26
all 103
imp 104 26
imp 105 26
all 106
imp 107 26
imp 108 26
all 109
imp 110 26
imp 111 26
* 7 3
* 7 17
+ 113 114
* 8 1
* 7 15
+ 116 117
+ 115 118
+ 76 119
+ 75 120
* 7 1
* 8 15
+ 122 123
+ 115 124
+ 81 125
+ 80 126
= 121 127
+ 122 117
* 8 17
+ 113 130
+ 129 131
+ 132 118
+ 14 133
+ 89 134
* 8 3
+ 136 114
+ 129 137
+ 138 124
+ 0 139
+ 94 140
= 135 141
imp 142 26
imp 128 143
imp 144 26
imp 145 26
all 146
imp 147 26
imp 148 26
all 149
imp 150 26
imp 151 26
all 152
imp 153 26
imp 154 26
all 155
imp 156 26
imp 157 26
+ 137 124
+ 76 159
+ 75 160
+ 131 118
+ 81 162
+ 80 163
= 161 164
+ 118 137
+ 166 124
+ 14 167
+ 89 168
+ 124 131
+ 170 118
+ 0 171
+ 94 172
= 169 173
imp 174 26
imp 165 175
imp 176 26
imp 177 26
all 178
imp 179 26
imp 180 26
all 181
imp 182 26
imp 183 26
all 184
imp 185 26
imp 186 26
all 187
imp 188 26
imp 158 189
imp 112 190
imp 72 191
imp 32 192
all 193
all 194
all 195
all 196
all 197
all 198
all 199
all 200"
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
= 59 0
bot
imp 88 89
all 90
imp 91 89
all 92
= 8 5
imp 94 89
all 95
imp 96 89
all 97
= 2 5
imp 99 89
all 100
imp 101 89
all 102
= 8 6
imp 104 89
all 105
imp 106 89
all 107
= 5 1
= 25 5
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 1
= 118 17
imp 119 89
all 120
imp 121 89
= 118 5
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
v n4
+ 132 1
= 133 117
imp 134 89
all 135
imp 136 89
+ 132 17
+ 138 1
+ 117 5
= 139 140
imp 141 89
all 142
imp 143 89
imp 113 144
imp 137 145
all 146
all 147
all 148
all 149
* 132 17
+ 151 1
* 117 5
= 152 153
imp 154 89
all 155
imp 156 89
imp 113 157
imp 137 158
all 159
all 160
all 161
all 162
+ 140 1
= 164 18
imp 165 89
all 166
imp 167 89
imp 168 122
all 169
all 170
all 171
s 17
+ 173 1
= 174 6
imp 175 89
all 176
imp 177 89
imp 113 178
all 179
all 180
= 7 5
imp 182 89
all 183
imp 184 89
imp 185 89
all 186
= 174 5
imp 188 89
all 189
imp 190 89
imp 109 89
imp 191 192
all 193
all 194
= 1 0
imp 196 89
s 1
= 5 198
imp 199 89
all 200
imp 201 89
imp 197 202
all 203
imp 113 89
= 8 17
imp 206 89
all 207
imp 208 89
imp 205 209
all 210
all 211
imp 192 191
imp 113 213
all 214
all 215
imp 209 109
imp 113 217
all 218
all 219
+ 51 1
= 221 5
imp 222 89
all 223
imp 224 89
imp 225 202
all 226
= 221 6
imp 228 89
all 229
imp 230 89
all 231
s 117
= 7 233
imp 234 89
all 235
imp 236 89
* 233 1
+ 238 5
= 239 17
imp 240 89
all 241
imp 242 89
imp 243 89
imp 237 244
imp 245 89
imp 246 89
all 247
imp 248 89
all 249
all 250
= 7 117
imp 252 89
all 253
imp 254 89
+ 69 1
= 256 117
imp 257 89
imp 255 258
imp 259 89
imp 260 89
all 261
imp 262 89
imp 263 89
all 264
imp 265 89
imp 225 266
all 267
all 268
imp 178 113
all 270
all 271
s 51
s 273
= 7 274
imp 275 89
all 276
imp 277 89
= 1 51
imp 279 89
= 1 273
imp 280 281
imp 197 282
imp 278 283
all 284
* 274 5
+ 17 286
* 274 1
+ 0 288
= 287 289
imp 290 89
all 291
imp 292 89
imp 293 89
all 294
imp 295 89
imp 296 89
+ 51 288
= 287 298
imp 299 89
all 300
imp 301 89
imp 302 89
all 303
imp 304 89
imp 305 89
+ 273 288
= 287 307
imp 308 89
all 309
imp 310 89
imp 311 89
all 312
imp 313 89
imp 306 314
imp 297 315
all 316
v n5
* 318 5
+ 132 319
* 318 1
+ 117 321
= 320 322
imp 323 89
all 324
imp 325 89
imp 326 89
all 327
imp 328 89
+ 117 319
+ 17 321
= 330 331
imp 332 89
all 333
imp 334 89
imp 335 89
all 336
imp 337 89
= 320 331
imp 339 89
all 340
imp 341 89
imp 342 89
all 343
imp 344 89
imp 338 345
imp 329 346
all 347
all 348
all 349
all 350
* 132 5
+ 117 352
* 132 1
+ 17 354
= 353 355
imp 356 89
all 357
imp 358 89
imp 359 89
all 360
imp 361 89
+ 17 352
+ 117 354
= 363 364
imp 365 89
all 366
imp 367 89
imp 368 89
all 369
imp 370 89
imp 362 371
all 372
all 373
all 374
+ 138 319
+ 117 17
+ 377 321
= 376 378
imp 379 89
all 380
imp 381 89
imp 382 89
all 383
imp 384 89
imp 329 385
all 386
all 387
all 388
all 389
+ 117 286
+ 17 0
+ 392 288
= 391 393
imp 394 89
all 395
imp 396 89
imp 397 89
all 398
imp 399 89
imp 400 89
+ 17 51
+ 402 288
= 391 403
imp 404 89
all 405
imp 406 89
imp 407 89
all 408
imp 409 89
imp 410 89
+ 17 273
+ 412 288
= 391 413
imp 414 89
all 415
imp 416 89
imp 417 89
all 418
imp 419 89
imp 411 420
imp 401 421
all 422
all 423
= 25 69
imp 425 89
all 426
imp 427 89
imp 225 428
all 429
all 430
= 70 5
imp 432 89
all 433
imp 434 89
imp 197 113
imp 435 436
all 437
all 438
= 8 0
imp 440 89
all 441
imp 442 89
imp 443 196
all 444
* 117 1
= 446 17
imp 447 89
all 448
imp 449 89
= 446 18
imp 451 89
all 452
imp 453 89
= 446 5
imp 455 89
all 456
imp 457 89
imp 454 458
imp 450 459
all 460
all 461
all 462
imp 454 450
imp 458 464
all 465
all 466
all 467
+ 17 153
+ 0 446
= 469 470
imp 471 89
all 472
imp 473 89
imp 474 89
all 475
imp 476 89
imp 477 435
all 478
all 479
+ 17 132
+ 481 319
+ 17 117
+ 483 321
= 482 484
imp 485 89
all 486
imp 487 89
imp 488 89
all 489
imp 490 89
imp 491 329
all 492
all 493
all 494
all 495
imp 329 491
all 497
all 498
all 499
all 500
imp 435 477
all 502
all 503
+ 377 354
= 353 505
imp 506 89
all 507
imp 508 89
imp 509 89
all 510
imp 511 89
imp 512 458
imp 458 512
imp 514 89
imp 513 515
imp 516 89
all 517
all 518
all 519
+ 483 1
= 521 5
imp 522 89
all 523
imp 524 89
imp 191 525
imp 362 526
all 527
all 528
all 529
= 7 17
imp 531 89
all 532
imp 533 89
imp 205 534
all 535
all 536
+ 5 117
= 174 538
imp 539 89
all 540
imp 541 89
imp 542 113
imp 362 543
all 544
all 545
all 546
= 174 117
imp 548 89
all 549
imp 550 89
imp 255 109
imp 551 552
imp 362 553
all 554
all 555
all 556
+ 318 286
+ 132 117
+ 559 288
= 558 560
imp 561 89
all 562
imp 563 89
imp 564 89
all 565
imp 566 89
+ 138 288
= 558 568
imp 569 89
all 570
imp 571 89
imp 572 89
all 573
imp 574 89
+ 17 288
= 391 576
imp 577 89
all 578
imp 579 89
imp 580 89
all 581
imp 582 89
imp 575 583
imp 567 584
all 585
all 586
all 587
all 588
v n6
* 590 5
+ 318 591
* 590 1
+ 132 593
= 592 594
imp 595 89
all 596
imp 597 89
imp 598 89
all 599
imp 600 89
+ 117 591
+ 17 593
= 602 603
imp 604 89
all 605
imp 606 89
imp 607 89
all 608
imp 609 89
+ 318 117
+ 611 591
+ 138 593
= 612 613
imp 614 89
all 615
imp 616 89
imp 617 89
all 618
imp 619 89
imp 610 620
imp 601 621
all 622
all 623
all 624
all 625
all 626
v n9
+ 628 590
v n10
* 630 5
+ 629 631
v n8
v n7
+ 633 634
* 630 1
+ 635 636
= 632 637
imp 638 89
all 639
imp 640 89
imp 641 89
all 642
imp 643 89
+ 318 17
+ 645 631
+ 559 636
= 646 647
imp 648 89
all 649
imp 650 89
imp 651 89
all 652
imp 653 89
+ 628 318
+ 590 17
+ 655 656
+ 657 631
+ 633 132
+ 634 117
+ 659 660
+ 661 636
= 658 662
imp 663 89
all 664
imp 665 89
imp 666 89
all 667
imp 668 89
imp 654 669
imp 644 670
all 671
all 672
all 673
all 674
all 675
all 676
all 677
all 678
all 679
+ 628 132
+ 681 286
+ 633 318
+ 683 288
= 682 684
imp 685 89
all 686
imp 687 89
imp 688 89
all 689
imp 690 89
+ 634 17
+ 692 286
+ 590 117
+ 694 288
= 693 695
imp 696 89
all 697
imp 698 89
imp 699 89
all 700
imp 701 89
imp 702 89
imp 691 703
imp 704 89
+ 628 634
+ 706 138
+ 707 286
+ 633 590
+ 709 611
+ 710 288
= 708 711
imp 712 89
all 713
imp 714 89
imp 715 89
all 716
imp 717 89
imp 705 718
all 719
all 720
all 721
all 722
all 723
all 724
all 725
all 726
v n17
v n12
+ 728 729
v n18
* 731 5
+ 730 732
v n16
v n13
+ 734 735
* 731 1
+ 736 737
= 733 738
imp 739 89
all 740
imp 741 89
imp 742 89
all 743
imp 744 89
v n15
+ 746 630
+ 747 732
v n14
v n11
+ 749 750
+ 751 737
= 748 752
imp 753 89
all 754
imp 755 89
imp 756 89
all 757
imp 758 89
imp 759 89
imp 745 760
imp 761 89
+ 681 732
+ 683 737
= 763 764
imp 765 89
all 766
imp 767 89
imp 768 89
all 769
imp 770 89
+ 692 732
+ 694 737
= 772 773
imp 774 89
all 775
imp 776 89
imp 777 89
all 778
imp 779 89
imp 780 89
imp 771 781
imp 782 89
+ 728 628
+ 729 132
+ 784 785
+ 786 732
+ 734 633
+ 735 318
+ 788 789
+ 790 737
= 787 791
imp 792 89
all 793
imp 794 89
imp 795 89
all 796
imp 797 89
+ 746 634
+ 630 17
+ 799 800
+ 801 732
+ 749 590
+ 750 117
+ 803 804
+ 805 737
= 802 806
imp 807 89
all 808
imp 809 89
imp 810 89
all 811
imp 812 89
imp 813 89
imp 798 814
imp 815 89
imp 783 816
imp 762 817
all 818
all 819
all 820
all 821
all 822
all 823
all 824
all 825
all 826
all 827
all 828
all 829
all 830
all 831
all 832
all 833
all 834
+ 132 0
+ 836 319
= 837 378
imp 838 89
all 839
imp 840 89
imp 841 89
all 842
imp 843 89
= 320 378
imp 845 89
all 846
imp 847 89
imp 848 89
all 849
imp 850 89
imp 844 851
imp 851 844
imp 853 89
imp 852 854
imp 855 89
all 856
all 857
all 858
all 859
= 645 559
= 118 18
+ 318 1
+ 132 5
= 863 864
imp 862 865
imp 861 866
all 867
all 868
all 869
all 870
all 871
all 872
+ 611 286
+ 138 0
+ 875 288
= 874 876
imp 877 89
all 878
imp 879 89
imp 880 89
all 881
imp 882 89
* 0 117
* 51 17
+ 884 885
* 0 5
+ 887 55
+ 886 888
+ 889 590
* 51 117
* 0 17
+ 891 892
* 51 5
+ 894 48
+ 893 895
+ 896 634
= 890 897
+ 888 893
+ 899 888
+ 900 132
+ 895 886
+ 902 895
+ 903 318
= 901 904
imp 905 89
imp 898 906
imp 907 89
imp 908 89
all 909
imp 910 89
imp 911 89
all 912
imp 913 89
imp 914 89
all 915
imp 916 89
imp 917 89
all 918
imp 919 89
imp 883 920
all 921
all 922
all 923
all 924
+ 559 593
= 592 926
imp 927 89
all 928
imp 929 89
imp 930 89
all 931
imp 932 89
= 592 613
imp 934 89
all 935
imp 936 89
imp 937 89
all 938
imp 939 89
imp 610 940
imp 933 941
all 942
all 943
all 944
all 945
all 946
+ 634 132
* 633 5
+ 948 949
+ 590 318
* 633 1
+ 951 952
= 950 953
imp 954 89
all 955
imp 956 89
imp 957 89
all 958
imp 959 89
+ 645 949
+ 559 952
= 961 962
imp 963 89
all 964
imp 965 89
imp 966 89
all 967
imp 968 89
+ 692 949
+ 694 952
= 970 971
imp 972 89
all 973
imp 974 89
imp 975 89
all 976
imp 977 89
imp 969 978
imp 960 979
all 980
all 981
all 982
all 983
all 984
all 985
all 986
+ 735 633
* 749 5
+ 988 989
+ 729 628
* 749 1
+ 991 992
= 990 993
imp 994 89
all 995
imp 996 89
imp 997 89
all 998
imp 999 89
+ 750 590
+ 1001 989
+ 630 634
+ 1003 992
= 1002 1004
imp 1005 89
all 1006
imp 1007 89
imp 1008 89
all 1009
imp 1010 89
imp 1011 89
imp 1000 1012
imp 1013 89
+ 681 989
+ 683 992
= 1015 1016
imp 1017 89
all 1018
imp 1019 89
imp 1020 89
all 1021
imp 1022 89
+ 692 989
+ 694 992
= 1024 1025
imp 1026 89
all 1027
imp 1028 89
imp 1029 89
all 1030
imp 1031 89
imp 1032 89
imp 1023 1033
imp 1034 89
+ 735 132
+ 1036 989
+ 729 318
+ 1038 992
= 1037 1039
imp 1040 89
all 1041
imp 1042 89
imp 1043 89
all 1044
imp 1045 89
+ 750 17
+ 1047 989
+ 630 117
+ 1049 992
= 1048 1050
imp 1051 89
all 1052
imp 1053 89
imp 1054 89
all 1055
imp 1056 89
imp 1057 89
imp 1046 1058
imp 1059 89
imp 1035 1060
imp 1014 1061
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
all 1072
all 1073
all 1074
+ 151 319
* 117 17
+ 1077 321
= 1076 1078
imp 1079 89
all 1080
imp 1081 89
imp 1082 89
all 1083
imp 1084 89
imp 329 1085
all 1086
all 1087
all 1088
all 1089
* 634 117
* 590 17
+ 1091 1092
* 132 117
* 318 17
+ 1094 1095
+ 1093 1096
+ 1097 949
* 590 117
* 634 17
+ 1099 1100
* 318 117
+ 1102 151
+ 1101 1103
+ 1104 952
= 1098 1105
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
imp 960 1112
all 1113
all 1114
all 1115
all 1116
all 1117
all 1118
all 1119
+ 17 446
= 469 1121
imp 1122 89
all 1123
imp 1124 89
imp 1125 89
all 1126
imp 1127 89
all 1128
all 1129
+ 645 591
= 1131 926
imp 1132 89
all 1133
imp 1134 89
imp 1135 89
all 1136
imp 1137 89
imp 862 1138
all 1139
all 1140
all 1141
all 1142
all 1143
* 628 318
* 633 132
+ 1145 1146
+ 1147 1101
+ 1148 631
* 633 318
* 628 132
+ 1150 1151
+ 1152 1093
+ 1153 636
= 1149 1154
imp 1155 89
all 1156
imp 1157 89
imp 1158 89
all 1159
imp 1160 89
imp 654 1161
imp 644 1162
all 1163
all 1164
all 1165
all 1166
all 1167
all 1168
all 1169
all 1170
all 1171
+ 559 591
+ 645 593
= 1173 1174
imp 1175 89
all 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
imp 1138 1181
all 1182
all 1183
all 1184
all 1185
all 1186
* 728 628
* 734 633
+ 1188 1189
* 749 634
* 746 590
+ 1191 1192
+ 1190 1193
* 729 318
* 735 132
+ 1195 1196
* 750 117
* 630 17
+ 1198 1199
+ 1197 1200
+ 1194 1201
+ 1202 732
* 734 628
* 728 633
+ 1204 1205
* 746 634
* 749 590
+ 1207 1208
+ 1206 1209
* 735 318
* 729 132
+ 1211 1212
* 630 117
* 750 17
+ 1214 1215
+ 1213 1216
+ 1210 1217
+ 1218 737
= 1203 1219
imp 1220 89
all 1221
imp 1222 89
imp 1223 89
all 1224
imp 1225 89
* 728 634
* 734 590
+ 1227 1228
* 746 628
* 749 633
+ 1230 1231
+ 1229 1232
+ 1233 1193
* 729 117
* 735 17
+ 1235 1236
* 630 318
* 750 132
+ 1238 1239
+ 1237 1240
+ 1241 1200
+ 1234 1242
+ 1243 732
* 734 634
* 728 590
+ 1245 1246
* 749 628
* 746 633
+ 1248 1249
+ 1247 1250
+ 1251 1209
* 735 117
* 729 17
+ 1253 1254
* 750 318
* 630 132
+ 1256 1257
+ 1255 1258
+ 1259 1216
+ 1252 1260
+ 1261 737
= 1244 1262
imp 1263 89
all 1264
imp 1265 89
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
imp 1226 1270
imp 1271 89
imp 783 1272
imp 762 1273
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
all 1286
all 1287
all 1288
all 1289
all 1290
+ 377 352
+ 483 354
= 1292 1293
imp 1294 89
all 1295
imp 1296 89
imp 1297 89
all 1298
imp 1299 89
all 1300
all 1301
all 1302
+ 836 288
= 558 1304
imp 1305 89
all 1306
imp 1307 89
imp 1308 89
all 1309
imp 1310 89
imp 1311 401
imp 1312 89
+ 884 892
+ 286 48
+ 1314 1315
+ 1316 590
+ 887 288
+ 1314 1318
+ 1319 634
= 1317 1320
+ 887 48
* 274 17
+ 884 1323
+ 1322 1324
+ 1325 1315
+ 1326 132
* 274 117
+ 1328 892
+ 1322 1329
+ 1330 1318
+ 1331 318
= 1327 1332
imp 1333 89
imp 1321 1334
imp 1335 89
imp 1336 89
all 1337
imp 1338 89
imp 1339 89
all 1340
imp 1341 89
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
imp 1313 1348
all 1349
all 1350
all 1351
all 1352
+ 655 660
+ 1354 286
+ 659 656
+ 1356 0
+ 1357 288
= 1355 1358
imp 1359 89
all 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 920 89
+ 630 590
+ 1316 1367
+ 750 634
+ 1319 1369
= 1368 1370
+ 1326 659
+ 1331 655
= 1372 1373
imp 1374 89
imp 1371 1375
imp 1376 89
imp 1377 89
all 1378
imp 1379 89
imp 1380 89
all 1381
imp 1382 89
imp 1383 89
all 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
imp 1389 89
* 0 634
* 0 590
+ 1391 1392
* 51 318
* 0 132
+ 1394 1395
+ 1393 1396
+ 630 1397
+ 1316 1398
* 0 318
* 51 132
+ 1400 1401
+ 1393 1402
+ 750 1403
+ 1319 1404
= 1399 1405
+ 1400 1395
* 51 590
+ 1391 1408
+ 1407 1409
+ 1410 1396
+ 633 1411
+ 1326 1412
* 51 634
+ 1414 1392
+ 1407 1415
+ 1416 1402
+ 628 1417
+ 1331 1418
= 1413 1419
imp 1420 89
imp 1406 1421
imp 1422 89
imp 1423 89
all 1424
imp 1425 89
imp 1426 89
all 1427
imp 1428 89
imp 1429 89
all 1430
imp 1431 89
imp 1432 89
all 1433
imp 1434 89
imp 1435 89
+ 1415 1402
+ 630 1437
+ 1316 1438
+ 1409 1396
+ 750 1440
+ 1319 1441
= 1439 1442
+ 1396 1415
+ 1444 1402
+ 633 1445
+ 1326 1446
+ 1402 1409
+ 1448 1396
+ 628 1449
+ 1331 1450
= 1447 1451
imp 1452 89
imp 1443 1453
imp 1454 89
imp 1455 89
all 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
imp 1464 89
all 1465
imp 1466 89
imp 1436 1467
imp 1390 1468
imp 1366 1469
imp 1365 1470
all 1471
all 1472
all 1473
all 1474
all 1475
all 1476
all 1477
all 1478
hyp
intro 1480
+ 628 286
+ 633 0
+ 1483 288
= 1482 1484
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
all 1489
imp 1490 89
imp 1491 89
+ 633 51
+ 1493 288
= 1482 1494
imp 1495 89
all 1496
imp 1497 89
imp 1498 89
all 1499
imp 1500 89
imp 1501 89
+ 633 273
+ 1503 288
= 1482 1504
imp 1505 89
all 1506
imp 1507 89
imp 1508 89
all 1509
imp 1510 89
imp 1502 1511
imp 1492 1512
+ 634 286
+ 590 0
+ 1515 288
= 1514 1516
imp 1517 89
all 1518
imp 1519 89
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
+ 590 51
+ 1525 288
= 1514 1526
imp 1527 89
all 1528
imp 1529 89
imp 1530 89
all 1531
imp 1532 89
imp 1533 89
+ 590 273
+ 1535 288
= 1514 1536
imp 1537 89
all 1538
imp 1539 89
imp 1540 89
all 1541
imp 1542 89
imp 1534 1543
imp 1524 1544
imp 1311 89
+ 132 51
+ 1547 288
= 558 1548
imp 1549 89
all 1550
imp 1551 89
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
+ 132 273
+ 1557 288
= 558 1558
imp 1559 89
all 1560
imp 1561 89
imp 1562 89
all 1563
imp 1564 89
imp 1556 1565
imp 1546 1566
= 0 273
= 221 273
imp 1569 89
all 1570
imp 1571 89
= 0 1
imp 1573 89
imp 225 1574
spec 194 0 1480
spec 1575 273 1576
+ 51 51
= 1578 273
spec 1570 51 1480
= 1 1578
= 1578 1
+ 51 0
s 1583
= 1584 198
add0 51
law 1586
refl 1584
law 1588
subst 1585 1583 51 1587 1589
addS 51 0
law 1591
subst 1582 1584 273 1590 1592
refl 1578
law 1594
subst 1581 1578 273 1593 1595
refl 273
law 1597
subst 281 273 1578 1596 1598
mp 1579 1580 1599
intro 1600
mp 1572 1577 1601
= 221 274
imp 1603 89
all 1604
imp 1605 89
+ 274 1
= 1607 274
imp 1608 89
all 1609
imp 1610 89
+ 273 286
= 1612 289
imp 1613 89
all 1614
imp 1615 89
imp 1616 89
all 1617
imp 1618 89
= 1612 576
imp 1620 89
all 1621
imp 1622 89
imp 1623 89
all 1624
imp 1625 89
= 273 1
imp 278 1627
imp 1611 1628
imp 1626 1629
= 174 274
imp 1631 89
all 1632
imp 1633 89
imp 278 109
imp 1634 1635
imp 583 1636
all 1637
spec 556 274 1480
spec 1638 273 1639
spec 1630 0 1640
s 274
s 1642
s 1643
s 1644
s 1645
+ 1646 286
= 1647 289
imp 1648 89
all 1649
imp 1650 89
imp 1651 89
all 1652
imp 1653 89
+ 1646 288
= 1612 1655
imp 1656 89
all 1657
imp 1658 89
imp 1659 89
all 1660
imp 1661 89
= 1647 576
imp 1663 89
all 1664
imp 1665 89
imp 1666 89
all 1667
imp 1668 89
imp 1669 1626
imp 1662 1670
+ 117 288
= 1612 1672
imp 1673 89
all 1674
imp 1675 89
imp 1676 89
all 1677
imp 1678 89
imp 583 1626
imp 1679 1680
all 1681
+ 132 286
= 1683 1672
imp 1684 89
all 1685
imp 1686 89
imp 1687 89
all 1688
imp 1689 89
= 1683 576
imp 1691 89
all 1692
imp 1693 89
imp 1694 89
all 1695
imp 1696 89
imp 583 1697
imp 1690 1698
all 1699
all 1700
spec 350 274 1480
spec 1701 273 1702
spec 1682 1646 1703
spec 1671 0 1704
= 1647 307
imp 1706 89
all 1707
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
= 287 1655
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
all 1717
imp 1718 89
imp 1669 1719
= 287 1672
imp 1721 89
all 1722
imp 1723 89
imp 1724 89
all 1725
imp 1726 89
imp 583 1727
all 1728
spec 374 274 1480
spec 1729 1646 1730
spec 1720 273 1731
* 274 0
+ 1646 1733
= 1734 307
imp 1735 89
all 1736
imp 1737 89
spec 1710 0 1480
* 274 273
+ 273 1740
= 1734 1741
spec 1736 273 1480
= 1734 1
+ 51 1578
+ 51 1745
+ 51 1746
+ 51 1747
+ 51 1748
+ 51 1749
= 1 1741
= 1741 1
+ 1578 1748
+ 1578 1
+ 51 221
= 1754 1755
+ 51 5
+ 1757 1
+ 51 8
= 1758 1759
all 1760
spec 23 51 1480
spec 1761 51 1762
spec 1756 1748 1763
+ 1578 1740
= 1765 1754
= 1740 1
* 1745 1578
= 1768 1
+ 1578 1746
spec 1756 1746 1763
* 51 1578
* 1578 1578
+ 1772 1773
= 1774 1
+ 1578 1773
= 1776 1754
= 1773 1
+ 1578 1578
spec 1756 1578 1763
+ 1772 1772
= 1781 1
+ 1578 1772
= 1783 1754
= 1772 1
* 51 51
+ 1786 1786
= 1787 1
+ 51 1786
= 1789 221
spec 56 51 1480
refl 1789
law 1792
subst 1790 1786 51 1791 1793
+ 1 1786
= 1787 1795
refl 1787
law 1797
subst 1796 1786 51 1791 1798
subst 1788 1789 1578 1794 1799
* 51 221
+ 1786 55
= 1801 1802
* 51 8
+ 894 55
= 1804 1805
all 1806
spec 74 51 1480
spec 1807 51 1808
spec 1803 51 1809
subst 1785 1787 1578 1800 1810
refl 1783
law 1812
subst 1784 1772 1578 1811 1813
+ 1 1772
= 1781 1815
refl 1781
law 1817
subst 1816 1772 1578 1811 1818
subst 1782 1783 1779 1814 1819
* 1578 1
+ 55 55
= 1821 1822
* 1757 1
+ 55 59
= 1824 1825
all 1826
spec 80 51 1480
spec 1827 51 1828
spec 1823 1578 1829
subst 1778 1781 1779 1820 1830
subst 1778 1779 1746 1780 1831
refl 1776
law 1833
subst 1777 1773 1746 1832 1834
+ 1 1773
= 1774 1836
refl 1774
law 1838
subst 1837 1772 1578 1811 1839
subst 1775 1776 1770 1835 1840
* 1745 1
+ 55 1821
= 1842 1843
spec 1827 1578 1828
spec 1844 1578 1845
subst 1769 1774 1770 1841 1846
subst 1769 1770 1748 1771 1847
* 1745 273
= 1849 1842
refl 1849
law 1851
subst 1850 273 1578 1596 1852
* 1 273
= 1740 1854
= 274 1
+ 1578 51
spec 1756 51 1763
s 1578
= 1 1857
= 1857 1
+ 1578 0
s 1862
= 1863 198
add0 1578
law 1865
refl 1863
law 1867
subst 1864 1862 1578 1866 1868
addS 1578 0
law 1870
subst 1861 1863 1859 1869 1871
refl 1857
law 1873
subst 1860 1857 1859 1872 1874
= 274 198
refl 274
law 1877
subst 1876 273 1578 1596 1878
subst 1856 1859 1857 1875 1879
subst 1856 1857 1745 1858 1880
refl 1740
law 1882
subst 1855 274 1745 1881 1883
subst 1767 1849 1768 1853 1884
subst 1767 1768 1748 1848 1885
refl 1765
law 1887
subst 1766 1740 1748 1886 1888
+ 1 1740
= 1741 1890
refl 1741
law 1892
subst 1891 273 1578 1596 1893
subst 1752 1765 1753 1889 1894
subst 1752 1753 1750 1764 1895
subst 1751 1741 1750 1896 1893
+ 1750 0
add0 1750
law 1899
+ 1750 1733
+ 1750 1
= 1901 1902
= 1733 1
* 1745 0
mul0 1745
law 1906
* 1 0
= 1733 1908
refl 1733
law 1910
subst 1909 274 1745 1881 1911
subst 1904 1905 0 1907 1912
refl 1901
law 1914
subst 1903 1733 0 1913 1915
+ 1 1733
= 1734 1917
= 1646 1
+ 1749 51
= 1920 1
+ 1748 51
+ 51 1922
= 1923 221
= 1922 1
+ 1747 51
+ 51 1926
= 1927 221
= 1926 1
+ 1746 51
+ 51 1930
= 1931 221
= 1930 1
+ 1745 51
+ 51 1934
= 1935 221
= 1934 1
+ 51 1857
= 1938 221
refl 1938
law 1940
subst 1939 1857 1745 1858 1941
+ 1745 1
+ 51 1754
= 1943 1944
spec 1761 1578 1762
spec 1945 51 1946
subst 1937 1938 1746 1942 1947
refl 1935
law 1949
subst 1936 1934 1746 1948 1950
+ 1746 1
+ 51 1943
= 1952 1953
spec 1761 1745 1762
spec 1954 51 1955
subst 1933 1935 1747 1951 1956
refl 1931
law 1958
subst 1932 1930 1747 1957 1959
+ 1747 1
+ 51 1952
= 1961 1962
spec 1761 1746 1762
spec 1963 51 1964
subst 1929 1931 1748 1960 1965
refl 1927
law 1967
subst 1928 1926 1748 1966 1968
+ 1748 1
+ 51 1961
= 1970 1971
spec 1761 1747 1762
spec 1972 51 1973
subst 1925 1927 1749 1969 1974
refl 1923
law 1976
subst 1924 1922 1749 1975 1977
+ 1749 1
+ 51 1970
= 1979 1980
spec 1761 1748 1762
spec 1981 51 1982
subst 1921 1923 1750 1978 1983
s 1749
= 1 1920
+ 1749 0
s 1987
= 1988 198
add0 1749
law 1990
refl 1988
law 1992
subst 1989 1987 1749 1991 1993
addS 1749 0
law 1995
subst 1921 1988 1985 1994 1996
refl 1920
law 1998
subst 1986 1920 1985 1997 1999
= 1646 198
= 1645 1
s 1748
= 1 1922
+ 1748 0
s 2005
= 2006 198
add0 1748
law 2008
refl 2006
law 2010
subst 2007 2005 1748 2009 2011
addS 1748 0
law 2013
subst 1925 2006 2003 2012 2014
refl 1922
law 2016
subst 2004 1922 2003 2015 2017
= 1645 198
= 1644 1
s 1747
= 1 1926
+ 1747 0
s 2023
= 2024 198
add0 1747
law 2026
refl 2024
law 2028
subst 2025 2023 1747 2027 2029
addS 1747 0
law 2031
subst 1929 2024 2021 2030 2032
refl 1926
law 2034
subst 2022 1926 2021 2033 2035
= 1644 198
= 1643 1
s 1746
= 1 1930
+ 1746 0
s 2041
= 2042 198
add0 1746
law 2044
refl 2042
law 2046
subst 2043 2041 1746 2045 2047
addS 1746 0
law 2049
subst 1933 2042 2039 2048 2050
refl 1930
law 2052
subst 2040 1930 2039 2051 2053
= 1643 198
= 1642 1
s 1745
= 1 1934
+ 1745 0
s 2059
= 2060 198
add0 1745
law 2062
refl 2060
law 2064
subst 2061 2059 1745 2063 2065
addS 1745 0
law 2067
subst 1937 2060 2057 2066 2068
refl 1934
law 2070
subst 2058 1934 2057 2069 2071
= 1642 198
refl 1642
law 2074
subst 2073 274 1745 1881 2075
subst 2056 2057 1934 2072 2076
subst 2056 1934 1746 1948 2077
refl 1643
law 2079
subst 2055 1642 1746 2078 2080
subst 2038 2039 1930 2054 2081
subst 2038 1930 1747 1957 2082
refl 1644
law 2084
subst 2037 1643 1747 2083 2085
subst 2020 2021 1926 2036 2086
subst 2020 1926 1748 1966 2087
refl 1645
law 2089
subst 2019 1644 1748 2088 2090
subst 2002 2003 1922 2018 2091
subst 2002 1922 1749 1975 2092
refl 1646
law 2094
subst 2001 1645 1749 2093 2095
subst 1919 1985 1920 2000 2096
subst 1919 1920 1750 1984 2097
refl 1734
law 2099
subst 1918 1646 1750 2098 2100
subst 1744 1901 1898 1916 2101
subst 1744 1898 1750 1900 2102
subst 1744 1750 1741 1897 2103
mp 1742 1743 2104
intro 2105
mp 1738 1739 2106
intro 2107
mp 1712 1732 2108
mp 1662 1705 2109
+ 1356 1646
+ 2111 288
= 1355 2112
imp 2113 89
all 2114
imp 2115 89
imp 2116 89
all 2117
imp 2118 89
+ 1367 659
+ 2120 286
+ 1354 1646
+ 2122 288
= 2121 2123
imp 2124 89
all 2125
imp 2126 89
imp 2127 89
all 2128
imp 2129 89
+ 1354 17
+ 2131 288
= 2121 2132
imp 2133 89
all 2134
imp 2135 89
imp 2136 89
all 2137
imp 2138 89
imp 2139 1669
imp 2130 2140
+ 1369 655
+ 2142 286
+ 2120 117
+ 2144 288
= 2143 2145
imp 2146 89
all 2147
imp 2148 89
imp 2149 89
all 2150
imp 2151 89
+ 2120 17
+ 2153 288
= 2143 2154
imp 2155 89
all 2156
imp 2157 89
imp 2158 89
all 2159
imp 2160 89
imp 2161 583
imp 2152 2162
all 2163
+ 729 633
+ 2165 1367
+ 2166 286
= 2167 560
imp 2168 89
all 2169
imp 2170 89
imp 2171 89
all 2172
imp 2173 89
= 2167 568
imp 2175 89
all 2176
imp 2177 89
imp 2178 89
all 2179
imp 2180 89
imp 2181 583
imp 2174 2182
all 2183
all 2184
+ 656 133
+ 318 5
+ 660 2187
spec 588 2188 1480
spec 2185 2186 2189
spec 2164 1646 2190
spec 2141 0 2191
= 2121 576
imp 2193 89
all 2194
imp 2195 89
imp 2196 89
all 2197
imp 2198 89
+ 273 273
+ 2200 2200
+ 2186 2201
+ 2186 1646
+ 2188 2201
= 2204 1
+ 132 590
+ 17 2206
+ 1 2207
+ 51 2208
+ 51 2209
+ 51 2210
+ 51 2211
+ 51 2212
+ 51 2213
+ 51 2214
+ 51 2215
+ 2188 1646
= 1 2217
= 2217 1
+ 2208 1750
+ 318 634
+ 117 2221
+ 5 2222
+ 2223 1750
= 2224 1
+ 51 2207
+ 51 2226
+ 51 2227
+ 51 2228
+ 51 2229
+ 51 2230
+ 51 2231
+ 51 2232
+ 1 2233
+ 51 2222
+ 51 2235
+ 51 2236
+ 51 2237
+ 51 2238
+ 51 2239
+ 51 2240
+ 51 2241
+ 5 2242
= 2243 1
+ 1 2232
+ 51 2245
+ 5 2241
+ 51 2247
= 2248 221
= 2247 1
+ 1 2231
+ 51 2251
+ 5 2240
+ 51 2253
= 2254 221
= 2253 1
+ 1 2230
+ 51 2257
+ 5 2239
+ 51 2259
= 2260 221
= 2259 1
+ 1 2229
+ 51 2263
+ 5 2238
+ 51 2265
= 2266 221
= 2265 1
+ 1 2228
+ 51 2269
+ 5 2237
+ 51 2271
= 2272 221
= 2271 1
+ 1 2227
+ 51 2275
+ 5 2236
+ 51 2277
= 2278 221
= 2277 1
+ 1 2226
+ 51 2281
+ 5 2235
+ 51 2283
= 2284 221
+ 5 221
= 2286 1759
spec 34 1 1480
spec 33 51 2288
spec 2287 2207 2289
refl 2282
law 2291
subst 2285 2281 2209 2290 2292
spec 2287 2226 2289
subst 2280 2282 2210 2293 2294
refl 2276
law 2296
subst 2279 2275 2210 2295 2297
spec 2287 2227 2289
subst 2274 2276 2211 2298 2299
refl 2270
law 2301
subst 2273 2269 2211 2300 2302
spec 2287 2228 2289
subst 2268 2270 2212 2303 2304
refl 2264
law 2306
subst 2267 2263 2212 2305 2307
spec 2287 2229 2289
subst 2262 2264 2213 2308 2309
refl 2258
law 2311
subst 2261 2257 2213 2310 2312
spec 2287 2230 2289
subst 2256 2258 2214 2313 2314
refl 2252
law 2316
subst 2255 2251 2214 2315 2317
spec 2287 2231 2289
subst 2250 2252 2215 2318 2319
refl 2246
law 2321
subst 2249 2245 2215 2320 2322
spec 2287 2232 2289
subst 2244 2246 2216 2323 2324
+ 2207 1750
+ 1 2326
+ 2222 1750
+ 5 2328
= 2329 8
= 2328 1
+ 51 2206
+ 51 2332
+ 51 2333
+ 51 2334
+ 51 2335
+ 51 2336
+ 51 2337
+ 51 2338
+ 17 2339
+ 51 2221
+ 51 2341
+ 51 2342
+ 51 2343
+ 51 2344
+ 51 2345
+ 51 2346
+ 51 2347
+ 117 2348
= 2349 1
+ 17 2338
+ 51 2351
+ 117 2347
+ 51 2353
= 2354 221
= 2353 1
+ 17 2337
+ 51 2357
+ 117 2346
+ 51 2359
= 2360 221
= 2359 1
+ 17 2336
+ 51 2363
+ 117 2345
+ 51 2365
= 2366 221
= 2365 1
+ 17 2335
+ 51 2369
+ 117 2344
+ 51 2371
= 2372 221
= 2371 1
+ 17 2334
+ 51 2375
+ 117 2343
+ 51 2377
= 2378 221
= 2377 1
+ 17 2333
+ 51 2381
+ 117 2342
+ 51 2383
= 2384 221
= 2383 1
+ 17 2332
+ 51 2387
+ 117 2341
+ 51 2389
= 2390 221
+ 117 221
+ 51 118
= 2392 2393
+ 132 8
+ 5 133
= 2395 2396
all 2397
spec 34 17 1480
spec 2398 51 2399
spec 2394 2206 2400
refl 2388
law 2402
subst 2391 2387 2226 2401 2403
spec 2394 2332 2400
subst 2386 2388 2227 2404 2405
refl 2382
law 2407
subst 2385 2381 2227 2406 2408
spec 2394 2333 2400
subst 2380 2382 2228 2409 2410
refl 2376
law 2412
subst 2379 2375 2228 2411 2413
spec 2394 2334 2400
subst 2374 2376 2229 2414 2415
refl 2370
law 2417
subst 2373 2369 2229 2416 2418
spec 2394 2335 2400
subst 2368 2370 2230 2419 2420
refl 2364
law 2422
subst 2367 2363 2230 2421 2423
spec 2394 2336 2400
subst 2362 2364 2231 2424 2425
refl 2358
law 2427
subst 2361 2357 2231 2426 2428
spec 2394 2337 2400
subst 2356 2358 2232 2429 2430
refl 2352
law 2432
subst 2355 2351 2232 2431 2433
spec 2394 2338 2400
subst 2350 2352 2233 2434 2435
+ 2206 1750
+ 17 2437
+ 2221 1750
+ 117 2439
= 2440 118
= 2439 1
+ 51 590
+ 51 2443
+ 51 2444
+ 51 2445
+ 51 2446
+ 51 2447
+ 51 2448
+ 51 2449
+ 132 2450
+ 51 634
+ 51 2452
+ 51 2453
+ 51 2454
+ 51 2455
+ 51 2456
+ 51 2457
+ 51 2458
+ 318 2459
= 2460 1
+ 132 2449
+ 51 2462
+ 318 2458
+ 51 2464
= 2465 221
= 2464 1
+ 132 2448
+ 51 2468
+ 318 2457
+ 51 2470
= 2471 221
= 2470 1
+ 132 2447
+ 51 2474
+ 318 2456
+ 51 2476
= 2477 221
= 2476 1
+ 132 2446
+ 51 2480
+ 318 2455
+ 51 2482
= 2483 221
= 2482 1
+ 132 2445
+ 51 2486
+ 318 2454
+ 51 2488
= 2489 221
= 2488 1
+ 132 2444
+ 51 2492
+ 318 2453
+ 51 2494
= 2495 221
= 2494 1
+ 132 2443
+ 51 2498
+ 318 2452
+ 51 2500
= 2501 221
+ 318 221
+ 51 863
= 2503 2504
+ 590 8
+ 590 1
+ 5 2507
= 2506 2508
all 2509
spec 34 132 1480
spec 2510 51 2511
spec 2505 590 2512
refl 2499
law 2514
subst 2502 2498 2332 2513 2515
spec 2505 2443 2512
subst 2497 2499 2333 2516 2517
refl 2493
law 2519
subst 2496 2492 2333 2518 2520
spec 2505 2444 2512
subst 2491 2493 2334 2521 2522
refl 2487
law 2524
subst 2490 2486 2334 2523 2525
spec 2505 2445 2512
subst 2485 2487 2335 2526 2527
refl 2481
law 2529
subst 2484 2480 2335 2528 2530
spec 2505 2446 2512
subst 2479 2481 2336 2531 2532
refl 2475
law 2534
subst 2478 2474 2336 2533 2535
spec 2505 2447 2512
subst 2473 2475 2337 2536 2537
refl 2469
law 2539
subst 2472 2468 2337 2538 2540
spec 2505 2448 2512
subst 2467 2469 2338 2541 2542
refl 2463
law 2544
subst 2466 2462 2338 2543 2545
spec 2505 2449 2512
subst 2461 2463 2339 2546 2547
+ 590 1750
+ 132 2549
+ 634 1750
+ 318 2551
= 2552 863
= 2551 1
+ 590 1749
+ 51 2555
+ 634 1749
+ 51 2557
= 2558 221
= 2557 1
+ 590 1748
+ 51 2561
+ 634 1748
+ 51 2563
= 2564 221
= 2563 1
+ 590 1747
+ 51 2567
+ 634 1747
+ 51 2569
= 2570 221
= 2569 1
+ 590 1746
+ 51 2573
+ 634 1746
+ 51 2575
= 2576 221
= 2575 1
+ 590 1745
+ 51 2579
+ 634 1745
+ 51 2581
= 2582 221
= 2581 1
+ 590 1578
+ 51 2585
+ 634 1578
+ 51 2587
= 2588 221
= 2587 1
+ 51 1525
+ 634 51
+ 51 2592
= 2593 221
+ 634 1
+ 1 634
= 2595 2596
spec 15 590 1480
spec 2597 51 2598
refl 2591
law 2600
subst 2594 1525 2443 2599 2601
+ 634 221
+ 51 2595
= 2603 2604
+ 633 8
+ 633 1
+ 5 2607
= 2606 2608
all 2609
spec 34 590 1480
spec 2610 51 2611
spec 2605 51 2612
subst 2590 2591 2444 2602 2613
refl 2586
law 2615
subst 2589 2585 2444 2614 2616
spec 2605 1578 2612
subst 2584 2586 2445 2617 2618
refl 2580
law 2620
subst 2583 2579 2445 2619 2621
spec 2605 1745 2612
subst 2578 2580 2446 2622 2623
refl 2574
law 2625
subst 2577 2573 2446 2624 2626
spec 2605 1746 2612
subst 2572 2574 2447 2627 2628
refl 2568
law 2630
subst 2571 2567 2447 2629 2631
spec 2605 1747 2612
subst 2566 2568 2448 2632 2633
refl 2562
law 2635
subst 2565 2561 2448 2634 2636
spec 2605 1748 2612
subst 2560 2562 2449 2637 2638
refl 2556
law 2640
subst 2559 2555 2449 2639 2641
spec 2605 1749 2612
subst 2554 2556 2450 2642 2643
refl 2550
law 2645
subst 2553 2549 2450 2644 2646
+ 2221 1
+ 318 2595
= 2648 2649
+ 590 5
+ 2651 1
= 2652 2506
all 2653
spec 23 132 1480
spec 2654 590 2655
spec 2650 1750 2656
subst 2442 2550 2451 2647 2657
subst 2442 2451 2339 2548 2658
refl 2438
law 2660
subst 2441 2437 2339 2659 2661
+ 2222 1
+ 117 2648
= 2663 2664
+ 864 1
= 2666 2395
all 2667
spec 23 17 1480
spec 2668 2206 2669
spec 2665 1750 2670
subst 2331 2438 2340 2662 2671
subst 2331 2340 2233 2436 2672
refl 2327
law 2674
subst 2330 2326 2233 2673 2675
+ 2223 1
+ 5 2663
= 2677 2678
spec 23 1 1480
spec 22 2207 2680
spec 2679 1750 2681
subst 2225 2327 2234 2676 2682
subst 2225 2234 2216 2325 2683
+ 2208 1646
+ 2223 1646
= 2686 2677
refl 2685
law 2688
subst 2687 1646 1750 2098 2689
+ 1 1646
= 2217 2691
= 2188 1
+ 17 590
+ 1 132
+ 2694 2695
+ 117 634
+ 5 318
+ 2697 2698
= 2699 1
+ 1 2206
+ 17 2701
+ 117 8
+ 5 118
= 2703 2704
spec 2398 1 2399
spec 2705 2206 2706
+ 590 2695
+ 17 2708
+ 634 2698
+ 117 2710
= 2711 118
= 2710 1
+ 590 132
+ 1 2714
+ 634 318
+ 5 2716
= 2717 8
spec 2597 132 2598
refl 2715
law 2720
subst 2718 2714 2206 2719 2721
+ 634 8
+ 5 2595
= 2723 2724
spec 2610 1 2611
spec 2725 132 2726
subst 2713 2715 2701 2722 2727
refl 2709
law 2729
subst 2712 2708 2701 2728 2730
+ 2697 1
+ 117 2595
= 2732 2733
spec 2668 590 2669
spec 2734 2695 2735
subst 2700 2709 2702 2731 2736
subst 2700 2702 2208 2707 2737
+ 2694 133
+ 2697 2187
= 2740 2732
+ 1 318
= 863 2742
spec 15 132 1480
spec 2743 1 2744
refl 2739
law 2746
subst 2741 133 2695 2745 2747
+ 1 2187
= 2188 2749
spec 2597 17 2598
refl 2186
law 2752
subst 2750 656 2694 2751 2753
subst 2693 2739 2696 2748 2754
subst 2693 2696 2208 2738 2755
refl 2203
law 2757
subst 2692 2186 2208 2756 2758
subst 2219 2685 2220 2690 2759
subst 2219 2220 2216 2684 2760
subst 2218 2203 2216 2761 2758
+ 2208 2201
+ 2223 2201
= 2764 2677
= 2201 1
+ 1746 1746
= 2767 1
+ 1745 1746
+ 51 2769
= 2770 221
= 2769 1
+ 51 1770
= 2773 221
refl 2773
law 2775
subst 2774 1770 1748 1771 2776
spec 1945 1746 1946
subst 2772 2773 1749 2777 2778
refl 2770
law 2780
subst 2771 2769 1749 2779 2781
spec 1954 1746 1955
subst 2768 2770 1750 2782 2783
+ 1746 2200
= 2785 1952
= 2200 1
+ 1578 273
= 2788 1754
refl 2788
law 2790
subst 2789 273 1578 1596 2791
+ 1 273
= 2200 2793
refl 2200
law 2795
subst 2794 273 1578 1596 2796
subst 2787 2788 1779 2792 2797
subst 2787 1779 1746 1780 2798
refl 2785
law 2800
subst 2786 2200 1746 2799 2801
+ 1 2200
= 2201 2803
refl 2201
law 2805
subst 2804 2200 1746 2799 2806
subst 2766 2785 2767 2802 2807
subst 2766 2767 1750 2784 2808
refl 2763
law 2810
subst 2765 2201 1750 2809 2811
+ 1 2201
= 2204 2813
refl 2202
law 2815
subst 2814 2186 2208 2756 2816
subst 2205 2763 2220 2812 2817
subst 2205 2220 2216 2684 2818
subst 2205 2216 2203 2762 2819
+ 1354 2201
+ 2821 288
= 287 2822
imp 2823 89
all 2824
imp 2825 89
imp 2826 89
all 2827
imp 2828 89
+ 0 0
+ 2830 2830
+ 2188 2831
+ 1356 2831
= 2833 1
= 1 1356
= 1356 1
+ 132 633
+ 2837 2694
= 2838 1
+ 5 2221
+ 117 2840
+ 132 25
+ 17 133
= 2842 2843
+ 318 8
+ 5 863
= 2845 2846
all 2847
spec 34 117 1480
spec 2848 5 2849
spec 2844 2221 2850
+ 633 2694
+ 132 2852
= 2853 133
= 2852 1
+ 17 709
= 2856 25
+ 1 633
= 2607 2858
spec 15 634 1480
spec 2859 318 2860
refl 2717
law 2862
subst 2857 2716 2221 2861 2863
+ 633 25
+ 17 2607
= 2865 2866
+ 628 8
+ 628 1
+ 5 2869
= 2868 2870
all 2871
spec 34 634 1480
spec 2872 5 2873
spec 2867 318 2874
subst 2855 2717 2840 2864 2875
refl 2711
law 2877
subst 2854 2710 2840 2876 2878
+ 2837 1
+ 132 2607
= 2880 2881
+ 2187 1
= 2883 2845
all 2884
spec 23 117 1480
spec 2885 634 2886
spec 2882 2698 2887
subst 2839 2711 2841 2879 2888
subst 2839 2841 2223 2851 2889
+ 2837 656
= 2891 2880
+ 1 590
= 2507 2893
spec 15 318 1480
spec 2894 5 2895
refl 2740
law 2897
subst 2892 2187 2698 2896 2898
+ 1 656
= 1356 2900
spec 2859 117 2860
refl 2188
law 2903
subst 2901 660 2697 2902 2904
subst 2836 2740 2699 2899 2905
subst 2836 2699 2223 2890 2906
subst 2835 2188 2223 2907 2904
+ 2223 0
add0 2223
law 2910
+ 2223 2831
+ 590 633
+ 132 2913
+ 17 2914
+ 2915 2831
+ 2915 1
= 2916 2917
= 2831 1
add0 0
law 2920
+ 0 2830
= 2922 2
refl 2922
law 2924
subst 2923 2830 0 2921 2925
+ 1 2830
= 2831 2927
refl 2831
law 2929
subst 2928 2830 0 2921 2930
subst 2919 2922 2830 2926 2931
subst 2919 2830 0 2921 2932
refl 2912
law 2934
subst 2918 2831 0 2933 2935
+ 1 2831
= 2833 2937
refl 2832
law 2939
subst 2938 2188 2223 2907 2940
subst 2834 2912 2909 2936 2941
subst 2834 2909 2223 2911 2942
subst 2834 2223 2188 2908 2943
+ 655 2830
+ 2945 286
+ 659 2200
+ 2947 288
= 2946 2948
imp 2949 89
all 2950
imp 2951 89
imp 2952 89
all 2953
imp 2954 89
+ 660 2830
+ 2956 286
+ 656 2200
+ 2958 288
= 2957 2959
imp 2960 89
all 2961
imp 2962 89
imp 2963 89
all 2964
imp 2965 89
imp 2966 89
imp 2955 2967
imp 2968 89
+ 1367 2830
+ 2970 286
+ 655 2200
+ 2972 288
= 2971 2973
imp 2974 89
all 2975
imp 2976 89
imp 2977 89
all 2978
imp 2979 89
+ 659 17
+ 2981 286
+ 660 2200
+ 2983 288
= 2982 2984
imp 2985 89
all 2986
imp 2987 89
imp 2988 89
all 2989
imp 2990 89
imp 2991 89
imp 2980 2992
imp 2993 89
+ 2830 17
+ 2120 2995
+ 2996 286
= 2997 2822
imp 2998 89
all 2999
imp 3000 89
imp 3001 89
all 3002
imp 3003 89
imp 2994 3004
+ 1369 2830
+ 3006 286
+ 1367 2200
+ 3008 288
= 3007 3009
imp 3010 89
all 3011
imp 3012 89
imp 3013 89
all 3014
imp 3015 89
+ 655 17
+ 3017 286
+ 659 117
+ 3019 288
= 3018 3020
imp 3021 89
all 3022
imp 3023 89
imp 3024 89
all 3025
imp 3026 89
imp 3027 89
imp 3016 3028
imp 3029 89
+ 2142 2995
+ 3031 286
+ 2200 117
+ 2120 3033
+ 3034 288
= 3032 3035
imp 3036 89
all 3037
imp 3038 89
imp 3039 89
all 3040
imp 3041 89
imp 3030 3042
all 3043
+ 2165 132
+ 3045 286
+ 1369 2200
+ 3047 288
= 3046 3048
imp 3049 89
all 3050
imp 3051 89
imp 3052 89
all 3053
imp 3054 89
+ 1367 17
+ 3056 286
+ 655 117
+ 3058 288
= 3057 3059
imp 3060 89
all 3061
imp 3062 89
imp 3063 89
all 3064
imp 3065 89
imp 3066 89
imp 3055 3067
imp 3068 89
+ 2166 138
+ 3070 286
+ 2142 3033
+ 3072 288
= 3071 3073
imp 3074 89
all 3075
imp 3076 89
imp 3077 89
all 3078
imp 3079 89
imp 3069 3080
all 3081
all 3082
+ 735 628
+ 3084 132
+ 3085 286
+ 2165 318
+ 3087 288
= 3086 3088
imp 3089 89
all 3090
imp 3091 89
imp 3092 89
all 3093
imp 3094 89
+ 1369 17
+ 3096 286
+ 1367 117
+ 3098 288
= 3097 3099
imp 3100 89
all 3101
imp 3102 89
imp 3103 89
all 3104
imp 3105 89
imp 3106 89
imp 3095 3107
imp 3108 89
+ 3084 1369
+ 3110 138
+ 3111 286
+ 2166 611
+ 3113 288
= 3112 3114
imp 3115 89
all 3116
imp 3117 89
imp 3118 89
all 3119
imp 3120 89
imp 3109 3121
all 3122
all 3123
all 3124
+ 749 630
+ 3126 132
+ 3127 286
+ 3084 318
+ 3129 288
= 3128 3130
imp 3131 89
all 3132
imp 3133 89
imp 3134 89
all 3135
imp 3136 89
+ 2165 17
+ 3138 286
= 3139 695
imp 3140 89
all 3141
imp 3142 89
imp 3143 89
all 3144
imp 3145 89
imp 3146 89
imp 3137 3147
imp 3148 89
+ 3126 2165
+ 3150 138
+ 3151 286
+ 3084 590
+ 3153 611
+ 3154 288
= 3152 3155
imp 3156 89
all 3157
imp 3158 89
imp 3159 89
all 3160
imp 3161 89
imp 3149 3162
all 3163
all 3164
all 3165
all 3166
+ 746 750
+ 3168 132
+ 3169 286
+ 3126 318
+ 3171 288
= 3170 3172
imp 3173 89
all 3174
imp 3175 89
imp 3176 89
all 3177
imp 3178 89
imp 3179 703
imp 3180 89
+ 3168 634
+ 3182 138
+ 3183 286
+ 3126 590
+ 3185 611
+ 3186 288
= 3184 3187
imp 3188 89
all 3189
imp 3190 89
imp 3191 89
all 3192
imp 3193 89
imp 3181 3194
all 3195
all 3196
all 3197
all 3198
all 3199
+ 734 729
+ 3201 132
+ 3202 286
= 3203 684
imp 3204 89
all 3205
imp 3206 89
imp 3207 89
all 3208
imp 3209 89
imp 3210 703
imp 3211 89
+ 3201 634
+ 3213 138
+ 3214 286
= 3215 711
imp 3216 89
all 3217
imp 3218 89
imp 3219 89
all 3220
imp 3221 89
imp 3212 3222
all 3223
all 3224
all 3225
all 3226
all 3227
all 3228
spec 726 660 1480
spec 3229 656 3230
spec 3200 2187 3231
spec 3167 133 3232
spec 3125 2200 3233
spec 3083 2830 3234
spec 3044 2200 3235
spec 3005 2830 3236
+ 318 0
+ 3238 286
= 3239 1558
imp 3240 89
all 3241
imp 3242 89
imp 3243 89
all 3244
imp 3245 89
+ 117 0
+ 3247 286
= 3248 413
imp 3249 89
all 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
imp 3255 89
imp 3246 3256
imp 3257 89
+ 628 0
+ 3259 286
= 3260 1504
imp 3261 89
all 3262
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
+ 634 0
+ 3268 286
= 3269 1536
imp 3270 89
all 3271
imp 3272 89
imp 3273 89
all 3274
imp 3275 89
imp 3276 89
imp 3267 3277
imp 3278 89
+ 630 0
+ 3280 286
+ 628 273
+ 3282 288
= 3281 3283
imp 3284 89
all 3285
imp 3286 89
imp 3287 89
all 3288
imp 3289 89
+ 1483 286
+ 634 273
+ 3292 288
= 3291 3293
imp 3294 89
all 3295
imp 3296 89
imp 3297 89
all 3298
imp 3299 89
imp 3300 89
imp 3290 3301
imp 3302 89
+ 1515 286
+ 318 273
+ 3305 288
= 3304 3306
imp 3307 89
all 3308
imp 3309 89
imp 3310 89
all 3311
imp 3312 89
+ 138 286
+ 117 273
+ 3315 288
= 3314 3316
imp 3317 89
all 3318
imp 3319 89
imp 3320 89
all 3321
imp 3322 89
imp 3323 89
imp 3313 3324
imp 3325 89
+ 0 17
+ 659 3327
+ 3328 286
= 3329 2984
imp 3330 89
all 3331
imp 3332 89
imp 3333 89
all 3334
imp 3335 89
imp 3336 89
imp 2980 3337
imp 3338 89
imp 3326 3339
imp 3303 3340
+ 750 0
+ 3342 286
+ 630 273
+ 3344 288
= 3343 3345
imp 3346 89
all 3347
imp 3348 89
imp 3349 89
all 3350
imp 3351 89
imp 3267 89
imp 3352 3353
imp 3354 89
+ 645 286
= 3356 560
imp 3357 89
all 3358
imp 3359 89
imp 3360 89
all 3361
imp 3362 89
imp 3363 89
imp 3276 3364
imp 3365 89
+ 655 3327
+ 3367 286
+ 273 117
+ 659 3369
+ 3370 288
= 3368 3371
imp 3372 89
all 3373
imp 3374 89
imp 3375 89
all 3376
imp 3377 89
imp 3378 89
imp 3016 3379
imp 3380 89
imp 3366 3381
imp 3355 3382
all 3383
+ 729 0
+ 3385 286
+ 750 273
+ 3387 288
= 3386 3388
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
all 3393
imp 3394 89
imp 3290 89
imp 3395 3396
imp 3397 89
+ 659 286
= 3399 3293
imp 3400 89
all 3401
imp 3402 89
imp 3403 89
all 3404
imp 3405 89
+ 656 286
+ 611 288
= 3407 3408
imp 3409 89
all 3410
imp 3411 89
imp 3412 89
all 3413
imp 3414 89
imp 3415 89
imp 3406 3416
imp 3417 89
+ 0 132
+ 2165 3419
+ 3420 286
= 3421 3048
imp 3422 89
all 3423
imp 3424 89
imp 3425 89
all 3426
imp 3427 89
+ 1367 3327
+ 3429 286
+ 655 3369
+ 3431 288
= 3430 3432
imp 3433 89
all 3434
imp 3435 89
imp 3436 89
all 3437
imp 3438 89
imp 3439 89
imp 3428 3440
imp 3441 89
imp 3418 3442
imp 3398 3443
all 3444
all 3445
+ 735 0
+ 3447 286
+ 729 273
+ 3449 288
= 3448 3450
imp 3451 89
all 3452
imp 3453 89
imp 3454 89
all 3455
imp 3456 89
imp 3352 89
imp 3457 3458
imp 3459 89
+ 3084 3419
+ 3461 286
+ 273 318
+ 2165 3463
+ 3464 288
= 3462 3465
imp 3466 89
all 3467
imp 3468 89
imp 3469 89
all 3470
imp 3471 89
+ 1369 3327
+ 3473 286
+ 1367 3369
+ 3475 288
= 3474 3476
imp 3477 89
all 3478
imp 3479 89
imp 3480 89
all 3481
imp 3482 89
imp 3483 89
imp 3472 3484
imp 3485 89
imp 705 3486
imp 3460 3487
all 3488
all 3489
all 3490
+ 749 0
+ 3492 286
+ 735 273
+ 3494 288
= 3493 3495
imp 3496 89
all 3497
imp 3498 89
imp 3499 89
all 3500
imp 3501 89
imp 3395 89
imp 3502 3503
imp 3504 89
+ 630 132
+ 3506 286
+ 655 288
= 3507 3508
imp 3509 89
all 3510
imp 3511 89
imp 3512 89
all 3513
imp 3514 89
+ 633 17
+ 3516 286
= 3517 695
imp 3518 89
all 3519
imp 3520 89
imp 3521 89
all 3522
imp 3523 89
imp 3524 89
imp 3515 3525
imp 3526 89
+ 3126 3419
+ 3528 286
+ 3084 3463
+ 3530 288
= 3529 3531
imp 3532 89
all 3533
imp 3534 89
imp 3535 89
all 3536
imp 3537 89
+ 2165 3327
+ 3539 286
+ 1001 3369
+ 3541 288
= 3540 3542
imp 3543 89
all 3544
imp 3545 89
imp 3546 89
all 3547
imp 3548 89
imp 3549 89
imp 3538 3550
imp 3551 89
imp 3527 3552
imp 3505 3553
all 3554
all 3555
all 3556
all 3557
+ 746 0
+ 3559 286
+ 749 273
+ 3561 288
= 3560 3562
imp 3563 89
all 3564
imp 3565 89
imp 3566 89
all 3567
imp 3568 89
imp 3457 89
imp 3569 3570
imp 3571 89
+ 750 132
+ 3573 286
+ 630 318
+ 3575 288
= 3574 3576
imp 3577 89
all 3578
imp 3579 89
imp 3580 89
all 3581
imp 3582 89
imp 3583 703
imp 3584 89
+ 3168 3419
+ 3586 286
+ 3126 3463
+ 3588 288
= 3587 3589
imp 3590 89
all 3591
imp 3592 89
imp 3593 89
all 3594
imp 3595 89
+ 735 634
+ 3597 3327
+ 3598 286
+ 729 590
+ 3600 3369
+ 3601 288
= 3599 3602
imp 3603 89
all 3604
imp 3605 89
imp 3606 89
all 3607
imp 3608 89
imp 3609 89
imp 3596 3610
imp 3611 89
imp 3585 3612
imp 3572 3613
all 3614
all 3615
all 3616
all 3617
all 3618
+ 734 0
+ 3620 286
+ 746 273
+ 3622 288
= 3621 3623
imp 3624 89
all 3625
imp 3626 89
imp 3627 89
all 3628
imp 3629 89
imp 3502 89
imp 3630 3631
imp 3632 89
+ 785 286
= 3634 684
imp 3635 89
all 3636
imp 3637 89
imp 3638 89
all 3639
imp 3640 89
imp 3641 703
imp 3642 89
+ 3201 3419
+ 3644 286
+ 746 633
+ 3646 3463
+ 3647 288
= 3645 3648
imp 3649 89
all 3650
imp 3651 89
imp 3652 89
all 3653
imp 3654 89
+ 749 634
+ 3656 3327
+ 3657 286
+ 735 590
+ 3659 3369
+ 3660 288
= 3658 3661
imp 3662 89
all 3663
imp 3664 89
imp 3665 89
all 3666
imp 3667 89
imp 3668 89
imp 3655 3669
imp 3670 89
imp 3643 3671
imp 3633 3672
all 3673
all 3674
all 3675
all 3676
all 3677
all 3678
+ 728 0
+ 3680 286
+ 734 273
+ 3682 288
= 3681 3683
imp 3684 89
all 3685
imp 3686 89
imp 3687 89
all 3688
imp 3689 89
imp 3569 89
imp 3690 3691
imp 3692 89
+ 784 3419
+ 3694 286
+ 788 3463
+ 3696 288
= 3695 3697
imp 3698 89
all 3699
imp 3700 89
imp 3701 89
all 3702
imp 3703 89
+ 799 3327
+ 3705 286
+ 803 3369
+ 3707 288
= 3706 3708
imp 3709 89
all 3710
imp 3711 89
imp 3712 89
all 3713
imp 3714 89
imp 3715 89
imp 3704 3716
imp 3717 89
imp 705 3718
imp 3693 3719
all 3720
all 3721
all 3722
all 3723
all 3724
all 3725
all 3726
+ 731 0
+ 3728 286
+ 728 273
+ 3730 288
= 3729 3731
imp 3732 89
all 3733
imp 3734 89
imp 3735 89
all 3736
imp 3737 89
+ 734 630
+ 3739 286
= 3740 3623
imp 3741 89
all 3742
imp 3743 89
imp 3744 89
all 3745
imp 3746 89
imp 3747 89
imp 3738 3748
imp 3749 89
+ 731 628
+ 3751 3419
+ 3752 286
+ 728 633
+ 3754 3463
+ 3755 288
= 3753 3756
imp 3757 89
all 3758
imp 3759 89
imp 3760 89
all 3761
imp 3762 89
+ 734 634
+ 3764 800
+ 3765 286
+ 746 590
+ 3767 3369
+ 3768 288
= 3766 3769
imp 3770 89
all 3771
imp 3772 89
imp 3773 89
all 3774
imp 3775 89
imp 3776 89
imp 3763 3777
imp 3778 89
imp 705 3779
imp 3750 3780
all 3781
all 3782
all 3783
all 3784
all 3785
all 3786
all 3787
all 3788
v n19
+ 3790 0
+ 3791 286
+ 731 273
+ 3793 288
= 3792 3794
imp 3795 89
all 3796
imp 3797 89
imp 3798 89
all 3799
imp 3800 89
+ 728 630
+ 3802 286
+ 734 750
+ 3804 288
= 3803 3805
imp 3806 89
all 3807
imp 3808 89
imp 3809 89
all 3810
imp 3811 89
imp 3812 89
imp 3801 3813
imp 3814 89
+ 3790 628
+ 3816 3419
+ 3817 286
+ 731 633
+ 3819 3463
+ 3820 288
= 3818 3821
imp 3822 89
all 3823
imp 3824 89
imp 3825 89
all 3826
imp 3827 89
+ 728 634
+ 3829 800
+ 3830 286
+ 734 590
+ 3832 804
+ 3833 288
= 3831 3834
imp 3835 89
all 3836
imp 3837 89
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
imp 3828 3842
imp 3843 89
imp 705 3844
imp 3815 3845
all 3846
all 3847
all 3848
all 3849
all 3850
all 3851
all 3852
all 3853
all 3854
v n20
+ 3856 729
+ 3857 286
+ 3790 273
+ 3859 288
= 3858 3860
imp 3861 89
all 3862
imp 3863 89
imp 3864 89
all 3865
imp 3866 89
+ 731 630
+ 3868 286
+ 728 750
+ 3870 288
= 3869 3871
imp 3872 89
all 3873
imp 3874 89
imp 3875 89
all 3876
imp 3877 89
imp 3878 89
imp 3867 3879
imp 3880 89
+ 3856 628
+ 3882 785
+ 3883 286
+ 3790 633
+ 3885 3463
+ 3886 288
= 3884 3887
imp 3888 89
all 3889
imp 3890 89
imp 3891 89
all 3892
imp 3893 89
+ 731 634
+ 3895 800
+ 3896 286
+ 728 590
+ 3898 804
+ 3899 288
= 3897 3900
imp 3901 89
all 3902
imp 3903 89
imp 3904 89
all 3905
imp 3906 89
imp 3907 89
imp 3894 3908
imp 3909 89
imp 705 3910
imp 3881 3911
all 3912
all 3913
all 3914
all 3915
all 3916
all 3917
all 3918
all 3919
all 3920
all 3921
v n21
+ 3923 729
+ 3924 286
+ 3856 735
+ 3926 288
= 3925 3927
imp 3928 89
all 3929
imp 3930 89
imp 3931 89
all 3932
imp 3933 89
+ 3790 630
+ 3935 286
+ 731 750
+ 3937 288
= 3936 3938
imp 3939 89
all 3940
imp 3941 89
imp 3942 89
all 3943
imp 3944 89
imp 3945 89
imp 3934 3946
imp 3947 89
+ 3923 628
+ 3949 785
+ 3950 286
+ 3856 633
+ 3952 789
+ 3953 288
= 3951 3954
imp 3955 89
all 3956
imp 3957 89
imp 3958 89
all 3959
imp 3960 89
+ 3790 634
+ 3962 800
+ 3963 286
+ 731 590
+ 3965 804
+ 3966 288
= 3964 3967
imp 3968 89
all 3969
imp 3970 89
imp 3971 89
all 3972
imp 3973 89
imp 3974 89
imp 3961 3975
imp 3976 89
imp 705 3977
imp 3948 3978
all 3979
all 3980
all 3981
all 3982
all 3983
all 3984
all 3985
all 3986
all 3987
all 3988
all 3989
v n22
+ 3991 729
+ 3992 286
+ 3923 735
+ 3994 288
= 3993 3995
imp 3996 89
all 3997
imp 3998 89
imp 3999 89
all 4000
imp 4001 89
+ 3856 630
+ 4003 286
+ 751 288
= 4004 4005
imp 4006 89
all 4007
imp 4008 89
imp 4009 89
all 4010
imp 4011 89
imp 4012 89
imp 4002 4013
imp 4014 89
+ 3991 628
+ 4016 785
+ 4017 286
+ 3923 633
+ 4019 789
+ 4020 288
= 4018 4021
imp 4022 89
all 4023
imp 4024 89
imp 4025 89
all 4026
imp 4027 89
+ 3856 634
+ 4029 800
+ 4030 286
+ 805 288
= 4031 4032
imp 4033 89
all 4034
imp 4035 89
imp 4036 89
all 4037
imp 4038 89
imp 4039 89
imp 4028 4040
imp 4041 89
imp 705 4042
imp 4015 4043
all 4044
all 4045
all 4046
all 4047
all 4048
all 4049
all 4050
all 4051
all 4052
all 4053
all 4054
all 4055
v n23
+ 4057 729
+ 4058 286
+ 3991 735
+ 4060 288
= 4059 4061
imp 4062 89
all 4063
imp 4064 89
imp 4065 89
all 4066
imp 4067 89
+ 747 286
= 4069 4005
imp 4070 89
all 4071
imp 4072 89
imp 4073 89
all 4074
imp 4075 89
imp 4076 89
imp 4068 4077
imp 4078 89
+ 4057 628
+ 4080 785
+ 4081 286
+ 3991 633
+ 4083 789
+ 4084 288
= 4082 4085
imp 4086 89
all 4087
imp 4088 89
imp 4089 89
all 4090
imp 4091 89
+ 801 286
= 4093 4032
imp 4094 89
all 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
imp 4100 89
imp 4092 4101
imp 4102 89
imp 705 4103
imp 4079 4104
all 4105
all 4106
all 4107
all 4108
all 4109
all 4110
all 4111
all 4112
all 4113
all 4114
all 4115
all 4116
all 4117
v n24
+ 4119 729
+ 4120 286
+ 736 288
= 4121 4122
imp 4123 89
all 4124
imp 4125 89
imp 4126 89
all 4127
imp 4128 89
imp 4129 4077
imp 4130 89
+ 4119 628
+ 4132 785
+ 4133 286
+ 790 288
= 4134 4135
imp 4136 89
all 4137
imp 4138 89
imp 4139 89
all 4140
imp 4141 89
imp 4142 4101
imp 4143 89
imp 705 4144
imp 4131 4145
all 4146
all 4147
all 4148
all 4149
all 4150
all 4151
all 4152
all 4153
all 4154
all 4155
all 4156
all 4157
all 4158
all 4159
+ 730 286
= 4161 4122
imp 4162 89
all 4163
imp 4164 89
imp 4165 89
all 4166
imp 4167 89
imp 4168 4077
imp 4169 89
+ 786 286
= 4171 4135
imp 4172 89
all 4173
imp 4174 89
imp 4175 89
all 4176
imp 4177 89
imp 4178 4101
imp 4179 89
imp 705 4180
imp 4170 4181
all 4182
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
spec 834 274 1480
spec 4197 634 4198
spec 4160 590 4199
spec 4118 318 4200
spec 4056 132 4201
spec 3990 273 4202
spec 3922 0 4203
spec 3855 273 4204
spec 3789 0 4205
spec 3727 117 4206
spec 3679 17 4207
spec 3619 5 4208
spec 3558 1 4209
spec 3491 273 4210
spec 3446 0 4211
spec 3384 273 4212
spec 3341 0 4213
imp 3267 1511
imp 1511 3267
imp 4216 89
imp 4215 4217
+ 628 17
+ 4219 288
= 3281 4220
imp 4221 89
all 4222
imp 4223 89
imp 4224 89
all 4225
imp 4226 89
+ 630 286
= 4228 4220
imp 4229 89
all 4230
imp 4231 89
imp 4232 89
all 4233
imp 4234 89
imp 4227 4235
imp 4235 4227
imp 4237 89
imp 4236 4238
imp 4239 89
+ 377 288
= 3343 4241
imp 4242 89
all 4243
imp 4244 89
imp 4245 89
all 4246
imp 4247 89
+ 750 286
= 4249 4241
imp 4250 89
all 4251
imp 4252 89
imp 4253 89
all 4254
imp 4255 89
imp 4248 4256
imp 4256 4248
imp 4258 89
imp 4257 4259
imp 4260 89
all 4261
+ 836 286
= 4263 4241
imp 4264 89
all 4265
imp 4266 89
imp 4267 89
all 4268
imp 4269 89
= 1683 4241
imp 4271 89
all 4272
imp 4273 89
imp 4274 89
all 4275
imp 4276 89
imp 4270 4277
imp 4277 4270
imp 4279 89
imp 4278 4280
imp 4281 89
all 4282
all 4283
spec 859 274 1480
spec 4284 634 4285
spec 4262 590 4286
spec 4240 273 4287
mp 4216 1480 1480
intro 4289
intro 4290
mp 4218 4288 4291
intro 4292
dne 4293
mp 1511 4294 1480
mp 3267 1480 4295
imp 3276 1543
imp 1543 3276
imp 4298 89
imp 4297 4299
+ 692 288
= 3291 4301
imp 4302 89
all 4303
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
+ 633 286
= 4309 4301
imp 4310 89
all 4311
imp 4312 89
imp 4313 89
all 4314
imp 4315 89
imp 4308 4316
imp 4316 4308
imp 4318 89
imp 4317 4319
imp 4320 89
= 3260 4241
imp 4322 89
all 4323
imp 4324 89
imp 4325 89
all 4326
imp 4327 89
= 1482 4241
imp 4329 89
all 4330
imp 4331 89
imp 4332 89
all 4333
imp 4334 89
imp 4328 4335
imp 4335 4328
imp 4337 89
imp 4336 4338
imp 4339 89
all 4340
spec 4284 318 4285
spec 4341 132 4342
spec 4321 273 4343
mp 4298 1480 1480
intro 4345
intro 4346
mp 4300 4344 4347
intro 4348
dne 4349
mp 1543 4350 1480
mp 3276 4296 4351
intro 4352
mp 3279 4214 4353
imp 3246 1565
imp 1565 3246
imp 4356 89
imp 4355 4357
+ 645 288
= 3304 4359
imp 4360 89
all 4361
imp 4362 89
imp 4363 89
all 4364
imp 4365 89
+ 590 286
= 4367 4359
imp 4368 89
all 4369
imp 4370 89
imp 4371 89
all 4372
imp 4373 89
imp 4366 4374
imp 4374 4366
imp 4376 89
imp 4375 4377
imp 4378 89
= 3269 4241
imp 4380 89
all 4381
imp 4382 89
imp 4383 89
all 4384
imp 4385 89
= 1514 4241
imp 4387 89
all 4388
imp 4389 89
imp 4390 89
all 4391
imp 4392 89
imp 4386 4393
imp 4393 4386
imp 4395 89
imp 4394 4396
imp 4397 89
all 4398
spec 4284 117 4285
spec 4399 17 4400
spec 4379 273 4401
mp 4356 1480 1480
intro 4403
intro 4404
mp 4358 4402 4405
intro 4406
dne 4407
mp 1565 4408 1480
mp 3246 1480 4409
imp 3255 420
imp 420 3255
imp 4412 89
imp 4411 4413
= 3239 4241
imp 4415 89
all 4416
imp 4417 89
imp 4418 89
all 4419
imp 4420 89
= 558 4241
imp 4422 89
all 4423
imp 4424 89
imp 4425 89
all 4426
imp 4427 89
imp 4421 4428
imp 4428 4421
imp 4430 89
imp 4429 4431
imp 4432 89
all 4433
spec 4284 5 4285
spec 4434 1 4435
spec 4282 273 4436
mp 4412 1480 1480
intro 4438
intro 4439
mp 4414 4437 4440
intro 4441
dne 4442
mp 420 4443 1480
mp 3255 4410 4444
intro 4445
mp 3258 4354 4446
mp 2969 3237 4447
subst 2829 2832 2188 2944 4448
subst 2199 2202 2203 2820 4449
mp 2119 2192 4450
mp 1365 4451 1480
mp 1654 2110 4452
mp 1619 1641 4453
+ 274 0
= 4455 274
spec 1609 0 1480
= 4455 1
= 1 274
subst 4459 274 1745 1881 1878
+ 1 0
= 4455 4461
refl 4455
law 4463
subst 4462 274 1745 1881 4464
subst 4458 2059 1745 2063 4465
subst 4458 1745 274 4460 4466
mp 4456 4457 4467
intro 4468
mp 1611 4454 4469
+ 51 273
= 4471 274
spec 1604 273 1480
= 4471 1
= 4471 221
refl 4471
law 4476
subst 4475 273 1578 1596 4477
subst 4474 1745 274 4460 4478
mp 4472 4473 4479
intro 4480
mp 1606 4470 4481
subst 281 273 0 4482 1598
mp 1568 1602 4483
intro 4484
dne 4485
intro 4486
mp 411 1480 1480
mp 420 4487 4488
mp 1469 1480 4489
intro 4490
+ 2714 286
+ 645 0
+ 4493 288
= 4492 4494
imp 4495 89
all 4496
imp 4497 89
imp 4498 89
all 4499
imp 4500 89
+ 889 634
+ 896 633
= 4502 4503
+ 903 590
= 901 4505
imp 4506 89
imp 4504 4507
imp 4508 89
imp 4509 89
all 4510
imp 4511 89
imp 4512 89
all 4513
imp 4514 89
imp 4515 89
all 4516
imp 4517 89
imp 4518 89
all 4519
imp 4520 89
imp 4501 4521
+ 660 286
+ 656 0
+ 4524 288
= 4523 4525
imp 4526 89
all 4527
imp 4528 89
imp 4529 89
all 4530
imp 4531 89
+ 889 633
+ 896 628
= 4533 4534
imp 4535 906
imp 4536 89
imp 4537 89
all 4538
imp 4539 89
imp 4540 89
all 4541
imp 4542 89
imp 4543 89
all 4544
imp 4545 89
imp 4546 89
all 4547
imp 4548 89
imp 4532 4549
all 4550
+ 633 117
+ 4552 286
= 4553 876
imp 4554 89
all 4555
imp 4556 89
imp 4557 89
all 4558
imp 4559 89
+ 896 630
= 890 4561
imp 4562 906
imp 4563 89
imp 4564 89
all 4565
imp 4566 89
imp 4567 89
all 4568
imp 4569 89
imp 4570 89
all 4571
imp 4572 89
imp 4573 89
all 4574
imp 4575 89
imp 4560 4576
all 4577
all 4578
spec 924 117 1480
spec 4579 17 4580
spec 4551 5 4581
spec 4522 1 4582
+ 274 286
= 4584 289
imp 4585 89
all 4586
imp 4587 89
imp 4588 89
all 4589
imp 4590 89
+ 138 274
+ 4592 288
= 874 4593
imp 4594 89
all 4595
imp 4596 89
imp 4597 89
all 4598
imp 4599 89
+ 611 274
+ 4601 288
= 4492 4602
imp 4603 89
all 4604
imp 4605 89
imp 4606 89
all 4607
imp 4608 89
= 4584 576
imp 4610 89
all 4611
imp 4612 89
imp 4613 89
all 4614
imp 4615 89
+ 611 17
+ 4617 288
= 4492 4618
imp 4619 89
all 4620
imp 4621 89
imp 4622 89
all 4623
imp 4624 89
imp 4616 4625
imp 4609 4626
+ 2716 286
+ 2714 117
+ 4629 288
= 4628 4630
imp 4631 89
all 4632
imp 4633 89
imp 4634 89
all 4635
imp 4636 89
+ 2714 17
+ 4638 288
= 4628 4639
imp 4640 89
all 4641
imp 4642 89
imp 4643 89
all 4644
imp 4645 89
imp 583 4646
imp 4637 4647
all 4648
+ 709 286
= 4650 560
imp 4651 89
all 4652
imp 4653 89
imp 4654 89
all 4655
imp 4656 89
= 4650 568
imp 4658 89
all 4659
imp 4660 89
imp 4661 89
all 4662
imp 4663 89
imp 583 4664
imp 4657 4665
all 4666
all 4667
imp 583 575
imp 567 4669
all 4670
all 4671
all 4672
spec 946 274 1480
spec 4673 140 4674
spec 4668 25 4675
spec 4649 274 4676
spec 4627 0 4677
= 4492 576
imp 4679 89
all 4680
imp 4681 89
imp 4682 89
all 4683
imp 4684 89
+ 273 51
+ 25 4686
+ 25 274
+ 140 4686
= 4689 1
+ 51 42
+ 51 4691
+ 51 4692
+ 140 274
= 1 4694
= 4694 1
+ 42 1745
+ 538 1745
= 4698 1
+ 51 17
+ 51 4700
+ 51 4701
+ 1 4702
+ 51 117
+ 51 4704
+ 51 4705
+ 5 4706
= 4707 1
+ 1 4701
+ 51 4709
+ 5 4705
+ 51 4711
= 4712 221
= 4711 1
+ 1 4700
+ 51 4715
+ 5 4704
+ 51 4717
= 4718 221
spec 2287 17 2289
refl 4716
law 4721
subst 4719 4715 4691 4720 4722
spec 2287 4700 2289
subst 4714 4716 4692 4723 4724
refl 4710
law 4726
subst 4713 4709 4692 4725 4727
spec 2287 4701 2289
subst 4708 4710 4693 4728 4729
+ 17 1745
+ 1 4731
+ 117 1745
+ 5 4733
= 4734 8
= 4733 1
+ 17 1578
+ 51 4737
+ 117 1578
+ 51 4739
= 4740 221
= 4739 1
+ 51 402
+ 117 51
+ 51 4744
= 4745 221
+ 1 117
= 118 4747
spec 15 17 1480
spec 4748 51 4749
refl 4743
law 4751
subst 4746 402 4700 4750 4752
spec 2394 51 2400
subst 4742 4743 4701 4753 4754
refl 4738
law 4756
subst 4741 4737 4701 4755 4757
spec 2394 1578 2400
subst 4736 4738 4702 4758 4759
refl 4732
law 4761
subst 4735 4731 4702 4760 4762
+ 538 1
= 4764 2704
spec 22 17 2680
spec 4765 1745 4766
subst 4699 4732 4703 4763 4767
subst 4699 4703 4693 4730 4768
+ 42 274
+ 538 274
= 4771 4764
refl 4770
law 4773
subst 4772 274 1745 1881 4774
+ 1 274
= 4694 4776
spec 4748 1 4749
refl 4688
law 4779
subst 4777 25 42 4778 4780
subst 4696 4770 4697 4775 4781
subst 4696 4697 4693 4769 4782
subst 4695 4688 4693 4783 4780
+ 42 4686
+ 538 4686
= 4786 4764
= 4686 1
+ 1 51
= 4686 4789
refl 4686
law 4791
subst 4790 273 1578 1596 4792
subst 4788 1857 1745 1858 4793
refl 4785
law 4795
subst 4787 4686 1745 4794 4796
+ 1 4686
= 4689 4798
refl 4687
law 4800
subst 4799 25 42 4778 4801
subst 4690 4785 4697 4797 4802
subst 4690 4697 4693 4769 4803
subst 4690 4693 4688 4784 4804
+ 611 4686
+ 4806 288
= 287 4807
imp 4808 89
all 4809
imp 4810 89
imp 4811 89
all 4812
imp 4813 89
+ 140 2830
+ 138 2830
= 4816 1
= 1 138
= 133 2695
spec 15 117 1480
spec 4819 5 4820
refl 140
law 4822
subst 4818 140 538 4821 4823
+ 538 0
add0 538
law 4826
+ 538 2830
+ 481 2830
+ 481 1
= 4829 4830
refl 4828
law 4832
subst 4831 2830 0 2921 4833
= 4816 2927
refl 4815
law 4836
subst 4835 140 538 4821 4837
subst 4817 4828 4825 4834 4838
subst 4817 4825 538 4827 4839
subst 4817 538 140 4824 4840
= 3248 403
imp 4842 89
all 4843
imp 4844 89
imp 4845 89
all 4846
imp 4847 89
imp 4848 89
imp 3246 4849
imp 4850 89
+ 4744 288
= 3314 4852
imp 4853 89
all 4854
imp 4855 89
imp 4856 89
all 4857
imp 4858 89
imp 4859 89
imp 3313 4860
imp 4861 89
+ 2714 3327
+ 4863 286
= 4864 4807
imp 4865 89
all 4866
imp 4867 89
imp 4868 89
all 4869
imp 4870 89
imp 4862 4871
+ 2716 3327
+ 4873 286
+ 2714 3369
+ 4875 288
= 4874 4876
imp 4877 89
all 4878
imp 4879 89
imp 4880 89
all 4881
imp 4882 89
imp 3366 4883
all 4884
+ 709 138
+ 4886 286
+ 2716 3369
+ 4888 288
= 4887 4889
imp 4890 89
all 4891
imp 4892 89
imp 4893 89
all 4894
imp 4895 89
imp 3418 4896
all 4897
all 4898
+ 630 633
+ 4900 138
+ 4901 286
+ 629 611
+ 4903 288
= 4902 4904
imp 4905 89
all 4906
imp 4907 89
imp 4908 89
all 4909
imp 4910 89
imp 3527 4911
all 4912
all 4913
all 4914
all 4915
+ 1369 138
+ 4917 286
+ 1367 611
+ 4919 288
= 4918 4920
imp 4921 89
all 4922
imp 4923 89
imp 4924 89
all 4925
imp 4926 89
imp 3585 4927
all 4928
all 4929
all 4930
all 4931
all 4932
+ 729 634
+ 4934 138
+ 4935 286
= 4936 711
imp 4937 89
all 4938
imp 4939 89
imp 4940 89
all 4941
imp 4942 89
imp 3643 4943
all 4944
all 4945
all 4946
all 4947
all 4948
all 4949
spec 726 117 1480
spec 4950 17 4951
spec 4933 5 4952
spec 4916 1 4953
spec 722 273 4954
spec 4899 0 4955
spec 4885 51 4956
spec 4872 0 4957
imp 4848 410
imp 410 4848
imp 4960 89
imp 4959 4961
spec 4282 51 4436
mp 4960 1480 1480
intro 4964
intro 4965
mp 4962 4963 4966
intro 4967
dne 4968
mp 410 4969 1480
mp 4848 4410 4970
intro 4971
mp 4851 4958 4972
subst 4814 4815 140 4841 4973
subst 4685 4687 4688 4805 4974
mp 4600 4678 4975
+ 274 1733
= 4977 289
imp 4978 89
all 4979
imp 4980 89
spec 4589 0 1480
* 274 51
+ 0 4983
= 4977 4984
spec 4979 51 1480
= 4977 1
= 1 4984
= 4984 1
+ 0 1745
spec 3 1745 1480
= 4984 2
= 4983 1
* 1745 51
= 4994 1
* 1578 51
+ 1786 4996
= 4997 1
+ 51 4996
= 4999 221
= 4996 1
spec 1823 51 1829
subst 5001 1787 1578 1800 5002
refl 4999
law 5004
subst 5000 4996 1578 5003 5005
+ 1 4996
= 4997 5007
refl 4997
law 5009
subst 5008 1786 51 1791 5010
subst 4998 4999 1745 5006 5011
spec 1844 51 1845
subst 4995 4997 1745 5012 5013
= 4983 52
refl 4983
law 5016
subst 5015 274 1745 1881 5017
subst 4993 4994 1745 5014 5018
refl 4984
law 5020
subst 4992 4983 1745 5019 5021
subst 4989 4990 1745 4991 5022
subst 4988 4984 1745 5023 5021
+ 1745 1733
= 5025 1943
refl 5025
law 5027
subst 5026 1733 0 1913 5028
= 4977 1917
refl 4977
law 5031
subst 5030 274 1745 1881 5032
subst 4987 5025 2059 5029 5033
subst 4987 2059 1745 2063 5034
subst 4987 1745 4984 5024 5035
mp 4985 4986 5036
intro 5037
mp 4981 4982 5038
intro 5039
mp 4591 4976 5040
mp 883 4583 5041
mp 920 1480 5042
intro 5043
dne 5044
mp 1469 1480 5045
intro 5046
mp 411 4491 5047
intro 5048
dne 5049
intro 5050
mp 401 1480 1480
mp 421 5051 5052
mp 1469 1480 5053
intro 5054
+ 1402 893
+ 628 5056
+ 5057 0
+ 5058 286
+ 1396 886
+ 633 5060
+ 5061 0
+ 5062 288
= 5059 5063
imp 5064 89
all 5065
imp 5066 89
imp 5067 89
all 5068
imp 5069 89
+ 886 1402
+ 5071 893
+ 634 5072
+ 5073 0
+ 5074 286
+ 893 1396
+ 5076 886
+ 590 5077
+ 5078 0
+ 5079 288
= 5075 5080
imp 5081 89
all 5082
imp 5083 89
imp 5084 89
all 5085
imp 5086 89
imp 5087 89
imp 5070 5088
imp 5089 89
+ 5057 286
= 5091 5063
imp 5092 89
all 5093
imp 5094 89
imp 5095 89
all 5096
imp 5097 89
+ 5073 286
= 5099 5080
imp 5100 89
all 5101
imp 5102 89
imp 5103 89
all 5104
imp 5105 89
imp 5106 89
imp 5098 5107
imp 5108 89
+ 1392 1394
+ 1401 884
+ 5110 5111
+ 630 5112
+ 5113 286
+ 1408 1400
+ 1395 891
+ 5115 5116
+ 628 5117
+ 5118 0
+ 5119 288
= 5114 5120
imp 5121 89
all 5122
imp 5123 89
imp 5124 89
all 5125
imp 5126 89
+ 5116 5110
+ 5128 5111
+ 633 5129
+ 5130 286
= 5131 393
imp 5132 89
all 5133
imp 5134 89
imp 5135 89
all 5136
imp 5137 89
imp 5138 89
imp 5127 5139
imp 5140 89
* 51 633
+ 5142 1391
+ 5143 5110
+ 750 5144
+ 1316 5145
* 0 633
+ 5147 1414
+ 5148 5115
+ 729 5149
+ 1319 5150
= 5146 5151
+ 5110 5148
+ 5153 5115
+ 630 5154
+ 1331 5155
= 1327 5156
imp 5157 89
imp 5152 5158
imp 5159 89
imp 5160 89
all 5161
imp 5162 89
imp 5163 89
all 5164
imp 5165 89
imp 5166 89
all 5167
imp 5168 89
imp 5169 89
all 5170
imp 5171 89
imp 5141 5172
+ 895 893
+ 5174 888
+ 132 5175
+ 1441 286
+ 1438 0
+ 5178 288
= 5177 5179
imp 5180 89
all 5181
imp 5182 89
imp 5183 89
all 5184
imp 5185 89
imp 5186 401
imp 5187 89
* 51 628
+ 5189 5147
+ 5190 1409
+ 729 5191
+ 1316 5192
* 0 628
+ 5194 5142
+ 5195 1415
+ 735 5196
+ 1319 5197
= 5193 5198
imp 5199 1334
imp 5200 89
imp 5201 89
all 5202
imp 5203 89
imp 5204 89
all 5205
imp 5206 89
imp 5207 89
all 5208
imp 5209 89
imp 5210 89
all 5211
imp 5212 89
imp 5188 5213
all 5214
+ 888 886
+ 5216 895
+ 318 5217
+ 5150 286
= 5219 1304
imp 5220 89
all 5221
imp 5222 89
imp 5223 89
all 5224
imp 5225 89
imp 5226 401
imp 5227 89
* 0 630
+ 5229 5189
+ 5230 5143
+ 749 5231
+ 1319 5232
= 1317 5233
imp 5234 1334
imp 5235 89
imp 5236 89
all 5237
imp 5238 89
imp 5239 89
all 5240
imp 5241 89
imp 5242 89
all 5243
imp 5244 89
imp 5245 89
all 5246
imp 5247 89
imp 5228 5248
all 5249
all 5250
+ 893 888
+ 590 5252
+ 886 895
+ 634 5254
spec 1352 5255 1480
spec 5251 5253 5256
spec 5215 5218 5257
spec 5173 5176 5258
imp 5070 5098
imp 5098 5070
imp 5261 89
imp 5260 5262
+ 5113 0
+ 5264 286
+ 5118 17
+ 5266 288
= 5265 5267
imp 5268 89
all 5269
imp 5270 89
imp 5271 89
all 5272
imp 5273 89
= 5114 5267
imp 5275 89
all 5276
imp 5277 89
imp 5278 89
all 5279
imp 5280 89
imp 5274 5281
imp 5281 5274
imp 5283 89
imp 5282 5284
imp 5285 89
+ 1441 0
+ 5287 286
= 5288 4241
imp 5289 89
all 5290
imp 5291 89
imp 5292 89
all 5293
imp 5294 89
= 5177 4241
imp 5296 89
all 5297
imp 5298 89
imp 5299 89
all 5300
imp 5301 89
imp 5295 5302
imp 5302 5295
imp 5304 89
imp 5303 5305
imp 5306 89
all 5307
spec 4284 5255 4285
spec 5308 5253 5309
spec 5286 0 5310
mp 5260 1480 1480
intro 5312
intro 5313
mp 5263 5311 5314
intro 5315
dne 5316
mp 5070 5317 1480
mp 5098 1480 5318
imp 5087 5106
imp 5106 5087
imp 5321 89
imp 5320 5322
+ 5130 0
+ 5324 286
+ 5111 5115
+ 5326 5116
+ 634 5327
+ 5328 17
+ 5329 288
= 5325 5330
imp 5331 89
all 5332
imp 5333 89
imp 5334 89
all 5335
imp 5336 89
= 5131 5330
imp 5338 89
all 5339
imp 5340 89
imp 5341 89
all 5342
imp 5343 89
imp 5337 5344
imp 5344 5337
imp 5346 89
imp 5345 5347
imp 5348 89
+ 1450 0
+ 5350 286
= 5351 4241
imp 5352 89
all 5353
imp 5354 89
imp 5355 89
all 5356
imp 5357 89
+ 1450 286
= 5359 4241
imp 5360 89
all 5361
imp 5362 89
imp 5363 89
all 5364
imp 5365 89
imp 5358 5366
imp 5366 5358
imp 5368 89
imp 5367 5369
imp 5370 89
all 5371
spec 4284 5218 4285
spec 5372 5176 5373
spec 5349 0 5374
mp 5320 1480 1480
intro 5376
intro 5377
mp 5323 5375 5378
intro 5379
dne 5380
mp 5087 5381 1480
mp 5106 5319 5382
intro 5383
mp 5109 5259 5384
intro 5385
mp 5087 1480 1480
intro 5387
intro 5388
mp 5089 1480 5389
intro 5390
dne 5391
mp 5087 5386 5392
intro 5393
mp 5070 1480 1480
intro 5395
intro 5396
mp 5089 1480 5397
intro 5398
dne 5399
mp 5070 5394 5400
intro 5401
* 0 273
* 51 0
+ 5403 5404
* 0 0
+ 5404 5406
+ 5405 5407
+ 273 5408
+ 5409 0
+ 5410 286
* 51 273
+ 5412 5406
+ 5406 5404
+ 5413 5414
+ 0 5415
+ 5416 0
+ 5417 288
= 5411 5418
imp 5419 89
all 5420
imp 5421 89
imp 5422 89
all 5423
imp 5424 89
+ 5414 5405
+ 5426 5407
+ 273 5427
+ 5428 0
+ 5429 286
+ 5407 5413
+ 5431 5414
+ 0 5432
+ 5433 0
+ 5434 288
= 5430 5435
imp 5436 89
all 5437
imp 5438 89
imp 5439 89
all 5440
imp 5441 89
imp 5442 89
imp 5425 5443
imp 5444 89
+ 5057 5416
+ 5446 286
+ 5061 5409
+ 5448 288
= 5447 5449
imp 5450 89
all 5451
imp 5452 89
imp 5453 89
all 5454
imp 5455 89
+ 5073 5433
+ 5457 286
+ 5078 5428
+ 5459 288
= 5458 5460
imp 5461 89
all 5462
imp 5463 89
imp 5464 89
all 5465
imp 5466 89
imp 5467 89
imp 5456 5468
imp 5469 89
+ 5113 5416
+ 5471 286
+ 5118 5409
+ 5473 288
= 5472 5474
imp 5475 89
all 5476
imp 5477 89
imp 5478 89
all 5479
imp 5480 89
+ 5130 5433
+ 5482 286
+ 5328 5428
+ 5484 288
= 5483 5485
imp 5486 89
all 5487
imp 5488 89
imp 5489 89
all 5490
imp 5491 89
imp 5492 89
imp 5481 5493
imp 5494 89
+ 5428 17
+ 5496 286
= 5497 5435
imp 5498 89
all 5499
imp 5500 89
imp 5501 89
all 5502
imp 5503 89
imp 5504 89
imp 5425 5505
imp 5506 89
= 5265 5120
imp 5508 89
all 5509
imp 5510 89
imp 5511 89
all 5512
imp 5513 89
+ 5130 17
+ 5515 286
+ 5328 0
+ 5517 288
= 5516 5518
imp 5519 89
all 5520
imp 5521 89
imp 5522 89
all 5523
imp 5524 89
imp 5525 89
imp 5514 5526
imp 5527 89
imp 5507 5528
imp 5495 5529
+ 1441 5416
+ 5531 286
+ 1438 5409
+ 5533 288
= 5532 5534
imp 5535 89
all 5536
imp 5537 89
imp 5538 89
all 5539
imp 5540 89
+ 1450 5433
+ 5542 286
+ 1446 5428
+ 5544 288
= 5543 5545
imp 5546 89
all 5547
imp 5548 89
imp 5549 89
all 5550
imp 5551 89
imp 5552 89
imp 5541 5553
imp 5554 89
+ 5433 117
+ 5556 288
= 5497 5557
imp 5558 89
all 5559
imp 5560 89
imp 5561 89
all 5562
imp 5563 89
imp 5564 89
imp 5425 5565
imp 5566 89
= 5288 5179
imp 5568 89
all 5569
imp 5570 89
imp 5571 89
all 5572
imp 5573 89
+ 1450 17
+ 5575 286
+ 1446 117
+ 5577 288
= 5576 5578
imp 5579 89
all 5580
imp 5581 89
imp 5582 89
all 5583
imp 5584 89
imp 5585 89
imp 5574 5586
imp 5587 89
imp 5567 5588
imp 5555 5589
all 5590
+ 5150 5416
+ 5592 286
+ 5145 5409
+ 5594 288
= 5593 5595
imp 5596 89
all 5597
imp 5598 89
imp 5599 89
all 5600
imp 5601 89
+ 5155 5433
+ 5603 286
+ 5115 5143
+ 5605 5110
+ 628 5606
+ 5607 5428
+ 5608 288
= 5604 5609
imp 5610 89
all 5611
imp 5612 89
imp 5613 89
all 5614
imp 5615 89
imp 5616 89
imp 5602 5617
imp 5618 89
+ 5409 132
+ 5620 286
= 5621 5418
imp 5622 89
all 5623
imp 5624 89
imp 5625 89
all 5626
imp 5627 89
imp 5628 5565
imp 5629 89
+ 5150 132
+ 5631 286
+ 5145 0
+ 5633 288
= 5632 5634
imp 5635 89
all 5636
imp 5637 89
imp 5638 89
all 5639
imp 5640 89
+ 5155 17
+ 5642 286
+ 5607 117
+ 5644 288
= 5643 5645
imp 5646 89
all 5647
imp 5648 89
imp 5649 89
all 5650
imp 5651 89
imp 5652 89
imp 5641 5653
imp 5654 89
imp 5630 5655
imp 5619 5656
all 5657
all 5658
+ 5197 5416
+ 5660 286
+ 5192 5409
+ 5662 288
= 5661 5663
imp 5664 89
all 5665
imp 5666 89
imp 5667 89
all 5668
imp 5669 89
+ 1409 5195
+ 5671 1415
+ 750 5672
+ 5673 5433
+ 5674 286
+ 1415 5190
+ 5676 1409
+ 630 5677
+ 5678 5428
+ 5679 288
= 5675 5680
imp 5681 89
all 5682
imp 5683 89
imp 5684 89
all 5685
imp 5686 89
imp 5687 89
imp 5670 5688
imp 5689 89
+ 5416 318
+ 5691 288
= 5621 5692
imp 5693 89
all 5694
imp 5695 89
imp 5696 89
all 5697
imp 5698 89
imp 5699 5565
imp 5700 89
+ 5197 132
+ 5702 286
+ 5192 318
+ 5704 288
= 5703 5705
imp 5706 89
all 5707
imp 5708 89
imp 5709 89
all 5710
imp 5711 89
+ 5673 17
+ 5713 286
+ 5678 117
+ 5715 288
= 5714 5716
imp 5717 89
all 5718
imp 5719 89
imp 5720 89
all 5721
imp 5722 89
imp 5723 89
imp 5712 5724
imp 5725 89
imp 5701 5726
imp 5690 5727
all 5728
all 5729
all 5730
+ 5232 5416
+ 5732 286
* 51 630
+ 5734 5194
+ 5735 5148
+ 735 5736
+ 5737 5409
+ 5738 288
= 5733 5739
imp 5740 89
all 5741
imp 5742 89
imp 5743 89
all 5744
imp 5745 89
+ 5148 5230
+ 5747 5143
+ 729 5748
+ 5749 590
+ 5750 286
+ 5143 5735
+ 5752 5148
+ 750 5753
+ 5754 5428
+ 5755 288
= 5751 5756
imp 5757 89
all 5758
imp 5759 89
imp 5760 89
all 5761
imp 5762 89
imp 5763 89
imp 5746 5764
imp 5765 89
= 5497 695
imp 5767 89
all 5768
imp 5769 89
imp 5770 89
all 5771
imp 5772 89
imp 5773 89
imp 5699 5774
imp 5775 89
+ 5232 132
+ 5777 286
+ 5737 318
+ 5779 288
= 5778 5780
imp 5781 89
all 5782
imp 5783 89
imp 5784 89
all 5785
imp 5786 89
+ 5749 17
+ 5788 286
+ 5754 117
+ 5790 288
= 5789 5791
imp 5792 89
all 5793
imp 5794 89
imp 5795 89
all 5796
imp 5797 89
imp 5798 89
imp 5787 5799
imp 5800 89
imp 5776 5801
imp 5766 5802
all 5803
all 5804
all 5805
all 5806
* 0 750
+ 5808 5734
+ 5809 5190
+ 746 5810
+ 5811 5416
+ 5812 286
* 51 750
+ 5814 5229
+ 5815 5195
+ 749 5816
+ 5817 5409
+ 5818 288
= 5813 5819
imp 5820 89
all 5821
imp 5822 89
imp 5823 89
all 5824
imp 5825 89
+ 5195 5809
+ 5827 5190
+ 735 5828
+ 5829 590
+ 5830 286
+ 5190 5815
+ 5832 5195
+ 729 5833
+ 5834 634
+ 5835 288
= 5831 5836
imp 5837 89
all 5838
imp 5839 89
imp 5840 89
all 5841
imp 5842 89
imp 5843 89
imp 5826 5844
imp 5845 89
imp 5699 703
imp 5847 89
+ 5811 132
+ 5849 286
+ 5817 318
+ 5851 288
= 5850 5852
imp 5853 89
all 5854
imp 5855 89
imp 5856 89
all 5857
imp 5858 89
+ 5829 17
+ 5860 286
+ 5834 117
+ 5862 288
= 5861 5863
imp 5864 89
all 5865
imp 5866 89
imp 5867 89
all 5868
imp 5869 89
imp 5870 89
imp 5859 5871
imp 5872 89
imp 5848 5873
imp 5846 5874
all 5875
all 5876
all 5877
all 5878
all 5879
* 0 729
+ 5881 5814
+ 5882 5735
+ 734 5883
+ 5884 633
+ 5885 286
* 51 729
+ 5887 5808
+ 5888 5230
+ 746 5889
+ 5890 5409
+ 5891 288
= 5886 5892
imp 5893 89
all 5894
imp 5895 89
imp 5896 89
all 5897
imp 5898 89
+ 5230 5882
+ 5900 5735
+ 749 5901
+ 5902 590
+ 5903 286
+ 5735 5888
+ 5905 5230
+ 735 5906
+ 5907 634
+ 5908 288
= 5904 5909
imp 5910 89
all 5911
imp 5912 89
imp 5913 89
all 5914
imp 5915 89
imp 5916 89
imp 5899 5917
imp 5918 89
= 5621 684
imp 5920 89
all 5921
imp 5922 89
imp 5923 89
all 5924
imp 5925 89
imp 5926 703
imp 5927 89
+ 5884 132
+ 5929 286
+ 5890 318
+ 5931 288
= 5930 5932
imp 5933 89
all 5934
imp 5935 89
imp 5936 89
all 5937
imp 5938 89
+ 5902 17
+ 5940 286
+ 5907 117
+ 5942 288
= 5941 5943
imp 5944 89
all 5945
imp 5946 89
imp 5947 89
all 5948
imp 5949 89
imp 5950 89
imp 5939 5951
imp 5952 89
imp 5928 5953
imp 5919 5954
all 5955
all 5956
all 5957
all 5958
all 5959
all 5960
* 0 735
+ 5962 5887
+ 5963 5815
+ 728 5964
+ 5965 633
+ 5966 286
* 51 735
+ 5968 5881
+ 5969 5809
+ 734 5970
+ 5971 628
+ 5972 288
= 5967 5973
imp 5974 89
all 5975
imp 5976 89
imp 5977 89
all 5978
imp 5979 89
+ 5809 5963
+ 5981 5815
+ 746 5982
+ 5983 590
+ 5984 286
+ 5815 5969
+ 5986 5809
+ 749 5987
+ 5988 634
+ 5989 288
= 5985 5990
imp 5991 89
all 5992
imp 5993 89
imp 5994 89
all 5995
imp 5996 89
imp 5997 89
imp 5980 5998
imp 5999 89
+ 5965 132
+ 6001 286
+ 5971 318
+ 6003 288
= 6002 6004
imp 6005 89
all 6006
imp 6007 89
imp 6008 89
all 6009
imp 6010 89
+ 5983 17
+ 6012 286
+ 5988 117
+ 6014 288
= 6013 6015
imp 6016 89
all 6017
imp 6018 89
imp 6019 89
all 6020
imp 6021 89
imp 6022 89
imp 6011 6023
imp 6024 89
imp 705 6025
imp 6000 6026
all 6027
all 6028
all 6029
all 6030
all 6031
all 6032
all 6033
* 0 749
+ 6035 5968
+ 6036 5888
+ 731 6037
+ 6038 633
+ 6039 286
* 51 749
+ 6041 5962
+ 6042 5882
+ 728 6043
+ 6044 628
+ 6045 288
= 6040 6046
imp 6047 89
all 6048
imp 6049 89
imp 6050 89
all 6051
imp 6052 89
+ 5882 6036
+ 6054 5888
+ 734 6055
+ 6056 590
+ 6057 286
+ 1003 288
= 6058 6059
imp 6060 89
all 6061
imp 6062 89
imp 6063 89
all 6064
imp 6065 89
imp 6066 89
imp 6053 6067
imp 6068 89
+ 6038 132
+ 6070 286
+ 6044 318
+ 6072 288
= 6071 6073
imp 6074 89
all 6075
imp 6076 89
imp 6077 89
all 6078
imp 6079 89
+ 6056 17
+ 6081 286
+ 1049 288
= 6082 6083
imp 6084 89
all 6085
imp 6086 89
imp 6087 89
all 6088
imp 6089 89
imp 6090 89
imp 6080 6091
imp 6092 89
imp 705 6093
imp 6069 6094
all 6095
all 6096
all 6097
all 6098
all 6099
all 6100
all 6101
all 6102
* 0 746
+ 6104 6041
+ 6105 5969
+ 3790 6106
+ 6107 633
+ 6108 286
* 51 746
+ 6110 6035
+ 6111 5963
+ 731 6112
+ 6113 628
+ 6114 288
= 6109 6115
imp 6116 89
all 6117
imp 6118 89
imp 6119 89
all 6120
imp 6121 89
+ 1001 286
= 6123 6059
imp 6124 89
all 6125
imp 6126 89
imp 6127 89
all 6128
imp 6129 89
imp 6130 89
imp 6122 6131
imp 6132 89
+ 6107 132
+ 6134 286
+ 6113 318
+ 6136 288
= 6135 6137
imp 6138 89
all 6139
imp 6140 89
imp 6141 89
all 6142
imp 6143 89
+ 1047 286
= 6145 6083
imp 6146 89
all 6147
imp 6148 89
imp 6149 89
all 6150
imp 6151 89
imp 6152 89
imp 6144 6153
imp 6154 89
imp 705 6155
imp 6133 6156
all 6157
all 6158
all 6159
all 6160
all 6161
all 6162
all 6163
all 6164
all 6165
* 0 734
+ 6167 6110
+ 6168 6042
+ 3856 6169
+ 6170 633
+ 6171 286
+ 991 288
= 6172 6173
imp 6174 89
all 6175
imp 6176 89
imp 6177 89
all 6178
imp 6179 89
imp 6180 6131
imp 6181 89
+ 6170 132
+ 6183 286
+ 1038 288
= 6184 6185
imp 6186 89
all 6187
imp 6188 89
imp 6189 89
all 6190
imp 6191 89
imp 6192 6153
imp 6193 89
imp 705 6194
imp 6182 6195
all 6196
all 6197
all 6198
all 6199
all 6200
all 6201
all 6202
all 6203
all 6204
all 6205
+ 988 286
= 6207 6173
imp 6208 89
all 6209
imp 6210 89
imp 6211 89
all 6212
imp 6213 89
imp 6214 6131
imp 6215 89
+ 1036 286
= 6217 6185
imp 6218 89
all 6219
imp 6220 89
imp 6221 89
all 6222
imp 6223 89
imp 6224 6153
imp 6225 89
imp 705 6226
imp 6216 6227
all 6228
all 6229
all 6230
all 6231
all 6232
all 6233
all 6234
all 6235
all 6236
all 6237
all 6238
spec 1074 274 1480
spec 6239 5255 6240
spec 6206 5253 6241
spec 6166 5218 6242
spec 6103 5176 6243
spec 6034 5409 6244
spec 5961 5416 6245
spec 5880 5428 6246
spec 5807 5433 6247
spec 5731 0 6248
spec 5659 0 6249
spec 5591 0 6250
spec 5530 0 6251
+ 5056 5415
+ 6253 286
+ 5060 5408
+ 6255 288
= 6254 6256
imp 6257 89
all 6258
imp 6259 89
imp 6260 89
all 6261
imp 6262 89
+ 5072 5432
+ 6264 286
+ 5077 5427
+ 6266 288
= 6265 6267
imp 6268 89
all 6269
imp 6270 89
imp 6271 89
all 6272
imp 6273 89
imp 6274 89
imp 6263 6275
imp 6276 89
+ 5112 5415
+ 6278 286
+ 5117 5408
+ 6280 288
= 6279 6281
imp 6282 89
all 6283
imp 6284 89
imp 6285 89
all 6286
imp 6287 89
+ 5129 17
+ 6289 286
+ 5327 5427
+ 6291 288
= 6290 6292
imp 6293 89
all 6294
imp 6295 89
imp 6296 89
all 6297
imp 6298 89
imp 6299 89
imp 6288 6300
imp 6301 89
+ 5130 3327
+ 6303 286
= 6304 5485
imp 6305 89
all 6306
imp 6307 89
imp 6308 89
all 6309
imp 6310 89
imp 6311 89
imp 5481 6312
imp 6313 89
imp 6302 6314
imp 3303 6315
+ 1440 5415
+ 6317 286
+ 1437 5408
+ 6319 288
= 6318 6320
imp 6321 89
all 6322
imp 6323 89
imp 6324 89
all 6325
imp 6326 89
+ 1449 17
+ 6328 286
+ 1445 117
+ 6330 288
= 6329 6331
imp 6332 89
all 6333
imp 6334 89
imp 6335 89
all 6336
imp 6337 89
imp 6338 89
imp 6327 6339
imp 6340 89
+ 1450 3327
+ 6342 286
+ 1446 3369
+ 6344 288
= 6343 6345
imp 6346 89
all 6347
imp 6348 89
imp 6349 89
all 6350
imp 6351 89
imp 6352 89
imp 5541 6353
imp 6354 89
imp 6341 6355
imp 3355 6356
all 6357
+ 5149 132
+ 6359 286
+ 5144 5408
+ 6361 288
= 6360 6362
imp 6363 89
all 6364
imp 6365 89
imp 6366 89
all 6367
imp 6368 89
+ 5154 17
+ 6370 286
+ 5606 117
+ 6372 288
= 6371 6373
imp 6374 89
all 6375
imp 6376 89
imp 6377 89
all 6378
imp 6379 89
imp 6380 89
imp 6369 6381
imp 6382 89
+ 5150 3419
+ 6384 286
= 6385 5595
imp 6386 89
all 6387
imp 6388 89
imp 6389 89
all 6390
imp 6391 89
+ 5155 3327
+ 6393 286
+ 5607 3369
+ 6395 288
= 6394 6396
imp 6397 89
all 6398
imp 6399 89
imp 6400 89
all 6401
imp 6402 89
imp 6403 89
imp 6392 6404
imp 6405 89
imp 6383 6406
imp 3398 6407
all 6408
all 6409
+ 5196 132
+ 6411 286
+ 5191 318
+ 6413 288
= 6412 6414
imp 6415 89
all 6416
imp 6417 89
imp 6418 89
all 6419
imp 6420 89
+ 5672 17
+ 6422 286
+ 5677 117
+ 6424 288
= 6423 6425
imp 6426 89
all 6427
imp 6428 89
imp 6429 89
all 6430
imp 6431 89
imp 6432 89
imp 6421 6433
imp 6434 89
+ 5197 3419
+ 6436 286
+ 5192 3463
+ 6438 288
= 6437 6439
imp 6440 89
all 6441
imp 6442 89
imp 6443 89
all 6444
imp 6445 89
+ 5673 3327
+ 6447 286
+ 5678 3369
+ 6449 288
= 6448 6450
imp 6451 89
all 6452
imp 6453 89
imp 6454 89
all 6455
imp 6456 89
imp 6457 89
imp 6446 6458
imp 6459 89
imp 6435 6460
imp 3460 6461
all 6462
all 6463
all 6464
+ 5231 132
+ 6466 286
+ 5736 318
+ 6468 288
= 6467 6469
imp 6470 89
all 6471
imp 6472 89
imp 6473 89
all 6474
imp 6475 89
+ 5748 17
+ 6477 286
= 6478 695
imp 6479 89
all 6480
imp 6481 89
imp 6482 89
all 6483
imp 6484 89
imp 6485 89
imp 6476 6486
imp 6487 89
+ 5232 3419
+ 6489 286
+ 5737 3463
+ 6491 288
= 6490 6492
imp 6493 89
all 6494
imp 6495 89
imp 6496 89
all 6497
imp 6498 89
+ 5749 3327
+ 6500 286
= 6501 3542
imp 6502 89
all 6503
imp 6504 89
imp 6505 89
all 6506
imp 6507 89
imp 6508 89
imp 6499 6509
imp 6510 89
imp 6488 6511
imp 3505 6512
all 6513
all 6514
all 6515
all 6516
+ 5810 132
+ 6518 286
+ 5816 318
+ 6520 288
= 6519 6521
imp 6522 89
all 6523
imp 6524 89
imp 6525 89
all 6526
imp 6527 89
imp 6528 703
imp 6529 89
+ 5811 3419
+ 6531 286
+ 5817 3463
+ 6533 288
= 6532 6534
imp 6535 89
all 6536
imp 6537 89
imp 6538 89
all 6539
imp 6540 89
imp 6541 3610
imp 6542 89
imp 6530 6543
imp 3572 6544
all 6545
all 6546
all 6547
all 6548
all 6549
+ 5883 132
+ 6551 286
= 6552 684
imp 6553 89
all 6554
imp 6555 89
imp 6556 89
all 6557
imp 6558 89
imp 6559 703
imp 6560 89
+ 5884 3419
+ 6562 286
= 6563 3648
imp 6564 89
all 6565
imp 6566 89
imp 6567 89
all 6568
imp 6569 89
imp 6570 3669
imp 6571 89
imp 6561 6572
imp 3633 6573
all 6574
all 6575
all 6576
all 6577
all 6578
all 6579
spec 3727 5254 4206
spec 6580 5252 6581
spec 6550 5217 6582
spec 6517 5175 6583
spec 6465 5408 6584
spec 6410 5415 6585
spec 6358 5427 6586
spec 6316 5432 6587
mp 3279 6588 4353
= 3248 393
imp 6590 89
all 6591
imp 6592 89
imp 6593 89
all 6594
imp 6595 89
imp 6596 89
imp 3246 6597
imp 6598 89
+ 0 51
+ 6600 286
+ 1583 288
= 6601 6602
imp 6603 89
all 6604
imp 6605 89
imp 6606 89
all 6607
imp 6608 89
imp 6609 89
imp 6609 6610
imp 6611 89
+ 3247 288
= 3314 6613
imp 6614 89
all 6615
imp 6616 89
imp 6617 89
all 6618
imp 6619 89
imp 6620 89
imp 3313 6621
imp 6622 89
+ 5406 885
+ 5413 6624
+ 5112 6625
+ 6626 286
+ 5404 892
+ 5405 6628
+ 5117 6629
+ 6630 288
= 6627 6631
imp 6632 89
all 6633
imp 6634 89
imp 6635 89
all 6636
imp 6637 89
+ 6628 5413
+ 6639 6624
+ 5129 6640
+ 6641 286
+ 6624 5405
+ 6643 6628
+ 5327 6644
+ 6645 288
= 6642 6646
imp 6647 89
all 6648
imp 6649 89
imp 6650 89
all 6651
imp 6652 89
imp 6653 89
imp 6638 6654
imp 6655 89
imp 6623 6656
imp 6612 6657
+ 5413 886
+ 1440 6659
+ 6660 286
+ 5405 893
+ 1437 6662
+ 6663 288
= 6661 6664
imp 6665 89
all 6666
imp 6667 89
imp 6668 89
all 6669
imp 6670 89
+ 893 5413
+ 6672 886
+ 1449 6673
+ 6674 286
+ 886 5405
+ 6676 893
+ 1445 6677
+ 6678 288
= 6675 6679
imp 6680 89
all 6681
imp 6682 89
imp 6683 89
all 6684
imp 6685 89
imp 6686 89
imp 6671 6687
imp 6688 89
imp 3366 6689
imp 6612 6690
all 6691
+ 5412 1395
+ 6693 886
+ 5149 6694
+ 6695 286
+ 5403 1401
+ 6697 893
+ 5144 6698
+ 6699 288
= 6696 6700
imp 6701 89
all 6702
imp 6703 89
imp 6704 89
all 6705
imp 6706 89
+ 893 6693
+ 6708 886
+ 5154 6709
+ 6710 286
+ 886 6697
+ 6712 893
+ 5606 6713
+ 6714 288
= 6711 6715
imp 6716 89
all 6717
imp 6718 89
imp 6719 89
all 6720
imp 6721 89
imp 6722 89
imp 6707 6723
imp 6724 89
imp 3418 6725
imp 6612 6726
all 6727
all 6728
+ 5196 5060
+ 6730 286
+ 5191 5056
+ 6732 288
= 6731 6733
imp 6734 89
all 6735
imp 6736 89
imp 6737 89
all 6738
imp 6739 89
+ 5672 5077
+ 6741 286
+ 5677 5072
+ 6743 288
= 6742 6744
imp 6745 89
all 6746
imp 6747 89
imp 6748 89
all 6749
imp 6750 89
imp 6751 89
imp 6740 6752
imp 6753 89
imp 705 6754
imp 6612 6755
all 6756
all 6757
all 6758
+ 5142 1392
+ 5230 6760
+ 6761 5060
+ 6762 286
+ 5147 1408
+ 5735 6764
+ 6765 5056
+ 6766 288
= 6763 6767
imp 6768 89
all 6769
imp 6770 89
imp 6771 89
all 6772
imp 6773 89
+ 6764 5230
+ 6775 6760
+ 6776 5077
+ 6777 286
+ 6760 5735
+ 6779 6764
+ 6780 5072
+ 6781 288
= 6778 6782
imp 6783 89
all 6784
imp 6785 89
imp 6786 89
all 6787
imp 6788 89
imp 6789 89
imp 6774 6790
imp 6791 89
imp 3527 6792
imp 6612 6793
all 6794
all 6795
all 6796
all 6797
+ 5809 1415
+ 6799 5060
+ 6800 286
+ 5815 1409
+ 6802 5056
+ 6803 288
= 6801 6804
imp 6805 89
all 6806
imp 6807 89
imp 6808 89
all 6809
imp 6810 89
+ 1409 5809
+ 6812 1415
+ 6813 5077
+ 6814 286
+ 1415 5815
+ 6816 1409
+ 6817 5072
+ 6818 288
= 6815 6819
imp 6820 89
all 6821
imp 6822 89
imp 6823 89
all 6824
imp 6825 89
imp 6826 89
imp 6811 6827
imp 6828 89
imp 3585 6829
imp 6612 6830
all 6831
all 6832
all 6833
all 6834
all 6835
+ 5881 5142
+ 6837 1415
+ 6838 5060
+ 6839 286
+ 5887 5147
+ 6841 1409
+ 6842 5056
+ 6843 288
= 6840 6844
imp 6845 89
all 6846
imp 6847 89
imp 6848 89
all 6849
imp 6850 89
+ 1409 6837
+ 6852 1415
+ 6853 5077
+ 6854 286
+ 1415 6841
+ 6856 1409
+ 6857 5072
+ 6858 288
= 6855 6859
imp 6860 89
all 6861
imp 6862 89
imp 6863 89
all 6864
imp 6865 89
imp 6866 89
imp 6851 6867
imp 6868 89
imp 3643 6869
imp 6612 6870
all 6871
all 6872
all 6873
all 6874
all 6875
all 6876
all 6759
all 6878
all 6879
all 6880
+ 0 630
+ 6882 286
= 6883 6602
imp 6884 89
all 6885
imp 6886 89
imp 6887 89
all 6888
imp 6889 89
imp 6890 89
imp 6609 6891
imp 6892 89
+ 884 1199
+ 1396 6894
+ 5196 6895
+ 6896 286
+ 1214 892
+ 1402 6898
+ 5191 6899
+ 6900 288
= 6897 6901
imp 6902 89
all 6903
imp 6904 89
imp 6905 89
all 6906
imp 6907 89
+ 1238 1395
+ 893 6909
+ 6910 6894
+ 5672 6911
+ 6912 286
+ 1400 1257
+ 886 6914
+ 6915 6898
+ 5677 6916
+ 6917 288
= 6913 6918
imp 6919 89
all 6920
imp 6921 89
imp 6922 89
all 6923
imp 6924 89
imp 6925 89
imp 6908 6926
imp 6927 89
imp 705 6928
imp 6893 6929
all 6930
all 6931
all 6932
all 6933
all 6934
all 6935
all 6936
all 6937
+ 51 750
+ 6939 288
= 6883 6940
imp 6941 89
all 6942
imp 6943 89
imp 6944 89
all 6945
imp 6946 89
imp 6947 89
imp 6609 6948
imp 6949 89
+ 1396 1200
+ 5196 6951
+ 6952 286
+ 1402 1216
+ 5191 6954
+ 6955 288
= 6953 6956
imp 6957 89
all 6958
imp 6959 89
imp 6960 89
all 6961
imp 6962 89
+ 893 1240
+ 6964 1200
+ 5672 6965
+ 6966 286
+ 886 1258
+ 6968 1216
+ 5677 6969
+ 6970 288
= 6967 6971
imp 6972 89
all 6973
imp 6974 89
imp 6975 89
all 6976
imp 6977 89
imp 6978 89
imp 6963 6979
imp 6980 89
imp 705 6981
imp 6950 6982
all 6983
all 6984
all 6985
all 6986
all 6987
all 6988
all 6989
all 6990
all 6991
+ 0 729
+ 6993 286
= 6994 6602
imp 6995 89
all 6996
imp 6997 89
imp 6998 89
all 6999
imp 7000 89
imp 7001 6948
imp 7002 89
+ 1195 1395
+ 7004 1200
+ 5196 7005
+ 7006 286
+ 1400 1212
+ 7008 1216
+ 5191 7009
+ 7010 288
= 7007 7011
imp 7012 89
all 7013
imp 7014 89
imp 7015 89
all 7016
imp 7017 89
+ 1235 892
+ 7019 1240
+ 7020 1200
+ 5672 7021
+ 7022 286
+ 884 1254
+ 7024 1258
+ 7025 1216
+ 5677 7026
+ 7027 288
= 7023 7028
imp 7029 89
all 7030
imp 7031 89
imp 7032 89
all 7033
imp 7034 89
imp 7035 89
imp 7018 7036
imp 7037 89
imp 705 7038
imp 7003 7039
all 7040
all 7041
all 7042
all 7043
all 7044
all 7045
all 7046
all 7047
all 7048
all 7049
+ 51 735
+ 7051 288
= 6994 7052
imp 7053 89
all 7054
imp 7055 89
imp 7056 89
all 7057
imp 7058 89
imp 7059 6948
imp 7060 89
+ 5196 1201
+ 7062 286
+ 5191 1217
+ 7064 288
= 7063 7065
imp 7066 89
all 7067
imp 7068 89
imp 7069 89
all 7070
imp 7071 89
+ 5672 1242
+ 7073 286
+ 5677 1260
+ 7075 288
= 7074 7076
imp 7077 89
all 7078
imp 7079 89
imp 7080 89
all 7081
imp 7082 89
imp 7083 89
imp 7072 7084
imp 7085 89
imp 705 7086
imp 7061 7087
all 7088
all 7089
all 7090
all 7091
all 7092
all 7093
all 7094
all 7095
all 7096
all 7097
all 7098
= 6883 4005
imp 7100 89
all 7101
imp 7102 89
imp 7103 89
all 7104
imp 7105 89
imp 7106 89
imp 7059 7107
imp 7108 89
+ 1191 1392
+ 5195 7110
+ 7111 1201
+ 7112 286
+ 1391 1208
+ 5190 7114
+ 7115 1217
+ 7116 288
= 7113 7117
imp 7118 89
all 7119
imp 7120 89
imp 7121 89
all 7122
imp 7123 89
+ 5194 1231
+ 1409 7125
+ 7126 7110
+ 7127 1242
+ 7128 286
+ 1248 5147
+ 1415 7130
+ 7131 7114
+ 7132 1260
+ 7133 288
= 7129 7134
imp 7135 89
all 7136
imp 7137 89
imp 7138 89
all 7139
imp 7140 89
imp 7141 89
imp 7124 7142
imp 7143 89
imp 705 7144
imp 7109 7145
all 7146
all 7147
all 7148
all 7149
all 7150
all 7151
all 7152
all 7153
all 7154
all 7155
all 7156
all 7157
imp 7059 4077
imp 7159 89
+ 5195 1193
+ 7161 1201
+ 7162 286
+ 5190 1209
+ 7164 1217
+ 7165 288
= 7163 7166
imp 7167 89
all 7168
imp 7169 89
imp 7170 89
all 7171
imp 7172 89
+ 1409 1232
+ 7174 1193
+ 7175 1242
+ 7176 286
+ 1415 1250
+ 7178 1209
+ 7179 1260
+ 7180 288
= 7177 7181
imp 7182 89
all 7183
imp 7184 89
imp 7185 89
all 7186
imp 7187 89
imp 7188 89
imp 7173 7189
imp 7190 89
imp 705 7191
imp 7160 7192
all 7193
all 7194
all 7195
all 7196
all 7197
all 7198
all 7199
all 7200
all 7201
all 7202
all 7203
all 7204
all 7205
= 6994 4122
imp 7207 89
all 7208
imp 7209 89
imp 7210 89
all 7211
imp 7212 89
imp 7213 4077
imp 7214 89
+ 5194 1189
+ 7216 1193
+ 7217 1201
+ 7218 286
+ 1204 5147
+ 7220 1209
+ 7221 1217
+ 7222 288
= 7219 7223
imp 7224 89
all 7225
imp 7226 89
imp 7227 89
all 7228
imp 7229 89
+ 1391 1228
+ 7231 1232
+ 7232 1193
+ 7233 1242
+ 7234 286
+ 1245 1392
+ 7236 1250
+ 7237 1209
+ 7238 1260
+ 7239 288
= 7235 7240
imp 7241 89
all 7242
imp 7243 89
imp 7244 89
all 7245
imp 7246 89
imp 7247 89
imp 7230 7248
imp 7249 89
imp 705 7250
imp 7215 7251
all 7252
all 7253
all 7254
all 7255
all 7256
all 7257
all 7258
all 7259
all 7260
all 7261
all 7262
all 7263
all 7264
all 7265
+ 1202 286
+ 1218 288
= 7267 7268
imp 7269 89
all 7270
imp 7271 89
imp 7272 89
all 7273
imp 7274 89
+ 1243 286
+ 1261 288
= 7276 7277
imp 7278 89
all 7279
imp 7280 89
imp 7281 89
all 7282
imp 7283 89
imp 7284 89
imp 7275 7285
imp 7286 89
imp 705 7287
imp 4170 7288
all 7289
all 7290
all 7291
all 7292
all 7293
all 7294
all 7295
all 7296
all 7297
all 7298
all 7299
all 7300
all 7301
all 7302
all 7303
spec 1290 274 1480
spec 7304 0 7305
spec 7266 51 7306
spec 7206 0 7307
spec 7158 51 7308
spec 7099 0 7309
spec 7050 51 7310
spec 6992 0 7311
spec 6938 51 7312
spec 6881 117 7313
spec 6877 17 7314
spec 6836 5 7315
spec 6798 1 7316
spec 6759 273 7317
spec 6729 0 7318
spec 6692 0 7319
spec 6658 0 7320
+ 3327 286
= 7322 393
imp 7323 89
all 7324
imp 7325 89
imp 7326 89
all 7327
imp 7328 89
+ 377 286
+ 483 288
= 7330 7331
imp 7332 89
all 7333
imp 7334 89
imp 7335 89
all 7336
imp 7337 89
all 7338
spec 1302 274 1480
spec 7339 0 7340
spec 7329 51 7341
mp 6609 1480 7342
mp 6609 7343 7342
intro 7344
mp 6612 7321 7345
imp 6596 400
imp 400 6596
imp 7348 89
imp 7347 7349
spec 4282 0 4436
mp 7348 1480 1480
intro 7352
intro 7353
mp 7350 7351 7354
intro 7355
dne 7356
mp 400 7357 1480
mp 6596 4410 7358
intro 7359
mp 6599 7346 7360
mp 6277 6589 7361
mp 5470 6252 7362
+ 5410 1733
= 7364 5418
imp 7365 89
all 7366
imp 7367 89
spec 5423 0 1480
+ 5417 1733
= 7364 7370
spec 7366 0 1480
= 7364 1
= 1 7370
= 7370 1
+ 1578 1733
= 7376 1754
refl 7376
law 7378
subst 7377 1733 0 1913 7379
= 7370 1917
= 5417 1
= 5417 4461
= 5416 1
+ 0 1578
spec 3 1578 1480
= 5416 2
= 5415 1
+ 1578 5414
= 7389 1754
= 5414 1
+ 0 5404
= 7392 2
mul0 51
law 7394
refl 7392
law 7396
subst 7393 5404 0 7395 7397
+ 1 5404
= 5414 7399
mul0 0
law 7401
refl 5414
law 7403
subst 7400 5406 0 7402 7404
subst 7391 7392 2830 7398 7405
subst 7391 2830 0 2921 7406
refl 7389
law 7408
subst 7390 5414 0 7407 7409
+ 1 5414
= 5415 7411
= 5413 1
+ 1578 5406
= 7414 1754
refl 7414
law 7416
subst 7415 5406 0 7402 7417
+ 1 5406
= 5413 7419
= 5412 1
= 5412 55
refl 5412
law 7423
subst 7422 273 1578 1596 7424
subst 7421 1772 1578 1811 7425
refl 5413
law 7427
subst 7420 5412 1578 7426 7428
subst 7413 7414 1862 7418 7429
subst 7413 1862 1578 1866 7430
refl 5415
law 7432
subst 7412 5413 1578 7431 7433
subst 7388 7389 1862 7410 7434
subst 7388 1862 1578 1866 7435
refl 5416
law 7437
subst 7387 5415 1578 7436 7438
subst 7384 7385 1578 7386 7439
refl 5417
law 7441
subst 7383 5416 1578 7440 7442
subst 7382 1862 1578 1866 7443
refl 7370
law 7445
subst 7381 5417 1578 7444 7446
subst 7375 7376 1862 7380 7447
subst 7375 1862 1578 1866 7448
subst 7374 7370 1578 7449 7446
= 7364 1917
= 5410 1
= 5410 4461
= 5409 1
+ 1578 5408
= 7455 1754
= 5408 1
+ 0 5407
= 7458 2
= 5407 1
+ 0 5406
= 7461 2
refl 7461
law 7463
subst 7462 5406 0 7402 7464
= 5407 7419
refl 5407
law 7467
subst 7466 5404 0 7395 7468
subst 7460 7461 2830 7465 7469
subst 7460 2830 0 2921 7470
refl 7458
law 7472
subst 7459 5407 0 7471 7473
+ 1 5407
= 5408 7475
= 5405 1
= 5405 7399
= 5403 1
* 0 1578
spec 49 1578 1480
= 5403 48
refl 5403
law 7483
subst 7482 273 1578 1596 7484
subst 7479 7480 0 7481 7485
refl 5405
law 7487
subst 7478 5403 0 7486 7488
subst 7477 7392 2830 7398 7489
subst 7477 2830 0 2921 7490
refl 5408
law 7492
subst 7476 5405 0 7491 7493
subst 7457 7458 2830 7474 7494
subst 7457 2830 0 2921 7495
refl 7455
law 7497
subst 7456 5408 0 7496 7498
+ 1 5408
= 5409 7500
refl 5409
law 7502
subst 7501 273 1578 1596 7503
subst 7454 7455 1862 7499 7504
subst 7454 1862 1578 1866 7505
refl 5410
law 7507
subst 7453 5409 1578 7506 7508
subst 7452 1862 1578 1866 7509
refl 7364
law 7511
subst 7451 5410 1578 7510 7512
subst 7373 7376 1862 7380 7513
subst 7373 1862 1578 1866 7514
subst 7373 1578 7370 7450 7515
mp 7371 7372 7516
intro 7517
mp 7368 7369 7518
intro 7519
mp 5425 1480 7520
+ 5429 1733
= 7522 5435
imp 7523 89
all 7524
imp 7525 89
spec 5440 0 1480
+ 5434 1733
= 7522 7528
spec 7524 0 1480
= 7522 1
= 1 7528
= 7528 1
= 7528 1917
= 5434 1
= 5434 4461
= 5433 1
= 5433 2
= 5432 1
= 5432 7411
= 5431 1
+ 0 5413
= 7542 2
refl 7542
law 7544
subst 7543 5413 1578 7431 7545
+ 1 5413
= 5431 7547
refl 5431
law 7549
subst 7548 5407 0 7471 7550
subst 7541 7542 7385 7546 7551
subst 7541 7385 1578 7386 7552
refl 5432
law 7554
subst 7540 5431 1578 7553 7555
subst 7539 7389 1862 7410 7556
subst 7539 1862 1578 1866 7557
refl 5433
law 7559
subst 7538 5432 1578 7558 7560
subst 7537 7385 1578 7386 7561
refl 5434
law 7563
subst 7536 5433 1578 7562 7564
subst 7535 1862 1578 1866 7565
refl 7528
law 7567
subst 7534 5434 1578 7566 7568
subst 7533 7376 1862 7380 7569
subst 7533 1862 1578 1866 7570
subst 7532 7528 1578 7571 7568
= 7522 1917
= 5429 1
= 5429 4461
= 5428 1
+ 1578 5427
= 7577 1754
= 5427 1
= 5427 7475
= 5426 1
+ 0 5405
= 7582 2
refl 7582
law 7584
subst 7583 5405 0 7491 7585
+ 1 5405
= 5426 7587
refl 5426
law 7589
subst 7588 5414 0 7407 7590
subst 7581 7582 2830 7586 7591
subst 7581 2830 0 2921 7592
refl 5427
law 7594
subst 7580 5426 0 7593 7595
subst 7579 7458 2830 7474 7596
subst 7579 2830 0 2921 7597
refl 7577
law 7599
subst 7578 5427 0 7598 7600
+ 1 5427
= 5428 7602
refl 5428
law 7604
subst 7603 273 1578 1596 7605
subst 7576 7577 1862 7601 7606
subst 7576 1862 1578 1866 7607
refl 5429
law 7609
subst 7575 5428 1578 7608 7610
subst 7574 1862 1578 1866 7611
refl 7522
law 7613
subst 7573 5429 1578 7612 7614
subst 7531 7376 1862 7380 7615
subst 7531 1862 1578 1866 7616
subst 7531 1578 7528 7572 7617
mp 7529 7530 7618
intro 7619
mp 7526 7527 7620
intro 7621
mp 5442 7521 7622
intro 7623
mp 5445 7363 7624
mp 5090 5402 7625
intro 7626
intro 7627
mp 1469 1480 7628
intro 7629
mp 401 5055 7630
intro 7631
dne 7632
intro 7633
= 1683 393
imp 7635 89
all 7636
imp 7637 89
imp 7638 89
all 7639
imp 7640 89
imp 7641 89
= 1683 403
imp 7643 89
all 7644
imp 7645 89
imp 7646 89
all 7647
imp 7648 89
imp 7649 89
= 1683 413
imp 7651 89
all 7652
imp 7653 89
imp 7654 89
all 7655
imp 7656 89
imp 7650 7657
imp 7642 7658
spec 423 5 1480
spec 7659 1 7660
mp 422 7634 7661
intro 7662
mp 1556 1480 1480
mp 1565 7663 7664
mp 1469 1480 7665
intro 7666
+ 25 4471
+ 140 4471
= 7669 1
+ 42 4471
+ 538 4471
= 7672 4764
refl 7671
law 7674
subst 7673 4471 1745 4478 7675
+ 1 4471
= 7669 7677
refl 7668
law 7679
subst 7678 25 42 4778 7680
subst 7670 7671 4697 7676 7681
subst 7670 4697 4693 4769 7682
subst 7670 4693 4688 4784 7683
+ 611 4471
+ 7685 288
= 287 7686
imp 7687 89
all 7688
imp 7689 89
imp 7690 89
all 7691
imp 7692 89
= 3239 1548
imp 7694 89
all 7695
imp 7696 89
imp 7697 89
all 7698
imp 7699 89
imp 7700 3256
imp 7701 89
+ 318 51
+ 7703 288
= 3304 7704
imp 7705 89
all 7706
imp 7707 89
imp 7708 89
all 7709
imp 7710 89
imp 7711 3324
imp 7712 89
= 4864 7686
imp 7714 89
all 7715
imp 7716 89
imp 7717 89
all 7718
imp 7719 89
imp 7713 7720
= 3269 1526
imp 7722 89
all 7723
imp 7724 89
imp 7725 89
all 7726
imp 7727 89
imp 7728 3364
imp 7729 89
+ 2714 4704
+ 7731 288
= 4874 7732
imp 7733 89
all 7734
imp 7735 89
imp 7736 89
all 7737
imp 7738 89
imp 7730 7739
all 7740
+ 2592 288
= 3399 7742
imp 7743 89
all 7744
imp 7745 89
imp 7746 89
all 7747
imp 7748 89
imp 7749 3416
imp 7750 89
+ 2716 4704
+ 7752 288
= 4887 7753
imp 7754 89
all 7755
imp 7756 89
imp 7757 89
all 7758
imp 7759 89
imp 7751 7760
all 7761
all 7762
spec 722 51 4954
spec 7763 0 7764
spec 7741 273 7765
spec 7721 0 7766
imp 7700 1555
imp 1555 7700
imp 7769 89
imp 7768 7770
spec 4379 51 4401
mp 7769 1480 1480
intro 7773
intro 7774
mp 7771 7772 7775
intro 7776
dne 7777
mp 1555 7778 1480
mp 7700 1480 7779
mp 3255 7780 4444
intro 7781
mp 7702 7767 7782
subst 7693 4815 140 4841 7783
subst 4685 7668 4688 7684 7784
mp 4600 4678 7785
mp 4591 7786 5040
mp 883 4583 7787
mp 920 1480 7788
intro 7789
dne 7790
intro 7791
mp 420 7792 4488
mp 1469 1480 7793
intro 7794
+ 655 0
+ 7796 286
+ 659 0
+ 7798 288
= 7797 7799
imp 7800 89
all 7801
imp 7802 89
imp 7803 89
all 7804
imp 7805 89
+ 660 0
+ 7807 286
= 7808 4525
imp 7809 89
all 7810
imp 7811 89
imp 7812 89
all 7813
imp 7814 89
imp 7815 89
imp 7806 7816
imp 7817 89
+ 655 286
= 7819 7799
imp 7820 89
all 7821
imp 7822 89
imp 7823 89
all 7824
imp 7825 89
imp 4532 89
imp 7826 7827
imp 7828 89
+ 1367 286
+ 7796 288
= 7830 7831
imp 7832 89
all 7833
imp 7834 89
imp 7835 89
all 7836
imp 7837 89
= 3399 393
imp 7839 89
all 7840
imp 7841 89
imp 7842 89
all 7843
imp 7844 89
imp 7845 89
imp 7838 7846
imp 7847 89
+ 1316 1369
+ 1319 2165
= 7849 7850
+ 1331 1367
= 1327 7852
imp 7853 89
imp 7851 7854
imp 7855 89
imp 7856 89
all 7857
imp 7858 89
imp 7859 89
all 7860
imp 7861 89
imp 7862 89
all 7863
imp 7864 89
imp 7865 89
all 7866
imp 7867 89
imp 7848 7868
+ 1369 286
+ 1367 0
+ 7871 288
= 7870 7872
imp 7873 89
all 7874
imp 7875 89
imp 7876 89
all 7877
imp 7878 89
imp 7879 401
imp 7880 89
+ 1316 2165
+ 1319 3084
= 7882 7883
imp 7884 1334
imp 7885 89
imp 7886 89
all 7887
imp 7888 89
imp 7889 89
all 7890
imp 7891 89
imp 7892 89
all 7893
imp 7894 89
imp 7895 89
all 7896
imp 7897 89
imp 7881 7898
all 7899
+ 2165 286
= 7901 1304
imp 7902 89
all 7903
imp 7904 89
imp 7905 89
all 7906
imp 7907 89
imp 7908 401
imp 7909 89
+ 1319 3126
= 1317 7911
imp 7912 1334
imp 7913 89
imp 7914 89
all 7915
imp 7916 89
imp 7917 89
all 7918
imp 7919 89
imp 7920 89
all 7921
imp 7922 89
imp 7923 89
all 7924
imp 7925 89
imp 7910 7926
all 7927
all 7928
spec 1352 660 1480
spec 7929 656 7930
spec 7900 2187 7931
spec 7869 133 7932
imp 7806 7826
imp 7826 7806
imp 7935 89
imp 7934 7936
+ 7871 286
+ 3017 288
= 7938 7939
imp 7940 89
all 7941
imp 7942 89
imp 7943 89
all 7944
imp 7945 89
= 7830 7939
imp 7947 89
all 7948
imp 7949 89
imp 7950 89
all 7951
imp 7952 89
imp 7946 7953
imp 7953 7946
imp 7955 89
imp 7954 7956
imp 7957 89
+ 1369 0
+ 7959 286
= 7960 4241
imp 7961 89
all 7962
imp 7963 89
imp 7964 89
all 7965
imp 7966 89
= 7870 4241
imp 7968 89
all 7969
imp 7970 89
imp 7971 89
all 7972
imp 7973 89
imp 7967 7974
imp 7974 7967
imp 7976 89
imp 7975 7977
imp 7978 89
all 7979
spec 4284 660 4285
spec 7980 656 7981
spec 7958 0 7982
mp 7934 1480 1480
intro 7984
intro 7985
mp 7937 7983 7986
intro 7987
dne 7988
mp 7806 7989 1480
mp 7826 1480 7990
imp 7815 4532
imp 4532 7815
imp 7993 89
imp 7992 7994
+ 7798 286
+ 660 17
+ 7997 288
= 7996 7998
imp 7999 89
all 8000
imp 8001 89
imp 8002 89
all 8003
imp 8004 89
= 3399 7998
imp 8006 89
all 8007
imp 8008 89
imp 8009 89
all 8010
imp 8011 89
imp 8005 8012
imp 8012 8005
imp 8014 89
imp 8013 8015
imp 8016 89
= 7797 4241
imp 8018 89
all 8019
imp 8020 89
imp 8021 89
all 8022
imp 8023 89
= 7819 4241
imp 8025 89
all 8026
imp 8027 89
imp 8028 89
all 8029
imp 8030 89
imp 8024 8031
imp 8031 8024
imp 8033 89
imp 8032 8034
imp 8035 89
all 8036
spec 4284 2187 4285
spec 8037 133 8038
spec 8017 0 8039
mp 7992 1480 1480
intro 8041
intro 8042
mp 7995 8040 8043
intro 8044
dne 8045
mp 7815 8046 1480
mp 4532 7991 8047
intro 8048
mp 7829 7933 8049
intro 8050
mp 7815 1480 1480
intro 8052
intro 8053
mp 7817 1480 8054
intro 8055
dne 8056
mp 7815 8051 8057
intro 8058
mp 7806 1480 1480
intro 8060
intro 8061
mp 7817 1480 8062
intro 8063
dne 8064
mp 7806 8059 8065
intro 8066
+ 4686 0
+ 8068 286
+ 2830 0
+ 8070 288
= 8069 8071
imp 8072 89
all 8073
imp 8074 89
imp 8075 89
all 8076
imp 8077 89
imp 8078 89
imp 8078 8079
imp 8080 89
+ 659 4686
+ 8082 288
= 2946 8083
imp 8084 89
all 8085
imp 8086 89
imp 8087 89
all 8088
imp 8089 89
+ 656 4686
+ 8091 288
= 2957 8092
imp 8093 89
all 8094
imp 8095 89
imp 8096 89
all 8097
imp 8098 89
imp 8099 89
imp 8090 8100
imp 8101 89
+ 655 4686
+ 8103 288
= 2971 8104
imp 8105 89
all 8106
imp 8107 89
imp 8108 89
all 8109
imp 8110 89
+ 659 2830
+ 8112 286
+ 660 4686
+ 8114 288
= 8113 8115
imp 8116 89
all 8117
imp 8118 89
imp 8119 89
all 8120
imp 8121 89
imp 8122 89
imp 8111 8123
imp 8124 89
+ 4686 17
+ 8126 286
= 8127 8071
imp 8128 89
all 8129
imp 8130 89
imp 8131 89
all 8132
imp 8133 89
imp 8134 89
imp 8078 8135
imp 8136 89
= 7938 7831
imp 8138 89
all 8139
imp 8140 89
imp 8141 89
all 8142
imp 8143 89
+ 7807 288
= 2982 8145
imp 8146 89
all 8147
imp 8148 89
imp 8149 89
all 8150
imp 8151 89
imp 8152 89
imp 8144 8153
imp 8154 89
imp 8137 8155
imp 8125 8156
+ 1367 4686
+ 8158 288
= 3007 8159
imp 8160 89
all 8161
imp 8162 89
imp 8163 89
all 8164
imp 8165 89
imp 8090 89
imp 8166 8167
imp 8168 89
+ 2830 117
+ 8170 288
= 8127 8171
imp 8172 89
all 8173
imp 8174 89
imp 8175 89
all 8176
imp 8177 89
imp 8178 89
imp 8078 8179
imp 8180 89
= 7960 7872
imp 8182 89
all 8183
imp 8184 89
imp 8185 89
all 8186
imp 8187 89
imp 8188 3028
imp 8189 89
imp 8181 8190
imp 8169 8191
all 8192
+ 2165 2830
+ 8194 286
+ 1369 4686
+ 8196 288
= 8195 8197
imp 8198 89
all 8199
imp 8200 89
imp 8201 89
all 8202
imp 8203 89
imp 8111 89
imp 8204 8205
imp 8206 89
+ 4686 132
+ 8208 286
= 8209 8071
imp 8210 89
all 8211
imp 8212 89
imp 8213 89
all 8214
imp 8215 89
imp 8216 8179
imp 8217 89
+ 7959 288
= 3046 8219
imp 8220 89
all 8221
imp 8222 89
imp 8223 89
all 8224
imp 8225 89
imp 8226 3067
imp 8227 89
imp 8218 8228
imp 8207 8229
all 8230
all 8231
+ 3084 2830
+ 8233 286
+ 2165 4686
+ 8235 288
= 8234 8236
imp 8237 89
all 8238
imp 8239 89
imp 8240 89
all 8241
imp 8242 89
imp 8166 89
imp 8243 8244
imp 8245 89
+ 2830 318
+ 8247 288
= 8209 8248
imp 8249 89
all 8250
imp 8251 89
imp 8252 89
all 8253
imp 8254 89
imp 8255 8179
imp 8256 89
imp 8257 3109
imp 8246 8258
all 8259
all 8260
all 8261
+ 3126 2830
+ 8263 286
+ 3084 4686
+ 8265 288
= 8264 8266
imp 8267 89
all 8268
imp 8269 89
imp 8270 89
all 8271
imp 8272 89
+ 2165 590
+ 8274 286
= 8275 8197
imp 8276 89
all 8277
imp 8278 89
imp 8279 89
all 8280
imp 8281 89
imp 8282 89
imp 8273 8283
imp 8284 89
= 8127 695
imp 8286 89
all 8287
imp 8288 89
imp 8289 89
all 8290
imp 8291 89
imp 8292 89
imp 8255 8293
imp 8294 89
+ 1369 117
+ 8296 288
= 3139 8297
imp 8298 89
all 8299
imp 8300 89
imp 8301 89
all 8302
imp 8303 89
imp 8304 89
imp 3137 8305
imp 8306 89
imp 8295 8307
imp 8285 8308
all 8309
all 8310
all 8311
all 8312
+ 3168 2830
+ 8314 286
+ 3126 4686
+ 8316 288
= 8315 8317
imp 8318 89
all 8319
imp 8320 89
imp 8321 89
all 8322
imp 8323 89
+ 3153 286
+ 2165 634
+ 8326 288
= 8325 8327
imp 8328 89
all 8329
imp 8330 89
imp 8331 89
all 8332
imp 8333 89
imp 8334 89
imp 8324 8335
imp 8336 89
imp 8255 703
imp 8338 89
+ 3084 17
+ 8340 286
+ 2165 117
+ 8342 288
= 8341 8343
imp 8344 89
all 8345
imp 8346 89
imp 8347 89
all 8348
imp 8349 89
imp 8350 89
imp 3179 8351
imp 8352 89
imp 8339 8353
imp 8337 8354
all 8355
all 8356
all 8357
all 8358
all 8359
+ 3201 633
+ 8361 286
+ 3168 4686
+ 8363 288
= 8362 8364
imp 8365 89
all 8366
imp 8367 89
imp 8368 89
all 8369
imp 8370 89
+ 3185 286
+ 3084 634
+ 8373 288
= 8372 8374
imp 8375 89
all 8376
imp 8377 89
imp 8378 89
all 8379
imp 8380 89
imp 8381 89
imp 8371 8382
imp 8383 89
= 8209 684
imp 8385 89
all 8386
imp 8387 89
imp 8388 89
all 8389
imp 8390 89
imp 8391 703
imp 8392 89
+ 3168 318
+ 8394 288
= 3203 8395
imp 8396 89
all 8397
imp 8398 89
imp 8399 89
all 8400
imp 8401 89
+ 3126 17
+ 8403 286
+ 3084 117
+ 8405 288
= 8404 8406
imp 8407 89
all 8408
imp 8409 89
imp 8410 89
all 8411
imp 8412 89
imp 8413 89
imp 8402 8414
imp 8415 89
imp 8393 8416
imp 8384 8417
all 8418
all 8419
all 8420
all 8421
all 8422
all 8423
+ 728 735
+ 8425 633
+ 8426 286
+ 3201 628
+ 8428 288
= 8427 8429
imp 8430 89
all 8431
imp 8432 89
imp 8433 89
all 8434
imp 8435 89
+ 3168 590
+ 8437 286
+ 3126 634
+ 8439 288
= 8438 8440
imp 8441 89
all 8442
imp 8443 89
imp 8444 89
all 8445
imp 8446 89
imp 8447 89
imp 8436 8448
imp 8449 89
+ 8425 132
+ 8451 286
+ 3201 318
+ 8453 288
= 8452 8454
imp 8455 89
all 8456
imp 8457 89
imp 8458 89
all 8459
imp 8460 89
+ 3168 17
+ 8462 286
+ 3126 117
+ 8464 288
= 8463 8465
imp 8466 89
all 8467
imp 8468 89
imp 8469 89
all 8470
imp 8471 89
imp 8472 89
imp 8461 8473
imp 8474 89
imp 705 8475
imp 8450 8476
all 8477
all 8478
all 8479
all 8480
all 8481
all 8482
all 8483
+ 731 749
+ 8485 633
+ 8486 286
+ 8425 628
+ 8488 288
= 8487 8489
imp 8490 89
all 8491
imp 8492 89
imp 8493 89
all 8494
imp 8495 89
+ 3201 590
+ 8497 286
= 8498 6059
imp 8499 89
all 8500
imp 8501 89
imp 8502 89
all 8503
imp 8504 89
imp 8505 89
imp 8496 8506
imp 8507 89
+ 8485 132
+ 8509 286
+ 8425 318
+ 8511 288
= 8510 8512
imp 8513 89
all 8514
imp 8515 89
imp 8516 89
all 8517
imp 8518 89
+ 3201 17
+ 8520 286
= 8521 6083
imp 8522 89
all 8523
imp 8524 89
imp 8525 89
all 8526
imp 8527 89
imp 8528 89
imp 8519 8529
imp 8530 89
imp 705 8531
imp 8508 8532
all 8533
all 8534
all 8535
all 8536
all 8537
all 8538
all 8539
all 8540
+ 3790 746
+ 8542 633
+ 8543 286
+ 8485 628
+ 8545 288
= 8544 8546
imp 8547 89
all 8548
imp 8549 89
imp 8550 89
all 8551
imp 8552 89
imp 8553 6131
imp 8554 89
+ 8542 132
+ 8556 286
+ 8485 318
+ 8558 288
= 8557 8559
imp 8560 89
all 8561
imp 8562 89
imp 8563 89
all 8564
imp 8565 89
imp 8566 6153
imp 8567 89
imp 705 8568
imp 8555 8569
all 8570
all 8571
all 8572
all 8573
all 8574
all 8575
all 8576
all 8577
all 8578
+ 3856 734
+ 8580 633
+ 8581 286
= 8582 6173
imp 8583 89
all 8584
imp 8585 89
imp 8586 89
all 8587
imp 8588 89
imp 8589 6131
imp 8590 89
+ 8580 132
+ 8592 286
= 8593 6185
imp 8594 89
all 8595
imp 8596 89
imp 8597 89
all 8598
imp 8599 89
imp 8600 6153
imp 8601 89
imp 705 8602
imp 8591 8603
all 8604
all 8605
all 8606
all 8607
all 8608
all 8609
all 8610
all 8611
all 8612
all 8613
spec 6239 660 6240
spec 8614 656 8615
spec 8579 2187 8616
spec 8541 133 8617
spec 8484 4686 8618
spec 8424 2830 8619
spec 8360 4686 8620
spec 8313 2830 8621
spec 8262 0 8622
spec 8232 0 8623
spec 8193 0 8624
spec 8157 0 8625
imp 7700 4849
imp 8627 89
imp 7711 4860
imp 8629 89
= 3329 8115
imp 8631 89
all 8632
imp 8633 89
imp 8634 89
all 8635
imp 8636 89
imp 8637 89
imp 8111 8638
imp 8639 89
imp 8630 8640
imp 3303 8641
imp 8166 3379
imp 8643 89
imp 7730 8644
imp 3355 8645
all 8646
= 3421 8197
imp 8648 89
all 8649
imp 8650 89
imp 8651 89
all 8652
imp 8653 89
imp 8654 3440
imp 8655 89
imp 7751 8656
imp 3398 8657
all 8658
all 8659
spec 3491 51 4210
spec 8660 0 8661
spec 8647 51 8662
spec 8642 0 8663
mp 3279 8664 4353
mp 4848 7780 4970
intro 8666
mp 8628 8665 8667
mp 8102 8626 8668
+ 8068 1733
= 8670 8071
imp 8671 89
all 8672
imp 8673 89
spec 8076 0 1480
+ 8070 4983
= 8670 8676
spec 8672 51 1480
= 8670 1
= 1 8676
= 8676 1
+ 1 4983
= 8676 8682
= 8070 1
= 8070 4461
refl 8070
law 8686
subst 8685 2830 0 2921 8687
subst 8684 2830 0 2921 8688
refl 8676
law 8690
subst 8683 8070 0 8689 8691
subst 8681 4984 4990 5022 8692
subst 8681 4990 1745 4991 8693
subst 8680 8676 1745 8694 8691
= 8670 1917
= 8068 1
= 8068 4461
refl 8068
law 8699
subst 8698 4686 1745 4794 8700
subst 8697 2059 1745 2063 8701
refl 8670
law 8703
subst 8696 8068 1745 8702 8704
subst 8679 5025 2059 5029 8705
subst 8679 2059 1745 2063 8706
subst 8679 1745 8676 8695 8707
mp 8677 8678 8708
intro 8709
mp 8674 8675 8710
intro 8711
mp 8078 1480 8712
mp 8078 8713 8712
intro 8714
mp 8081 8669 8715
mp 7818 8067 8716
mp 1389 1480 8717
intro 8718
dne 8719
intro 8720
mp 1469 1480 8721
intro 8722
mp 411 7795 8723
intro 8724
dne 8725
intro 8726
mp 421 8727 5052
mp 1469 1480 8728
intro 8729
+ 1643 286
= 8731 289
imp 8732 89
all 8733
imp 8734 89
imp 8735 89
all 8736
imp 8737 89
+ 1643 288
= 1612 8739
imp 8740 89
all 8741
imp 8742 89
imp 8743 89
all 8744
imp 8745 89
= 8731 576
imp 8747 89
all 8748
imp 8749 89
imp 8750 89
all 8751
imp 8752 89
imp 8753 1626
imp 8746 8754
spec 1682 1643 1703
spec 8755 0 8756
= 8731 307
imp 8758 89
all 8759
imp 8760 89
imp 8761 89
all 8762
imp 8763 89
= 287 8739
imp 8765 89
all 8766
imp 8767 89
imp 8768 89
all 8769
imp 8770 89
imp 8753 8771
spec 1729 1643 1730
spec 8772 273 8773
+ 1643 1733
= 8775 307
imp 8776 89
all 8777
imp 8778 89
spec 8762 0 1480
+ 273 4983
= 8775 8781
spec 8777 51 1480
= 8775 1
= 1 8781
= 8781 1
+ 1578 1745
spec 1756 1745 1763
+ 1578 4983
= 8789 1754
refl 8789
law 8791
subst 8790 4983 1745 5019 8792
= 8781 8682
refl 8781
law 8795
subst 8794 273 1578 1596 8796
subst 8786 8789 8787 8793 8797
subst 8786 8787 1747 8788 8798
subst 8785 8781 1747 8799 8796
+ 1747 1733
= 8801 1961
refl 8801
law 8803
subst 8802 1733 0 1913 8804
= 8775 1917
refl 8775
law 8807
subst 8806 1643 1747 2083 8808
subst 8784 8801 2023 8805 8809
subst 8784 2023 1747 2027 8810
subst 8784 1747 8781 8800 8811
mp 8782 8783 8812
intro 8813
mp 8779 8780 8814
intro 8815
mp 8764 8774 8816
mp 8746 8757 8817
+ 1356 1643
+ 8819 288
= 1355 8820
imp 8821 89
all 8822
imp 8823 89
imp 8824 89
all 8825
imp 8826 89
+ 1354 1643
+ 8828 288
= 2121 8829
imp 8830 89
all 8831
imp 8832 89
imp 8833 89
all 8834
imp 8835 89
imp 2139 8753
imp 8836 8837
spec 2164 1643 2190
spec 8838 0 8839
+ 273 0
+ 4686 8841
+ 2186 8842
+ 2186 1643
+ 2188 8842
= 8845 1
+ 2188 1643
= 1 8847
= 8847 1
+ 2208 1747
+ 2223 1747
= 8851 1
+ 2207 1747
+ 1 8853
+ 2222 1747
+ 5 8855
= 8856 8
= 8855 1
+ 2206 1747
+ 17 8859
+ 2221 1747
+ 117 8861
= 8862 118
= 8861 1
+ 132 2567
+ 318 2569
= 8866 863
refl 8865
law 8868
subst 8867 2567 2447 2629 8869
spec 2650 1747 2656
subst 8864 8865 2474 8870 8871
subst 8864 2474 2336 2533 8872
refl 8860
law 8874
subst 8863 8859 2336 8873 8875
spec 2665 1747 2670
subst 8858 8860 2363 8876 8877
subst 8858 2363 2230 2421 8878
refl 8854
law 8880
subst 8857 8853 2230 8879 8881
spec 2679 1747 2681
subst 8852 8854 2257 8882 8883
subst 8852 2257 2213 2310 8884
+ 2208 1643
+ 2223 1643
= 8887 2677
refl 8886
law 8889
subst 8888 1643 1747 2083 8890
+ 1 1643
= 8847 8892
refl 8844
law 8894
subst 8893 2186 2208 2756 8895
subst 8849 8886 8850 8891 8896
subst 8849 8850 2213 8885 8897
subst 8848 8844 2213 8898 8895
+ 2208 8842
+ 2223 8842
= 8901 2677
= 8842 1
+ 1745 1578
= 8904 1
+ 51 1779
= 8906 221
refl 8906
law 8908
subst 8907 1779 1746 1780 8909
spec 1945 1578 1946
subst 8905 8906 1747 8910 8911
+ 1745 8841
= 8913 1943
= 8841 1
= 8841 4461
refl 8841
law 8917
subst 8916 273 1578 1596 8918
subst 8915 1862 1578 1866 8919
refl 8913
law 8921
subst 8914 8841 1578 8920 8922
+ 1 8841
= 8842 8924
refl 8842
law 8926
subst 8925 4686 1745 4794 8927
subst 8903 8913 8904 8923 8928
subst 8903 8904 1747 8912 8929
refl 8900
law 8931
subst 8902 8842 1747 8930 8932
+ 1 8842
= 8845 8934
refl 8843
law 8936
subst 8935 2186 2208 2756 8937
subst 8846 8900 8850 8933 8938
subst 8846 8850 2213 8885 8939
subst 8846 2213 8844 8899 8940
+ 1354 8842
+ 8942 288
= 287 8943
imp 8944 89
all 8945
imp 8946 89
imp 8947 89
all 8948
imp 8949 89
+ 656 8841
+ 8951 288
= 2957 8952
imp 8953 89
all 8954
imp 8955 89
imp 8956 89
all 8957
imp 8958 89
imp 8959 89
imp 8090 8960
imp 8961 89
+ 660 8841
+ 8963 288
= 2982 8964
imp 8965 89
all 8966
imp 8967 89
imp 8968 89
all 8969
imp 8970 89
imp 8971 89
imp 8111 8972
imp 8973 89
= 2997 8943
imp 8975 89
all 8976
imp 8977 89
imp 8978 89
all 8979
imp 8980 89
imp 8974 8981
imp 8166 3028
imp 8983 89
+ 4686 117
+ 2120 8985
+ 8986 288
= 3032 8987
imp 8988 89
all 8989
imp 8990 89
imp 8991 89
all 8992
imp 8993 89
imp 8984 8994
all 8995
= 3046 8197
imp 8997 89
all 8998
imp 8999 89
imp 9000 89
all 9001
imp 9002 89
imp 9003 3067
imp 9004 89
+ 2142 8985
+ 9006 288
= 3071 9007
imp 9008 89
all 9009
imp 9010 89
imp 9011 89
all 9012
imp 9013 89
imp 9005 9014
all 9015
all 9016
spec 3125 4686 3233
spec 9017 2830 9018
spec 8996 8841 9019
spec 8982 2830 9020
imp 7700 6597
imp 9022 89
imp 7711 6621
imp 9024 89
= 3329 8964
imp 9026 89
all 9027
imp 9028 89
imp 9029 89
all 9030
imp 9031 89
imp 9032 89
imp 8111 9033
imp 9034 89
imp 9025 9035
imp 3303 9036
spec 8647 0 8662
spec 9037 0 9038
mp 3279 9039 4353
mp 6596 7780 7358
intro 9041
mp 9023 9040 9042
mp 8962 9021 9043
subst 8950 2832 2188 2944 9044
subst 2199 8843 8844 8941 9045
mp 8827 8840 9046
mp 1365 9047 1480
mp 8738 8818 9048
mp 1619 1641 9049
mp 1611 9050 4469
mp 1606 9051 4481
subst 281 273 0 9052 1598
mp 1568 1602 9053
intro 9054
dne 9055
mp 1469 1480 9056
intro 9057
mp 401 8730 9058
intro 9059
dne 9060
intro 9061
mp 422 9062 7661
mp 1469 1480 9063
intro 9064
mp 1556 7667 9065
intro 9066
dne 9067
intro 9068
mp 1546 1480 1480
mp 1566 9069 9070
mp 1469 1480 9071
intro 9072
+ 1407 886
+ 628 9074
+ 9075 0
+ 9076 286
+ 1407 893
+ 633 9078
+ 9079 0
+ 9080 288
= 9077 9081
imp 9082 89
all 9083
imp 9084 89
imp 9085 89
all 9086
imp 9087 89
+ 1314 1396
+ 9089 886
+ 634 9090
+ 9091 0
+ 9092 286
+ 1314 1402
+ 9094 893
+ 590 9095
+ 9096 0
+ 9097 288
= 9093 9098
imp 9099 89
all 9100
imp 9101 89
imp 9102 89
all 9103
imp 9104 89
imp 9105 89
imp 9088 9106
imp 9107 89
+ 9075 286
= 9109 9081
imp 9110 89
all 9111
imp 9112 89
imp 9113 89
all 9114
imp 9115 89
+ 9091 286
= 9117 9098
imp 9118 89
all 9119
imp 9120 89
imp 9121 89
all 9122
imp 9123 89
imp 9124 89
imp 9116 9125
imp 9126 89
+ 1392 1400
+ 9128 5116
+ 630 9129
+ 9130 286
+ 9128 5111
+ 628 9132
+ 9133 0
+ 9134 288
= 9131 9135
imp 9136 89
all 9137
imp 9138 89
imp 9139 89
all 9140
imp 9141 89
+ 1395 884
+ 9143 5115
+ 9144 5116
+ 633 9145
+ 9146 286
= 9147 393
imp 9148 89
all 9149
imp 9150 89
imp 9151 89
all 9152
imp 9153 89
imp 9154 89
imp 9142 9155
imp 9156 89
+ 5147 1391
+ 9158 5115
+ 750 9159
+ 1316 9160
+ 9158 5110
+ 729 9162
+ 1319 9163
= 9161 9164
+ 9128 5143
+ 9166 5110
+ 630 9167
+ 1331 9168
= 1327 9169
imp 9170 89
imp 9165 9171
imp 9172 89
imp 9173 89
all 9174
imp 9175 89
imp 9176 89
all 9177
imp 9178 89
imp 9179 89
all 9180
imp 9181 89
imp 9182 89
all 9183
imp 9184 89
imp 9157 9185
+ 1322 886
+ 9187 895
+ 132 9188
+ 1404 286
+ 1398 0
+ 9191 288
= 9190 9192
imp 9193 89
all 9194
imp 9195 89
imp 9196 89
all 9197
imp 9198 89
imp 9199 401
imp 9200 89
+ 5194 5147
+ 9202 1415
+ 729 9203
+ 1316 9204
+ 9202 1409
+ 735 9206
+ 1319 9207
= 9205 9208
imp 9209 1334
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
imp 9220 89
all 9221
imp 9222 89
imp 9201 9223
all 9224
+ 1322 893
+ 9226 888
+ 318 9227
+ 9163 286
= 9229 1304
imp 9230 89
all 9231
imp 9232 89
imp 9233 89
all 9234
imp 9235 89
imp 9236 401
imp 9237 89
+ 5229 5194
+ 9239 5148
+ 749 9240
+ 1319 9241
= 1317 9242
imp 9243 1334
imp 9244 89
imp 9245 89
all 9246
imp 9247 89
imp 9248 89
all 9249
imp 9250 89
imp 9251 89
all 9252
imp 9253 89
imp 9254 89
all 9255
imp 9256 89
imp 9238 9257
all 9258
all 9259
+ 1314 895
+ 590 9261
+ 1314 888
+ 634 9263
spec 1352 9264 1480
spec 9260 9262 9265
spec 9225 9228 9266
spec 9186 9189 9267
imp 9088 9116
imp 9116 9088
imp 9270 89
imp 9269 9271
+ 9130 0
+ 9273 286
+ 9133 17
+ 9275 288
= 9274 9276
imp 9277 89
all 9278
imp 9279 89
imp 9280 89
all 9281
imp 9282 89
= 9131 9276
imp 9284 89
all 9285
imp 9286 89
imp 9287 89
all 9288
imp 9289 89
imp 9283 9290
imp 9290 9283
imp 9292 89
imp 9291 9293
imp 9294 89
+ 1404 0
+ 9296 286
= 9297 4241
imp 9298 89
all 9299
imp 9300 89
imp 9301 89
all 9302
imp 9303 89
= 9190 4241
imp 9305 89
all 9306
imp 9307 89
imp 9308 89
all 9309
imp 9310 89
imp 9304 9311
imp 9311 9304
imp 9313 89
imp 9312 9314
imp 9315 89
all 9316
spec 4284 9264 4285
spec 9317 9262 9318
spec 9295 0 9319
mp 9269 1480 1480
intro 9321
intro 9322
mp 9272 9320 9323
intro 9324
dne 9325
mp 9088 9326 1480
mp 9116 1480 9327
imp 9105 9124
imp 9124 9105
imp 9330 89
imp 9329 9331
+ 9146 0
+ 9333 286
+ 9143 5110
+ 9335 5111
+ 634 9336
+ 9337 17
+ 9338 288
= 9334 9339
imp 9340 89
all 9341
imp 9342 89
imp 9343 89
all 9344
imp 9345 89
= 9147 9339
imp 9347 89
all 9348
imp 9349 89
imp 9350 89
all 9351
imp 9352 89
imp 9346 9353
imp 9353 9346
imp 9355 89
imp 9354 9356
imp 9357 89
+ 1418 0
+ 9359 286
= 9360 4241
imp 9361 89
all 9362
imp 9363 89
imp 9364 89
all 9365
imp 9366 89
+ 1418 286
= 9368 4241
imp 9369 89
all 9370
imp 9371 89
imp 9372 89
all 9373
imp 9374 89
imp 9367 9375
imp 9375 9367
imp 9377 89
imp 9376 9378
imp 9379 89
all 9380
spec 4284 9228 4285
spec 9381 9189 9382
spec 9358 0 9383
mp 9329 1480 1480
intro 9385
intro 9386
mp 9332 9384 9387
intro 9388
dne 9389
mp 9105 9390 1480
mp 9124 9328 9391
intro 9392
mp 9127 9268 9393
intro 9394
mp 9105 1480 1480
intro 9396
intro 9397
mp 9107 1480 9398
intro 9399
dne 9400
mp 9105 9395 9401
intro 9402
mp 9088 1480 1480
intro 9404
intro 9405
mp 9107 1480 9406
intro 9407
dne 9408
mp 9088 9403 9409
intro 9410
+ 5406 5406
+ 9412 5405
+ 273 9413
+ 9414 0
+ 9415 286
+ 9412 5413
+ 0 9417
+ 9418 0
+ 9419 288
= 9416 9420
imp 9421 89
all 9422
imp 9423 89
imp 9424 89
all 9425
imp 9426 89
+ 5403 5406
+ 9428 5407
+ 9429 5405
+ 273 9430
+ 9431 0
+ 9432 286
+ 9428 5414
+ 9434 5413
+ 0 9435
+ 9436 0
+ 9437 288
= 9433 9438
imp 9439 89
all 9440
imp 9441 89
imp 9442 89
all 9443
imp 9444 89
imp 9445 89
imp 9427 9446
imp 9447 89
+ 9075 9418
+ 9449 286
+ 9079 9414
+ 9451 288
= 9450 9452
imp 9453 89
all 9454
imp 9455 89
imp 9456 89
all 9457
imp 9458 89
+ 9091 9436
+ 9460 286
+ 9096 9431
+ 9462 288
= 9461 9463
imp 9464 89
all 9465
imp 9466 89
imp 9467 89
all 9468
imp 9469 89
imp 9470 89
imp 9459 9471
imp 9472 89
+ 9130 9418
+ 9474 286
+ 9133 9414
+ 9476 288
= 9475 9477
imp 9478 89
all 9479
imp 9480 89
imp 9481 89
all 9482
imp 9483 89
+ 9146 9436
+ 9485 286
+ 9337 9431
+ 9487 288
= 9486 9488
imp 9489 89
all 9490
imp 9491 89
imp 9492 89
all 9493
imp 9494 89
imp 9495 89
imp 9484 9496
imp 9497 89
+ 9431 17
+ 9499 286
= 9500 9438
imp 9501 89
all 9502
imp 9503 89
imp 9504 89
all 9505
imp 9506 89
imp 9507 89
imp 9427 9508
imp 9509 89
= 9274 9135
imp 9511 89
all 9512
imp 9513 89
imp 9514 89
all 9515
imp 9516 89
+ 9146 17
+ 9518 286
+ 9337 0
+ 9520 288
= 9519 9521
imp 9522 89
all 9523
imp 9524 89
imp 9525 89
all 9526
imp 9527 89
imp 9528 89
imp 9517 9529
imp 9530 89
imp 9510 9531
imp 9498 9532
+ 1404 9418
+ 9534 286
+ 1398 9414
+ 9536 288
= 9535 9537
imp 9538 89
all 9539
imp 9540 89
imp 9541 89
all 9542
imp 9543 89
+ 1418 9436
+ 9545 286
+ 1412 9431
+ 9547 288
= 9546 9548
imp 9549 89
all 9550
imp 9551 89
imp 9552 89
all 9553
imp 9554 89
imp 9555 89
imp 9544 9556
imp 9557 89
+ 9436 117
+ 9559 288
= 9500 9560
imp 9561 89
all 9562
imp 9563 89
imp 9564 89
all 9565
imp 9566 89
imp 9567 89
imp 9427 9568
imp 9569 89
= 9297 9192
imp 9571 89
all 9572
imp 9573 89
imp 9574 89
all 9575
imp 9576 89
+ 1418 17
+ 9578 286
+ 1412 117
+ 9580 288
= 9579 9581
imp 9582 89
all 9583
imp 9584 89
imp 9585 89
all 9586
imp 9587 89
imp 9588 89
imp 9577 9589
imp 9590 89
imp 9570 9591
imp 9558 9592
all 9593
+ 9163 9418
+ 9595 286
+ 9160 9414
+ 9597 288
= 9596 9598
imp 9599 89
all 9600
imp 9601 89
imp 9602 89
all 9603
imp 9604 89
+ 9168 9436
+ 9606 286
+ 9128 5148
+ 9608 5115
+ 628 9609
+ 9610 9431
+ 9611 288
= 9607 9612
imp 9613 89
all 9614
imp 9615 89
imp 9616 89
all 9617
imp 9618 89
imp 9619 89
imp 9605 9620
imp 9621 89
+ 9414 132
+ 9623 286
= 9624 9420
imp 9625 89
all 9626
imp 9627 89
imp 9628 89
all 9629
imp 9630 89
imp 9631 9568
imp 9632 89
+ 9163 132
+ 9634 286
+ 9160 0
+ 9636 288
= 9635 9637
imp 9638 89
all 9639
imp 9640 89
imp 9641 89
all 9642
imp 9643 89
+ 9168 17
+ 9645 286
+ 9610 117
+ 9647 288
= 9646 9648
imp 9649 89
all 9650
imp 9651 89
imp 9652 89
all 9653
imp 9654 89
imp 9655 89
imp 9644 9656
imp 9657 89
imp 9633 9658
imp 9622 9659
all 9660
all 9661
+ 9207 9418
+ 9663 286
+ 9204 9414
+ 9665 288
= 9664 9666
imp 9667 89
all 9668
imp 9669 89
imp 9670 89
all 9671
imp 9672 89
+ 1393 5190
+ 9674 1409
+ 750 9675
+ 9676 9436
+ 9677 286
+ 1393 5195
+ 9679 1415
+ 630 9680
+ 9681 9431
+ 9682 288
= 9678 9683
imp 9684 89
all 9685
imp 9686 89
imp 9687 89
all 9688
imp 9689 89
imp 9690 89
imp 9673 9691
imp 9692 89
+ 9418 318
+ 9694 288
= 9624 9695
imp 9696 89
all 9697
imp 9698 89
imp 9699 89
all 9700
imp 9701 89
imp 9702 9568
imp 9703 89
+ 9207 132
+ 9705 286
+ 9204 318
+ 9707 288
= 9706 9708
imp 9709 89
all 9710
imp 9711 89
imp 9712 89
all 9713
imp 9714 89
+ 9676 17
+ 9716 286
+ 9681 117
+ 9718 288
= 9717 9719
imp 9720 89
all 9721
imp 9722 89
imp 9723 89
all 9724
imp 9725 89
imp 9726 89
imp 9715 9727
imp 9728 89
imp 9704 9729
imp 9693 9730
all 9731
all 9732
all 9733
+ 9241 9418
+ 9735 286
+ 9239 5143
+ 735 9737
+ 9738 9414
+ 9739 288
= 9736 9740
imp 9741 89
all 9742
imp 9743 89
imp 9744 89
all 9745
imp 9746 89
+ 9158 5735
+ 9748 5148
+ 729 9749
+ 9750 590
+ 9751 286
+ 9158 5230
+ 9753 5143
+ 750 9754
+ 9755 9431
+ 9756 288
= 9752 9757
imp 9758 89
all 9759
imp 9760 89
imp 9761 89
all 9762
imp 9763 89
imp 9764 89
imp 9747 9765
imp 9766 89
= 9500 695
imp 9768 89
all 9769
imp 9770 89
imp 9771 89
all 9772
imp 9773 89
imp 9774 89
imp 9702 9775
imp 9776 89
+ 9241 132
+ 9778 286
+ 9738 318
+ 9780 288
= 9779 9781
imp 9782 89
all 9783
imp 9784 89
imp 9785 89
all 9786
imp 9787 89
+ 9750 17
+ 9789 286
+ 9755 117
+ 9791 288
= 9790 9792
imp 9793 89
all 9794
imp 9795 89
imp 9796 89
all 9797
imp 9798 89
imp 9799 89
imp 9788 9800
imp 9801 89
imp 9777 9802
imp 9767 9803
all 9804
all 9805
all 9806
all 9807
+ 5808 5229
+ 9809 5195
+ 746 9810
+ 9811 9418
+ 9812 286
+ 9809 5190
+ 749 9814
+ 9815 9414
+ 9816 288
= 9813 9817
imp 9818 89
all 9819
imp 9820 89
imp 9821 89
all 9822
imp 9823 89
+ 9202 5815
+ 9825 5195
+ 735 9826
+ 9827 590
+ 9828 286
+ 9202 5809
+ 9830 5190
+ 729 9831
+ 9832 634
+ 9833 288
= 9829 9834
imp 9835 89
all 9836
imp 9837 89
imp 9838 89
all 9839
imp 9840 89
imp 9841 89
imp 9824 9842
imp 9843 89
imp 9702 703
imp 9845 89
+ 9811 132
+ 9847 286
+ 9815 318
+ 9849 288
= 9848 9850
imp 9851 89
all 9852
imp 9853 89
imp 9854 89
all 9855
imp 9856 89
+ 9827 17
+ 9858 286
+ 9832 117
+ 9860 288
= 9859 9861
imp 9862 89
all 9863
imp 9864 89
imp 9865 89
all 9866
imp 9867 89
imp 9868 89
imp 9857 9869
imp 9870 89
imp 9846 9871
imp 9844 9872
all 9873
all 9874
all 9875
all 9876
all 9877
+ 5881 5808
+ 9879 5230
+ 734 9880
+ 9881 633
+ 9882 286
+ 9879 5735
+ 746 9884
+ 9885 9414
+ 9886 288
= 9883 9887
imp 9888 89
all 9889
imp 9890 89
imp 9891 89
all 9892
imp 9893 89
+ 9239 5888
+ 9895 5230
+ 749 9896
+ 9897 590
+ 9898 286
+ 9239 5882
+ 9900 5735
+ 735 9901
+ 9902 634
+ 9903 288
= 9899 9904
imp 9905 89
all 9906
imp 9907 89
imp 9908 89
all 9909
imp 9910 89
imp 9911 89
imp 9894 9912
imp 9913 89
= 9624 684
imp 9915 89
all 9916
imp 9917 89
imp 9918 89
all 9919
imp 9920 89
imp 9921 703
imp 9922 89
+ 9881 132
+ 9924 286
+ 9885 318
+ 9926 288
= 9925 9927
imp 9928 89
all 9929
imp 9930 89
imp 9931 89
all 9932
imp 9933 89
+ 9897 17
+ 9935 286
+ 9902 117
+ 9937 288
= 9936 9938
imp 9939 89
all 9940
imp 9941 89
imp 9942 89
all 9943
imp 9944 89
imp 9945 89
imp 9934 9946
imp 9947 89
imp 9923 9948
imp 9914 9949
all 9950
all 9951
all 9952
all 9953
all 9954
all 9955
+ 5962 5881
+ 9957 5809
+ 728 9958
+ 9959 633
+ 9960 286
+ 9957 5815
+ 734 9962
+ 9963 628
+ 9964 288
= 9961 9965
imp 9966 89
all 9967
imp 9968 89
imp 9969 89
all 9970
imp 9971 89
+ 9809 5969
+ 9973 5809
+ 746 9974
+ 9975 590
+ 9976 286
+ 9809 5963
+ 9978 5815
+ 749 9979
+ 9980 634
+ 9981 288
= 9977 9982
imp 9983 89
all 9984
imp 9985 89
imp 9986 89
all 9987
imp 9988 89
imp 9989 89
imp 9972 9990
imp 9991 89
+ 9959 132
+ 9993 286
+ 9963 318
+ 9995 288
= 9994 9996
imp 9997 89
all 9998
imp 9999 89
imp 10000 89
all 10001
imp 10002 89
+ 9975 17
+ 10004 286
+ 9980 117
+ 10006 288
= 10005 10007
imp 10008 89
all 10009
imp 10010 89
imp 10011 89
all 10012
imp 10013 89
imp 10014 89
imp 10003 10015
imp 10016 89
imp 705 10017
imp 9992 10018
all 10019
all 10020
all 10021
all 10022
all 10023
all 10024
all 10025
+ 6035 5962
+ 10027 5882
+ 731 10028
+ 10029 633
+ 10030 286
+ 10027 5888
+ 728 10032
+ 10033 628
+ 10034 288
= 10031 10035
imp 10036 89
all 10037
imp 10038 89
imp 10039 89
all 10040
imp 10041 89
+ 9879 6042
+ 10043 5882
+ 734 10044
+ 10045 590
+ 10046 286
= 10047 6059
imp 10048 89
all 10049
imp 10050 89
imp 10051 89
all 10052
imp 10053 89
imp 10054 89
imp 10042 10055
imp 10056 89
+ 10029 132
+ 10058 286
+ 10033 318
+ 10060 288
= 10059 10061
imp 10062 89
all 10063
imp 10064 89
imp 10065 89
all 10066
imp 10067 89
+ 10045 17
+ 10069 286
= 10070 6083
imp 10071 89
all 10072
imp 10073 89
imp 10074 89
all 10075
imp 10076 89
imp 10077 89
imp 10068 10078
imp 10079 89
imp 705 10080
imp 10057 10081
all 10082
all 10083
all 10084
all 10085
all 10086
all 10087
all 10088
all 10089
+ 6104 6035
+ 10091 5963
+ 3790 10092
+ 10093 633
+ 10094 286
+ 10091 5969
+ 731 10096
+ 10097 628
+ 10098 288
= 10095 10099
imp 10100 89
all 10101
imp 10102 89
imp 10103 89
all 10104
imp 10105 89
imp 10106 6131
imp 10107 89
+ 10093 132
+ 10109 286
+ 10097 318
+ 10111 288
= 10110 10112
imp 10113 89
all 10114
imp 10115 89
imp 10116 89
all 10117
imp 10118 89
imp 10119 6153
imp 10120 89
imp 705 10121
imp 10108 10122
all 10123
all 10124
all 10125
all 10126
all 10127
all 10128
all 10129
all 10130
all 10131
+ 6167 6104
+ 10133 6036
+ 3856 10134
+ 10135 633
+ 10136 286
= 10137 6173
imp 10138 89
all 10139
imp 10140 89
imp 10141 89
all 10142
imp 10143 89
imp 10144 6131
imp 10145 89
+ 10135 132
+ 10147 286
= 10148 6185
imp 10149 89
all 10150
imp 10151 89
imp 10152 89
all 10153
imp 10154 89
imp 10155 6153
imp 10156 89
imp 705 10157
imp 10146 10158
all 10159
all 10160
all 10161
all 10162
all 10163
all 10164
all 10165
all 10166
all 10167
all 10168
spec 6239 9264 6240
spec 10169 9262 10170
spec 10132 9228 10171
spec 10090 9189 10172
spec 10026 9414 10173
spec 9956 9418 10174
spec 9878 9431 10175
spec 9808 9436 10176
spec 9734 0 10177
spec 9662 0 10178
spec 9594 0 10179
spec 9533 0 10180
+ 9074 9417
+ 10182 286
+ 9078 9413
+ 10184 288
= 10183 10185
imp 10186 89
all 10187
imp 10188 89
imp 10189 89
all 10190
imp 10191 89
+ 9090 9435
+ 10193 286
+ 9095 9430
+ 10195 288
= 10194 10196
imp 10197 89
all 10198
imp 10199 89
imp 10200 89
all 10201
imp 10202 89
imp 10203 89
imp 10192 10204
imp 10205 89
+ 9129 9417
+ 10207 286
+ 9132 9413
+ 10209 288
= 10208 10210
imp 10211 89
all 10212
imp 10213 89
imp 10214 89
all 10215
imp 10216 89
+ 9145 17
+ 10218 286
+ 9336 9430
+ 10220 288
= 10219 10221
imp 10222 89
all 10223
imp 10224 89
imp 10225 89
all 10226
imp 10227 89
imp 10228 89
imp 10217 10229
imp 10230 89
+ 9146 3327
+ 10232 286
= 10233 9488
imp 10234 89
all 10235
imp 10236 89
imp 10237 89
all 10238
imp 10239 89
imp 10240 89
imp 9484 10241
imp 10242 89
imp 10231 10243
imp 3303 10244
+ 1403 9417
+ 10246 286
+ 1397 9413
+ 10248 288
= 10247 10249
imp 10250 89
all 10251
imp 10252 89
imp 10253 89
all 10254
imp 10255 89
+ 1417 17
+ 10257 286
+ 1411 117
+ 10259 288
= 10258 10260
imp 10261 89
all 10262
imp 10263 89
imp 10264 89
all 10265
imp 10266 89
imp 10267 89
imp 10256 10268
imp 10269 89
+ 1418 3327
+ 10271 286
+ 1412 3369
+ 10273 288
= 10272 10274
imp 10275 89
all 10276
imp 10277 89
imp 10278 89
all 10279
imp 10280 89
imp 10281 89
imp 9544 10282
imp 10283 89
imp 10270 10284
imp 3355 10285
all 10286
+ 9162 132
+ 10288 286
+ 9159 9413
+ 10290 288
= 10289 10291
imp 10292 89
all 10293
imp 10294 89
imp 10295 89
all 10296
imp 10297 89
+ 9167 17
+ 10299 286
+ 9609 117
+ 10301 288
= 10300 10302
imp 10303 89
all 10304
imp 10305 89
imp 10306 89
all 10307
imp 10308 89
imp 10309 89
imp 10298 10310
imp 10311 89
+ 9163 3419
+ 10313 286
= 10314 9598
imp 10315 89
all 10316
imp 10317 89
imp 10318 89
all 10319
imp 10320 89
+ 9168 3327
+ 10322 286
+ 9610 3369
+ 10324 288
= 10323 10325
imp 10326 89
all 10327
imp 10328 89
imp 10329 89
all 10330
imp 10331 89
imp 10332 89
imp 10321 10333
imp 10334 89
imp 10312 10335
imp 3398 10336
all 10337
all 10338
+ 9206 132
+ 10340 286
+ 9203 318
+ 10342 288
= 10341 10343
imp 10344 89
all 10345
imp 10346 89
imp 10347 89
all 10348
imp 10349 89
+ 9675 17
+ 10351 286
+ 9680 117
+ 10353 288
= 10352 10354
imp 10355 89
all 10356
imp 10357 89
imp 10358 89
all 10359
imp 10360 89
imp 10361 89
imp 10350 10362
imp 10363 89
+ 9207 3419
+ 10365 286
+ 9204 3463
+ 10367 288
= 10366 10368
imp 10369 89
all 10370
imp 10371 89
imp 10372 89
all 10373
imp 10374 89
+ 9676 3327
+ 10376 286
+ 9681 3369
+ 10378 288
= 10377 10379
imp 10380 89
all 10381
imp 10382 89
imp 10383 89
all 10384
imp 10385 89
imp 10386 89
imp 10375 10387
imp 10388 89
imp 10364 10389
imp 3460 10390
all 10391
all 10392
all 10393
+ 9240 132
+ 10395 286
+ 9737 318
+ 10397 288
= 10396 10398
imp 10399 89
all 10400
imp 10401 89
imp 10402 89
all 10403
imp 10404 89
+ 9749 17
+ 10406 286
= 10407 695
imp 10408 89
all 10409
imp 10410 89
imp 10411 89
all 10412
imp 10413 89
imp 10414 89
imp 10405 10415
imp 10416 89
+ 9241 3419
+ 10418 286
+ 9738 3463
+ 10420 288
= 10419 10421
imp 10422 89
all 10423
imp 10424 89
imp 10425 89
all 10426
imp 10427 89
+ 9750 3327
+ 10429 286
= 10430 3542
imp 10431 89
all 10432
imp 10433 89
imp 10434 89
all 10435
imp 10436 89
imp 10437 89
imp 10428 10438
imp 10439 89
imp 10417 10440
imp 3505 10441
all 10442
all 10443
all 10444
all 10445
+ 9810 132
+ 10447 286
+ 9814 318
+ 10449 288
= 10448 10450
imp 10451 89
all 10452
imp 10453 89
imp 10454 89
all 10455
imp 10456 89
imp 10457 703
imp 10458 89
+ 9811 3419
+ 10460 286
+ 9815 3463
+ 10462 288
= 10461 10463
imp 10464 89
all 10465
imp 10466 89
imp 10467 89
all 10468
imp 10469 89
imp 10470 3610
imp 10471 89
imp 10459 10472
imp 3572 10473
all 10474
all 10475
all 10476
all 10477
all 10478
+ 9880 132
+ 10480 286
= 10481 684
imp 10482 89
all 10483
imp 10484 89
imp 10485 89
all 10486
imp 10487 89
imp 10488 703
imp 10489 89
+ 9881 3419
+ 10491 286
= 10492 3648
imp 10493 89
all 10494
imp 10495 89
imp 10496 89
all 10497
imp 10498 89
imp 10499 3669
imp 10500 89
imp 10490 10501
imp 3633 10502
all 10503
all 10504
all 10505
all 10506
all 10507
all 10508
spec 3727 9263 4206
spec 10509 9261 10510
spec 10479 9227 10511
spec 10446 9188 10512
spec 10394 9413 10513
spec 10339 9417 10514
spec 10287 9430 10515
spec 10245 9435 10516
mp 3279 10517 4353
= 3239 1304
imp 10519 89
all 10520
imp 10521 89
imp 10522 89
all 10523
imp 10524 89
imp 10525 3256
imp 10526 89
+ 2830 286
+ 2830 288
= 10528 10529
imp 10530 89
all 10531
imp 10532 89
imp 10533 89
all 10534
imp 10535 89
+ 1583 286
+ 6600 288
= 10537 10538
imp 10539 89
all 10540
imp 10541 89
imp 10542 89
all 10543
imp 10544 89
imp 10545 89
imp 10536 10546
imp 10547 89
+ 3238 288
= 3304 10549
imp 10550 89
all 10551
imp 10552 89
imp 10553 89
all 10554
imp 10555 89
imp 10556 3324
imp 10557 89
+ 5412 892
+ 9412 10559
+ 9129 10560
+ 10561 286
+ 5403 885
+ 9412 10563
+ 9132 10564
+ 10565 288
= 10562 10566
imp 10567 89
all 10568
imp 10569 89
imp 10570 89
all 10571
imp 10572 89
+ 5403 892
+ 10574 5414
+ 10575 10559
+ 9145 10576
+ 10577 286
+ 10574 5407
+ 10579 10563
+ 9336 10580
+ 10581 288
= 10578 10582
imp 10583 89
all 10584
imp 10585 89
imp 10586 89
all 10587
imp 10588 89
imp 10589 89
imp 10573 10590
imp 10591 89
imp 10558 10592
imp 10548 10593
= 3269 1516
imp 10595 89
all 10596
imp 10597 89
imp 10598 89
all 10599
imp 10600 89
imp 10601 3364
imp 10602 89
+ 9412 893
+ 1403 10604
+ 10605 286
+ 9412 886
+ 1397 10607
+ 10608 288
= 10606 10609
imp 10610 89
all 10611
imp 10612 89
imp 10613 89
all 10614
imp 10615 89
+ 1314 5414
+ 10617 893
+ 1417 10618
+ 10619 286
+ 1314 5407
+ 10621 886
+ 1411 10622
+ 10623 288
= 10620 10624
imp 10625 89
all 10626
imp 10627 89
imp 10628 89
all 10629
imp 10630 89
imp 10631 89
imp 10616 10632
imp 10633 89
imp 10603 10634
imp 10548 10635
all 10636
+ 3268 288
= 3399 10638
imp 10639 89
all 10640
imp 10641 89
imp 10642 89
all 10643
imp 10644 89
imp 10645 3416
imp 10646 89
+ 5406 1395
+ 10648 893
+ 9162 10649
+ 10650 286
+ 10648 886
+ 9159 10652
+ 10653 288
= 10651 10654
imp 10655 89
all 10656
imp 10657 89
imp 10658 89
all 10659
imp 10660 89
+ 5406 1401
+ 1314 10662
+ 10663 893
+ 9167 10664
+ 10665 286
+ 5404 1395
+ 1314 10667
+ 10668 886
+ 9609 10669
+ 10670 288
= 10666 10671
imp 10672 89
all 10673
imp 10674 89
imp 10675 89
all 10676
imp 10677 89
imp 10678 89
imp 10661 10679
imp 10680 89
imp 10647 10681
imp 10548 10682
all 10683
all 10684
+ 9206 9078
+ 10686 286
+ 9203 9074
+ 10688 288
= 10687 10689
imp 10690 89
all 10691
imp 10692 89
imp 10693 89
all 10694
imp 10695 89
+ 9675 9095
+ 10697 286
+ 9680 9090
+ 10699 288
= 10698 10700
imp 10701 89
all 10702
imp 10703 89
imp 10704 89
all 10705
imp 10706 89
imp 10707 89
imp 10696 10708
imp 10709 89
imp 705 10710
imp 10548 10711
all 10712
all 10713
all 10714
+ 9239 6764
+ 10716 9078
+ 10717 286
+ 9239 6760
+ 10719 9074
+ 10720 288
= 10718 10721
imp 10722 89
all 10723
imp 10724 89
imp 10725 89
all 10726
imp 10727 89
+ 5147 1392
+ 10729 5735
+ 10730 6764
+ 10731 9095
+ 10732 286
+ 10729 5230
+ 10734 6760
+ 10735 9090
+ 10736 288
= 10733 10737
imp 10738 89
all 10739
imp 10740 89
imp 10741 89
all 10742
imp 10743 89
imp 10744 89
imp 10728 10745
imp 10746 89
imp 3527 10747
imp 10548 10748
all 10749
all 10750
all 10751
all 10752
+ 9809 1409
+ 10754 9078
+ 10755 286
+ 9809 1415
+ 10757 9074
+ 10758 288
= 10756 10759
imp 10760 89
all 10761
imp 10762 89
imp 10763 89
all 10764
imp 10765 89
+ 1393 5815
+ 10767 1409
+ 10768 9095
+ 10769 286
+ 1393 5809
+ 10771 1415
+ 10772 9090
+ 10773 288
= 10770 10774
imp 10775 89
all 10776
imp 10777 89
imp 10778 89
all 10779
imp 10780 89
imp 10781 89
imp 10766 10782
imp 10783 89
imp 3585 10784
imp 10548 10785
all 10786
all 10787
all 10788
all 10789
all 10790
+ 5881 5147
+ 10792 1409
+ 10793 9078
+ 10794 286
+ 10792 1415
+ 10796 9074
+ 10797 288
= 10795 10798
imp 10799 89
all 10800
imp 10801 89
imp 10802 89
all 10803
imp 10804 89
+ 1393 6841
+ 10806 1409
+ 10807 9095
+ 10808 286
+ 1393 6837
+ 10810 1415
+ 10811 9090
+ 10812 288
= 10809 10813
imp 10814 89
all 10815
imp 10816 89
imp 10817 89
all 10818
imp 10819 89
imp 10820 89
imp 10805 10821
imp 10822 89
imp 3643 10823
imp 10548 10824
all 10825
all 10826
all 10827
all 10828
all 10829
all 10830
all 10715
all 10832
all 10833
all 10834
+ 51 630
+ 10836 286
= 10837 10538
imp 10838 89
all 10839
imp 10840 89
imp 10841 89
all 10842
imp 10843 89
imp 10844 89
imp 10536 10845
imp 10846 89
+ 891 1199
+ 1407 10848
+ 9206 10849
+ 10850 286
+ 1214 885
+ 1407 10852
+ 9203 10853
+ 10854 288
= 10851 10855
imp 10856 89
all 10857
imp 10858 89
imp 10859 89
all 10860
imp 10861 89
+ 1238 1401
+ 1314 10863
+ 10864 10848
+ 9675 10865
+ 10866 286
+ 1394 1257
+ 1314 10868
+ 10869 10852
+ 9680 10870
+ 10871 288
= 10867 10872
imp 10873 89
all 10874
imp 10875 89
imp 10876 89
all 10877
imp 10878 89
imp 10879 89
imp 10862 10880
imp 10881 89
imp 705 10882
imp 10847 10883
all 10884
all 10885
all 10886
all 10887
all 10888
all 10889
all 10890
all 10891
+ 0 750
+ 10893 288
= 10837 10894
imp 10895 89
all 10896
imp 10897 89
imp 10898 89
all 10899
imp 10900 89
imp 10901 89
imp 10536 10902
imp 10903 89
+ 1407 1200
+ 9206 10905
+ 10906 286
+ 1407 1216
+ 9203 10908
+ 10909 288
= 10907 10910
imp 10911 89
all 10912
imp 10913 89
imp 10914 89
all 10915
imp 10916 89
+ 1314 1240
+ 10918 1200
+ 9675 10919
+ 10920 286
+ 1314 1258
+ 10922 1216
+ 9680 10923
+ 10924 288
= 10921 10925
imp 10926 89
all 10927
imp 10928 89
imp 10929 89
all 10930
imp 10931 89
imp 10932 89
imp 10917 10933
imp 10934 89
imp 705 10935
imp 10904 10936
all 10937
all 10938
all 10939
all 10940
all 10941
all 10942
all 10943
all 10944
all 10945
= 6994 10529
imp 10947 89
all 10948
imp 10949 89
imp 10950 89
all 10951
imp 10952 89
imp 10953 10902
imp 10954 89
+ 9206 7005
+ 10956 286
+ 9203 7009
+ 10958 288
= 10957 10959
imp 10960 89
all 10961
imp 10962 89
imp 10963 89
all 10964
imp 10965 89
+ 9675 7021
+ 10967 286
+ 9680 7026
+ 10969 288
= 10968 10970
imp 10971 89
all 10972
imp 10973 89
imp 10974 89
all 10975
imp 10976 89
imp 10977 89
imp 10966 10978
imp 10979 89
imp 705 10980
imp 10955 10981
all 10982
all 10983
all 10984
all 10985
all 10986
all 10987
all 10988
all 10989
all 10990
all 10991
+ 0 735
+ 10993 288
= 6994 10994
imp 10995 89
all 10996
imp 10997 89
imp 10998 89
all 10999
imp 11000 89
imp 11001 10902
imp 11002 89
+ 9206 1201
+ 11004 286
+ 9203 1217
+ 11006 288
= 11005 11007
imp 11008 89
all 11009
imp 11010 89
imp 11011 89
all 11012
imp 11013 89
+ 9675 1242
+ 11015 286
+ 9680 1260
+ 11017 288
= 11016 11018
imp 11019 89
all 11020
imp 11021 89
imp 11022 89
all 11023
imp 11024 89
imp 11025 89
imp 11014 11026
imp 11027 89
imp 705 11028
imp 11003 11029
all 11030
all 11031
all 11032
all 11033
all 11034
all 11035
all 11036
all 11037
all 11038
all 11039
all 11040
= 10837 4005
imp 11042 89
all 11043
imp 11044 89
imp 11045 89
all 11046
imp 11047 89
imp 11048 89
imp 11001 11049
imp 11050 89
+ 1191 1408
+ 9202 11052
+ 11053 1201
+ 11054 286
+ 1414 1208
+ 9202 11056
+ 11057 1217
+ 11058 288
= 11055 11059
imp 11060 89
all 11061
imp 11062 89
imp 11063 89
all 11064
imp 11065 89
+ 5189 1231
+ 1393 11067
+ 11068 11052
+ 11069 1242
+ 11070 286
+ 1248 5142
+ 1393 11072
+ 11073 11056
+ 11074 1260
+ 11075 288
= 11071 11076
imp 11077 89
all 11078
imp 11079 89
imp 11080 89
all 11081
imp 11082 89
imp 11083 89
imp 11066 11084
imp 11085 89
imp 705 11086
imp 11051 11087
all 11088
all 11089
all 11090
all 11091
all 11092
all 11093
all 11094
all 11095
all 11096
all 11097
all 11098
all 11099
imp 11001 4077
imp 11101 89
+ 9202 1193
+ 11103 1201
+ 11104 286
+ 9202 1209
+ 11106 1217
+ 11107 288
= 11105 11108
imp 11109 89
all 11110
imp 11111 89
imp 11112 89
all 11113
imp 11114 89
+ 1393 1232
+ 11116 1193
+ 11117 1242
+ 11118 286
+ 1393 1250
+ 11120 1209
+ 11121 1260
+ 11122 288
= 11119 11123
imp 11124 89
all 11125
imp 11126 89
imp 11127 89
all 11128
imp 11129 89
imp 11130 89
imp 11115 11131
imp 11132 89
imp 705 11133
imp 11102 11134
all 11135
all 11136
all 11137
all 11138
all 11139
all 11140
all 11141
all 11142
all 11143
all 11144
all 11145
all 11146
all 11147
spec 7266 0 7306
spec 11148 51 11149
spec 11100 0 11150
spec 11041 0 11151
spec 10992 0 11152
spec 10946 51 11153
spec 10892 0 11154
spec 10835 117 11155
spec 10831 17 11156
spec 10791 5 11157
spec 10753 1 11158
spec 10715 0 11159
spec 10685 0 11160
spec 10637 273 11161
spec 10594 0 11162
spec 7329 0 7341
mp 10536 1480 11164
+ 4700 286
= 11166 403
imp 11167 89
all 11168
imp 11169 89
imp 11170 89
all 11171
imp 11172 89
spec 7339 51 7340
spec 11173 0 11174
mp 10545 11165 11175
intro 11176
mp 10548 11163 11177
imp 10525 1311
imp 1311 10525
imp 11180 89
imp 11179 11181
spec 4379 0 4401
mp 11180 1480 1480
intro 11184
intro 11185
mp 11182 11183 11186
intro 11187
dne 11188
mp 1311 11189 1480
mp 10525 1480 11190
mp 3255 11191 4444
intro 11192
mp 10527 11178 11193
mp 10206 10518 11194
mp 9473 10181 11195
+ 9415 1733
= 11197 9420
imp 11198 89
all 11199
imp 11200 89
spec 9425 0 1480
+ 9419 1733
= 11197 11203
spec 11199 0 1480
= 11197 1
= 1 11203
= 11203 1
= 11203 1917
= 9419 1
= 9419 4461
= 9418 1
= 9418 2
= 9417 1
= 9417 7547
= 9412 1
= 9412 7419
refl 9412
law 11218
subst 11217 5406 0 7402 11219
subst 11216 7461 2830 7465 11220
subst 11216 2830 0 2921 11221
refl 9417
law 11223
subst 11215 9412 0 11222 11224
subst 11214 7542 7385 7546 11225
subst 11214 7385 1578 7386 11226
refl 9418
law 11228
subst 11213 9417 1578 11227 11229
subst 11212 7385 1578 7386 11230
refl 9419
law 11232
subst 11211 9418 1578 11231 11233
subst 11210 1862 1578 1866 11234
refl 11203
law 11236
subst 11209 9419 1578 11235 11237
subst 11208 7376 1862 7380 11238
subst 11208 1862 1578 1866 11239
subst 11207 11203 1578 11240 11237
= 11197 1917
= 9415 1
= 9415 4461
= 9414 1
+ 1578 9413
= 11246 1754
= 9413 1
= 9413 7587
refl 9413
law 11250
subst 11249 9412 0 11222 11251
subst 11248 7582 2830 7586 11252
subst 11248 2830 0 2921 11253
refl 11246
law 11255
subst 11247 9413 0 11254 11256
+ 1 9413
= 9414 11258
refl 9414
law 11260
subst 11259 273 1578 1596 11261
subst 11245 11246 1862 11257 11262
subst 11245 1862 1578 1866 11263
refl 9415
law 11265
subst 11244 9414 1578 11264 11266
subst 11243 1862 1578 1866 11267
refl 11197
law 11269
subst 11242 9415 1578 11268 11270
subst 11206 7376 1862 7380 11271
subst 11206 1862 1578 1866 11272
subst 11206 1578 11203 11241 11273
mp 11204 11205 11274
intro 11275
mp 11201 11202 11276
intro 11277
mp 9427 1480 11278
+ 9432 1733
= 11280 9438
imp 11281 89
all 11282
imp 11283 89
spec 9443 0 1480
+ 9437 1733
= 11280 11286
spec 11282 0 1480
= 11280 1
= 1 11286
= 11286 1
= 11286 1917
= 9437 1
= 9437 4461
= 9436 1
= 9436 2
= 9435 1
= 9435 7547
= 9434 1
+ 0 5414
= 11300 2
refl 11300
law 11302
subst 11301 5414 0 7407 11303
= 9434 7411
= 9428 1
= 9428 7419
refl 9428
law 11308
subst 11307 5403 0 7486 11309
subst 11306 7461 2830 7465 11310
subst 11306 2830 0 2921 11311
refl 9434
law 11313
subst 11305 9428 0 11312 11314
subst 11299 11300 2830 11304 11315
subst 11299 2830 0 2921 11316
refl 9435
law 11318
subst 11298 9434 0 11317 11319
subst 11297 7542 7385 7546 11320
subst 11297 7385 1578 7386 11321
refl 9436
law 11323
subst 11296 9435 1578 11322 11324
subst 11295 7385 1578 7386 11325
refl 9437
law 11327
subst 11294 9436 1578 11326 11328
subst 11293 1862 1578 1866 11329
refl 11286
law 11331
subst 11292 9437 1578 11330 11332
subst 11291 7376 1862 7380 11333
subst 11291 1862 1578 1866 11334
subst 11290 11286 1578 11335 11332
= 11280 1917
= 9432 1
= 9432 4461
= 9431 1
+ 1578 9430
= 11341 1754
= 9430 1
= 9430 7587
= 9429 1
= 9429 7475
refl 9429
law 11347
subst 11346 9428 0 11312 11348
subst 11345 7458 2830 7474 11349
subst 11345 2830 0 2921 11350
refl 9430
law 11352
subst 11344 9429 0 11351 11353
subst 11343 7582 2830 7586 11354
subst 11343 2830 0 2921 11355
refl 11341
law 11357
subst 11342 9430 0 11356 11358
+ 1 9430
= 9431 11360
refl 9431
law 11362
subst 11361 273 1578 1596 11363
subst 11340 11341 1862 11359 11364
subst 11340 1862 1578 1866 11365
refl 9432
law 11367
subst 11339 9431 1578 11366 11368
subst 11338 1862 1578 1866 11369
refl 11280
law 11371
subst 11337 9432 1578 11370 11372
subst 11289 7376 1862 7380 11373
subst 11289 1862 1578 1866 11374
subst 11289 1578 11286 11336 11375
mp 11287 11288 11376
intro 11377
mp 11284 11285 11378
intro 11379
mp 9445 11279 11380
intro 11381
mp 9448 11196 11382
mp 9108 9411 11383
mp 1435 1480 11384
intro 11385
dne 11386
intro 11387
intro 11388
intro 11389
mp 420 11390 4488
mp 1469 1480 11391
intro 11392
+ 8841 4686
+ 2186 11394
+ 2188 11394
= 11396 1
+ 2208 11394
+ 2223 11394
= 11399 2677
= 11394 1
+ 1578 4686
= 11402 1754
refl 11402
law 11404
subst 11403 4686 1745 4794 11405
= 11394 4798
refl 11394
law 11408
subst 11407 8841 1578 8920 11409
subst 11401 11402 8787 11406 11410
subst 11401 8787 1747 8788 11411
refl 11398
law 11413
subst 11400 11394 1747 11412 11414
+ 1 11394
= 11396 11416
refl 11395
law 11418
subst 11417 2186 2208 2756 11419
subst 11397 11398 8850 11415 11420
subst 11397 8850 2213 8885 11421
subst 11397 2213 8844 8899 11422
+ 1354 11394
+ 11424 288
= 287 11425
imp 11426 89
all 11427
imp 11428 89
imp 11429 89
all 11430
imp 11431 89
+ 659 8841
+ 11433 288
= 2946 11434
imp 11435 89
all 11436
imp 11437 89
imp 11438 89
all 11439
imp 11440 89
imp 11441 8100
imp 11442 89
+ 655 8841
+ 11444 288
= 2971 11445
imp 11446 89
all 11447
imp 11448 89
imp 11449 89
all 11450
imp 11451 89
= 2982 8115
imp 11453 89
all 11454
imp 11455 89
imp 11456 89
all 11457
imp 11458 89
imp 11459 89
imp 11452 11460
imp 11461 89
= 2997 11425
imp 11463 89
all 11464
imp 11465 89
imp 11466 89
all 11467
imp 11468 89
imp 11462 11469
+ 1367 8841
+ 11471 288
= 3007 11472
imp 11473 89
all 11474
imp 11475 89
imp 11476 89
all 11477
imp 11478 89
imp 11479 3028
imp 11480 89
+ 8841 117
+ 2120 11482
+ 11483 288
= 3032 11484
imp 11485 89
all 11486
imp 11487 89
imp 11488 89
all 11489
imp 11490 89
imp 11481 11491
all 11492
+ 1369 8841
+ 11494 288
= 3046 11495
imp 11496 89
all 11497
imp 11498 89
imp 11499 89
all 11500
imp 11501 89
imp 11502 3067
imp 11503 89
+ 2142 11482
+ 11505 288
= 3071 11506
imp 11507 89
all 11508
imp 11509 89
imp 11510 89
all 11511
imp 11512 89
imp 11504 11513
all 11514
all 11515
spec 3125 8841 3233
spec 11516 2830 11517
spec 11493 4686 11518
spec 11470 2830 11519
imp 10525 4849
imp 11521 89
imp 10556 4860
imp 11523 89
imp 11452 8638
imp 11525 89
imp 11524 11526
imp 3303 11527
imp 11479 3379
imp 11529 89
imp 10603 11530
imp 3355 11531
all 11532
= 3421 11495
imp 11534 89
all 11535
imp 11536 89
imp 11537 89
all 11538
imp 11539 89
imp 11540 3440
imp 11541 89
imp 10647 11542
imp 3398 11543
all 11544
all 11545
spec 3491 0 4210
spec 11546 0 11547
spec 11533 51 11548
spec 11528 0 11549
mp 3279 11550 4353
mp 4848 11191 4970
intro 11552
mp 11522 11551 11553
mp 11443 11520 11554
subst 11432 2832 2188 2944 11555
subst 2199 11395 8844 11423 11556
mp 8827 8840 11557
mp 1365 11558 1480
mp 8738 8818 11559
mp 1619 1641 11560
mp 1611 11561 4469
mp 1606 11562 4481
subst 281 273 0 11563 1598
mp 1568 1602 11564
intro 11565
dne 11566
mp 1469 1480 11567
intro 11568
mp 411 11393 11569
intro 11570
dne 11571
intro 11572
mp 421 11573 5052
mp 1469 1480 11574
intro 11575
+ 0 286
= 11577 289
imp 11578 89
all 11579
imp 11580 89
imp 11581 89
all 11582
imp 11583 89
+ 611 0
+ 11585 288
= 4492 11586
imp 11587 89
all 11588
imp 11589 89
imp 11590 89
all 11591
imp 11592 89
= 11577 576
imp 11594 89
all 11595
imp 11596 89
imp 11597 89
all 11598
imp 11599 89
imp 11600 4625
imp 11593 11601
spec 4649 0 4676
spec 11602 0 11603
+ 25 2830
+ 25 0
= 4815 1
+ 140 0
= 1 11608
= 11608 1
+ 42 0
add0 42
law 11612
= 11608 4461
refl 11606
law 11615
subst 11614 25 42 4778 11616
subst 11610 11611 42 11613 11617
subst 11609 11606 42 11618 11616
+ 42 2830
= 4828 4764
refl 11620
law 11622
subst 11621 2830 0 2921 11623
= 4815 2927
refl 11605
law 11626
subst 11625 25 42 4778 11627
subst 11607 11620 11611 11624 11628
subst 11607 11611 42 11613 11629
subst 11607 42 11606 11619 11630
+ 611 2830
+ 11632 288
= 287 11633
imp 11634 89
all 11635
imp 11636 89
imp 11637 89
all 11638
imp 11639 89
imp 10525 6597
imp 11641 89
imp 10556 6621
imp 11643 89
= 4864 11633
imp 11645 89
all 11646
imp 11647 89
imp 11648 89
all 11649
imp 11650 89
imp 11644 11651
+ 0 117
+ 2714 11653
+ 11654 288
= 4874 11655
imp 11656 89
all 11657
imp 11658 89
imp 11659 89
all 11660
imp 11661 89
imp 10603 11662
all 11663
+ 2716 11653
+ 11665 288
= 4887 11666
imp 11667 89
all 11668
imp 11669 89
imp 11670 89
all 11671
imp 11672 89
imp 10647 11673
all 11674
all 11675
spec 722 0 4954
spec 11676 0 11677
spec 11664 0 11678
spec 11652 0 11679
mp 6596 11191 7358
intro 11681
mp 11642 11680 11682
subst 11640 4815 140 4841 11683
subst 4685 11605 11606 11631 11684
mp 883 11604 11685
+ 0 1733
= 11687 289
imp 11688 89
all 11689
imp 11690 89
spec 11582 0 1480
= 11687 11687
spec 11689 0 1480
refl 11687
law 11695
mp 11693 11694 11696
intro 11697
mp 11691 11692 11698
intro 11699
mp 11584 11686 11700
mp 883 4583 11701
mp 920 1480 11702
intro 11703
dne 11704
mp 1469 1480 11705
intro 11706
mp 401 11576 11707
intro 11708
dne 11709
intro 11710
mp 422 11711 7661
mp 1469 1480 11712
intro 11713
mp 1546 9073 11714
intro 11715
dne 11716
intro 11717
= 4367 393
imp 11719 89
all 11720
imp 11721 89
imp 11722 89
all 11723
imp 11724 89
imp 11725 89
= 4367 403
imp 11727 89
all 11728
imp 11729 89
imp 11730 89
all 11731
imp 11732 89
imp 11733 89
= 4367 413
imp 11735 89
all 11736
imp 11737 89
imp 11738 89
all 11739
imp 11740 89
imp 11734 11741
imp 11726 11742
spec 423 117 1480
spec 11743 17 11744
mp 1567 11718 11745
intro 11746
mp 1534 1480 1480
mp 1543 11747 11748
mp 1469 1480 11749
intro 11750
= 0 51
= 221 51
imp 11753 89
all 11754
imp 11755 89
spec 1575 51 1576
= 1583 51
spec 11754 0 1480
mp 11758 11759 1587
intro 11760
mp 11756 11757 11761
+ 273 1
= 11763 274
imp 11764 89
all 11765
imp 11766 89
+ 51 286
= 11768 289
imp 11769 89
all 11770
imp 11771 89
imp 11772 89
all 11773
imp 11774 89
= 11768 576
imp 11776 89
all 11777
imp 11778 89
imp 11779 89
all 11780
imp 11781 89
= 51 1
imp 278 11783
imp 11767 11784
imp 11782 11785
spec 1638 51 1639
spec 11786 0 11787
+ 1645 286
= 11789 289
imp 11790 89
all 11791
imp 11792 89
imp 11793 89
all 11794
imp 11795 89
+ 1645 288
= 11768 11797
imp 11798 89
all 11799
imp 11800 89
imp 11801 89
all 11802
imp 11803 89
= 11789 576
imp 11805 89
all 11806
imp 11807 89
imp 11808 89
all 11809
imp 11810 89
imp 11811 11782
imp 11804 11812
= 11768 1672
imp 11814 89
all 11815
imp 11816 89
imp 11817 89
all 11818
imp 11819 89
imp 583 11782
imp 11820 11821
all 11822
spec 1701 51 1702
spec 11823 1645 11824
spec 11813 0 11825
= 11789 298
imp 11827 89
all 11828
imp 11829 89
imp 11830 89
all 11831
imp 11832 89
= 287 11797
imp 11834 89
all 11835
imp 11836 89
imp 11837 89
all 11838
imp 11839 89
imp 11811 11840
spec 1729 1645 1730
spec 11841 51 11842
+ 1645 1733
= 11844 298
imp 11845 89
all 11846
imp 11847 89
spec 11831 0 1480
+ 51 1740
= 11844 11850
spec 11846 273 1480
= 11844 1
= 1 11850
= 11850 221
refl 11850
law 11856
subst 11855 1740 1748 1886 11857
subst 11854 11850 1749 11858 11857
+ 1749 1733
= 11860 1979
refl 11860
law 11862
subst 11861 1733 0 1913 11863
= 11844 1917
refl 11844
law 11866
subst 11865 1645 1749 2093 11867
subst 11853 11860 1987 11864 11868
subst 11853 1987 1749 1991 11869
subst 11853 1749 11850 11859 11870
mp 11851 11852 11871
intro 11872
mp 11848 11849 11873
intro 11874
mp 11833 11843 11875
mp 11804 11826 11876
+ 1356 1645
+ 11878 288
= 1355 11879
imp 11880 89
all 11881
imp 11882 89
imp 11883 89
all 11884
imp 11885 89
+ 1354 1645
+ 11887 288
= 2121 11888
imp 11889 89
all 11890
imp 11891 89
imp 11892 89
all 11893
imp 11894 89
imp 2139 11811
imp 11895 11896
spec 2164 1645 2190
spec 11897 0 11898
+ 2200 4471
+ 2186 11900
+ 2186 1645
+ 2188 11900
= 11903 1
+ 2188 1645
= 1 11905
= 11905 1
+ 2208 1749
+ 2223 1749
= 11909 1
+ 2207 1749
+ 1 11911
+ 2222 1749
+ 5 11913
= 11914 8
= 11913 1
+ 2206 1749
+ 17 11917
+ 2221 1749
+ 117 11919
= 11920 118
= 11919 1
+ 132 2555
+ 318 2557
= 11924 863
refl 11923
law 11926
subst 11925 2555 2449 2639 11927
spec 2650 1749 2656
subst 11922 11923 2462 11928 11929
subst 11922 2462 2338 2543 11930
refl 11918
law 11932
subst 11921 11917 2338 11931 11933
spec 2665 1749 2670
subst 11916 11918 2351 11934 11935
subst 11916 2351 2232 2431 11936
refl 11912
law 11938
subst 11915 11911 2232 11937 11939
spec 2679 1749 2681
subst 11910 11912 2245 11940 11941
subst 11910 2245 2215 2320 11942
+ 2208 1645
+ 2223 1645
= 11945 2677
refl 11944
law 11947
subst 11946 1645 1749 2093 11948
+ 1 1645
= 11905 11950
refl 11902
law 11952
subst 11951 2186 2208 2756 11953
subst 11907 11944 11908 11949 11954
subst 11907 11908 2215 11943 11955
subst 11906 11902 2215 11956 11953
+ 2208 11900
+ 2223 11900
= 11959 2677
= 11900 1
+ 1746 1745
= 11962 1
+ 1745 1745
+ 51 11964
= 11965 221
= 11964 1
+ 51 8787
= 11968 221
refl 11968
law 11970
subst 11969 8787 1747 8788 11971
spec 1945 1745 1946
subst 11967 11968 1748 11972 11973
refl 11965
law 11975
subst 11966 11964 1748 11974 11976
spec 1954 1745 1955
subst 11963 11965 1749 11977 11978
+ 1746 4471
= 11980 1952
refl 11980
law 11982
subst 11981 4471 1745 4478 11983
= 11900 7677
refl 11900
law 11986
subst 11985 2200 1746 2799 11987
subst 11961 11980 11962 11984 11988
subst 11961 11962 1749 11979 11989
refl 11958
law 11991
subst 11960 11900 1749 11990 11992
+ 1 11900
= 11903 11994
refl 11901
law 11996
subst 11995 2186 2208 2756 11997
subst 11904 11958 11908 11993 11998
subst 11904 11908 2215 11943 11999
subst 11904 2215 11902 11957 12000
+ 1354 11900
+ 12002 288
= 287 12003
imp 12004 89
all 12005
imp 12006 89
imp 12007 89
all 12008
imp 12009 89
+ 656 4471
+ 12011 288
= 2957 12012
imp 12013 89
all 12014
imp 12015 89
imp 12016 89
all 12017
imp 12018 89
imp 12019 89
imp 2955 12020
imp 12021 89
+ 660 4471
+ 12023 288
= 2982 12024
imp 12025 89
all 12026
imp 12027 89
imp 12028 89
all 12029
imp 12030 89
imp 12031 89
imp 2980 12032
imp 12033 89
= 2997 12003
imp 12035 89
all 12036
imp 12037 89
imp 12038 89
all 12039
imp 12040 89
imp 12034 12041
spec 3044 4471 3235
spec 12042 2830 12043
imp 7728 89
imp 3267 12045
imp 12046 89
= 3291 7742
imp 12048 89
all 12049
imp 12050 89
imp 12051 89
all 12052
imp 12053 89
imp 12054 89
imp 3290 12055
imp 12056 89
= 3329 12024
imp 12058 89
all 12059
imp 12060 89
imp 12061 89
all 12062
imp 12063 89
imp 12064 89
imp 2980 12065
imp 12066 89
imp 3326 12067
imp 12057 12068
= 3260 1494
imp 12070 89
all 12071
imp 12072 89
imp 12073 89
all 12074
imp 12075 89
imp 12076 89
imp 3352 12077
imp 12078 89
+ 659 4704
+ 12080 288
= 3368 12081
imp 12082 89
all 12083
imp 12084 89
imp 12085 89
all 12086
imp 12087 89
imp 12088 89
imp 3016 12089
imp 12090 89
imp 3366 12091
imp 12079 12092
all 12093
+ 628 51
+ 12095 288
= 3281 12096
imp 12097 89
all 12098
imp 12099 89
imp 12100 89
all 12101
imp 12102 89
imp 12103 89
imp 3395 12104
imp 12105 89
+ 655 4704
+ 12107 288
= 3430 12108
imp 12109 89
all 12110
imp 12111 89
imp 12112 89
all 12113
imp 12114 89
imp 12115 89
imp 3428 12116
imp 12117 89
imp 3418 12118
imp 12106 12119
all 12120
all 12121
+ 630 51
+ 12123 288
= 3343 12124
imp 12125 89
all 12126
imp 12127 89
imp 12128 89
all 12129
imp 12130 89
imp 12131 89
imp 3457 12132
imp 12133 89
+ 1367 4704
+ 12135 288
= 3474 12136
imp 12137 89
all 12138
imp 12139 89
imp 12140 89
all 12141
imp 12142 89
imp 12143 89
imp 3472 12144
imp 12145 89
imp 705 12146
imp 12134 12147
all 12148
all 12149
all 12150
+ 750 51
+ 12152 288
= 3386 12153
imp 12154 89
all 12155
imp 12156 89
imp 12157 89
all 12158
imp 12159 89
imp 12160 89
imp 3502 12161
imp 12162 89
+ 1001 4704
+ 12164 288
= 3540 12165
imp 12166 89
all 12167
imp 12168 89
imp 12169 89
all 12170
imp 12171 89
imp 12172 89
imp 3538 12173
imp 12174 89
imp 3527 12175
imp 12163 12176
all 12177
all 12178
all 12179
all 12180
+ 729 51
+ 12182 288
= 3448 12183
imp 12184 89
all 12185
imp 12186 89
imp 12187 89
all 12188
imp 12189 89
imp 12190 89
imp 3569 12191
imp 12192 89
+ 3600 4704
+ 12194 288
= 3599 12195
imp 12196 89
all 12197
imp 12198 89
imp 12199 89
all 12200
imp 12201 89
imp 12202 89
imp 3596 12203
imp 12204 89
imp 3585 12205
imp 12193 12206
all 12207
all 12208
all 12209
all 12210
all 12211
+ 735 51
+ 12213 288
= 3493 12214
imp 12215 89
all 12216
imp 12217 89
imp 12218 89
all 12219
imp 12220 89
imp 12221 89
imp 3630 12222
imp 12223 89
+ 3659 4704
+ 12225 288
= 3658 12226
imp 12227 89
all 12228
imp 12229 89
imp 12230 89
all 12231
imp 12232 89
imp 12233 89
imp 3655 12234
imp 12235 89
imp 3643 12236
imp 12224 12237
all 12238
all 12239
all 12240
all 12241
all 12242
all 12243
+ 749 51
+ 12245 288
= 3560 12246
imp 12247 89
all 12248
imp 12249 89
imp 12250 89
all 12251
imp 12252 89
imp 12253 89
imp 3690 12254
imp 12255 89
+ 803 4704
+ 12257 288
= 3706 12258
imp 12259 89
all 12260
imp 12261 89
imp 12262 89
all 12263
imp 12264 89
imp 12265 89
imp 3704 12266
imp 12267 89
imp 705 12268
imp 12256 12269
all 12270
all 12271
all 12272
all 12273
all 12274
all 12275
all 12276
+ 746 51
+ 12278 288
= 3740 12279
imp 12280 89
all 12281
imp 12282 89
imp 12283 89
all 12284
imp 12285 89
imp 12286 89
imp 3738 12287
imp 12288 89
+ 3767 4704
+ 12290 288
= 3766 12291
imp 12292 89
all 12293
imp 12294 89
imp 12295 89
all 12296
imp 12297 89
imp 12298 89
imp 3763 12299
imp 12300 89
imp 705 12301
imp 12289 12302
all 12303
all 12304
all 12305
all 12306
all 12307
all 12308
all 12309
all 12310
spec 3855 51 4204
spec 12311 0 12312
spec 12277 117 12313
spec 12244 17 12314
spec 12212 5 12315
spec 12181 1 12316
spec 12151 273 12317
spec 12122 0 12318
spec 12094 273 12319
spec 12069 0 12320
imp 7728 1533
imp 1533 7728
imp 12323 89
imp 12322 12324
spec 4321 51 4343
mp 12323 1480 1480
intro 12327
intro 12328
mp 12325 12326 12329
intro 12330
dne 12331
mp 1533 12332 1480
mp 7728 4296 12333
intro 12334
mp 12047 12321 12335
mp 3258 12336 4446
mp 12022 12044 12337
subst 12010 2832 2188 2944 12338
subst 2199 11901 11902 12001 12339
mp 11886 11899 12340
mp 1365 12341 1480
mp 11796 11877 12342
mp 11775 11788 12343
= 4686 274
spec 11765 51 1480
subst 4788 1745 274 4460 4794
mp 12345 12346 12347
intro 12348
mp 11767 12344 12349
mp 1606 12350 4481
refl 51
law 12352
subst 279 51 0 12351 12353
mp 11752 11762 12354
intro 12355
dne 12356
intro 12357
mp 420 12358 4488
mp 1469 1480 12359
intro 12360
mp 411 12361 5047
intro 12362
dne 12363
intro 12364
mp 421 12365 5052
mp 1469 1480 12366
intro 12367
+ 2200 1583
+ 2186 12369
+ 2188 12369
= 12371 1
+ 2208 12369
+ 2223 12369
= 12374 2677
= 12369 1
+ 1746 1583
= 12377 1952
refl 12377
law 12379
subst 12378 1583 51 1587 12380
+ 1 1583
= 12369 12382
refl 12369
law 12384
subst 12383 2200 1746 2799 12385
subst 12376 12377 1930 12381 12386
subst 12376 1930 1747 1957 12387
refl 12373
law 12389
subst 12375 12369 1747 12388 12390
+ 1 12369
= 12371 12392
refl 12370
law 12394
subst 12393 2186 2208 2756 12395
subst 12372 12373 8850 12391 12396
subst 12372 8850 2213 8885 12397
subst 12372 2213 8844 8899 12398
+ 1354 12369
+ 12400 288
= 287 12401
imp 12402 89
all 12403
imp 12404 89
imp 12405 89
all 12406
imp 12407 89
+ 656 1583
+ 12409 288
= 2957 12410
imp 12411 89
all 12412
imp 12413 89
imp 12414 89
all 12415
imp 12416 89
imp 12417 89
imp 2955 12418
imp 12419 89
+ 660 1583
+ 12421 288
= 2982 12422
imp 12423 89
all 12424
imp 12425 89
imp 12426 89
all 12427
imp 12428 89
imp 12429 89
imp 2980 12430
imp 12431 89
= 2997 12401
imp 12433 89
all 12434
imp 12435 89
imp 12436 89
all 12437
imp 12438 89
imp 12432 12439
spec 3044 1583 3235
spec 12440 2830 12441
= 3329 12422
imp 12443 89
all 12444
imp 12445 89
imp 12446 89
all 12447
imp 12448 89
imp 12449 89
imp 2980 12450
imp 12451 89
imp 6623 12452
imp 12057 12453
spec 12094 0 12319
spec 12454 0 12455
mp 12047 12456 12335
mp 6599 12457 7360
mp 12420 12442 12458
subst 12408 2832 2188 2944 12459
subst 2199 12370 8844 12399 12460
mp 8827 8840 12461
mp 1365 12462 1480
mp 8738 8818 12463
mp 1619 1641 12464
mp 1611 12465 4469
mp 1606 12466 4481
subst 281 273 0 12467 1598
mp 1568 1602 12468
intro 12469
dne 12470
mp 1469 1480 12471
intro 12472
mp 401 12368 12473
intro 12474
dne 12475
intro 12476
mp 422 12477 7661
intro 12478
mp 1565 12479 7664
mp 1469 1480 12480
intro 12481
+ 4686 1578
+ 2186 12483
+ 2188 12483
= 12485 1
+ 2208 12483
+ 2223 12483
= 12488 2677
= 12483 1
+ 1 1578
= 12483 12491
refl 12483
law 12493
subst 12492 4686 1745 4794 12494
subst 12490 8904 1747 8912 12495
refl 12487
law 12497
subst 12489 12483 1747 12496 12498
+ 1 12483
= 12485 12500
refl 12484
law 12502
subst 12501 2186 2208 2756 12503
subst 12486 12487 8850 12499 12504
subst 12486 8850 2213 8885 12505
subst 12486 2213 8844 8899 12506
+ 1354 12483
+ 12508 288
= 287 12509
imp 12510 89
all 12511
imp 12512 89
imp 12513 89
all 12514
imp 12515 89
+ 656 1578
+ 12517 288
= 2957 12518
imp 12519 89
all 12520
imp 12521 89
imp 12522 89
all 12523
imp 12524 89
imp 12525 89
imp 8090 12526
imp 12527 89
+ 660 1578
+ 12529 288
= 2982 12530
imp 12531 89
all 12532
imp 12533 89
imp 12534 89
all 12535
imp 12536 89
imp 12537 89
imp 8111 12538
imp 12539 89
= 2997 12509
imp 12541 89
all 12542
imp 12543 89
imp 12544 89
all 12545
imp 12546 89
imp 12540 12547
spec 8996 1578 9019
spec 12548 2830 12549
= 3329 12530
imp 12551 89
all 12552
imp 12553 89
imp 12554 89
all 12555
imp 12556 89
imp 12557 89
imp 8111 12558
imp 12559 89
imp 8630 12560
imp 12057 12561
imp 8166 12089
imp 12563 89
imp 7730 12564
imp 12079 12565
all 12566
imp 8654 12116
imp 12568 89
imp 7751 12569
imp 12106 12570
all 12571
all 12572
spec 12151 51 12317
spec 12573 0 12574
spec 12567 51 12575
spec 12562 0 12576
mp 12047 12577 12335
mp 8628 12578 8667
mp 12528 12550 12579
subst 12516 2832 2188 2944 12580
subst 2199 12484 8844 12507 12581
mp 8827 8840 12582
mp 1365 12583 1480
mp 8738 8818 12584
mp 1619 1641 12585
mp 1611 12586 4469
mp 1606 12587 4481
subst 281 273 0 12588 1598
mp 1568 1602 12589
intro 12590
dne 12591
mp 1469 1480 12592
intro 12593
mp 411 7795 12594
intro 12595
dne 12596
intro 12597
mp 421 12598 5052
mp 1469 1480 12599
intro 12600
+ 1642 286
= 12602 289
imp 12603 89
all 12604
imp 12605 89
imp 12606 89
all 12607
imp 12608 89
+ 1642 288
= 11768 12610
imp 12611 89
all 12612
imp 12613 89
imp 12614 89
all 12615
imp 12616 89
= 12602 576
imp 12618 89
all 12619
imp 12620 89
imp 12621 89
all 12622
imp 12623 89
imp 12624 11782
imp 12617 12625
spec 11823 1642 11824
spec 12626 0 12627
= 12602 298
imp 12629 89
all 12630
imp 12631 89
imp 12632 89
all 12633
imp 12634 89
= 287 12610
imp 12636 89
all 12637
imp 12638 89
imp 12639 89
all 12640
imp 12641 89
imp 12624 12642
spec 1729 1642 1730
spec 12643 51 12644
+ 1642 1733
= 12646 298
imp 12647 89
all 12648
imp 12649 89
spec 12633 0 1480
+ 51 4983
= 12646 12652
spec 12648 51 1480
= 12646 1
= 1 12652
= 12652 221
refl 12652
law 12658
subst 12657 4983 1745 5019 12659
subst 12656 12652 1746 12660 12659
+ 1746 1733
= 12662 1952
refl 12662
law 12664
subst 12663 1733 0 1913 12665
= 12646 1917
refl 12646
law 12668
subst 12667 1642 1746 2078 12669
subst 12655 12662 2041 12666 12670
subst 12655 2041 1746 2045 12671
subst 12655 1746 12652 12661 12672
mp 12653 12654 12673
intro 12674
mp 12650 12651 12675
intro 12676
mp 12635 12645 12677
mp 12617 12628 12678
+ 1356 1642
+ 12680 288
= 1355 12681
imp 12682 89
all 12683
imp 12684 89
imp 12685 89
all 12686
imp 12687 89
+ 1354 1642
+ 12689 288
= 2121 12690
imp 12691 89
all 12692
imp 12693 89
imp 12694 89
all 12695
imp 12696 89
imp 2139 12624
imp 12697 12698
spec 2164 1642 2190
spec 12699 0 12700
+ 4686 1583
+ 2186 12702
+ 2186 1642
+ 2188 12702
= 12705 1
+ 2188 1642
= 1 12707
= 12707 1
+ 2208 1746
+ 2223 1746
= 12711 1
+ 2207 1746
+ 1 12713
+ 2222 1746
+ 5 12715
= 12716 8
= 12715 1
+ 2206 1746
+ 17 12719
+ 2221 1746
+ 117 12721
= 12722 118
= 12721 1
+ 132 2573
+ 318 2575
= 12726 863
refl 12725
law 12728
subst 12727 2573 2446 2624 12729
spec 2650 1746 2656
subst 12724 12725 2480 12730 12731
subst 12724 2480 2335 2528 12732
refl 12720
law 12734
subst 12723 12719 2335 12733 12735
spec 2665 1746 2670
subst 12718 12720 2369 12736 12737
subst 12718 2369 2229 2416 12738
refl 12714
law 12740
subst 12717 12713 2229 12739 12741
spec 2679 1746 2681
subst 12712 12714 2263 12742 12743
subst 12712 2263 2212 2305 12744
+ 2208 1642
+ 2223 1642
= 12747 2677
refl 12746
law 12749
subst 12748 1642 1746 2078 12750
+ 1 1642
= 12707 12752
refl 12704
law 12754
subst 12753 2186 2208 2756 12755
subst 12709 12746 12710 12751 12756
subst 12709 12710 2212 12745 12757
subst 12708 12704 2212 12758 12755
+ 2208 12702
+ 2223 12702
= 12761 2677
= 12702 1
+ 1745 1583
= 12764 1943
refl 12764
law 12766
subst 12765 1583 51 1587 12767
= 12702 12382
refl 12702
law 12770
subst 12769 4686 1745 4794 12771
subst 12763 12764 1934 12768 12772
subst 12763 1934 1746 1948 12773
refl 12760
law 12775
subst 12762 12702 1746 12774 12776
+ 1 12702
= 12705 12778
refl 12703
law 12780
subst 12779 2186 2208 2756 12781
subst 12706 12760 12710 12777 12782
subst 12706 12710 2212 12745 12783
subst 12706 2212 12704 12759 12784
+ 1354 12702
+ 12786 288
= 287 12787
imp 12788 89
all 12789
imp 12790 89
imp 12791 89
all 12792
imp 12793 89
imp 8090 12418
imp 12795 89
imp 8111 12430
imp 12797 89
= 2997 12787
imp 12799 89
all 12800
imp 12801 89
imp 12802 89
all 12803
imp 12804 89
imp 12798 12805
spec 8996 1583 9019
spec 12806 2830 12807
imp 8111 12450
imp 12809 89
imp 9025 12810
imp 12057 12811
spec 12567 0 12575
spec 12812 0 12813
mp 12047 12814 12335
mp 9023 12815 9042
mp 12796 12808 12816
subst 12794 2832 2188 2944 12817
subst 2199 12703 12704 12785 12818
mp 12688 12701 12819
mp 1365 12820 1480
mp 12609 12679 12821
mp 11775 11788 12822
mp 11767 12823 12349
mp 1606 12824 4481
subst 279 51 0 12825 12353
mp 11752 11762 12826
intro 12827
dne 12828
mp 1469 1480 12829
intro 12830
mp 401 12601 12831
intro 12832
dne 12833
intro 12834
mp 422 12835 7661
mp 1469 1480 12836
intro 12837
mp 1556 12482 12838
intro 12839
dne 12840
intro 12841
mp 1566 12842 9070
mp 1469 1480 12843
intro 12844
+ 8841 4471
+ 2186 12846
+ 2188 12846
= 12848 1
+ 2208 12846
+ 2223 12846
= 12851 2677
= 12846 1
+ 1578 4471
= 12854 1754
refl 12854
law 12856
subst 12855 4471 1745 4478 12857
= 12846 7677
refl 12846
law 12860
subst 12859 8841 1578 8920 12861
subst 12853 12854 8787 12858 12862
subst 12853 8787 1747 8788 12863
refl 12850
law 12865
subst 12852 12846 1747 12864 12866
+ 1 12846
= 12848 12868
refl 12847
law 12870
subst 12869 2186 2208 2756 12871
subst 12849 12850 8850 12867 12872
subst 12849 8850 2213 8885 12873
subst 12849 2213 8844 8899 12874
+ 1354 12846
+ 12876 288
= 287 12877
imp 12878 89
all 12879
imp 12880 89
imp 12881 89
all 12882
imp 12883 89
imp 11441 12020
imp 12885 89
imp 11452 12032
imp 12887 89
= 2997 12877
imp 12889 89
all 12890
imp 12891 89
imp 12892 89
all 12893
imp 12894 89
imp 12888 12895
spec 11493 4471 11518
spec 12896 2830 12897
imp 11452 12065
imp 12899 89
imp 10558 12900
imp 12057 12901
imp 11479 12089
imp 12903 89
imp 10603 12904
imp 12079 12905
all 12906
imp 11540 12116
imp 12908 89
imp 10647 12909
imp 12106 12910
all 12911
all 12912
spec 12151 0 12317
spec 12913 0 12914
spec 12907 273 12915
spec 12902 0 12916
mp 12047 12917 12335
mp 10527 12918 11193
mp 12886 12898 12919
subst 12884 2832 2188 2944 12920
subst 2199 12847 8844 12875 12921
mp 8827 8840 12922
mp 1365 12923 1480
mp 8738 8818 12924
mp 1619 1641 12925
mp 1611 12926 4469
mp 1606 12927 4481
subst 281 273 0 12928 1598
mp 1568 1602 12929
intro 12930
dne 12931
intro 12932
mp 420 12933 4488
mp 1469 1480 12934
intro 12935
+ 8841 1578
+ 2186 12937
+ 2188 12937
= 12939 1
+ 2208 12937
+ 2223 12937
= 12942 2677
= 12937 1
= 12937 12491
refl 12937
law 12946
subst 12945 8841 1578 8920 12947
subst 12944 1779 1746 1780 12948
refl 12941
law 12950
subst 12943 12937 1746 12949 12951
+ 1 12937
= 12939 12953
refl 12938
law 12955
subst 12954 2186 2208 2756 12956
subst 12940 12941 12710 12952 12957
subst 12940 12710 2212 12745 12958
subst 12940 2212 12704 12759 12959
+ 1354 12937
+ 12961 288
= 287 12962
imp 12963 89
all 12964
imp 12965 89
imp 12966 89
all 12967
imp 12968 89
imp 11441 12526
imp 12970 89
imp 11452 12538
imp 12972 89
= 2997 12962
imp 12974 89
all 12975
imp 12976 89
imp 12977 89
all 12978
imp 12979 89
imp 12973 12980
spec 11493 1578 11518
spec 12981 2830 12982
imp 11452 12558
imp 12984 89
imp 11524 12985
imp 12057 12986
spec 12907 51 12915
spec 12987 0 12988
mp 12047 12989 12335
mp 11522 12990 11553
mp 12971 12983 12991
subst 12969 2832 2188 2944 12992
subst 2199 12938 12704 12960 12993
mp 12688 12701 12994
mp 1365 12995 1480
mp 12609 12679 12996
mp 11775 11788 12997
mp 11767 12998 12349
mp 1606 12999 4481
subst 279 51 0 13000 12353
mp 11752 11762 13001
intro 13002
dne 13003
mp 1469 1480 13004
intro 13005
mp 411 12936 13006
intro 13007
dne 13008
intro 13009
mp 421 13010 5052
mp 1469 1480 13011
intro 13012
mp 401 13013 11707
intro 13014
dne 13015
intro 13016
mp 422 13017 7661
mp 1469 1480 13018
intro 13019
mp 1546 12845 13020
intro 13021
dne 13022
intro 13023
mp 1567 13024 11745
mp 1469 1480 13025
intro 13026
mp 1534 11751 13027
intro 13028
dne 13029
intro 13030
mp 1524 1480 1480
mp 1544 13031 13032
mp 1469 1480 13033
intro 13034
+ 9428 5405
+ 273 13036
+ 13037 0
+ 13038 286
+ 9428 5413
+ 0 13040
+ 13041 0
+ 13042 288
= 13039 13043
imp 13044 89
all 13045
imp 13046 89
imp 13047 89
all 13048
imp 13049 89
+ 13040 5405
+ 0 13051
+ 13052 0
+ 13053 286
+ 13036 5413
+ 0 13055
+ 13056 0
+ 13057 288
= 13054 13058
imp 13059 89
all 13060
imp 13061 89
imp 13062 89
all 13063
imp 13064 89
imp 13065 89
imp 13050 13066
imp 13067 89
+ 9075 13041
+ 13069 286
+ 9079 13037
+ 13071 288
= 13070 13072
imp 13073 89
all 13074
imp 13075 89
imp 13076 89
all 13077
imp 13078 89
+ 9091 13056
+ 13080 286
+ 9096 13052
+ 13082 288
= 13081 13083
imp 13084 89
all 13085
imp 13086 89
imp 13087 89
all 13088
imp 13089 89
imp 13090 89
imp 13079 13091
imp 13092 89
+ 9130 13041
+ 13094 286
+ 9133 13037
+ 13096 288
= 13095 13097
imp 13098 89
all 13099
imp 13100 89
imp 13101 89
all 13102
imp 13103 89
+ 9146 13056
+ 13105 286
+ 9337 13052
+ 13107 288
= 13106 13108
imp 13109 89
all 13110
imp 13111 89
imp 13112 89
all 13113
imp 13114 89
imp 13115 89
imp 13104 13116
imp 13117 89
+ 13052 17
+ 13119 286
= 13120 13058
imp 13121 89
all 13122
imp 13123 89
imp 13124 89
all 13125
imp 13126 89
imp 13127 89
imp 13050 13128
imp 13129 89
imp 13130 9531
imp 13118 13131
+ 1404 13041
+ 13133 286
+ 1398 13037
+ 13135 288
= 13134 13136
imp 13137 89
all 13138
imp 13139 89
imp 13140 89
all 13141
imp 13142 89
+ 1418 13056
+ 13144 286
+ 1412 13052
+ 13146 288
= 13145 13147
imp 13148 89
all 13149
imp 13150 89
imp 13151 89
all 13152
imp 13153 89
imp 13154 89
imp 13143 13155
imp 13156 89
+ 13056 117
+ 13158 288
= 13120 13159
imp 13160 89
all 13161
imp 13162 89
imp 13163 89
all 13164
imp 13165 89
imp 13166 89
imp 13050 13167
imp 13168 89
imp 13169 9591
imp 13157 13170
all 13171
+ 9163 13041
+ 13173 286
+ 9160 13037
+ 13175 288
= 13174 13176
imp 13177 89
all 13178
imp 13179 89
imp 13180 89
all 13181
imp 13182 89
+ 9168 13056
+ 13184 286
+ 9610 13052
+ 13186 288
= 13185 13187
imp 13188 89
all 13189
imp 13190 89
imp 13191 89
all 13192
imp 13193 89
imp 13194 89
imp 13183 13195
imp 13196 89
+ 13037 132
+ 13198 286
= 13199 13043
imp 13200 89
all 13201
imp 13202 89
imp 13203 89
all 13204
imp 13205 89
imp 13206 13167
imp 13207 89
imp 13208 9658
imp 13197 13209
all 13210
all 13211
+ 9207 13041
+ 13213 286
+ 9204 13037
+ 13215 288
= 13214 13216
imp 13217 89
all 13218
imp 13219 89
imp 13220 89
all 13221
imp 13222 89
+ 9676 13056
+ 13224 286
+ 9681 13052
+ 13226 288
= 13225 13227
imp 13228 89
all 13229
imp 13230 89
imp 13231 89
all 13232
imp 13233 89
imp 13234 89
imp 13223 13235
imp 13236 89
+ 13041 318
+ 13238 288
= 13199 13239
imp 13240 89
all 13241
imp 13242 89
imp 13243 89
all 13244
imp 13245 89
imp 13246 13167
imp 13247 89
imp 13248 9729
imp 13237 13249
all 13250
all 13251
all 13252
+ 9241 13041
+ 13254 286
+ 9738 13037
+ 13256 288
= 13255 13257
imp 13258 89
all 13259
imp 13260 89
imp 13261 89
all 13262
imp 13263 89
+ 9755 13052
+ 13265 288
= 9752 13266
imp 13267 89
all 13268
imp 13269 89
imp 13270 89
all 13271
imp 13272 89
imp 13273 89
imp 13264 13274
imp 13275 89
= 13120 695
imp 13277 89
all 13278
imp 13279 89
imp 13280 89
all 13281
imp 13282 89
imp 13283 89
imp 13246 13284
imp 13285 89
imp 13286 9802
imp 13276 13287
all 13288
all 13289
all 13290
all 13291
+ 9811 13041
+ 13293 286
+ 9815 13037
+ 13295 288
= 13294 13296
imp 13297 89
all 13298
imp 13299 89
imp 13300 89
all 13301
imp 13302 89
imp 13303 9842
imp 13304 89
imp 13246 703
imp 13306 89
imp 13307 9871
imp 13305 13308
all 13309
all 13310
all 13311
all 13312
all 13313
+ 9885 13037
+ 13315 288
= 9883 13316
imp 13317 89
all 13318
imp 13319 89
imp 13320 89
all 13321
imp 13322 89
imp 13323 9912
imp 13324 89
= 13199 684
imp 13326 89
all 13327
imp 13328 89
imp 13329 89
all 13330
imp 13331 89
imp 13332 703
imp 13333 89
imp 13334 9948
imp 13325 13335
all 13336
all 13337
all 13338
all 13339
all 13340
all 13341
spec 10026 13037 10173
spec 13342 13041 13343
spec 13314 13052 13344
spec 13292 13056 13345
spec 13253 0 13346
spec 13212 0 13347
spec 13172 0 13348
spec 13132 0 13349
+ 9074 13040
+ 13351 286
+ 9078 13036
+ 13353 288
= 13352 13354
imp 13355 89
all 13356
imp 13357 89
imp 13358 89
all 13359
imp 13360 89
+ 9090 13055
+ 13362 286
+ 9095 13051
+ 13364 288
= 13363 13365
imp 13366 89
all 13367
imp 13368 89
imp 13369 89
all 13370
imp 13371 89
imp 13372 89
imp 13361 13373
imp 13374 89
imp 10601 89
imp 3267 13376
imp 13377 89
= 3291 10638
imp 13379 89
all 13380
imp 13381 89
imp 13382 89
all 13383
imp 13384 89
imp 13385 89
imp 3290 13386
imp 13387 89
+ 9129 13040
+ 13389 286
+ 9132 13036
+ 13391 288
= 13390 13392
imp 13393 89
all 13394
imp 13395 89
imp 13396 89
all 13397
imp 13398 89
+ 9336 13051
+ 13400 288
= 10219 13401
imp 13402 89
all 13403
imp 13404 89
imp 13405 89
all 13406
imp 13407 89
imp 13408 89
imp 13399 13409
imp 13410 89
= 10233 13108
imp 13412 89
all 13413
imp 13414 89
imp 13415 89
all 13416
imp 13417 89
imp 13418 89
imp 13104 13419
imp 13420 89
imp 13411 13421
imp 13388 13422
= 3260 1484
imp 13424 89
all 13425
imp 13426 89
imp 13427 89
all 13428
imp 13429 89
imp 13430 89
imp 3352 13431
imp 13432 89
+ 1403 13040
+ 13434 286
+ 1397 13036
+ 13436 288
= 13435 13437
imp 13438 89
all 13439
imp 13440 89
imp 13441 89
all 13442
imp 13443 89
imp 13444 10268
imp 13445 89
+ 1412 11653
+ 13447 288
= 10272 13448
imp 13449 89
all 13450
imp 13451 89
imp 13452 89
all 13453
imp 13454 89
imp 13455 89
imp 13143 13456
imp 13457 89
imp 13446 13458
imp 13433 13459
all 13460
+ 3259 288
= 3281 13462
imp 13463 89
all 13464
imp 13465 89
imp 13466 89
all 13467
imp 13468 89
imp 13469 89
imp 3395 13470
imp 13471 89
+ 9159 13036
+ 13473 288
= 10289 13474
imp 13475 89
all 13476
imp 13477 89
imp 13478 89
all 13479
imp 13480 89
imp 13481 10310
imp 13482 89
= 10314 13176
imp 13484 89
all 13485
imp 13486 89
imp 13487 89
all 13488
imp 13489 89
+ 9610 11653
+ 13491 288
= 10323 13492
imp 13493 89
all 13494
imp 13495 89
imp 13496 89
all 13497
imp 13498 89
imp 13499 89
imp 13490 13500
imp 13501 89
imp 13483 13502
imp 13472 13503
all 13504
all 13505
+ 3280 288
= 3343 13507
imp 13508 89
all 13509
imp 13510 89
imp 13511 89
all 13512
imp 13513 89
imp 13514 89
imp 3457 13515
imp 13516 89
+ 9681 11653
+ 13518 288
= 10377 13519
imp 13520 89
all 13521
imp 13522 89
imp 13523 89
all 13524
imp 13525 89
imp 13526 89
imp 10375 13527
imp 13528 89
imp 10364 13529
imp 13517 13530
all 13531
all 13532
all 13533
+ 3342 288
= 3386 13535
imp 13536 89
all 13537
imp 13538 89
imp 13539 89
all 13540
imp 13541 89
imp 13542 89
imp 3502 13543
imp 13544 89
+ 1001 11653
+ 13546 288
= 10430 13547
imp 13548 89
all 13549
imp 13550 89
imp 13551 89
all 13552
imp 13553 89
imp 13554 89
imp 10428 13555
imp 13556 89
imp 10417 13557
imp 13545 13558
all 13559
all 13560
all 13561
all 13562
+ 3385 288
= 3448 13564
imp 13565 89
all 13566
imp 13567 89
imp 13568 89
all 13569
imp 13570 89
imp 13571 89
imp 3569 13572
imp 13573 89
+ 3600 11653
+ 13575 288
= 3599 13576
imp 13577 89
all 13578
imp 13579 89
imp 13580 89
all 13581
imp 13582 89
imp 13583 89
imp 10470 13584
imp 13585 89
imp 10459 13586
imp 13574 13587
all 13588
all 13589
all 13590
all 13591
all 13592
+ 3447 288
= 3493 13594
imp 13595 89
all 13596
imp 13597 89
imp 13598 89
all 13599
imp 13600 89
imp 13601 89
imp 3630 13602
imp 13603 89
+ 3659 11653
+ 13605 288
= 3658 13606
imp 13607 89
all 13608
imp 13609 89
imp 13610 89
all 13611
imp 13612 89
imp 13613 89
imp 10499 13614
imp 13615 89
imp 10490 13616
imp 13604 13617
all 13618
all 13619
all 13620
all 13621
all 13622
all 13623
+ 3492 288
= 3560 13625
imp 13626 89
all 13627
imp 13628 89
imp 13629 89
all 13630
imp 13631 89
imp 13632 89
imp 3690 13633
imp 13634 89
+ 803 11653
+ 13636 288
= 3706 13637
imp 13638 89
all 13639
imp 13640 89
imp 13641 89
all 13642
imp 13643 89
imp 13644 89
imp 3704 13645
imp 13646 89
imp 705 13647
imp 13635 13648
all 13649
all 13650
all 13651
all 13652
all 13653
all 13654
all 13655
+ 3559 288
= 3740 13657
imp 13658 89
all 13659
imp 13660 89
imp 13661 89
all 13662
imp 13663 89
imp 13664 89
imp 3738 13665
imp 13666 89
+ 3767 11653
+ 13668 288
= 3766 13669
imp 13670 89
all 13671
imp 13672 89
imp 13673 89
all 13674
imp 13675 89
imp 13676 89
imp 3763 13677
imp 13678 89
imp 705 13679
imp 13667 13680
all 13681
all 13682
all 13683
all 13684
all 13685
all 13686
all 13687
all 13688
spec 3855 0 4204
spec 13689 0 13690
spec 13656 9263 13691
spec 13624 9261 13692
spec 13593 9227 13693
spec 13563 9188 13694
spec 13534 13036 13695
spec 13506 13040 13696
spec 13461 13051 13697
spec 13423 13055 13698
imp 10601 1523
imp 1523 10601
imp 13701 89
imp 13700 13702
spec 4321 0 4343
mp 13701 1480 1480
intro 13705
intro 13706
mp 13703 13704 13707
intro 13708
dne 13709
mp 1523 13710 1480
mp 10601 4296 13711
intro 13712
mp 13378 13699 13713
+ 9428 10559
+ 9129 13715
+ 13716 286
+ 9428 10563
+ 9132 13718
+ 13719 288
= 13717 13720
imp 13721 89
all 13722
imp 13723 89
imp 13724 89
all 13725
imp 13726 89
+ 10574 5405
+ 13728 10559
+ 9145 13729
+ 13730 286
+ 10574 5413
+ 13732 10563
+ 9336 13733
+ 13734 288
= 13731 13735
imp 13736 89
all 13737
imp 13738 89
imp 13739 89
all 13740
imp 13741 89
imp 13742 89
imp 13727 13743
imp 13744 89
imp 3326 13745
imp 10548 13746
+ 9428 893
+ 1403 13748
+ 13749 286
+ 9428 886
+ 1397 13751
+ 13752 288
= 13750 13753
imp 13754 89
all 13755
imp 13756 89
imp 13757 89
all 13758
imp 13759 89
+ 1314 5405
+ 13761 893
+ 1417 13762
+ 13763 286
+ 1314 5413
+ 13765 886
+ 1411 13766
+ 13767 288
= 13764 13768
imp 13769 89
all 13770
imp 13771 89
imp 13772 89
all 13773
imp 13774 89
imp 13775 89
imp 13760 13776
imp 13777 89
imp 3366 13778
imp 10548 13779
all 13780
+ 5403 1395
+ 13782 893
+ 9162 13783
+ 13784 286
+ 13782 886
+ 9159 13786
+ 13787 288
= 13785 13788
imp 13789 89
all 13790
imp 13791 89
imp 13792 89
all 13793
imp 13794 89
+ 1314 6697
+ 13796 893
+ 9167 13797
+ 13798 286
+ 1314 6693
+ 13800 886
+ 9609 13801
+ 13802 288
= 13799 13803
imp 13804 89
all 13805
imp 13806 89
imp 13807 89
all 13808
imp 13809 89
imp 13810 89
imp 13795 13811
imp 13812 89
imp 3418 13813
imp 10548 13814
all 13815
all 13816
spec 10715 273 11159
spec 13817 0 13818
spec 13781 273 13819
spec 13747 0 13820
mp 10548 13821 11177
mp 3258 13822 4446
mp 13375 13714 13823
mp 13093 13350 13824
+ 13038 1733
= 13826 13043
imp 13827 89
all 13828
imp 13829 89
spec 13048 0 1480
+ 13042 1733
= 13826 13832
spec 13828 0 1480
= 13826 1
= 1 13832
= 13832 1
= 13832 1917
= 13042 1
= 13042 4461
= 13041 1
= 13041 2
= 13040 1
= 13040 7547
refl 13040
law 13845
subst 13844 9428 0 11312 13846
subst 13843 7542 7385 7546 13847
subst 13843 7385 1578 7386 13848
refl 13041
law 13850
subst 13842 13040 1578 13849 13851
subst 13841 7385 1578 7386 13852
refl 13042
law 13854
subst 13840 13041 1578 13853 13855
subst 13839 1862 1578 1866 13856
refl 13832
law 13858
subst 13838 13042 1578 13857 13859
subst 13837 7376 1862 7380 13860
subst 13837 1862 1578 1866 13861
subst 13836 13832 1578 13862 13859
= 13826 1917
= 13038 1
= 13038 4461
= 13037 1
+ 1578 13036
= 13868 1754
= 13036 1
= 13036 7587
refl 13036
law 13872
subst 13871 9428 0 11312 13873
subst 13870 7582 2830 7586 13874
subst 13870 2830 0 2921 13875
refl 13868
law 13877
subst 13869 13036 0 13876 13878
+ 1 13036
= 13037 13880
refl 13037
law 13882
subst 13881 273 1578 1596 13883
subst 13867 13868 1862 13879 13884
subst 13867 1862 1578 1866 13885
refl 13038
law 13887
subst 13866 13037 1578 13886 13888
subst 13865 1862 1578 1866 13889
refl 13826
law 13891
subst 13864 13038 1578 13890 13892
subst 13835 7376 1862 7380 13893
subst 13835 1862 1578 1866 13894
subst 13835 1578 13832 13863 13895
mp 13833 13834 13896
intro 13897
mp 13830 13831 13898
intro 13899
mp 13050 1480 13900
+ 13053 1733
= 13902 13058
imp 13903 89
all 13904
imp 13905 89
spec 13063 0 1480
+ 13057 1733
= 13902 13908
spec 13904 0 1480
= 13902 1
= 1 13908
= 13908 1
= 13908 1917
= 13057 1
= 13057 4461
= 13056 1
= 13056 2
= 13055 1
= 13055 7547
refl 13055
law 13921
subst 13920 13036 0 13876 13922
subst 13919 7542 7385 7546 13923
subst 13919 7385 1578 7386 13924
refl 13056
law 13926
subst 13918 13055 1578 13925 13927
subst 13917 7385 1578 7386 13928
refl 13057
law 13930
subst 13916 13056 1578 13929 13931
subst 13915 1862 1578 1866 13932
refl 13908
law 13934
subst 13914 13057 1578 13933 13935
subst 13913 7376 1862 7380 13936
subst 13913 1862 1578 1866 13937
subst 13912 13908 1578 13938 13935
= 13902 1917
= 13053 1
= 13053 4461
= 13052 1
= 13052 2
= 13051 1
+ 1578 5405
= 13946 1754
refl 13946
law 13948
subst 13947 5405 0 7491 13949
= 13051 7587
refl 13051
law 13952
subst 13951 13040 1578 13849 13953
subst 13945 13946 1862 13950 13954
subst 13945 1862 1578 1866 13955
refl 13052
law 13957
subst 13944 13051 1578 13956 13958
subst 13943 7385 1578 7386 13959
refl 13053
law 13961
subst 13942 13052 1578 13960 13962
subst 13941 1862 1578 1866 13963
refl 13902
law 13965
subst 13940 13053 1578 13964 13966
subst 13911 7376 1862 7380 13967
subst 13911 1862 1578 1866 13968
subst 13911 1578 13908 13939 13969
mp 13909 13910 13970
intro 13971
mp 13906 13907 13972
intro 13973
mp 13065 13901 13974
intro 13975
mp 13068 13825 13976
mp 9108 9411 13977
mp 1435 1480 13978
intro 13979
dne 13980
intro 13981
intro 13982
intro 13983
mp 420 13984 4488
mp 1469 1480 13985
intro 13986
mp 411 13987 5047
intro 13988
dne 13989
intro 13990
mp 421 13991 5052
mp 1469 1480 13992
intro 13993
+ 2200 2830
+ 2186 13995
+ 2188 13995
= 13997 1
+ 2208 13995
+ 2223 13995
= 14000 2677
= 13995 1
+ 1746 2830
= 14003 1952
refl 14003
law 14005
subst 14004 2830 0 2921 14006
= 13995 2927
refl 13995
law 14009
subst 14008 2200 1746 2799 14010
subst 14002 14003 2041 14007 14011
subst 14002 2041 1746 2045 14012
refl 13999
law 14014
subst 14001 13995 1746 14013 14015
+ 1 13995
= 13997 14017
refl 13996
law 14019
subst 14018 2186 2208 2756 14020
subst 13998 13999 12710 14016 14021
subst 13998 12710 2212 12745 14022
subst 13998 2212 12704 12759 14023
+ 1354 13995
+ 14025 288
= 287 14026
imp 14027 89
all 14028
imp 14029 89
imp 14030 89
all 14031
imp 14032 89
+ 656 2830
+ 14034 288
= 2957 14035
imp 14036 89
all 14037
imp 14038 89
imp 14039 89
all 14040
imp 14041 89
imp 14042 89
imp 2955 14043
imp 14044 89
+ 2956 288
= 2982 14046
imp 14047 89
all 14048
imp 14049 89
imp 14050 89
all 14051
imp 14052 89
imp 14053 89
imp 2980 14054
imp 14055 89
= 2997 14026
imp 14057 89
all 14058
imp 14059 89
imp 14060 89
all 14061
imp 14062 89
imp 14056 14063
spec 3044 2830 3235
spec 14064 2830 14065
= 3329 14046
imp 14067 89
all 14068
imp 14069 89
imp 14070 89
all 14071
imp 14072 89
imp 14073 89
imp 2980 14074
imp 14075 89
imp 6623 14076
imp 13388 14077
+ 659 11653
+ 14079 288
= 3368 14080
imp 14081 89
all 14082
imp 14083 89
imp 14084 89
all 14085
imp 14086 89
imp 14087 89
imp 3016 14088
imp 14089 89
imp 3366 14090
imp 13433 14091
all 14092
+ 655 11653
+ 14094 288
= 3430 14095
imp 14096 89
all 14097
imp 14098 89
imp 14099 89
all 14100
imp 14101 89
imp 14102 89
imp 3428 14103
imp 14104 89
imp 3418 14105
imp 13472 14106
all 14107
all 14108
+ 1367 11653
+ 14110 288
= 3474 14111
imp 14112 89
all 14113
imp 14114 89
imp 14115 89
all 14116
imp 14117 89
imp 14118 89
imp 3472 14119
imp 14120 89
imp 705 14121
imp 13517 14122
all 14123
all 14124
all 14125
= 3540 13547
imp 14127 89
all 14128
imp 14129 89
imp 14130 89
all 14131
imp 14132 89
imp 14133 89
imp 3538 14134
imp 14135 89
imp 3527 14136
imp 13545 14137
all 14138
all 14139
all 14140
all 14141
imp 3596 13584
imp 14143 89
imp 3585 14144
imp 13574 14145
all 14146
all 14147
all 14148
all 14149
all 14150
imp 3655 13614
imp 14152 89
imp 3643 14153
imp 13604 14154
all 14155
all 14156
all 14157
all 14158
all 14159
all 14160
spec 13656 117 13691
spec 14161 17 14162
spec 14151 5 14163
spec 14142 1 14164
spec 14126 273 14165
spec 14109 0 14166
spec 14093 0 14167
spec 14078 0 14168
mp 13378 14169 13713
mp 6599 14170 7360
mp 14045 14066 14171
subst 14033 2832 2188 2944 14172
subst 2199 13996 12704 14024 14173
mp 12688 12701 14174
mp 1365 14175 1480
mp 12609 12679 14176
mp 11775 11788 14177
mp 11767 14178 12349
mp 1606 14179 4481
subst 279 51 0 14180 12353
mp 11752 11762 14181
intro 14182
dne 14183
mp 1469 1480 14184
intro 14185
mp 401 13994 14186
intro 14187
dne 14188
intro 14189
mp 422 14190 7661
intro 14191
mp 1565 14192 7664
mp 1469 1480 14193
intro 14194
+ 4686 6600
+ 2186 14196
+ 2188 14196
= 14198 1
+ 2208 14196
+ 2223 14196
= 14201 2677
= 14196 1
+ 1745 6600
= 14204 1943
spec 3 51 1480
refl 14204
law 14207
subst 14205 6600 51 14206 14208
+ 1 6600
= 14196 14210
refl 14196
law 14212
subst 14211 4686 1745 4794 14213
subst 14203 14204 1934 14209 14214
subst 14203 1934 1746 1948 14215
refl 14200
law 14217
subst 14202 14196 1746 14216 14218
+ 1 14196
= 14198 14220
refl 14197
law 14222
subst 14221 2186 2208 2756 14223
subst 14199 14200 12710 14219 14224
subst 14199 12710 2212 12745 14225
subst 14199 2212 12704 12759 14226
+ 1354 14196
+ 14228 288
= 287 14229
imp 14230 89
all 14231
imp 14232 89
imp 14233 89
all 14234
imp 14235 89
+ 656 6600
+ 14237 288
= 2957 14238
imp 14239 89
all 14240
imp 14241 89
imp 14242 89
all 14243
imp 14244 89
imp 14245 89
imp 8090 14246
imp 14247 89
+ 660 6600
+ 14249 288
= 2982 14250
imp 14251 89
all 14252
imp 14253 89
imp 14254 89
all 14255
imp 14256 89
imp 14257 89
imp 8111 14258
imp 14259 89
= 2997 14229
imp 14261 89
all 14262
imp 14263 89
imp 14264 89
all 14265
imp 14266 89
imp 14260 14267
spec 8996 6600 9019
spec 14268 2830 14269
= 3329 14250
imp 14271 89
all 14272
imp 14273 89
imp 14274 89
all 14275
imp 14276 89
imp 14277 89
imp 8111 14278
imp 14279 89
imp 8630 14280
imp 13388 14281
imp 8166 14088
imp 14283 89
imp 7730 14284
imp 13433 14285
all 14286
imp 8654 14103
imp 14288 89
imp 7751 14289
imp 13472 14290
all 14291
all 14292
spec 14126 51 14165
spec 14293 0 14294
spec 14287 51 14295
spec 14282 0 14296
mp 13378 14297 13713
mp 8628 14298 8667
mp 14248 14270 14299
subst 14236 2832 2188 2944 14300
subst 2199 14197 12704 14227 14301
mp 12688 12701 14302
mp 1365 14303 1480
mp 12609 12679 14304
mp 11775 11788 14305
mp 11767 14306 12349
mp 1606 14307 4481
subst 279 51 0 14308 12353
mp 11752 11762 14309
intro 14310
dne 14311
mp 1469 1480 14312
intro 14313
mp 411 7795 14314
intro 14315
dne 14316
intro 14317
mp 421 14318 5052
mp 1469 1480 14319
intro 14320
+ 8070 286
= 14322 8071
imp 14323 89
all 14324
imp 14325 89
imp 14326 89
all 14327
imp 14328 89
imp 14329 89
imp 8078 14330
imp 14331 89
imp 8090 14043
imp 14333 89
= 8113 14046
imp 14335 89
all 14336
imp 14337 89
imp 14338 89
all 14339
imp 14340 89
imp 14341 89
imp 8111 14342
imp 14343 89
+ 2995 286
= 14345 8071
imp 14346 89
all 14347
imp 14348 89
imp 14349 89
all 14350
imp 14351 89
imp 14352 89
imp 8078 14353
imp 14354 89
imp 14355 8155
imp 14344 14356
+ 8112 288
= 2946 14358
imp 14359 89
all 14360
imp 14361 89
imp 14362 89
all 14363
imp 14364 89
imp 14365 89
imp 8166 14366
imp 14367 89
= 14345 8171
imp 14369 89
all 14370
imp 14371 89
imp 14372 89
all 14373
imp 14374 89
imp 14375 89
imp 8078 14376
imp 14377 89
imp 14378 8190
imp 14368 14379
all 14380
+ 2945 288
= 2971 14382
imp 14383 89
all 14384
imp 14385 89
imp 14386 89
all 14387
imp 14388 89
imp 14389 89
imp 8204 14390
imp 14391 89
imp 8216 14376
imp 14393 89
imp 14394 8228
imp 14392 14395
all 14396
all 14397
+ 2970 288
= 3007 14399
imp 14400 89
all 14401
imp 14402 89
imp 14403 89
all 14404
imp 14405 89
imp 14406 89
imp 8243 14407
imp 14408 89
imp 8255 14376
imp 14410 89
imp 14411 3109
imp 14409 14412
all 14413
all 14414
all 14415
+ 3006 288
= 8275 14417
imp 14418 89
all 14419
imp 14420 89
imp 14421 89
all 14422
imp 14423 89
imp 14424 89
imp 8273 14425
imp 14426 89
= 14345 695
imp 14428 89
all 14429
imp 14430 89
imp 14431 89
all 14432
imp 14433 89
imp 14434 89
imp 8255 14435
imp 14436 89
imp 14437 8307
imp 14427 14438
all 14439
all 14440
all 14441
all 14442
spec 8360 2830 8620
spec 14443 2830 14444
spec 14416 0 14445
spec 14398 0 14446
spec 14381 0 14447
spec 14357 0 14448
imp 8111 14074
imp 14450 89
imp 9025 14451
imp 13388 14452
spec 14287 0 14295
spec 14453 0 14454
mp 13378 14455 13713
mp 9023 14456 9042
mp 14334 14449 14457
+ 8070 1733
= 14459 8071
imp 14460 89
all 14461
imp 14462 89
spec 14327 0 1480
= 14459 14459
spec 14461 0 1480
refl 14459
law 14467
mp 14465 14466 14468
intro 14469
mp 14463 14464 14470
intro 14471
mp 14329 8713 14472
intro 14473
mp 14332 14458 14474
mp 7818 8067 14475
mp 1389 1480 14476
intro 14477
dne 14478
intro 14479
mp 1469 1480 14480
intro 14481
mp 401 14321 14482
intro 14483
dne 14484
intro 14485
mp 422 14486 7661
mp 1469 1480 14487
intro 14488
mp 1556 14195 14489
intro 14490
dne 14491
intro 14492
mp 1566 14493 9070
mp 1469 1480 14494
intro 14495
+ 0 273
+ 8841 14497
+ 2186 14498
+ 2188 14498
= 14500 1
+ 2208 14498
+ 2223 14498
= 14503 2677
= 14498 1
+ 1578 14497
= 14506 1754
= 14497 1
= 14497 2
refl 14497
law 14510
subst 14509 273 1578 1596 14511
subst 14508 7385 1578 7386 14512
refl 14506
law 14514
subst 14507 14497 1578 14513 14515
+ 1 14497
= 14498 14517
refl 14498
law 14519
subst 14518 8841 1578 8920 14520
subst 14505 14506 1779 14516 14521
subst 14505 1779 1746 1780 14522
refl 14502
law 14524
subst 14504 14498 1746 14523 14525
+ 1 14498
= 14500 14527
refl 14499
law 14529
subst 14528 2186 2208 2756 14530
subst 14501 14502 12710 14526 14531
subst 14501 12710 2212 12745 14532
subst 14501 2212 12704 12759 14533
+ 1354 14498
+ 14535 288
= 287 14536
imp 14537 89
all 14538
imp 14539 89
imp 14540 89
all 14541
imp 14542 89
+ 656 14497
+ 14544 288
= 2957 14545
imp 14546 89
all 14547
imp 14548 89
imp 14549 89
all 14550
imp 14551 89
imp 14552 89
imp 11441 14553
imp 14554 89
+ 660 14497
+ 14556 288
= 2982 14557
imp 14558 89
all 14559
imp 14560 89
imp 14561 89
all 14562
imp 14563 89
imp 14564 89
imp 11452 14565
imp 14566 89
= 2997 14536
imp 14568 89
all 14569
imp 14570 89
imp 14571 89
all 14572
imp 14573 89
imp 14567 14574
spec 11493 14497 11518
spec 14575 2830 14576
= 3329 14557
imp 14578 89
all 14579
imp 14580 89
imp 14581 89
all 14582
imp 14583 89
imp 14584 89
imp 11452 14585
imp 14586 89
imp 10558 14587
imp 13388 14588
imp 11479 14088
imp 14590 89
imp 10603 14591
imp 13433 14592
all 14593
imp 11540 14103
imp 14595 89
imp 10647 14596
imp 13472 14597
all 14598
all 14599
spec 14126 0 14165
spec 14600 0 14601
spec 14594 273 14602
spec 14589 0 14603
mp 13378 14604 13713
mp 10527 14605 11193
mp 14555 14577 14606
subst 14543 2832 2188 2944 14607
subst 2199 14499 12704 14534 14608
mp 12688 12701 14609
mp 1365 14610 1480
mp 12609 12679 14611
mp 11775 11788 14612
mp 11767 14613 12349
mp 1606 14614 4481
subst 279 51 0 14615 12353
mp 11752 11762 14616
intro 14617
dne 14618
intro 14619
mp 420 14620 4488
mp 1469 1480 14621
intro 14622
+ 1786 5406
+ 5414 14624
+ 273 14625
+ 14626 0
+ 14627 286
* 0 51
+ 14629 5404
+ 5407 14630
+ 0 14631
+ 14632 0
+ 14633 288
= 14628 14634
imp 14635 89
all 14636
imp 14637 89
imp 14638 89
all 14639
imp 14640 89
+ 14630 5414
+ 14642 14624
+ 0 14643
+ 14644 0
+ 14645 286
+ 14624 5407
+ 14647 14630
+ 0 14648
+ 14649 0
+ 14650 288
= 14646 14651
imp 14652 89
all 14653
imp 14654 89
imp 14655 89
all 14656
imp 14657 89
imp 14658 89
imp 14641 14659
imp 14660 89
+ 5057 14632
+ 14662 286
+ 5061 14626
+ 14664 288
= 14663 14665
imp 14666 89
all 14667
imp 14668 89
imp 14669 89
all 14670
imp 14671 89
+ 5073 14649
+ 14673 286
+ 5078 14644
+ 14675 288
= 14674 14676
imp 14677 89
all 14678
imp 14679 89
imp 14680 89
all 14681
imp 14682 89
imp 14683 89
imp 14672 14684
imp 14685 89
+ 5113 14632
+ 14687 286
+ 5118 14626
+ 14689 288
= 14688 14690
imp 14691 89
all 14692
imp 14693 89
imp 14694 89
all 14695
imp 14696 89
+ 5130 14649
+ 14698 286
+ 5328 14644
+ 14700 288
= 14699 14701
imp 14702 89
all 14703
imp 14704 89
imp 14705 89
all 14706
imp 14707 89
imp 14708 89
imp 14697 14709
imp 14710 89
+ 14644 17
+ 14712 286
= 14713 14651
imp 14714 89
all 14715
imp 14716 89
imp 14717 89
all 14718
imp 14719 89
imp 14720 89
imp 14641 14721
imp 14722 89
imp 14723 5528
imp 14711 14724
+ 1441 14632
+ 14726 286
+ 1438 14626
+ 14728 288
= 14727 14729
imp 14730 89
all 14731
imp 14732 89
imp 14733 89
all 14734
imp 14735 89
+ 1450 14649
+ 14737 286
+ 1446 14644
+ 14739 288
= 14738 14740
imp 14741 89
all 14742
imp 14743 89
imp 14744 89
all 14745
imp 14746 89
imp 14747 89
imp 14736 14748
imp 14749 89
+ 14649 117
+ 14751 288
= 14713 14752
imp 14753 89
all 14754
imp 14755 89
imp 14756 89
all 14757
imp 14758 89
imp 14759 89
imp 14641 14760
imp 14761 89
imp 14762 5588
imp 14750 14763
all 14764
+ 5150 14632
+ 14766 286
+ 5145 14626
+ 14768 288
= 14767 14769
imp 14770 89
all 14771
imp 14772 89
imp 14773 89
all 14774
imp 14775 89
+ 5155 14649
+ 14777 286
+ 5607 14644
+ 14779 288
= 14778 14780
imp 14781 89
all 14782
imp 14783 89
imp 14784 89
all 14785
imp 14786 89
imp 14787 89
imp 14776 14788
imp 14789 89
+ 14626 132
+ 14791 286
= 14792 14634
imp 14793 89
all 14794
imp 14795 89
imp 14796 89
all 14797
imp 14798 89
imp 14799 14760
imp 14800 89
imp 14801 5655
imp 14790 14802
all 14803
all 14804
+ 5197 14632
+ 14806 286
+ 5192 14626
+ 14808 288
= 14807 14809
imp 14810 89
all 14811
imp 14812 89
imp 14813 89
all 14814
imp 14815 89
+ 5673 14649
+ 14817 286
+ 5678 14644
+ 14819 288
= 14818 14820
imp 14821 89
all 14822
imp 14823 89
imp 14824 89
all 14825
imp 14826 89
imp 14827 89
imp 14816 14828
imp 14829 89
+ 14632 318
+ 14831 288
= 14792 14832
imp 14833 89
all 14834
imp 14835 89
imp 14836 89
all 14837
imp 14838 89
imp 14839 14760
imp 14840 89
imp 14841 5726
imp 14830 14842
all 14843
all 14844
all 14845
+ 5232 14632
+ 14847 286
+ 5737 14626
+ 14849 288
= 14848 14850
imp 14851 89
all 14852
imp 14853 89
imp 14854 89
all 14855
imp 14856 89
+ 5754 14644
+ 14858 288
= 5751 14859
imp 14860 89
all 14861
imp 14862 89
imp 14863 89
all 14864
imp 14865 89
imp 14866 89
imp 14857 14867
imp 14868 89
= 14713 695
imp 14870 89
all 14871
imp 14872 89
imp 14873 89
all 14874
imp 14875 89
imp 14876 89
imp 14839 14877
imp 14878 89
imp 14879 5801
imp 14869 14880
all 14881
all 14882
all 14883
all 14884
+ 5811 14632
+ 14886 286
+ 5817 14626
+ 14888 288
= 14887 14889
imp 14890 89
all 14891
imp 14892 89
imp 14893 89
all 14894
imp 14895 89
imp 14896 5844
imp 14897 89
imp 14839 703
imp 14899 89
imp 14900 5873
imp 14898 14901
all 14902
all 14903
all 14904
all 14905
all 14906
+ 5890 14626
+ 14908 288
= 5886 14909
imp 14910 89
all 14911
imp 14912 89
imp 14913 89
all 14914
imp 14915 89
imp 14916 5917
imp 14917 89
= 14792 684
imp 14919 89
all 14920
imp 14921 89
imp 14922 89
all 14923
imp 14924 89
imp 14925 703
imp 14926 89
imp 14927 5953
imp 14918 14928
all 14929
all 14930
all 14931
all 14932
all 14933
all 14934
spec 6034 14626 6244
spec 14935 14632 14936
spec 14907 14644 14937
spec 14885 14649 14938
spec 14846 0 14939
spec 14805 0 14940
spec 14765 0 14941
spec 14725 0 14942
+ 5056 14631
+ 14944 286
+ 5060 14625
+ 14946 288
= 14945 14947
imp 14948 89
all 14949
imp 14950 89
imp 14951 89
all 14952
imp 14953 89
+ 5072 14648
+ 14955 286
+ 5077 14643
+ 14957 288
= 14956 14958
imp 14959 89
all 14960
imp 14961 89
imp 14962 89
all 14963
imp 14964 89
imp 14965 89
imp 14954 14966
imp 14967 89
+ 5112 14631
+ 14969 286
+ 5117 14625
+ 14971 288
= 14970 14972
imp 14973 89
all 14974
imp 14975 89
imp 14976 89
all 14977
imp 14978 89
+ 5327 14643
+ 14980 288
= 6290 14981
imp 14982 89
all 14983
imp 14984 89
imp 14985 89
all 14986
imp 14987 89
imp 14988 89
imp 14979 14989
imp 14990 89
= 6304 14701
imp 14992 89
all 14993
imp 14994 89
imp 14995 89
all 14996
imp 14997 89
imp 14998 89
imp 14697 14999
imp 15000 89
imp 14991 15001
imp 13388 15002
+ 1440 14631
+ 15004 286
+ 1437 14625
+ 15006 288
= 15005 15007
imp 15008 89
all 15009
imp 15010 89
imp 15011 89
all 15012
imp 15013 89
imp 15014 6339
imp 15015 89
+ 1446 11653
+ 15017 288
= 6343 15018
imp 15019 89
all 15020
imp 15021 89
imp 15022 89
all 15023
imp 15024 89
imp 15025 89
imp 14736 15026
imp 15027 89
imp 15016 15028
imp 13433 15029
all 15030
+ 5144 14625
+ 15032 288
= 6360 15033
imp 15034 89
all 15035
imp 15036 89
imp 15037 89
all 15038
imp 15039 89
imp 15040 6381
imp 15041 89
= 6385 14769
imp 15043 89
all 15044
imp 15045 89
imp 15046 89
all 15047
imp 15048 89
+ 5607 11653
+ 15050 288
= 6394 15051
imp 15052 89
all 15053
imp 15054 89
imp 15055 89
all 15056
imp 15057 89
imp 15058 89
imp 15049 15059
imp 15060 89
imp 15042 15061
imp 13472 15062
all 15063
all 15064
+ 5678 11653
+ 15066 288
= 6448 15067
imp 15068 89
all 15069
imp 15070 89
imp 15071 89
all 15072
imp 15073 89
imp 15074 89
imp 6446 15075
imp 15076 89
imp 6435 15077
imp 13517 15078
all 15079
all 15080
all 15081
= 6501 13547
imp 15083 89
all 15084
imp 15085 89
imp 15086 89
all 15087
imp 15088 89
imp 15089 89
imp 6499 15090
imp 15091 89
imp 6488 15092
imp 13545 15093
all 15094
all 15095
all 15096
all 15097
imp 6541 13584
imp 15099 89
imp 6530 15100
imp 13574 15101
all 15102
all 15103
all 15104
all 15105
all 15106
imp 6570 13614
imp 15108 89
imp 6561 15109
imp 13604 15110
all 15111
all 15112
all 15113
all 15114
all 15115
all 15116
spec 13656 5254 13691
spec 15117 5252 15118
spec 15107 5217 15119
spec 15098 5175 15120
spec 15082 14625 15121
spec 15065 14631 15122
spec 15031 14643 15123
spec 15003 14648 15124
mp 13378 15125 13713
+ 14629 885
+ 5407 15127
+ 5112 15128
+ 15129 286
+ 1786 892
+ 5414 15131
+ 5117 15132
+ 15133 288
= 15130 15134
imp 15135 89
all 15136
imp 15137 89
imp 15138 89
all 15139
imp 15140 89
+ 15131 5407
+ 15142 15127
+ 5129 15143
+ 15144 286
+ 15127 5414
+ 15146 15131
+ 5327 15147
+ 15148 288
= 15145 15149
imp 15150 89
all 15151
imp 15152 89
imp 15153 89
all 15154
imp 15155 89
imp 15156 89
imp 15141 15157
imp 15158 89
imp 11524 15159
imp 6612 15160
+ 5407 886
+ 1440 15162
+ 15163 286
+ 5414 893
+ 1437 15165
+ 15166 288
= 15164 15167
imp 15168 89
all 15169
imp 15170 89
imp 15171 89
all 15172
imp 15173 89
+ 893 5407
+ 15175 886
+ 1449 15176
+ 15177 286
+ 886 5414
+ 15179 893
+ 1445 15180
+ 15181 288
= 15178 15182
imp 15183 89
all 15184
imp 15185 89
imp 15186 89
all 15187
imp 15188 89
imp 15189 89
imp 15174 15190
imp 15191 89
imp 10603 15192
imp 6612 15193
all 15194
+ 10667 886
+ 5149 15196
+ 15197 286
+ 10662 893
+ 5144 15199
+ 15200 288
= 15198 15201
imp 15202 89
all 15203
imp 15204 89
imp 15205 89
all 15206
imp 15207 89
+ 893 10667
+ 15209 886
+ 5154 15210
+ 15211 286
+ 886 10662
+ 15213 893
+ 5606 15214
+ 15215 288
= 15212 15216
imp 15217 89
all 15218
imp 15219 89
imp 15220 89
all 15221
imp 15222 89
imp 15223 89
imp 15208 15224
imp 15225 89
imp 10647 15226
imp 6612 15227
all 15228
all 15229
spec 6759 0 7317
spec 15230 0 15231
spec 15195 51 15232
spec 15161 0 15233
mp 6612 15234 7345
mp 11522 15235 11553
mp 14968 15126 15236
mp 14686 14943 15237
+ 14627 1733
= 15239 14634
imp 15240 89
all 15241
imp 15242 89
spec 14639 0 1480
+ 14633 4983
= 15239 15245
spec 15241 51 1480
= 15239 1
= 1 15245
= 15245 1
= 15245 8682
= 14633 1
= 14633 4461
= 14632 1
= 14632 2
= 14631 1
+ 0 14630
= 15257 2
= 14630 1
= 14630 7399
spec 49 51 1480
refl 14630
law 15262
subst 15260 14629 0 15261 15263
subst 15259 7392 2830 7398 15264
subst 15259 2830 0 2921 15265
refl 15257
law 15267
subst 15258 14630 0 15266 15268
+ 1 14630
= 14631 15270
refl 14631
law 15272
subst 15271 5407 0 7471 15273
subst 15256 15257 2830 15269 15274
subst 15256 2830 0 2921 15275
refl 14632
law 15277
subst 15255 14631 0 15276 15278
subst 15254 2830 0 2921 15279
refl 14633
law 15281
subst 15253 14632 0 15280 15282
subst 15252 2830 0 2921 15283
refl 15245
law 15285
subst 15251 14633 0 15284 15286
subst 15250 4984 4990 5022 15287
subst 15250 4990 1745 4991 15288
subst 15249 15245 1745 15289 15286
= 15239 1917
= 14627 1
= 14627 4461
= 14626 1
+ 1578 14625
= 15295 1754
= 14625 1
+ 0 14624
= 15298 2
= 14624 1
+ 51 5406
= 15301 221
refl 15301
law 15303
subst 15302 5406 0 7402 15304
= 14624 7419
refl 14624
law 15307
subst 15306 1786 51 1791 15308
subst 15300 15301 1583 15305 15309
subst 15300 1583 51 1587 15310
refl 15298
law 15312
subst 15299 14624 51 15311 15313
+ 1 14624
= 14625 15315
refl 14625
law 15317
subst 15316 5414 0 7407 15318
subst 15297 15298 6600 15314 15319
subst 15297 6600 51 14206 15320
refl 15295
law 15322
subst 15296 14625 51 15321 15323
+ 1 14625
= 14626 15325
refl 14626
law 15327
subst 15326 273 1578 1596 15328
subst 15294 15295 1857 15324 15329
subst 15294 1857 1745 1858 15330
refl 14627
law 15332
subst 15293 14626 1745 15331 15333
subst 15292 2059 1745 2063 15334
refl 15239
law 15336
subst 15291 14627 1745 15335 15337
subst 15248 5025 2059 5029 15338
subst 15248 2059 1745 2063 15339
subst 15248 1745 15245 15290 15340
mp 15246 15247 15341
intro 15342
mp 15243 15244 15343
intro 15344
mp 14641 1480 15345
+ 14645 1733
= 15347 14651
imp 15348 89
all 15349
imp 15350 89
spec 14656 0 1480
+ 14650 1733
= 15347 15353
spec 15349 0 1480
= 15347 1
= 1 15353
= 15353 1
+ 51 1733
= 15359 221
refl 15359
law 15361
subst 15360 1733 0 1913 15362
= 15353 1917
= 14650 1
= 14650 4461
= 14649 1
= 14649 2
= 14648 1
+ 51 14630
= 15370 221
refl 15370
law 15372
subst 15371 14630 0 15266 15373
= 14648 15270
= 14647 1
+ 51 5407
= 15377 221
refl 15377
law 15379
subst 15378 5407 0 7471 15380
= 14647 7475
refl 14647
law 15383
subst 15382 14624 51 15311 15384
subst 15376 15377 1583 15381 15385
subst 15376 1583 51 1587 15386
refl 14648
law 15388
subst 15375 14647 51 15387 15389
subst 15369 15370 1583 15374 15390
subst 15369 1583 51 1587 15391
refl 14649
law 15393
subst 15368 14648 51 15392 15394
subst 15367 6600 51 14206 15395
refl 14650
law 15397
subst 15366 14649 51 15396 15398
subst 15365 1583 51 1587 15399
refl 15353
law 15401
subst 15364 14650 51 15400 15402
subst 15358 15359 1583 15363 15403
subst 15358 1583 51 1587 15404
subst 15357 15353 51 15405 15402
= 15347 1917
= 14645 1
= 14645 4461
= 14644 1
= 14644 2
= 14643 1
= 14643 15315
= 14642 1
= 14642 7411
refl 14642
law 15416
subst 15415 14630 0 15266 15417
subst 15414 11300 2830 11304 15418
subst 15414 2830 0 2921 15419
refl 14643
law 15421
subst 15413 14642 0 15420 15422
subst 15412 15298 6600 15314 15423
subst 15412 6600 51 14206 15424
refl 14644
law 15426
subst 15411 14643 51 15425 15427
subst 15410 6600 51 14206 15428
refl 14645
law 15430
subst 15409 14644 51 15429 15431
subst 15408 1583 51 1587 15432
refl 15347
law 15434
subst 15407 14645 51 15433 15435
subst 15356 15359 1583 15363 15436
subst 15356 1583 51 1587 15437
subst 15356 51 15353 15406 15438
mp 15354 15355 15439
intro 15440
mp 15351 15352 15441
intro 15442
mp 14658 15346 15443
intro 15444
mp 14661 15238 15445
mp 5090 5402 15446
intro 15447
intro 15448
mp 1469 1480 15449
intro 15450
mp 411 14623 15451
intro 15452
dne 15453
intro 15454
mp 421 15455 5052
mp 1469 1480 15456
intro 15457
mp 401 15458 11707
intro 15459
dne 15460
intro 15461
mp 422 15462 7661
mp 1469 1480 15463
intro 15464
mp 1546 14496 15465
intro 15466
dne 15467
intro 15468
mp 1567 15469 11745
mp 1469 1480 15470
intro 15471
mp 1524 13035 15472
intro 15473
dne 15474
intro 15475
= 4309 393
imp 15477 89
all 15478
imp 15479 89
imp 15480 89
all 15481
imp 15482 89
imp 15483 89
= 4309 403
imp 15485 89
all 15486
imp 15487 89
imp 15488 89
all 15489
imp 15490 89
imp 15491 89
= 4309 413
imp 15493 89
all 15494
imp 15495 89
imp 15496 89
all 15497
imp 15498 89
imp 15492 15499
imp 15484 15500
spec 423 318 1480
spec 15501 132 15502
mp 1545 15476 15503
intro 15504
mp 1502 1480 1480
mp 1511 15505 15506
mp 1469 1480 15507
intro 15508
+ 4471 2200
+ 2186 15510
+ 2188 15510
= 15512 1
+ 2208 15510
+ 2223 15510
= 15515 2677
= 15510 1
+ 1745 2200
= 15518 1943
refl 15518
law 15520
subst 15519 2200 1746 2799 15521
= 15510 2803
refl 15510
law 15524
subst 15523 4471 1745 4478 15525
subst 15517 15518 2769 15522 15526
subst 15517 2769 1749 2779 15527
refl 15514
law 15529
subst 15516 15510 1749 15528 15530
+ 1 15510
= 15512 15532
refl 15511
law 15534
subst 15533 2186 2208 2756 15535
subst 15513 15514 11908 15531 15536
subst 15513 11908 2215 11943 15537
subst 15513 2215 11902 11957 15538
+ 1354 15510
+ 15540 288
= 287 15541
imp 15542 89
all 15543
imp 15544 89
imp 15545 89
all 15546
imp 15547 89
+ 659 4471
+ 15549 288
= 2946 15550
imp 15551 89
all 15552
imp 15553 89
imp 15554 89
all 15555
imp 15556 89
imp 15557 2967
imp 15558 89
+ 655 4471
+ 15560 288
= 2971 15561
imp 15562 89
all 15563
imp 15564 89
imp 15565 89
all 15566
imp 15567 89
imp 15568 2992
imp 15569 89
= 2997 15541
imp 15571 89
all 15572
imp 15573 89
imp 15574 89
all 15575
imp 15576 89
imp 15570 15577
+ 1367 4471
+ 15579 288
= 3007 15580
imp 15581 89
all 15582
imp 15583 89
imp 15584 89
all 15585
imp 15586 89
imp 15587 3028
imp 15588 89
+ 4471 117
+ 2120 15590
+ 15591 288
= 3032 15592
imp 15593 89
all 15594
imp 15595 89
imp 15596 89
all 15597
imp 15598 89
imp 15589 15599
all 15600
+ 1369 4471
+ 15602 288
= 3046 15603
imp 15604 89
all 15605
imp 15606 89
imp 15607 89
all 15608
imp 15609 89
imp 15610 3067
imp 15611 89
+ 2142 15590
+ 15613 288
= 3071 15614
imp 15615 89
all 15616
imp 15617 89
imp 15618 89
all 15619
imp 15620 89
imp 15612 15621
all 15622
all 15623
spec 3125 4471 3233
spec 15624 2830 15625
spec 15601 2200 15626
spec 15578 2830 15627
imp 12076 3277
imp 15629 89
imp 12103 3301
imp 15631 89
imp 15568 3337
imp 15633 89
imp 3326 15634
imp 15632 15635
imp 12131 3353
imp 15637 89
imp 15587 3379
imp 15639 89
imp 3366 15640
imp 15638 15641
all 15642
imp 12160 3396
imp 15644 89
= 3421 15603
imp 15646 89
all 15647
imp 15648 89
imp 15649 89
all 15650
imp 15651 89
imp 15652 3440
imp 15653 89
imp 3418 15654
imp 15645 15655
all 15656
all 15657
imp 12190 3458
imp 15659 89
+ 51 318
+ 2165 15661
+ 15662 288
= 3462 15663
imp 15664 89
all 15665
imp 15666 89
imp 15667 89
all 15668
imp 15669 89
imp 15670 3484
imp 15671 89
imp 705 15672
imp 15660 15673
all 15674
all 15675
all 15676
imp 12221 3503
imp 15678 89
+ 3084 15661
+ 15680 288
= 3529 15681
imp 15682 89
all 15683
imp 15684 89
imp 15685 89
all 15686
imp 15687 89
imp 15688 3550
imp 15689 89
imp 3527 15690
imp 15679 15691
all 15692
all 15693
all 15694
all 15695
imp 12253 3570
imp 15697 89
+ 3126 15661
+ 15699 288
= 3587 15700
imp 15701 89
all 15702
imp 15703 89
imp 15704 89
all 15705
imp 15706 89
imp 15707 3610
imp 15708 89
imp 3585 15709
imp 15698 15710
all 15711
all 15712
all 15713
all 15714
all 15715
= 3621 12279
imp 15717 89
all 15718
imp 15719 89
imp 15720 89
all 15721
imp 15722 89
imp 15723 3631
imp 15724 89
+ 3646 15661
+ 15726 288
= 3645 15727
imp 15728 89
all 15729
imp 15730 89
imp 15731 89
all 15732
imp 15733 89
imp 15734 3669
imp 15735 89
imp 3643 15736
imp 15725 15737
all 15738
all 15739
all 15740
all 15741
all 15742
all 15743
+ 734 51
+ 15745 288
= 3681 15746
imp 15747 89
all 15748
imp 15749 89
imp 15750 89
all 15751
imp 15752 89
imp 15753 3691
imp 15754 89
+ 788 15661
+ 15756 288
= 3695 15757
imp 15758 89
all 15759
imp 15760 89
imp 15761 89
all 15762
imp 15763 89
imp 15764 3716
imp 15765 89
imp 705 15766
imp 15755 15767
all 15768
all 15769
all 15770
all 15771
all 15772
all 15773
all 15774
+ 728 51
+ 15776 288
= 3729 15777
imp 15778 89
all 15779
imp 15780 89
imp 15781 89
all 15782
imp 15783 89
imp 15784 3748
imp 15785 89
+ 3754 15661
+ 15787 288
= 3753 15788
imp 15789 89
all 15790
imp 15791 89
imp 15792 89
all 15793
imp 15794 89
imp 15795 3777
imp 15796 89
imp 705 15797
imp 15786 15798
all 15799
all 15800
all 15801
all 15802
all 15803
all 15804
all 15805
all 15806
+ 731 51
+ 15808 288
= 3792 15809
imp 15810 89
all 15811
imp 15812 89
imp 15813 89
all 15814
imp 15815 89
imp 15816 3813
imp 15817 89
+ 3819 15661
+ 15819 288
= 3818 15820
imp 15821 89
all 15822
imp 15823 89
imp 15824 89
all 15825
imp 15826 89
imp 15827 3842
imp 15828 89
imp 705 15829
imp 15818 15830
all 15831
all 15832
all 15833
all 15834
all 15835
all 15836
all 15837
all 15838
all 15839
+ 3790 51
+ 15841 288
= 3858 15842
imp 15843 89
all 15844
imp 15845 89
imp 15846 89
all 15847
imp 15848 89
imp 15849 3879
imp 15850 89
+ 3885 15661
+ 15852 288
= 3884 15853
imp 15854 89
all 15855
imp 15856 89
imp 15857 89
all 15858
imp 15859 89
imp 15860 3908
imp 15861 89
imp 705 15862
imp 15851 15863
all 15864
all 15865
all 15866
all 15867
all 15868
all 15869
all 15870
all 15871
all 15872
all 15873
spec 3990 51 4202
spec 15874 0 15875
spec 15840 273 15876
spec 15807 0 15877
spec 15775 117 15878
spec 15744 17 15879
spec 15716 5 15880
spec 15696 1 15881
spec 15677 273 15882
spec 15658 0 15883
spec 15643 273 15884
spec 15636 0 15885
imp 12076 1501
imp 1501 12076
imp 15888 89
imp 15887 15889
spec 4240 51 4287
mp 15888 1480 1480
intro 15892
intro 15893
mp 15890 15891 15894
intro 15895
dne 15896
mp 1501 15897 1480
mp 12076 1480 15898
mp 3276 15899 4351
intro 15900
mp 15630 15886 15901
mp 3258 15902 4446
mp 15559 15628 15903
subst 15548 2832 2188 2944 15904
subst 2199 15511 11902 15539 15905
mp 11886 11899 15906
mp 1365 15907 1480
mp 11796 11877 15908
mp 11775 11788 15909
mp 11767 15910 12349
mp 1606 15911 4481
subst 279 51 0 15912 12353
mp 11752 11762 15913
intro 15914
dne 15915
intro 15916
mp 420 15917 4488
mp 1469 1480 15918
intro 15919
mp 411 15920 5047
intro 15921
dne 15922
intro 15923
mp 421 15924 5052
mp 1469 1480 15925
intro 15926
+ 4471 8841
+ 2186 15928
+ 2188 15928
= 15930 1
+ 2208 15928
+ 2223 15928
= 15933 2677
= 15928 1
= 15928 8924
refl 15928
law 15937
subst 15936 4471 1745 4478 15938
subst 15935 8913 8904 8923 15939
subst 15935 8904 1747 8912 15940
refl 15932
law 15942
subst 15934 15928 1747 15941 15943
+ 1 15928
= 15930 15945
refl 15929
law 15947
subst 15946 2186 2208 2756 15948
subst 15931 15932 8850 15944 15949
subst 15931 8850 2213 8885 15950
subst 15931 2213 8844 8899 15951
+ 1354 15928
+ 15953 288
= 287 15954
imp 15955 89
all 15956
imp 15957 89
imp 15958 89
all 15959
imp 15960 89
imp 15557 8960
imp 15962 89
imp 15568 8972
imp 15964 89
= 2997 15954
imp 15966 89
all 15967
imp 15968 89
imp 15969 89
all 15970
imp 15971 89
imp 15965 15972
spec 15601 8841 15626
spec 15973 2830 15974
imp 15568 9033
imp 15976 89
imp 6623 15977
imp 15632 15978
spec 15643 0 15884
spec 15979 0 15980
mp 15630 15981 15901
mp 6599 15982 7360
mp 15963 15975 15983
subst 15961 2832 2188 2944 15984
subst 2199 15929 8844 15952 15985
mp 8827 8840 15986
mp 1365 15987 1480
mp 8738 8818 15988
mp 1619 1641 15989
mp 1611 15990 4469
mp 1606 15991 4481
subst 281 273 0 15992 1598
mp 1568 1602 15993
intro 15994
dne 15995
mp 1469 1480 15996
intro 15997
mp 401 15927 15998
intro 15999
dne 16000
intro 16001
mp 422 16002 7661
intro 16003
mp 1565 16004 7664
mp 1469 1480 16005
intro 16006
+ 2186 11402
+ 2188 11402
= 16009 1
+ 2208 11402
+ 2223 11402
= 16012 2677
= 11402 1
subst 16014 8787 1747 8788 11406
refl 16011
law 16016
subst 16013 11402 1747 16015 16017
+ 1 11402
= 16009 16019
refl 16008
law 16021
subst 16020 2186 2208 2756 16022
subst 16010 16011 8850 16018 16023
subst 16010 8850 2213 8885 16024
subst 16010 2213 8844 8899 16025
+ 1354 11402
+ 16027 288
= 287 16028
imp 16029 89
all 16030
imp 16031 89
imp 16032 89
all 16033
imp 16034 89
+ 659 1578
+ 16036 288
= 2946 16037
imp 16038 89
all 16039
imp 16040 89
imp 16041 89
all 16042
imp 16043 89
imp 16044 8100
imp 16045 89
+ 655 1578
+ 16047 288
= 2971 16048
imp 16049 89
all 16050
imp 16051 89
imp 16052 89
all 16053
imp 16054 89
imp 16055 11460
imp 16056 89
= 2997 16028
imp 16058 89
all 16059
imp 16060 89
imp 16061 89
all 16062
imp 16063 89
imp 16057 16064
+ 1367 1578
+ 16066 288
= 3007 16067
imp 16068 89
all 16069
imp 16070 89
imp 16071 89
all 16072
imp 16073 89
imp 16074 3028
imp 16075 89
+ 1578 117
+ 2120 16077
+ 16078 288
= 3032 16079
imp 16080 89
all 16081
imp 16082 89
imp 16083 89
all 16084
imp 16085 89
imp 16076 16086
all 16087
+ 1369 1578
+ 16089 288
= 3046 16090
imp 16091 89
all 16092
imp 16093 89
imp 16094 89
all 16095
imp 16096 89
imp 16097 3067
imp 16098 89
+ 2142 16077
+ 16100 288
= 3071 16101
imp 16102 89
all 16103
imp 16104 89
imp 16105 89
all 16106
imp 16107 89
imp 16099 16108
all 16109
all 16110
spec 3125 1578 3233
spec 16111 2830 16112
spec 16088 4686 16113
spec 16065 2830 16114
imp 16055 8638
imp 16116 89
imp 8630 16117
imp 15632 16118
imp 16074 3379
imp 16120 89
imp 7730 16121
imp 15638 16122
all 16123
= 3421 16090
imp 16125 89
all 16126
imp 16127 89
imp 16128 89
all 16129
imp 16130 89
imp 16131 3440
imp 16132 89
imp 7751 16133
imp 15645 16134
all 16135
all 16136
spec 15677 51 15882
spec 16137 0 16138
spec 16124 51 16139
spec 16119 0 16140
mp 15630 16141 15901
mp 8628 16142 8667
mp 16046 16115 16143
subst 16035 2832 2188 2944 16144
subst 2199 16008 8844 16026 16145
mp 8827 8840 16146
mp 1365 16147 1480
mp 8738 8818 16148
mp 1619 1641 16149
mp 1611 16150 4469
mp 1606 16151 4481
subst 281 273 0 16152 1598
mp 1568 1602 16153
intro 16154
dne 16155
mp 1469 1480 16156
intro 16157
mp 411 7795 16158
intro 16159
dne 16160
intro 16161
mp 421 16162 5052
mp 1469 1480 16163
intro 16164
+ 1578 8841
+ 2186 16166
+ 2188 16166
= 16168 1
+ 2208 16166
+ 2223 16166
= 16171 2677
= 16166 1
= 16166 1754
refl 16166
law 16175
subst 16174 8841 1578 8920 16176
subst 16173 1779 1746 1780 16177
refl 16170
law 16179
subst 16172 16166 1746 16178 16180
+ 1 16166
= 16168 16182
refl 16167
law 16184
subst 16183 2186 2208 2756 16185
subst 16169 16170 12710 16181 16186
subst 16169 12710 2212 12745 16187
subst 16169 2212 12704 12759 16188
+ 1354 16166
+ 16190 288
= 287 16191
imp 16192 89
all 16193
imp 16194 89
imp 16195 89
all 16196
imp 16197 89
imp 16044 8960
imp 16199 89
imp 16055 8972
imp 16201 89
= 2997 16191
imp 16203 89
all 16204
imp 16205 89
imp 16206 89
all 16207
imp 16208 89
imp 16202 16209
spec 16088 8841 16113
spec 16210 2830 16211
imp 16055 9033
imp 16213 89
imp 9025 16214
imp 15632 16215
spec 16124 0 16139
spec 16216 0 16217
mp 15630 16218 15901
mp 9023 16219 9042
mp 16200 16212 16220
subst 16198 2832 2188 2944 16221
subst 2199 16167 12704 16189 16222
mp 12688 12701 16223
mp 1365 16224 1480
mp 12609 12679 16225
mp 11775 11788 16226
mp 11767 16227 12349
mp 1606 16228 4481
subst 279 51 0 16229 12353
mp 11752 11762 16230
intro 16231
dne 16232
mp 1469 1480 16233
intro 16234
mp 401 16165 16235
intro 16236
dne 16237
intro 16238
mp 422 16239 7661
mp 1469 1480 16240
intro 16241
mp 1556 16007 16242
intro 16243
dne 16244
intro 16245
mp 1566 16246 9070
mp 1469 1480 16247
intro 16248
+ 1583 2200
+ 2186 16250
+ 2188 16250
= 16252 1
+ 2208 16250
+ 2223 16250
= 16255 2677
= 16250 1
+ 51 2200
= 16258 221
refl 16258
law 16260
subst 16259 2200 1746 2799 16261
= 16250 2803
refl 16250
law 16264
subst 16263 1583 51 1587 16265
subst 16257 16258 1747 16262 16266
refl 16254
law 16268
subst 16256 16250 1747 16267 16269
+ 1 16250
= 16252 16271
refl 16251
law 16273
subst 16272 2186 2208 2756 16274
subst 16253 16254 8850 16270 16275
subst 16253 8850 2213 8885 16276
subst 16253 2213 8844 8899 16277
+ 1354 16250
+ 16279 288
= 287 16280
imp 16281 89
all 16282
imp 16283 89
imp 16284 89
all 16285
imp 16286 89
+ 659 1583
+ 16288 288
= 2946 16289
imp 16290 89
all 16291
imp 16292 89
imp 16293 89
all 16294
imp 16295 89
imp 16296 2967
imp 16297 89
+ 655 1583
+ 16299 288
= 2971 16300
imp 16301 89
all 16302
imp 16303 89
imp 16304 89
all 16305
imp 16306 89
imp 16307 2992
imp 16308 89
= 2997 16280
imp 16310 89
all 16311
imp 16312 89
imp 16313 89
all 16314
imp 16315 89
imp 16309 16316
+ 1367 1583
+ 16318 288
= 3007 16319
imp 16320 89
all 16321
imp 16322 89
imp 16323 89
all 16324
imp 16325 89
imp 16326 3028
imp 16327 89
+ 1583 117
+ 2120 16329
+ 16330 288
= 3032 16331
imp 16332 89
all 16333
imp 16334 89
imp 16335 89
all 16336
imp 16337 89
imp 16328 16338
all 16339
+ 1369 1583
+ 16341 288
= 3046 16342
imp 16343 89
all 16344
imp 16345 89
imp 16346 89
all 16347
imp 16348 89
imp 16349 3067
imp 16350 89
+ 2142 16329
+ 16352 288
= 3071 16353
imp 16354 89
all 16355
imp 16356 89
imp 16357 89
all 16358
imp 16359 89
imp 16351 16360
all 16361
all 16362
spec 3125 1583 3233
spec 16363 2830 16364
spec 16340 2200 16365
spec 16317 2830 16366
imp 16307 3337
imp 16368 89
imp 10558 16369
imp 15632 16370
imp 16326 3379
imp 16372 89
imp 10603 16373
imp 15638 16374
all 16375
= 3421 16342
imp 16377 89
all 16378
imp 16379 89
imp 16380 89
all 16381
imp 16382 89
imp 16383 3440
imp 16384 89
imp 10647 16385
imp 15645 16386
all 16387
all 16388
spec 15677 0 15882
spec 16389 0 16390
spec 16376 273 16391
spec 16371 0 16392
mp 15630 16393 15901
mp 10527 16394 11193
mp 16298 16367 16395
subst 16287 2832 2188 2944 16396
subst 2199 16251 8844 16278 16397
mp 8827 8840 16398
mp 1365 16399 1480
mp 8738 8818 16400
mp 1619 1641 16401
mp 1611 16402 4469
mp 1606 16403 4481
subst 281 273 0 16404 1598
mp 1568 1602 16405
intro 16406
dne 16407
intro 16408
mp 420 16409 4488
mp 1469 1480 16410
intro 16411
+ 1583 4686
+ 2186 16413
+ 2188 16413
= 16415 1
+ 2208 16413
+ 2223 16413
= 16418 2677
= 16413 1
+ 51 4686
= 16421 221
refl 16421
law 16423
subst 16422 4686 1745 4794 16424
= 16413 4798
refl 16413
law 16427
subst 16426 1583 51 1587 16428
subst 16420 16421 1746 16425 16429
refl 16417
law 16431
subst 16419 16413 1746 16430 16432
+ 1 16413
= 16415 16434
refl 16414
law 16436
subst 16435 2186 2208 2756 16437
subst 16416 16417 12710 16433 16438
subst 16416 12710 2212 12745 16439
subst 16416 2212 12704 12759 16440
+ 1354 16413
+ 16442 288
= 287 16443
imp 16444 89
all 16445
imp 16446 89
imp 16447 89
all 16448
imp 16449 89
imp 16296 8100
imp 16451 89
imp 16307 11460
imp 16453 89
= 2997 16443
imp 16455 89
all 16456
imp 16457 89
imp 16458 89
all 16459
imp 16460 89
imp 16454 16461
spec 16340 4686 16365
spec 16462 2830 16463
imp 16307 8638
imp 16465 89
imp 11524 16466
imp 15632 16467
spec 16376 51 16391
spec 16468 0 16469
mp 15630 16470 15901
mp 11522 16471 11553
mp 16452 16464 16472
subst 16450 2832 2188 2944 16473
subst 2199 16414 12704 16441 16474
mp 12688 12701 16475
mp 1365 16476 1480
mp 12609 12679 16477
mp 11775 11788 16478
mp 11767 16479 12349
mp 1606 16480 4481
subst 279 51 0 16481 12353
mp 11752 11762 16482
intro 16483
dne 16484
mp 1469 1480 16485
intro 16486
mp 411 16412 16487
intro 16488
dne 16489
intro 16490
mp 421 16491 5052
mp 1469 1480 16492
intro 16493
mp 401 16494 11707
intro 16495
dne 16496
intro 16497
mp 422 16498 7661
mp 1469 1480 16499
intro 16500
mp 1546 16249 16501
intro 16502
dne 16503
intro 16504
mp 1567 16505 11745
intro 16506
mp 1543 16507 11748
mp 1469 1480 16508
intro 16509
+ 4471 0
+ 16511 286
= 16512 8071
imp 16513 89
all 16514
imp 16515 89
imp 16516 89
all 16517
imp 16518 89
imp 16519 89
imp 16519 16520
imp 16521 89
imp 15557 12020
imp 16523 89
= 8113 12024
imp 16525 89
all 16526
imp 16527 89
imp 16528 89
all 16529
imp 16530 89
imp 16531 89
imp 15568 16532
imp 16533 89
+ 4471 17
+ 16535 286
= 16536 8071
imp 16537 89
all 16538
imp 16539 89
imp 16540 89
all 16541
imp 16542 89
imp 16543 89
imp 16519 16544
imp 16545 89
imp 16546 8155
imp 16534 16547
imp 15557 89
imp 15587 16549
imp 16550 89
= 16536 8171
imp 16552 89
all 16553
imp 16554 89
imp 16555 89
all 16556
imp 16557 89
imp 16558 89
imp 16519 16559
imp 16560 89
imp 16561 8190
imp 16551 16562
all 16563
= 8195 15603
imp 16565 89
all 16566
imp 16567 89
imp 16568 89
all 16569
imp 16570 89
imp 15568 89
imp 16571 16572
imp 16573 89
+ 4471 132
+ 16575 286
= 16576 8071
imp 16577 89
all 16578
imp 16579 89
imp 16580 89
all 16581
imp 16582 89
imp 16583 16559
imp 16584 89
imp 16585 8228
imp 16574 16586
all 16587
all 16588
+ 2165 4471
+ 16590 288
= 8234 16591
imp 16592 89
all 16593
imp 16594 89
imp 16595 89
all 16596
imp 16597 89
imp 15587 89
imp 16598 16599
imp 16600 89
= 16576 8248
imp 16602 89
all 16603
imp 16604 89
imp 16605 89
all 16606
imp 16607 89
imp 16608 16559
imp 16609 89
imp 16610 3109
imp 16601 16611
all 16612
all 16613
all 16614
+ 3084 4471
+ 16616 288
= 8264 16617
imp 16618 89
all 16619
imp 16620 89
imp 16621 89
all 16622
imp 16623 89
= 8275 15603
imp 16625 89
all 16626
imp 16627 89
imp 16628 89
all 16629
imp 16630 89
imp 16631 89
imp 16624 16632
imp 16633 89
= 16536 695
imp 16635 89
all 16636
imp 16637 89
imp 16638 89
all 16639
imp 16640 89
imp 16641 89
imp 16608 16642
imp 16643 89
imp 16644 8307
imp 16634 16645
all 16646
all 16647
all 16648
all 16649
+ 3126 4471
+ 16651 288
= 8315 16652
imp 16653 89
all 16654
imp 16655 89
imp 16656 89
all 16657
imp 16658 89
imp 16659 8335
imp 16660 89
imp 16608 703
imp 16662 89
imp 16663 8353
imp 16661 16664
all 16665
all 16666
all 16667
all 16668
all 16669
+ 3168 4471
+ 16671 288
= 8362 16672
imp 16673 89
all 16674
imp 16675 89
imp 16676 89
all 16677
imp 16678 89
imp 16679 8382
imp 16680 89
= 16576 684
imp 16682 89
all 16683
imp 16684 89
imp 16685 89
all 16686
imp 16687 89
imp 16688 703
imp 16689 89
imp 16690 8416
imp 16681 16691
all 16692
all 16693
all 16694
all 16695
all 16696
all 16697
spec 8484 4471 8618
spec 16698 2830 16699
spec 16670 4471 16700
spec 16650 2830 16701
spec 16615 0 16702
spec 16589 0 16703
spec 16564 0 16704
spec 16548 0 16705
imp 12076 12045
imp 16707 89
imp 12103 12055
imp 16709 89
imp 15568 12065
imp 16711 89
imp 3326 16712
imp 16710 16713
imp 12131 12077
imp 16715 89
imp 15587 12089
imp 16717 89
imp 3366 16718
imp 16716 16719
all 16720
imp 12160 12104
imp 16722 89
imp 15652 12116
imp 16724 89
imp 3418 16725
imp 16723 16726
all 16727
all 16728
imp 12190 12132
imp 16730 89
imp 15670 12144
imp 16732 89
imp 705 16733
imp 16731 16734
all 16735
all 16736
all 16737
imp 12221 12161
imp 16739 89
imp 15688 12173
imp 16741 89
imp 3527 16742
imp 16740 16743
all 16744
all 16745
all 16746
all 16747
imp 12253 12191
imp 16749 89
imp 15707 12203
imp 16751 89
imp 3585 16752
imp 16750 16753
all 16754
all 16755
all 16756
all 16757
all 16758
imp 15723 12222
imp 16760 89
imp 15734 12234
imp 16762 89
imp 3643 16763
imp 16761 16764
all 16765
all 16766
all 16767
all 16768
all 16769
all 16770
imp 15753 12254
imp 16772 89
imp 15764 12266
imp 16774 89
imp 705 16775
imp 16773 16776
all 16777
all 16778
all 16779
all 16780
all 16781
all 16782
all 16783
imp 15784 12287
imp 16785 89
imp 15795 12299
imp 16787 89
imp 705 16788
imp 16786 16789
all 16790
all 16791
all 16792
all 16793
all 16794
all 16795
all 16796
all 16797
spec 15840 51 15876
spec 16798 0 16799
spec 16784 117 16800
spec 16771 17 16801
spec 16759 5 16802
spec 16748 1 16803
spec 16738 273 16804
spec 16729 0 16805
spec 16721 273 16806
spec 16714 0 16807
mp 7728 15899 12333
intro 16809
mp 16708 16808 16810
mp 3258 16811 4446
mp 16524 16706 16812
+ 16511 1733
= 16814 8071
imp 16815 89
all 16816
imp 16817 89
spec 16517 0 1480
= 16814 8676
spec 16816 51 1480
= 16814 1
= 16814 1917
= 16511 1
= 16511 4461
refl 16511
law 16826
subst 16825 4471 1745 4478 16827
subst 16824 2059 1745 2063 16828
refl 16814
law 16830
subst 16823 16511 1745 16829 16831
subst 16822 5025 2059 5029 16832
subst 16822 2059 1745 2063 16833
subst 16822 1745 8676 8695 16834
mp 16820 16821 16835
intro 16836
mp 16818 16819 16837
intro 16838
mp 16519 1480 16839
mp 16519 16840 16839
intro 16841
mp 16522 16813 16842
mp 7818 8067 16843
mp 1389 1480 16844
intro 16845
dne 16846
intro 16847
intro 16848
mp 420 16849 4488
mp 1469 1480 16850
intro 16851
mp 411 16852 5047
intro 16853
dne 16854
intro 16855
mp 421 16856 5052
mp 1469 1480 16857
intro 16858
+ 4471 1583
+ 2186 16860
+ 2188 16860
= 16862 1
+ 2208 16860
+ 2223 16860
= 16865 2677
= 16860 1
= 16860 12382
refl 16860
law 16869
subst 16868 4471 1745 4478 16870
subst 16867 12764 1934 12768 16871
subst 16867 1934 1746 1948 16872
refl 16864
law 16874
subst 16866 16860 1746 16873 16875
+ 1 16860
= 16862 16877
refl 16861
law 16879
subst 16878 2186 2208 2756 16880
subst 16863 16864 12710 16876 16881
subst 16863 12710 2212 12745 16882
subst 16863 2212 12704 12759 16883
+ 1354 16860
+ 16885 288
= 287 16886
imp 16887 89
all 16888
imp 16889 89
imp 16890 89
all 16891
imp 16892 89
imp 15557 12418
imp 16894 89
imp 15568 12430
imp 16896 89
= 2997 16886
imp 16898 89
all 16899
imp 16900 89
imp 16901 89
all 16902
imp 16903 89
imp 16897 16904
spec 15601 1583 15626
spec 16905 2830 16906
imp 15568 12450
imp 16908 89
imp 6623 16909
imp 16710 16910
spec 16721 0 16806
spec 16911 0 16912
mp 16708 16913 16810
mp 6599 16914 7360
mp 16895 16907 16915
subst 16893 2832 2188 2944 16916
subst 2199 16861 12704 16884 16917
mp 12688 12701 16918
mp 1365 16919 1480
mp 12609 12679 16920
mp 11775 11788 16921
mp 11767 16922 12349
mp 1606 16923 4481
subst 279 51 0 16924 12353
mp 11752 11762 16925
intro 16926
dne 16927
mp 1469 1480 16928
intro 16929
mp 401 16859 16930
intro 16931
dne 16932
intro 16933
mp 422 16934 7661
intro 16935
mp 1565 16936 7664
mp 1469 1480 16937
intro 16938
+ 2186 1779
+ 2188 1779
= 16941 1
+ 2208 1779
+ 2223 1779
= 16944 2677
refl 16943
law 16946
subst 16945 1779 1746 1780 16947
+ 1 1779
= 16941 16949
refl 16940
law 16951
subst 16950 2186 2208 2756 16952
subst 16942 16943 12710 16948 16953
subst 16942 12710 2212 12745 16954
subst 16942 2212 12704 12759 16955
+ 1354 1779
+ 16957 288
= 287 16958
imp 16959 89
all 16960
imp 16961 89
imp 16962 89
all 16963
imp 16964 89
imp 16044 12526
imp 16966 89
imp 16055 12538
imp 16968 89
= 2997 16958
imp 16970 89
all 16971
imp 16972 89
imp 16973 89
all 16974
imp 16975 89
imp 16969 16976
spec 16088 1578 16113
spec 16977 2830 16978
imp 16055 12558
imp 16980 89
imp 8630 16981
imp 16710 16982
imp 16074 12089
imp 16984 89
imp 7730 16985
imp 16716 16986
all 16987
imp 16131 12116
imp 16989 89
imp 7751 16990
imp 16723 16991
all 16992
all 16993
spec 16738 51 16804
spec 16994 0 16995
spec 16988 51 16996
spec 16983 0 16997
mp 16708 16998 16810
mp 8628 16999 8667
mp 16967 16979 17000
subst 16965 2832 2188 2944 17001
subst 2199 16940 12704 16956 17002
mp 12688 12701 17003
mp 1365 17004 1480
mp 12609 12679 17005
mp 11775 11788 17006
mp 11767 17007 12349
mp 1606 17008 4481
subst 279 51 0 17009 12353
mp 11752 11762 17010
intro 17011
dne 17012
mp 1469 1480 17013
intro 17014
mp 411 7795 17015
intro 17016
dne 17017
intro 17018
mp 421 17019 5052
mp 1469 1480 17020
intro 17021
+ 14630 5407
+ 51 17023
+ 17024 0
+ 17025 286
+ 14624 5414
+ 0 17027
+ 17028 0
+ 17029 288
= 17026 17030
imp 17031 89
all 17032
imp 17033 89
imp 17034 89
all 17035
imp 17036 89
+ 5414 14630
+ 17038 5407
+ 51 17039
+ 17040 0
+ 17041 286
+ 5407 14624
+ 17043 5414
+ 0 17044
+ 17045 0
+ 17046 288
= 17042 17047
imp 17048 89
all 17049
imp 17050 89
imp 17051 89
all 17052
imp 17053 89
imp 17054 89
imp 17037 17055
imp 17056 89
+ 5057 17028
+ 17058 286
+ 5061 17024
+ 17060 288
= 17059 17061
imp 17062 89
all 17063
imp 17064 89
imp 17065 89
all 17066
imp 17067 89
+ 5073 17045
+ 17069 286
+ 5078 17040
+ 17071 288
= 17070 17072
imp 17073 89
all 17074
imp 17075 89
imp 17076 89
all 17077
imp 17078 89
imp 17079 89
imp 17068 17080
imp 17081 89
+ 5113 17028
+ 17083 286
+ 5118 17024
+ 17085 288
= 17084 17086
imp 17087 89
all 17088
imp 17089 89
imp 17090 89
all 17091
imp 17092 89
+ 5130 17045
+ 17094 286
+ 5328 17040
+ 17096 288
= 17095 17097
imp 17098 89
all 17099
imp 17100 89
imp 17101 89
all 17102
imp 17103 89
imp 17104 89
imp 17093 17105
imp 17106 89
+ 17040 17
+ 17108 286
= 17109 17047
imp 17110 89
all 17111
imp 17112 89
imp 17113 89
all 17114
imp 17115 89
imp 17116 89
imp 17037 17117
imp 17118 89
imp 17119 5528
imp 17107 17120
+ 1441 17028
+ 17122 286
+ 1438 17024
+ 17124 288
= 17123 17125
imp 17126 89
all 17127
imp 17128 89
imp 17129 89
all 17130
imp 17131 89
+ 1450 17045
+ 17133 286
+ 1446 17040
+ 17135 288
= 17134 17136
imp 17137 89
all 17138
imp 17139 89
imp 17140 89
all 17141
imp 17142 89
imp 17143 89
imp 17132 17144
imp 17145 89
+ 17045 117
+ 17147 288
= 17109 17148
imp 17149 89
all 17150
imp 17151 89
imp 17152 89
all 17153
imp 17154 89
imp 17155 89
imp 17037 17156
imp 17157 89
imp 17158 5588
imp 17146 17159
all 17160
+ 5150 17028
+ 17162 286
+ 5145 17024
+ 17164 288
= 17163 17165
imp 17166 89
all 17167
imp 17168 89
imp 17169 89
all 17170
imp 17171 89
+ 5155 17045
+ 17173 286
+ 5607 17040
+ 17175 288
= 17174 17176
imp 17177 89
all 17178
imp 17179 89
imp 17180 89
all 17181
imp 17182 89
imp 17183 89
imp 17172 17184
imp 17185 89
+ 17024 132
+ 17187 286
= 17188 17030
imp 17189 89
all 17190
imp 17191 89
imp 17192 89
all 17193
imp 17194 89
imp 17195 17156
imp 17196 89
imp 17197 5655
imp 17186 17198
all 17199
all 17200
+ 5197 17028
+ 17202 286
+ 5192 17024
+ 17204 288
= 17203 17205
imp 17206 89
all 17207
imp 17208 89
imp 17209 89
all 17210
imp 17211 89
+ 5673 17045
+ 17213 286
+ 5678 17040
+ 17215 288
= 17214 17216
imp 17217 89
all 17218
imp 17219 89
imp 17220 89
all 17221
imp 17222 89
imp 17223 89
imp 17212 17224
imp 17225 89
+ 17028 318
+ 17227 288
= 17188 17228
imp 17229 89
all 17230
imp 17231 89
imp 17232 89
all 17233
imp 17234 89
imp 17235 17156
imp 17236 89
imp 17237 5726
imp 17226 17238
all 17239
all 17240
all 17241
+ 5232 17028
+ 17243 286
+ 5737 17024
+ 17245 288
= 17244 17246
imp 17247 89
all 17248
imp 17249 89
imp 17250 89
all 17251
imp 17252 89
+ 5754 17040
+ 17254 288
= 5751 17255
imp 17256 89
all 17257
imp 17258 89
imp 17259 89
all 17260
imp 17261 89
imp 17262 89
imp 17253 17263
imp 17264 89
= 17109 695
imp 17266 89
all 17267
imp 17268 89
imp 17269 89
all 17270
imp 17271 89
imp 17272 89
imp 17235 17273
imp 17274 89
imp 17275 5801
imp 17265 17276
all 17277
all 17278
all 17279
all 17280
+ 5811 17028
+ 17282 286
+ 5817 17024
+ 17284 288
= 17283 17285
imp 17286 89
all 17287
imp 17288 89
imp 17289 89
all 17290
imp 17291 89
imp 17292 5844
imp 17293 89
imp 17235 703
imp 17295 89
imp 17296 5873
imp 17294 17297
all 17298
all 17299
all 17300
all 17301
all 17302
+ 5890 17024
+ 17304 288
= 5886 17305
imp 17306 89
all 17307
imp 17308 89
imp 17309 89
all 17310
imp 17311 89
imp 17312 5917
imp 17313 89
= 17188 684
imp 17315 89
all 17316
imp 17317 89
imp 17318 89
all 17319
imp 17320 89
imp 17321 703
imp 17322 89
imp 17323 5953
imp 17314 17324
all 17325
all 17326
all 17327
all 17328
all 17329
all 17330
spec 6034 17024 6244
spec 17331 17028 17332
spec 17303 17040 17333
spec 17281 17045 17334
spec 17242 0 17335
spec 17201 0 17336
spec 17161 0 17337
spec 17121 0 17338
+ 5056 17027
+ 17340 286
+ 5060 17023
+ 17342 288
= 17341 17343
imp 17344 89
all 17345
imp 17346 89
imp 17347 89
all 17348
imp 17349 89
+ 5072 17044
+ 17351 286
+ 5077 17039
+ 17353 288
= 17352 17354
imp 17355 89
all 17356
imp 17357 89
imp 17358 89
all 17359
imp 17360 89
imp 17361 89
imp 17350 17362
imp 17363 89
+ 5112 17027
+ 17365 286
+ 5117 17023
+ 17367 288
= 17366 17368
imp 17369 89
all 17370
imp 17371 89
imp 17372 89
all 17373
imp 17374 89
+ 5327 17039
+ 17376 288
= 6290 17377
imp 17378 89
all 17379
imp 17380 89
imp 17381 89
all 17382
imp 17383 89
imp 17384 89
imp 17375 17385
imp 17386 89
= 6304 17097
imp 17388 89
all 17389
imp 17390 89
imp 17391 89
all 17392
imp 17393 89
imp 17394 89
imp 17093 17395
imp 17396 89
imp 17387 17397
imp 16710 17398
+ 1440 17027
+ 17400 286
+ 1437 17023
+ 17402 288
= 17401 17403
imp 17404 89
all 17405
imp 17406 89
imp 17407 89
all 17408
imp 17409 89
imp 17410 6339
imp 17411 89
+ 1446 4704
+ 17413 288
= 6343 17414
imp 17415 89
all 17416
imp 17417 89
imp 17418 89
all 17419
imp 17420 89
imp 17421 89
imp 17132 17422
imp 17423 89
imp 17412 17424
imp 16716 17425
all 17426
+ 5144 17023
+ 17428 288
= 6360 17429
imp 17430 89
all 17431
imp 17432 89
imp 17433 89
all 17434
imp 17435 89
imp 17436 6381
imp 17437 89
= 6385 17165
imp 17439 89
all 17440
imp 17441 89
imp 17442 89
all 17443
imp 17444 89
+ 5607 4704
+ 17446 288
= 6394 17447
imp 17448 89
all 17449
imp 17450 89
imp 17451 89
all 17452
imp 17453 89
imp 17454 89
imp 17445 17455
imp 17456 89
imp 17438 17457
imp 16723 17458
all 17459
all 17460
+ 5192 15661
+ 17462 288
= 6437 17463
imp 17464 89
all 17465
imp 17466 89
imp 17467 89
all 17468
imp 17469 89
+ 5678 4704
+ 17471 288
= 6448 17472
imp 17473 89
all 17474
imp 17475 89
imp 17476 89
all 17477
imp 17478 89
imp 17479 89
imp 17470 17480
imp 17481 89
imp 6435 17482
imp 16731 17483
all 17484
all 17485
all 17486
+ 5737 15661
+ 17488 288
= 6490 17489
imp 17490 89
all 17491
imp 17492 89
imp 17493 89
all 17494
imp 17495 89
= 6501 12165
imp 17497 89
all 17498
imp 17499 89
imp 17500 89
all 17501
imp 17502 89
imp 17503 89
imp 17496 17504
imp 17505 89
imp 6488 17506
imp 16740 17507
all 17508
all 17509
all 17510
all 17511
+ 5817 15661
+ 17513 288
= 6532 17514
imp 17515 89
all 17516
imp 17517 89
imp 17518 89
all 17519
imp 17520 89
imp 17521 12203
imp 17522 89
imp 6530 17523
imp 16750 17524
all 17525
all 17526
all 17527
all 17528
all 17529
= 6563 15727
imp 17531 89
all 17532
imp 17533 89
imp 17534 89
all 17535
imp 17536 89
imp 17537 12234
imp 17538 89
imp 6561 17539
imp 16761 17540
all 17541
all 17542
all 17543
all 17544
all 17545
all 17546
spec 16784 5254 16800
spec 17547 5252 17548
spec 17530 5217 17549
spec 17512 5175 17550
spec 17487 17023 17551
spec 17461 17027 17552
spec 17427 17039 17553
spec 17399 17044 17554
mp 16708 17555 16810
+ 14624 6624
+ 5112 17557
+ 17558 286
+ 14630 6628
+ 5117 17560
+ 17561 288
= 17559 17562
imp 17563 89
all 17564
imp 17565 89
imp 17566 89
all 17567
imp 17568 89
+ 6628 14624
+ 17570 6624
+ 5129 17571
+ 17572 286
+ 6624 14630
+ 17574 6628
+ 5327 17575
+ 17576 288
= 17573 17577
imp 17578 89
all 17579
imp 17580 89
imp 17581 89
all 17582
imp 17583 89
imp 17584 89
imp 17569 17585
imp 17586 89
imp 9025 17587
imp 6612 17588
+ 14624 886
+ 1440 17590
+ 17591 286
+ 14630 893
+ 1437 17593
+ 17594 288
= 17592 17595
imp 17596 89
all 17597
imp 17598 89
imp 17599 89
all 17600
imp 17601 89
+ 893 14624
+ 17603 886
+ 1449 17604
+ 17605 286
+ 886 14630
+ 17607 893
+ 1445 17608
+ 17609 288
= 17606 17610
imp 17611 89
all 17612
imp 17613 89
imp 17614 89
all 17615
imp 17616 89
imp 17617 89
imp 17602 17618
imp 17619 89
imp 7730 17620
imp 6612 17621
all 17622
+ 1786 1395
+ 17624 886
+ 5149 17625
+ 17626 286
+ 14629 1401
+ 17628 893
+ 5144 17629
+ 17630 288
= 17627 17631
imp 17632 89
all 17633
imp 17634 89
imp 17635 89
all 17636
imp 17637 89
+ 893 17624
+ 17639 886
+ 5154 17640
+ 17641 286
+ 886 17628
+ 17643 893
+ 5606 17644
+ 17645 288
= 17642 17646
imp 17647 89
all 17648
imp 17649 89
imp 17650 89
all 17651
imp 17652 89
imp 17653 89
imp 17638 17654
imp 17655 89
imp 7751 17656
imp 6612 17657
all 17658
all 17659
spec 6759 51 7317
spec 17660 0 17661
spec 17623 0 17662
spec 17589 0 17663
mp 6612 17664 7345
mp 9023 17665 9042
mp 17364 17556 17666
mp 17082 17339 17667
+ 17025 1733
= 17669 17030
imp 17670 89
all 17671
imp 17672 89
spec 17035 0 1480
+ 17029 1733
= 17669 17675
spec 17671 0 1480
= 17669 1
= 1 17675
= 17675 1
= 17675 1917
= 17029 1
= 17029 4461
= 17028 1
= 17028 2
= 17027 1
+ 51 5414
= 17687 221
refl 17687
law 17689
subst 17688 5414 0 7407 17690
= 17027 7411
refl 17027
law 17693
subst 17692 14624 51 15311 17694
subst 17686 17687 1583 17691 17695
subst 17686 1583 51 1587 17696
refl 17028
law 17698
subst 17685 17027 51 17697 17699
subst 17684 6600 51 14206 17700
refl 17029
law 17702
subst 17683 17028 51 17701 17703
subst 17682 1583 51 1587 17704
refl 17675
law 17706
subst 17681 17029 51 17705 17707
subst 17680 15359 1583 15363 17708
subst 17680 1583 51 1587 17709
subst 17679 17675 51 17710 17707
= 17669 1917
= 17025 1
= 17025 4461
= 17024 1
= 17024 221
= 17023 1
= 17023 7475
refl 17023
law 17719
subst 17718 14630 0 15266 17720
subst 17717 7458 2830 7474 17721
subst 17717 2830 0 2921 17722
refl 17024
law 17724
subst 17716 17023 0 17723 17725
subst 17715 1583 51 1587 17726
refl 17025
law 17728
subst 17714 17024 51 17727 17729
subst 17713 1583 51 1587 17730
refl 17669
law 17732
subst 17712 17025 51 17731 17733
subst 17678 15359 1583 15363 17734
subst 17678 1583 51 1587 17735
subst 17678 51 17675 17711 17736
mp 17676 17677 17737
intro 17738
mp 17673 17674 17739
intro 17740
mp 17037 1480 17741
+ 17041 1733
= 17743 17047
imp 17744 89
all 17745
imp 17746 89
spec 17052 0 1480
+ 17046 1733
= 17743 17749
spec 17745 0 1480
= 17743 1
= 1 17749
= 17749 1
= 17749 1917
= 17046 1
= 17046 4461
= 17045 1
= 17045 2
= 17044 1
= 17044 7411
= 17043 1
= 17043 15315
refl 17043
law 17764
subst 17763 5407 0 7471 17765
subst 17762 15298 6600 15314 17766
subst 17762 6600 51 14206 17767
refl 17044
law 17769
subst 17761 17043 51 17768 17770
subst 17760 17687 1583 17691 17771
subst 17760 1583 51 1587 17772
refl 17045
law 17774
subst 17759 17044 51 17773 17775
subst 17758 6600 51 14206 17776
refl 17046
law 17778
subst 17757 17045 51 17777 17779
subst 17756 1583 51 1587 17780
refl 17749
law 17782
subst 17755 17046 51 17781 17783
subst 17754 15359 1583 15363 17784
subst 17754 1583 51 1587 17785
subst 17753 17749 51 17786 17783
= 17743 1917
= 17041 1
= 17041 4461
= 17040 1
= 17040 221
= 17039 1
= 17039 7475
= 17038 1
= 17038 15270
refl 17038
law 17797
subst 17796 5414 0 7407 17798
subst 17795 15257 2830 15269 17799
subst 17795 2830 0 2921 17800
refl 17039
law 17802
subst 17794 17038 0 17801 17803
subst 17793 7458 2830 7474 17804
subst 17793 2830 0 2921 17805
refl 17040
law 17807
subst 17792 17039 0 17806 17808
subst 17791 1583 51 1587 17809
refl 17041
law 17811
subst 17790 17040 51 17810 17812
subst 17789 1583 51 1587 17813
refl 17743
law 17815
subst 17788 17041 51 17814 17816
subst 17752 15359 1583 15363 17817
subst 17752 1583 51 1587 17818
subst 17752 51 17749 17787 17819
mp 17750 17751 17820
intro 17821
mp 17747 17748 17822
intro 17823
mp 17054 17742 17824
intro 17825
mp 17057 17668 17826
mp 5090 5402 17827
intro 17828
intro 17829
mp 1469 1480 17830
intro 17831
mp 401 17022 17832
intro 17833
dne 17834
intro 17835
mp 422 17836 7661
mp 1469 1480 17837
intro 17838
mp 1556 16939 17839
intro 17840
dne 17841
intro 17842
mp 1566 17843 9070
mp 1469 1480 17844
intro 17845
+ 1583 4471
+ 2186 17847
+ 2188 17847
= 17849 1
+ 2208 17847
+ 2223 17847
= 17852 2677
= 17847 1
+ 51 4471
= 17855 221
refl 17855
law 17857
subst 17856 4471 1745 4478 17858
= 17847 7677
refl 17847
law 17861
subst 17860 1583 51 1587 17862
subst 17854 17855 1746 17859 17863
refl 17851
law 17865
subst 17853 17847 1746 17864 17866
+ 1 17847
= 17849 17868
refl 17848
law 17870
subst 17869 2186 2208 2756 17871
subst 17850 17851 12710 17867 17872
subst 17850 12710 2212 12745 17873
subst 17850 2212 12704 12759 17874
+ 1354 17847
+ 17876 288
= 287 17877
imp 17878 89
all 17879
imp 17880 89
imp 17881 89
all 17882
imp 17883 89
imp 16296 12020
imp 17885 89
imp 16307 12032
imp 17887 89
= 2997 17877
imp 17889 89
all 17890
imp 17891 89
imp 17892 89
all 17893
imp 17894 89
imp 17888 17895
spec 16340 4471 16365
spec 17896 2830 17897
imp 16307 12065
imp 17899 89
imp 10558 17900
imp 16710 17901
imp 16326 12089
imp 17903 89
imp 10603 17904
imp 16716 17905
all 17906
imp 16383 12116
imp 17908 89
imp 10647 17909
imp 16723 17910
all 17911
all 17912
spec 16738 0 16804
spec 17913 0 17914
spec 17907 273 17915
spec 17902 0 17916
mp 16708 17917 16810
mp 10527 17918 11193
mp 17886 17898 17919
subst 17884 2832 2188 2944 17920
subst 2199 17848 12704 17875 17921
mp 12688 12701 17922
mp 1365 17923 1480
mp 12609 12679 17924
mp 11775 11788 17925
mp 11767 17926 12349
mp 1606 17927 4481
subst 279 51 0 17928 12353
mp 11752 11762 17929
intro 17930
dne 17931
intro 17932
mp 420 17933 4488
mp 1469 1480 17934
intro 17935
+ 9412 14630
+ 51 17937
+ 17938 0
+ 17939 286
+ 9412 14624
+ 0 17941
+ 17942 0
+ 17943 288
= 17940 17944
imp 17945 89
all 17946
imp 17947 89
imp 17948 89
all 17949
imp 17950 89
+ 14629 5406
+ 17952 5407
+ 17953 14630
+ 51 17954
+ 17955 0
+ 17956 286
+ 17952 5414
+ 17958 14624
+ 0 17959
+ 17960 0
+ 17961 288
= 17957 17962
imp 17963 89
all 17964
imp 17965 89
imp 17966 89
all 17967
imp 17968 89
imp 17969 89
imp 17951 17970
imp 17971 89
+ 9075 17942
+ 17973 286
+ 9079 17938
+ 17975 288
= 17974 17976
imp 17977 89
all 17978
imp 17979 89
imp 17980 89
all 17981
imp 17982 89
+ 9091 17960
+ 17984 286
+ 9096 17955
+ 17986 288
= 17985 17987
imp 17988 89
all 17989
imp 17990 89
imp 17991 89
all 17992
imp 17993 89
imp 17994 89
imp 17983 17995
imp 17996 89
+ 9130 17942
+ 17998 286
+ 9133 17938
+ 18000 288
= 17999 18001
imp 18002 89
all 18003
imp 18004 89
imp 18005 89
all 18006
imp 18007 89
+ 9146 17960
+ 18009 286
+ 9337 17955
+ 18011 288
= 18010 18012
imp 18013 89
all 18014
imp 18015 89
imp 18016 89
all 18017
imp 18018 89
imp 18019 89
imp 18008 18020
imp 18021 89
+ 17955 17
+ 18023 286
= 18024 17962
imp 18025 89
all 18026
imp 18027 89
imp 18028 89
all 18029
imp 18030 89
imp 18031 89
imp 17951 18032
imp 18033 89
imp 18034 9531
imp 18022 18035
+ 1404 17942
+ 18037 286
+ 1398 17938
+ 18039 288
= 18038 18040
imp 18041 89
all 18042
imp 18043 89
imp 18044 89
all 18045
imp 18046 89
+ 1418 17960
+ 18048 286
+ 1412 17955
+ 18050 288
= 18049 18051
imp 18052 89
all 18053
imp 18054 89
imp 18055 89
all 18056
imp 18057 89
imp 18058 89
imp 18047 18059
imp 18060 89
+ 17960 117
+ 18062 288
= 18024 18063
imp 18064 89
all 18065
imp 18066 89
imp 18067 89
all 18068
imp 18069 89
imp 18070 89
imp 17951 18071
imp 18072 89
imp 18073 9591
imp 18061 18074
all 18075
+ 9163 17942
+ 18077 286
+ 9160 17938
+ 18079 288
= 18078 18080
imp 18081 89
all 18082
imp 18083 89
imp 18084 89
all 18085
imp 18086 89
+ 9168 17960
+ 18088 286
+ 9610 17955
+ 18090 288
= 18089 18091
imp 18092 89
all 18093
imp 18094 89
imp 18095 89
all 18096
imp 18097 89
imp 18098 89
imp 18087 18099
imp 18100 89
+ 17938 132
+ 18102 286
= 18103 17944
imp 18104 89
all 18105
imp 18106 89
imp 18107 89
all 18108
imp 18109 89
imp 18110 18071
imp 18111 89
imp 18112 9658
imp 18101 18113
all 18114
all 18115
+ 9207 17942
+ 18117 286
+ 9204 17938
+ 18119 288
= 18118 18120
imp 18121 89
all 18122
imp 18123 89
imp 18124 89
all 18125
imp 18126 89
+ 9676 17960
+ 18128 286
+ 9681 17955
+ 18130 288
= 18129 18131
imp 18132 89
all 18133
imp 18134 89
imp 18135 89
all 18136
imp 18137 89
imp 18138 89
imp 18127 18139
imp 18140 89
+ 17942 318
+ 18142 288
= 18103 18143
imp 18144 89
all 18145
imp 18146 89
imp 18147 89
all 18148
imp 18149 89
imp 18150 18071
imp 18151 89
imp 18152 9729
imp 18141 18153
all 18154
all 18155
all 18156
+ 9241 17942
+ 18158 286
+ 9738 17938
+ 18160 288
= 18159 18161
imp 18162 89
all 18163
imp 18164 89
imp 18165 89
all 18166
imp 18167 89
+ 9755 17955
+ 18169 288
= 9752 18170
imp 18171 89
all 18172
imp 18173 89
imp 18174 89
all 18175
imp 18176 89
imp 18177 89
imp 18168 18178
imp 18179 89
= 18024 695
imp 18181 89
all 18182
imp 18183 89
imp 18184 89
all 18185
imp 18186 89
imp 18187 89
imp 18150 18188
imp 18189 89
imp 18190 9802
imp 18180 18191
all 18192
all 18193
all 18194
all 18195
+ 9811 17942
+ 18197 286
+ 9815 17938
+ 18199 288
= 18198 18200
imp 18201 89
all 18202
imp 18203 89
imp 18204 89
all 18205
imp 18206 89
imp 18207 9842
imp 18208 89
imp 18150 703
imp 18210 89
imp 18211 9871
imp 18209 18212
all 18213
all 18214
all 18215
all 18216
all 18217
+ 9885 17938
+ 18219 288
= 9883 18220
imp 18221 89
all 18222
imp 18223 89
imp 18224 89
all 18225
imp 18226 89
imp 18227 9912
imp 18228 89
= 18103 684
imp 18230 89
all 18231
imp 18232 89
imp 18233 89
all 18234
imp 18235 89
imp 18236 703
imp 18237 89
imp 18238 9948
imp 18229 18239
all 18240
all 18241
all 18242
all 18243
all 18244
all 18245
spec 10026 17938 10173
spec 18246 17942 18247
spec 18218 17955 18248
spec 18196 17960 18249
spec 18157 0 18250
spec 18116 0 18251
spec 18076 0 18252
spec 18036 0 18253
+ 9074 17941
+ 18255 286
+ 9078 17937
+ 18257 288
= 18256 18258
imp 18259 89
all 18260
imp 18261 89
imp 18262 89
all 18263
imp 18264 89
+ 9090 17959
+ 18266 286
+ 9095 17954
+ 18268 288
= 18267 18269
imp 18270 89
all 18271
imp 18272 89
imp 18273 89
all 18274
imp 18275 89
imp 18276 89
imp 18265 18277
imp 18278 89
+ 9129 17941
+ 18280 286
+ 9132 17937
+ 18282 288
= 18281 18283
imp 18284 89
all 18285
imp 18286 89
imp 18287 89
all 18288
imp 18289 89
+ 9336 17954
+ 18291 288
= 10219 18292
imp 18293 89
all 18294
imp 18295 89
imp 18296 89
all 18297
imp 18298 89
imp 18299 89
imp 18290 18300
imp 18301 89
= 10233 18012
imp 18303 89
all 18304
imp 18305 89
imp 18306 89
all 18307
imp 18308 89
imp 18309 89
imp 18008 18310
imp 18311 89
imp 18302 18312
imp 16710 18313
+ 1403 17941
+ 18315 286
+ 1397 17937
+ 18317 288
= 18316 18318
imp 18319 89
all 18320
imp 18321 89
imp 18322 89
all 18323
imp 18324 89
imp 18325 10268
imp 18326 89
+ 1412 4704
+ 18328 288
= 10272 18329
imp 18330 89
all 18331
imp 18332 89
imp 18333 89
all 18334
imp 18335 89
imp 18336 89
imp 18047 18337
imp 18338 89
imp 18327 18339
imp 16716 18340
all 18341
+ 9159 17937
+ 18343 288
= 10289 18344
imp 18345 89
all 18346
imp 18347 89
imp 18348 89
all 18349
imp 18350 89
imp 18351 10310
imp 18352 89
= 10314 18080
imp 18354 89
all 18355
imp 18356 89
imp 18357 89
all 18358
imp 18359 89
+ 9610 4704
+ 18361 288
= 10323 18362
imp 18363 89
all 18364
imp 18365 89
imp 18366 89
all 18367
imp 18368 89
imp 18369 89
imp 18360 18370
imp 18371 89
imp 18353 18372
imp 16723 18373
all 18374
all 18375
+ 9204 15661
+ 18377 288
= 10366 18378
imp 18379 89
all 18380
imp 18381 89
imp 18382 89
all 18383
imp 18384 89
+ 9681 4704
+ 18386 288
= 10377 18387
imp 18388 89
all 18389
imp 18390 89
imp 18391 89
all 18392
imp 18393 89
imp 18394 89
imp 18385 18395
imp 18396 89
imp 10364 18397
imp 16731 18398
all 18399
all 18400
all 18401
+ 9738 15661
+ 18403 288
= 10419 18404
imp 18405 89
all 18406
imp 18407 89
imp 18408 89
all 18409
imp 18410 89
= 10430 12165
imp 18412 89
all 18413
imp 18414 89
imp 18415 89
all 18416
imp 18417 89
imp 18418 89
imp 18411 18419
imp 18420 89
imp 10417 18421
imp 16740 18422
all 18423
all 18424
all 18425
all 18426
+ 9815 15661
+ 18428 288
= 10461 18429
imp 18430 89
all 18431
imp 18432 89
imp 18433 89
all 18434
imp 18435 89
imp 18436 12203
imp 18437 89
imp 10459 18438
imp 16750 18439
all 18440
all 18441
all 18442
all 18443
all 18444
= 10492 15727
imp 18446 89
all 18447
imp 18448 89
imp 18449 89
all 18450
imp 18451 89
imp 18452 12234
imp 18453 89
imp 10490 18454
imp 16761 18455
all 18456
all 18457
all 18458
all 18459
all 18460
all 18461
spec 16784 9263 16800
spec 18462 9261 18463
spec 18445 9227 18464
spec 18427 9188 18465
spec 18402 17937 18466
spec 18376 17941 18467
spec 18342 17954 18468
spec 18314 17959 18469
mp 16708 18470 16810
+ 9412 15131
+ 9129 18472
+ 18473 286
+ 9412 15127
+ 9132 18475
+ 18476 288
= 18474 18477
imp 18478 89
all 18479
imp 18480 89
imp 18481 89
all 18482
imp 18483 89
+ 14629 892
+ 18485 5414
+ 18486 15131
+ 9145 18487
+ 18488 286
+ 18485 5407
+ 18490 15127
+ 9336 18491
+ 18492 288
= 18489 18493
imp 18494 89
all 18495
imp 18496 89
imp 18497 89
all 18498
imp 18499 89
imp 18500 89
imp 18484 18501
imp 18502 89
imp 11524 18503
imp 10548 18504
spec 10637 51 11161
spec 18505 0 18506
mp 10548 18507 11177
mp 11522 18508 11553
mp 18279 18471 18509
mp 17997 18254 18510
+ 17939 1733
= 18512 17944
imp 18513 89
all 18514
imp 18515 89
spec 17949 0 1480
+ 17943 1733
= 18512 18518
spec 18514 0 1480
= 18512 1
= 1 18518
= 18518 1
= 18518 1917
= 17943 1
= 17943 4461
= 17942 1
= 17942 2
= 17941 1
= 17941 15315
refl 17941
law 18531
subst 18530 9412 0 11222 18532
subst 18529 15298 6600 15314 18533
subst 18529 6600 51 14206 18534
refl 17942
law 18536
subst 18528 17941 51 18535 18537
subst 18527 6600 51 14206 18538
refl 17943
law 18540
subst 18526 17942 51 18539 18541
subst 18525 1583 51 1587 18542
refl 18518
law 18544
subst 18524 17943 51 18543 18545
subst 18523 15359 1583 15363 18546
subst 18523 1583 51 1587 18547
subst 18522 18518 51 18548 18545
= 18512 1917
= 17939 1
= 17939 4461
= 17938 1
= 17938 221
= 17937 1
= 17937 15270
refl 17937
law 18557
subst 18556 9412 0 11222 18558
subst 18555 15257 2830 15269 18559
subst 18555 2830 0 2921 18560
refl 17938
law 18562
subst 18554 17937 0 18561 18563
subst 18553 1583 51 1587 18564
refl 17939
law 18566
subst 18552 17938 51 18565 18567
subst 18551 1583 51 1587 18568
refl 18512
law 18570
subst 18550 17939 51 18569 18571
subst 18521 15359 1583 15363 18572
subst 18521 1583 51 1587 18573
subst 18521 51 18518 18549 18574
mp 18519 18520 18575
intro 18576
mp 18516 18517 18577
intro 18578
mp 17951 1480 18579
+ 17956 1733
= 18581 17962
imp 18582 89
all 18583
imp 18584 89
spec 17967 0 1480
+ 17961 1733
= 18581 18587
spec 18583 0 1480
= 18581 1
= 1 18587
= 18587 1
= 18587 1917
= 17961 1
= 17961 4461
= 17960 1
= 17960 2
= 17959 1
= 17959 15315
= 17958 1
= 17958 7411
= 17952 1
= 17952 7419
refl 17952
law 18604
subst 18603 14629 0 15261 18605
subst 18602 7461 2830 7465 18606
subst 18602 2830 0 2921 18607
refl 17958
law 18609
subst 18601 17952 0 18608 18610
subst 18600 11300 2830 11304 18611
subst 18600 2830 0 2921 18612
refl 17959
law 18614
subst 18599 17958 0 18613 18615
subst 18598 15298 6600 15314 18616
subst 18598 6600 51 14206 18617
refl 17960
law 18619
subst 18597 17959 51 18618 18620
subst 18596 6600 51 14206 18621
refl 17961
law 18623
subst 18595 17960 51 18622 18624
subst 18594 1583 51 1587 18625
refl 18587
law 18627
subst 18593 17961 51 18626 18628
subst 18592 15359 1583 15363 18629
subst 18592 1583 51 1587 18630
subst 18591 18587 51 18631 18628
= 18581 1917
= 17956 1
= 17956 4461
= 17955 1
= 17955 221
= 17954 1
= 17954 15270
= 17953 1
= 17953 7475
refl 17953
law 18642
subst 18641 17952 0 18608 18643
subst 18640 7458 2830 7474 18644
subst 18640 2830 0 2921 18645
refl 17954
law 18647
subst 18639 17953 0 18646 18648
subst 18638 15257 2830 15269 18649
subst 18638 2830 0 2921 18650
refl 17955
law 18652
subst 18637 17954 0 18651 18653
subst 18636 1583 51 1587 18654
refl 17956
law 18656
subst 18635 17955 51 18655 18657
subst 18634 1583 51 1587 18658
refl 18581
law 18660
subst 18633 17956 51 18659 18661
subst 18590 15359 1583 15363 18662
subst 18590 1583 51 1587 18663
subst 18590 51 18587 18632 18664
mp 18588 18589 18665
intro 18666
mp 18585 18586 18667
intro 18668
mp 17969 18580 18669
intro 18670
mp 17972 18511 18671
mp 9108 9411 18672
mp 1435 1480 18673
intro 18674
dne 18675
intro 18676
intro 18677
mp 1469 1480 18678
intro 18679
mp 411 17936 18680
intro 18681
dne 18682
intro 18683
mp 421 18684 5052
mp 1469 1480 18685
intro 18686
mp 401 18687 11707
intro 18688
dne 18689
intro 18690
mp 422 18691 7661
mp 1469 1480 18692
intro 18693
mp 1546 17846 18694
intro 18695
dne 18696
intro 18697
mp 1567 18698 11745
mp 1469 1480 18699
intro 18700
mp 1534 16510 18701
intro 18702
dne 18703
intro 18704
mp 1544 18705 13032
mp 1469 1480 18706
intro 18707
+ 4471 14497
+ 2186 18709
+ 2188 18709
= 18711 1
+ 2208 18709
+ 2223 18709
= 18714 2677
= 18709 1
+ 1745 14497
= 18717 1943
refl 18717
law 18719
subst 18718 14497 1578 14513 18720
= 18709 14517
refl 18709
law 18723
subst 18722 4471 1745 4478 18724
subst 18716 18717 8904 18721 18725
subst 18716 8904 1747 8912 18726
refl 18713
law 18728
subst 18715 18709 1747 18727 18729
+ 1 18709
= 18711 18731
refl 18710
law 18733
subst 18732 2186 2208 2756 18734
subst 18712 18713 8850 18730 18735
subst 18712 8850 2213 8885 18736
subst 18712 2213 8844 8899 18737
+ 1354 18709
+ 18739 288
= 287 18740
imp 18741 89
all 18742
imp 18743 89
imp 18744 89
all 18745
imp 18746 89
imp 15557 14553
imp 18748 89
imp 15568 14565
imp 18750 89
= 2997 18740
imp 18752 89
all 18753
imp 18754 89
imp 18755 89
all 18756
imp 18757 89
imp 18751 18758
spec 15601 14497 15626
spec 18759 2830 18760
imp 12076 13376
imp 18762 89
imp 12103 13386
imp 18764 89
imp 15568 14585
imp 18766 89
imp 3326 18767
imp 18765 18768
imp 12131 13431
imp 18770 89
imp 15587 14088
imp 18772 89
imp 3366 18773
imp 18771 18774
all 18775
imp 12160 13470
imp 18777 89
imp 15652 14103
imp 18779 89
imp 3418 18780
imp 18778 18781
all 18782
all 18783
imp 12190 13515
imp 18785 89
imp 15670 14119
imp 18787 89
imp 705 18788
imp 18786 18789
all 18790
all 18791
all 18792
imp 12221 13543
imp 18794 89
imp 15688 14134
imp 18796 89
imp 3527 18797
imp 18795 18798
all 18799
all 18800
all 18801
all 18802
imp 12253 13572
imp 18804 89
imp 15707 13584
imp 18806 89
imp 3585 18807
imp 18805 18808
all 18809
all 18810
all 18811
all 18812
all 18813
imp 15723 13602
imp 18815 89
imp 15734 13614
imp 18817 89
imp 3643 18818
imp 18816 18819
all 18820
all 18821
all 18822
all 18823
all 18824
all 18825
imp 15753 13633
imp 18827 89
imp 15764 13645
imp 18829 89
imp 705 18830
imp 18828 18831
all 18832
all 18833
all 18834
all 18835
all 18836
all 18837
all 18838
imp 15784 13665
imp 18840 89
imp 15795 13677
imp 18842 89
imp 705 18843
imp 18841 18844
all 18845
all 18846
all 18847
all 18848
all 18849
all 18850
all 18851
all 18852
spec 15840 0 15876
spec 18853 0 18854
spec 18839 117 18855
spec 18826 17 18856
spec 18814 5 18857
spec 18803 1 18858
spec 18793 273 18859
spec 18784 0 18860
spec 18776 273 18861
spec 18769 0 18862
mp 10601 15899 13711
intro 18864
mp 18763 18863 18865
mp 3258 18866 4446
mp 18749 18761 18867
subst 18747 2832 2188 2944 18868
subst 2199 18710 8844 18738 18869
mp 8827 8840 18870
mp 1365 18871 1480
mp 8738 8818 18872
mp 1619 1641 18873
mp 1611 18874 4469
mp 1606 18875 4481
subst 281 273 0 18876 1598
mp 1568 1602 18877
intro 18878
dne 18879
intro 18880
mp 420 18881 4488
mp 1469 1480 18882
intro 18883
mp 411 18884 5047
intro 18885
dne 18886
intro 18887
mp 421 18888 5052
mp 1469 1480 18889
intro 18890
imp 16519 14330
imp 18892 89
imp 15557 14043
imp 18894 89
imp 15568 14342
imp 18896 89
imp 16519 14353
imp 18898 89
imp 18899 8155
imp 18897 18900
imp 15587 14366
imp 18902 89
imp 16519 14376
imp 18904 89
imp 18905 8190
imp 18903 18906
all 18907
imp 16571 14390
imp 18909 89
imp 16583 14376
imp 18911 89
imp 18912 8228
imp 18910 18913
all 18914
all 18915
imp 16598 14407
imp 18917 89
imp 16608 14376
imp 18919 89
imp 18920 3109
imp 18918 18921
all 18922
all 18923
all 18924
imp 16624 14425
imp 18926 89
imp 16608 14435
imp 18928 89
imp 18929 8307
imp 18927 18930
all 18931
all 18932
all 18933
all 18934
spec 16670 2830 16700
spec 18935 2830 18936
spec 18925 0 18937
spec 18916 0 18938
spec 18908 0 18939
spec 18901 0 18940
imp 15568 14074
imp 18942 89
imp 6623 18943
imp 18765 18944
spec 18776 0 18861
spec 18945 0 18946
mp 18763 18947 18865
mp 6599 18948 7360
mp 18895 18941 18949
mp 14329 16840 14472
intro 18951
mp 18893 18950 18952
mp 7818 8067 18953
mp 1389 1480 18954
intro 18955
dne 18956
intro 18957
mp 1469 1480 18958
intro 18959
mp 401 18891 18960
intro 18961
dne 18962
intro 18963
mp 422 18964 7661
intro 18965
mp 1565 18966 7664
mp 1469 1480 18967
intro 18968
+ 17952 14630
+ 51 18970
+ 18971 0
+ 18972 286
+ 17952 14624
+ 0 18974
+ 18975 0
+ 18976 288
= 18973 18977
imp 18978 89
all 18979
imp 18980 89
imp 18981 89
all 18982
imp 18983 89
+ 18974 14630
+ 0 18985
+ 18986 0
+ 18987 286
+ 18970 14624
+ 0 18989
+ 18990 0
+ 18991 288
= 18988 18992
imp 18993 89
all 18994
imp 18995 89
imp 18996 89
all 18997
imp 18998 89
imp 18999 89
imp 18984 19000
imp 19001 89
+ 9075 18975
+ 19003 286
+ 9079 18971
+ 19005 288
= 19004 19006
imp 19007 89
all 19008
imp 19009 89
imp 19010 89
all 19011
imp 19012 89
+ 9091 18990
+ 19014 286
+ 9096 18986
+ 19016 288
= 19015 19017
imp 19018 89
all 19019
imp 19020 89
imp 19021 89
all 19022
imp 19023 89
imp 19024 89
imp 19013 19025
imp 19026 89
+ 9130 18975
+ 19028 286
+ 9133 18971
+ 19030 288
= 19029 19031
imp 19032 89
all 19033
imp 19034 89
imp 19035 89
all 19036
imp 19037 89
+ 9146 18990
+ 19039 286
+ 9337 18986
+ 19041 288
= 19040 19042
imp 19043 89
all 19044
imp 19045 89
imp 19046 89
all 19047
imp 19048 89
imp 19049 89
imp 19038 19050
imp 19051 89
+ 18986 17
+ 19053 286
= 19054 18992
imp 19055 89
all 19056
imp 19057 89
imp 19058 89
all 19059
imp 19060 89
imp 19061 89
imp 18984 19062
imp 19063 89
imp 19064 9531
imp 19052 19065
+ 1404 18975
+ 19067 286
+ 1398 18971
+ 19069 288
= 19068 19070
imp 19071 89
all 19072
imp 19073 89
imp 19074 89
all 19075
imp 19076 89
+ 1418 18990
+ 19078 286
+ 1412 18986
+ 19080 288
= 19079 19081
imp 19082 89
all 19083
imp 19084 89
imp 19085 89
all 19086
imp 19087 89
imp 19088 89
imp 19077 19089
imp 19090 89
+ 18990 117
+ 19092 288
= 19054 19093
imp 19094 89
all 19095
imp 19096 89
imp 19097 89
all 19098
imp 19099 89
imp 19100 89
imp 18984 19101
imp 19102 89
imp 19103 9591
imp 19091 19104
all 19105
+ 9163 18975
+ 19107 286
+ 9160 18971
+ 19109 288
= 19108 19110
imp 19111 89
all 19112
imp 19113 89
imp 19114 89
all 19115
imp 19116 89
+ 9168 18990
+ 19118 286
+ 9610 18986
+ 19120 288
= 19119 19121
imp 19122 89
all 19123
imp 19124 89
imp 19125 89
all 19126
imp 19127 89
imp 19128 89
imp 19117 19129
imp 19130 89
+ 18971 132
+ 19132 286
= 19133 18977
imp 19134 89
all 19135
imp 19136 89
imp 19137 89
all 19138
imp 19139 89
imp 19140 19101
imp 19141 89
imp 19142 9658
imp 19131 19143
all 19144
all 19145
+ 9207 18975
+ 19147 286
+ 9204 18971
+ 19149 288
= 19148 19150
imp 19151 89
all 19152
imp 19153 89
imp 19154 89
all 19155
imp 19156 89
+ 9676 18990
+ 19158 286
+ 9681 18986
+ 19160 288
= 19159 19161
imp 19162 89
all 19163
imp 19164 89
imp 19165 89
all 19166
imp 19167 89
imp 19168 89
imp 19157 19169
imp 19170 89
+ 18975 318
+ 19172 288
= 19133 19173
imp 19174 89
all 19175
imp 19176 89
imp 19177 89
all 19178
imp 19179 89
imp 19180 19101
imp 19181 89
imp 19182 9729
imp 19171 19183
all 19184
all 19185
all 19186
+ 9241 18975
+ 19188 286
+ 9738 18971
+ 19190 288
= 19189 19191
imp 19192 89
all 19193
imp 19194 89
imp 19195 89
all 19196
imp 19197 89
+ 9755 18986
+ 19199 288
= 9752 19200
imp 19201 89
all 19202
imp 19203 89
imp 19204 89
all 19205
imp 19206 89
imp 19207 89
imp 19198 19208
imp 19209 89
= 19054 695
imp 19211 89
all 19212
imp 19213 89
imp 19214 89
all 19215
imp 19216 89
imp 19217 89
imp 19180 19218
imp 19219 89
imp 19220 9802
imp 19210 19221
all 19222
all 19223
all 19224
all 19225
+ 9811 18975
+ 19227 286
+ 9815 18971
+ 19229 288
= 19228 19230
imp 19231 89
all 19232
imp 19233 89
imp 19234 89
all 19235
imp 19236 89
imp 19237 9842
imp 19238 89
imp 19180 703
imp 19240 89
imp 19241 9871
imp 19239 19242
all 19243
all 19244
all 19245
all 19246
all 19247
+ 9885 18971
+ 19249 288
= 9883 19250
imp 19251 89
all 19252
imp 19253 89
imp 19254 89
all 19255
imp 19256 89
imp 19257 9912
imp 19258 89
= 19133 684
imp 19260 89
all 19261
imp 19262 89
imp 19263 89
all 19264
imp 19265 89
imp 19266 703
imp 19267 89
imp 19268 9948
imp 19259 19269
all 19270
all 19271
all 19272
all 19273
all 19274
all 19275
spec 10026 18971 10173
spec 19276 18975 19277
spec 19248 18986 19278
spec 19226 18990 19279
spec 19187 0 19280
spec 19146 0 19281
spec 19106 0 19282
spec 19066 0 19283
+ 9074 18974
+ 19285 286
+ 9078 18970
+ 19287 288
= 19286 19288
imp 19289 89
all 19290
imp 19291 89
imp 19292 89
all 19293
imp 19294 89
+ 9090 18989
+ 19296 286
+ 9095 18985
+ 19298 288
= 19297 19299
imp 19300 89
all 19301
imp 19302 89
imp 19303 89
all 19304
imp 19305 89
imp 19306 89
imp 19295 19307
imp 19308 89
+ 9129 18974
+ 19310 286
+ 9132 18970
+ 19312 288
= 19311 19313
imp 19314 89
all 19315
imp 19316 89
imp 19317 89
all 19318
imp 19319 89
+ 9336 18985
+ 19321 288
= 10219 19322
imp 19323 89
all 19324
imp 19325 89
imp 19326 89
all 19327
imp 19328 89
imp 19329 89
imp 19320 19330
imp 19331 89
= 10233 19042
imp 19333 89
all 19334
imp 19335 89
imp 19336 89
all 19337
imp 19338 89
imp 19339 89
imp 19038 19340
imp 19341 89
imp 19332 19342
imp 18765 19343
+ 1403 18974
+ 19345 286
+ 1397 18970
+ 19347 288
= 19346 19348
imp 19349 89
all 19350
imp 19351 89
imp 19352 89
all 19353
imp 19354 89
imp 19355 10268
imp 19356 89
imp 19077 13456
imp 19358 89
imp 19357 19359
imp 18771 19360
all 19361
+ 9159 18970
+ 19363 288
= 10289 19364
imp 19365 89
all 19366
imp 19367 89
imp 19368 89
all 19369
imp 19370 89
imp 19371 10310
imp 19372 89
= 10314 19110
imp 19374 89
all 19375
imp 19376 89
imp 19377 89
all 19378
imp 19379 89
imp 19380 13500
imp 19381 89
imp 19373 19382
imp 18778 19383
all 19384
all 19385
imp 18385 13527
imp 19387 89
imp 10364 19388
imp 18786 19389
all 19390
all 19391
all 19392
imp 18411 13555
imp 19394 89
imp 10417 19395
imp 18795 19396
all 19397
all 19398
all 19399
all 19400
imp 18436 13584
imp 19402 89
imp 10459 19403
imp 18805 19404
all 19405
all 19406
all 19407
all 19408
all 19409
imp 18452 13614
imp 19411 89
imp 10490 19412
imp 18816 19413
all 19414
all 19415
all 19416
all 19417
all 19418
all 19419
spec 18839 9263 18855
spec 19420 9261 19421
spec 19410 9227 19422
spec 19401 9188 19423
spec 19393 18970 19424
spec 19386 18974 19425
spec 19362 18985 19426
spec 19344 18989 19427
mp 18763 19428 18865
+ 17952 15131
+ 9129 19430
+ 19431 286
+ 17952 15127
+ 9132 19433
+ 19434 288
= 19432 19435
imp 19436 89
all 19437
imp 19438 89
imp 19439 89
all 19440
imp 19441 89
+ 18485 14630
+ 19443 15131
+ 9145 19444
+ 19445 286
+ 18485 14624
+ 19447 15127
+ 9336 19448
+ 19449 288
= 19446 19450
imp 19451 89
all 19452
imp 19453 89
imp 19454 89
all 19455
imp 19456 89
imp 19457 89
imp 19442 19458
imp 19459 89
imp 8630 19460
imp 10548 19461
+ 17952 893
+ 1403 19463
+ 19464 286
+ 17952 886
+ 1397 19466
+ 19467 288
= 19465 19468
imp 19469 89
all 19470
imp 19471 89
imp 19472 89
all 19473
imp 19474 89
+ 1314 14630
+ 19476 893
+ 1417 19477
+ 19478 286
+ 1314 14624
+ 19480 886
+ 1411 19481
+ 19482 288
= 19479 19483
imp 19484 89
all 19485
imp 19486 89
imp 19487 89
all 19488
imp 19489 89
imp 19490 89
imp 19475 19491
imp 19492 89
imp 7730 19493
imp 10548 19494
all 19495
+ 14629 1395
+ 19497 893
+ 9162 19498
+ 19499 286
+ 19497 886
+ 9159 19501
+ 19502 288
= 19500 19503
imp 19504 89
all 19505
imp 19506 89
imp 19507 89
all 19508
imp 19509 89
+ 1314 17628
+ 19511 893
+ 9167 19512
+ 19513 286
+ 1314 17624
+ 19515 886
+ 9609 19516
+ 19517 288
= 19514 19518
imp 19519 89
all 19520
imp 19521 89
imp 19522 89
all 19523
imp 19524 89
imp 19525 89
imp 19510 19526
imp 19527 89
imp 7751 19528
imp 10548 19529
all 19530
all 19531
spec 10715 51 11159
spec 19532 0 19533
spec 19496 51 19534
spec 19462 0 19535
mp 10548 19536 11177
mp 8628 19537 8667
mp 19309 19429 19538
mp 19027 19284 19539
+ 18972 1733
= 19541 18977
imp 19542 89
all 19543
imp 19544 89
spec 18982 0 1480
+ 18976 1733
= 19541 19547
spec 19543 0 1480
= 19541 1
= 1 19547
= 19547 1
= 19547 1917
= 18976 1
= 18976 4461
= 18975 1
= 18975 2
= 18974 1
= 18974 15315
refl 18974
law 19560
subst 19559 17952 0 18608 19561
subst 19558 15298 6600 15314 19562
subst 19558 6600 51 14206 19563
refl 18975
law 19565
subst 19557 18974 51 19564 19566
subst 19556 6600 51 14206 19567
refl 18976
law 19569
subst 19555 18975 51 19568 19570
subst 19554 1583 51 1587 19571
refl 19547
law 19573
subst 19553 18976 51 19572 19574
subst 19552 15359 1583 15363 19575
subst 19552 1583 51 1587 19576
subst 19551 19547 51 19577 19574
= 19541 1917
= 18972 1
= 18972 4461
= 18971 1
= 18971 221
= 18970 1
= 18970 15270
refl 18970
law 19586
subst 19585 17952 0 18608 19587
subst 19584 15257 2830 15269 19588
subst 19584 2830 0 2921 19589
refl 18971
law 19591
subst 19583 18970 0 19590 19592
subst 19582 1583 51 1587 19593
refl 18972
law 19595
subst 19581 18971 51 19594 19596
subst 19580 1583 51 1587 19597
refl 19541
law 19599
subst 19579 18972 51 19598 19600
subst 19550 15359 1583 15363 19601
subst 19550 1583 51 1587 19602
subst 19550 51 19547 19578 19603
mp 19548 19549 19604
intro 19605
mp 19545 19546 19606
intro 19607
mp 18984 1480 19608
+ 18987 1733
= 19610 18992
imp 19611 89
all 19612
imp 19613 89
spec 18997 0 1480
+ 18991 1733
= 19610 19616
spec 19612 0 1480
= 19610 1
= 1 19616
= 19616 1
= 19616 1917
= 18991 1
= 18991 4461
= 18990 1
= 18990 2
= 18989 1
= 18989 15315
refl 18989
law 19629
subst 19628 18970 0 19590 19630
subst 19627 15298 6600 15314 19631
subst 19627 6600 51 14206 19632
refl 18990
law 19634
subst 19626 18989 51 19633 19635
subst 19625 6600 51 14206 19636
refl 18991
law 19638
subst 19624 18990 51 19637 19639
subst 19623 1583 51 1587 19640
refl 19616
law 19642
subst 19622 18991 51 19641 19643
subst 19621 15359 1583 15363 19644
subst 19621 1583 51 1587 19645
subst 19620 19616 51 19646 19643
= 19610 1917
= 18987 1
= 18987 4461
= 18986 1
= 18986 2
= 18985 1
= 18985 15270
refl 18985
law 19655
subst 19654 18974 51 19564 19656
subst 19653 15370 1583 15374 19657
subst 19653 1583 51 1587 19658
refl 18986
law 19660
subst 19652 18985 51 19659 19661
subst 19651 6600 51 14206 19662
refl 18987
law 19664
subst 19650 18986 51 19663 19665
subst 19649 1583 51 1587 19666
refl 19610
law 19668
subst 19648 18987 51 19667 19669
subst 19619 15359 1583 15363 19670
subst 19619 1583 51 1587 19671
subst 19619 51 19616 19647 19672
mp 19617 19618 19673
intro 19674
mp 19614 19615 19675
intro 19676
mp 18999 19609 19677
intro 19678
mp 19002 19540 19679
mp 9108 9411 19680
mp 1435 1480 19681
intro 19682
dne 19683
intro 19684
intro 19685
mp 1469 1480 19686
intro 19687
mp 411 7795 19688
intro 19689
dne 19690
intro 19691
mp 421 19692 5052
mp 1469 1480 19693
intro 19694
= 1612 307
imp 19696 89
all 19697
imp 19698 89
imp 19699 89
all 19700
imp 19701 89
imp 1626 1626
imp 19702 19703
spec 1682 273 1703
spec 19704 0 19705
imp 1626 314
spec 1729 273 1730
spec 19707 273 19708
+ 273 1733
= 19710 307
imp 19711 89
all 19712
imp 19713 89
spec 19700 0 1480
= 19710 19710
spec 19712 0 1480
refl 19710
law 19718
mp 19716 19717 19719
intro 19720
mp 19714 19715 19721
intro 19722
mp 19702 19709 19723
mp 19702 19706 19724
+ 1356 273
+ 19726 288
= 1355 19727
imp 19728 89
all 19729
imp 19730 89
imp 19731 89
all 19732
imp 19733 89
+ 1354 273
+ 19735 288
= 2121 19736
imp 19737 89
all 19738
imp 19739 89
imp 19740 89
all 19741
imp 19742 89
imp 2139 1626
imp 19743 19744
spec 2164 273 2190
spec 19745 0 19746
+ 1578 2830
+ 2186 19748
+ 2186 273
+ 2188 19748
= 19751 1
+ 2188 273
= 1 19753
= 19753 1
+ 2208 1578
+ 2223 1578
= 19757 1
+ 2207 1578
+ 1 19759
+ 2222 1578
+ 5 19761
= 19762 8
= 19761 1
+ 2206 1578
+ 17 19765
+ 2221 1578
+ 117 19767
= 19768 118
= 19767 1
+ 132 2585
+ 318 2587
= 19772 863
refl 19771
law 19774
subst 19773 2585 2444 2614 19775
spec 2650 1578 2656
subst 19770 19771 2492 19776 19777
subst 19770 2492 2333 2518 19778
refl 19766
law 19780
subst 19769 19765 2333 19779 19781
spec 2665 1578 2670
subst 19764 19766 2381 19782 19783
subst 19764 2381 2227 2406 19784
refl 19760
law 19786
subst 19763 19759 2227 19785 19787
spec 2679 1578 2681
subst 19758 19760 2275 19788 19789
subst 19758 2275 2210 2295 19790
+ 2208 273
+ 2223 273
= 19793 2677
refl 19792
law 19795
subst 19794 273 1578 1596 19796
= 19753 2793
refl 19750
law 19799
subst 19798 2186 2208 2756 19800
subst 19755 19792 19756 19797 19801
subst 19755 19756 2210 19791 19802
subst 19754 19750 2210 19803 19800
+ 2208 19748
+ 2223 19748
= 19806 2677
= 19748 1
= 19748 1754
refl 19748
law 19810
subst 19809 2830 0 2921 19811
subst 19808 1862 1578 1866 19812
refl 19805
law 19814
subst 19807 19748 1578 19813 19815
+ 1 19748
= 19751 19817
refl 19749
law 19819
subst 19818 2186 2208 2756 19820
subst 19752 19805 19756 19816 19821
subst 19752 19756 2210 19791 19822
subst 19752 2210 19750 19804 19823
+ 1354 19748
+ 19825 288
= 287 19826
imp 19827 89
all 19828
imp 19829 89
imp 19830 89
all 19831
imp 19832 89
imp 16044 14043
imp 19834 89
imp 16055 14054
imp 19836 89
= 2997 19826
imp 19838 89
all 19839
imp 19840 89
imp 19841 89
all 19842
imp 19843 89
imp 19837 19844
spec 16088 2830 16113
spec 19845 2830 19846
imp 16055 14074
imp 19848 89
imp 9025 19849
imp 18765 19850
imp 16074 14088
imp 19852 89
imp 7730 19853
imp 18771 19854
all 19855
imp 16131 14103
imp 19857 89
imp 7751 19858
imp 18778 19859
all 19860
all 19861
spec 18793 51 18859
spec 19862 0 19863
spec 19856 0 19864
spec 19851 0 19865
mp 18763 19866 18865
mp 9023 19867 9042
mp 19835 19847 19868
subst 19833 2832 2188 2944 19869
subst 2199 19749 19750 19824 19870
mp 19734 19747 19871
mp 1365 19872 1480
mp 1619 19725 19873
mp 1619 1641 19874
mp 1611 19875 4469
mp 1606 19876 4481
subst 281 273 0 19877 1598
mp 1568 1602 19878
intro 19879
dne 19880
mp 1469 1480 19881
intro 19882
mp 401 19695 19883
intro 19884
dne 19885
intro 19886
mp 422 19887 7661
mp 1469 1480 19888
intro 19889
mp 1556 18969 19890
intro 19891
dne 19892
intro 19893
mp 1566 19894 9070
mp 1469 1480 19895
intro 19896
+ 5414 5413
+ 51 19898
+ 19899 0
+ 19900 286
+ 5407 5405
+ 0 19902
+ 19903 0
+ 19904 288
= 19901 19905
imp 19906 89
all 19907
imp 19908 89
imp 19909 89
all 19910
imp 19911 89
+ 5405 5414
+ 19913 5413
+ 0 19914
+ 19915 0
+ 19916 286
+ 5413 5407
+ 19918 5405
+ 0 19919
+ 19920 0
+ 19921 288
= 19917 19922
imp 19923 89
all 19924
imp 19925 89
imp 19926 89
all 19927
imp 19928 89
imp 19929 89
imp 19912 19930
imp 19931 89
+ 5057 19903
+ 19933 286
+ 5061 19899
+ 19935 288
= 19934 19936
imp 19937 89
all 19938
imp 19939 89
imp 19940 89
all 19941
imp 19942 89
+ 5073 19920
+ 19944 286
+ 5078 19915
+ 19946 288
= 19945 19947
imp 19948 89
all 19949
imp 19950 89
imp 19951 89
all 19952
imp 19953 89
imp 19954 89
imp 19943 19955
imp 19956 89
+ 5113 19903
+ 19958 286
+ 5118 19899
+ 19960 288
= 19959 19961
imp 19962 89
all 19963
imp 19964 89
imp 19965 89
all 19966
imp 19967 89
+ 5130 19920
+ 19969 286
+ 5328 19915
+ 19971 288
= 19970 19972
imp 19973 89
all 19974
imp 19975 89
imp 19976 89
all 19977
imp 19978 89
imp 19979 89
imp 19968 19980
imp 19981 89
+ 19915 17
+ 19983 286
= 19984 19922
imp 19985 89
all 19986
imp 19987 89
imp 19988 89
all 19989
imp 19990 89
imp 19991 89
imp 19912 19992
imp 19993 89
imp 19994 5528
imp 19982 19995
+ 1441 19903
+ 19997 286
+ 1438 19899
+ 19999 288
= 19998 20000
imp 20001 89
all 20002
imp 20003 89
imp 20004 89
all 20005
imp 20006 89
+ 1450 19920
+ 20008 286
+ 1446 19915
+ 20010 288
= 20009 20011
imp 20012 89
all 20013
imp 20014 89
imp 20015 89
all 20016
imp 20017 89
imp 20018 89
imp 20007 20019
imp 20020 89
+ 19920 117
+ 20022 288
= 19984 20023
imp 20024 89
all 20025
imp 20026 89
imp 20027 89
all 20028
imp 20029 89
imp 20030 89
imp 19912 20031
imp 20032 89
imp 20033 5588
imp 20021 20034
all 20035
+ 5150 19903
+ 20037 286
+ 5145 19899
+ 20039 288
= 20038 20040
imp 20041 89
all 20042
imp 20043 89
imp 20044 89
all 20045
imp 20046 89
+ 5155 19920
+ 20048 286
+ 5607 19915
+ 20050 288
= 20049 20051
imp 20052 89
all 20053
imp 20054 89
imp 20055 89
all 20056
imp 20057 89
imp 20058 89
imp 20047 20059
imp 20060 89
+ 19899 132
+ 20062 286
= 20063 19905
imp 20064 89
all 20065
imp 20066 89
imp 20067 89
all 20068
imp 20069 89
imp 20070 20031
imp 20071 89
imp 20072 5655
imp 20061 20073
all 20074
all 20075
+ 5197 19903
+ 20077 286
+ 5192 19899
+ 20079 288
= 20078 20080
imp 20081 89
all 20082
imp 20083 89
imp 20084 89
all 20085
imp 20086 89
+ 5673 19920
+ 20088 286
+ 5678 19915
+ 20090 288
= 20089 20091
imp 20092 89
all 20093
imp 20094 89
imp 20095 89
all 20096
imp 20097 89
imp 20098 89
imp 20087 20099
imp 20100 89
+ 19903 318
+ 20102 288
= 20063 20103
imp 20104 89
all 20105
imp 20106 89
imp 20107 89
all 20108
imp 20109 89
imp 20110 20031
imp 20111 89
imp 20112 5726
imp 20101 20113
all 20114
all 20115
all 20116
+ 5232 19903
+ 20118 286
+ 5737 19899
+ 20120 288
= 20119 20121
imp 20122 89
all 20123
imp 20124 89
imp 20125 89
all 20126
imp 20127 89
+ 5754 19915
+ 20129 288
= 5751 20130
imp 20131 89
all 20132
imp 20133 89
imp 20134 89
all 20135
imp 20136 89
imp 20137 89
imp 20128 20138
imp 20139 89
= 19984 695
imp 20141 89
all 20142
imp 20143 89
imp 20144 89
all 20145
imp 20146 89
imp 20147 89
imp 20110 20148
imp 20149 89
imp 20150 5801
imp 20140 20151
all 20152
all 20153
all 20154
all 20155
+ 5811 19903
+ 20157 286
+ 5817 19899
+ 20159 288
= 20158 20160
imp 20161 89
all 20162
imp 20163 89
imp 20164 89
all 20165
imp 20166 89
imp 20167 5844
imp 20168 89
imp 20110 703
imp 20170 89
imp 20171 5873
imp 20169 20172
all 20173
all 20174
all 20175
all 20176
all 20177
+ 5890 19899
+ 20179 288
= 5886 20180
imp 20181 89
all 20182
imp 20183 89
imp 20184 89
all 20185
imp 20186 89
imp 20187 5917
imp 20188 89
= 20063 684
imp 20190 89
all 20191
imp 20192 89
imp 20193 89
all 20194
imp 20195 89
imp 20196 703
imp 20197 89
imp 20198 5953
imp 20189 20199
all 20200
all 20201
all 20202
all 20203
all 20204
all 20205
spec 6034 19899 6244
spec 20206 19903 20207
spec 20178 19915 20208
spec 20156 19920 20209
spec 20117 0 20210
spec 20076 0 20211
spec 20036 0 20212
spec 19996 0 20213
+ 5056 19902
+ 20215 286
+ 5060 19898
+ 20217 288
= 20216 20218
imp 20219 89
all 20220
imp 20221 89
imp 20222 89
all 20223
imp 20224 89
+ 5072 19919
+ 20226 286
+ 5077 19914
+ 20228 288
= 20227 20229
imp 20230 89
all 20231
imp 20232 89
imp 20233 89
all 20234
imp 20235 89
imp 20236 89
imp 20225 20237
imp 20238 89
+ 5112 19902
+ 20240 286
+ 5117 19898
+ 20242 288
= 20241 20243
imp 20244 89
all 20245
imp 20246 89
imp 20247 89
all 20248
imp 20249 89
+ 5327 19914
+ 20251 288
= 6290 20252
imp 20253 89
all 20254
imp 20255 89
imp 20256 89
all 20257
imp 20258 89
imp 20259 89
imp 20250 20260
imp 20261 89
= 6304 19972
imp 20263 89
all 20264
imp 20265 89
imp 20266 89
all 20267
imp 20268 89
imp 20269 89
imp 19968 20270
imp 20271 89
imp 20262 20272
imp 18765 20273
+ 1440 19902
+ 20275 286
+ 1437 19898
+ 20277 288
= 20276 20278
imp 20279 89
all 20280
imp 20281 89
imp 20282 89
all 20283
imp 20284 89
imp 20285 6339
imp 20286 89
imp 20007 15026
imp 20288 89
imp 20287 20289
imp 18771 20290
all 20291
+ 5144 19898
+ 20293 288
= 6360 20294
imp 20295 89
all 20296
imp 20297 89
imp 20298 89
all 20299
imp 20300 89
imp 20301 6381
imp 20302 89
= 6385 20040
imp 20304 89
all 20305
imp 20306 89
imp 20307 89
all 20308
imp 20309 89
imp 20310 15059
imp 20311 89
imp 20303 20312
imp 18778 20313
all 20314
all 20315
imp 17470 15075
imp 20317 89
imp 6435 20318
imp 18786 20319
all 20320
all 20321
all 20322
imp 17496 15090
imp 20324 89
imp 6488 20325
imp 18795 20326
all 20327
all 20328
all 20329
all 20330
imp 17521 13584
imp 20332 89
imp 6530 20333
imp 18805 20334
all 20335
all 20336
all 20337
all 20338
all 20339
imp 17537 13614
imp 20341 89
imp 6561 20342
imp 18816 20343
all 20344
all 20345
all 20346
all 20347
all 20348
all 20349
spec 18839 5254 18855
spec 20350 5252 20351
spec 20340 5217 20352
spec 20331 5175 20353
spec 20323 19898 20354
spec 20316 19902 20355
spec 20292 19914 20356
spec 20274 19919 20357
mp 18763 20358 18865
+ 5407 10563
+ 5112 20360
+ 20361 286
+ 5414 10559
+ 5117 20363
+ 20364 288
= 20362 20365
imp 20366 89
all 20367
imp 20368 89
imp 20369 89
all 20370
imp 20371 89
+ 10559 5407
+ 20373 10563
+ 5129 20374
+ 20375 286
+ 10563 5414
+ 20377 10559
+ 5327 20378
+ 20379 288
= 20376 20380
imp 20381 89
all 20382
imp 20383 89
imp 20384 89
all 20385
imp 20386 89
imp 20387 89
imp 20372 20388
imp 20389 89
imp 10558 20390
imp 6612 20391
spec 15195 273 15232
spec 20392 0 20393
mp 6612 20394 7345
mp 10527 20395 11193
mp 20239 20359 20396
mp 19957 20214 20397
+ 19900 1733
= 20399 19905
imp 20400 89
all 20401
imp 20402 89
spec 19910 0 1480
+ 19904 4983
= 20399 20405
spec 20401 51 1480
= 20399 1
= 1 20405
= 20405 1
= 20405 8682
= 19904 1
= 19904 4461
= 19903 1
= 19903 2
= 19902 1
= 19902 7587
refl 19902
law 20418
subst 20417 5407 0 7471 20419
subst 20416 7582 2830 7586 20420
subst 20416 2830 0 2921 20421
refl 19903
law 20423
subst 20415 19902 0 20422 20424
subst 20414 2830 0 2921 20425
refl 19904
law 20427
subst 20413 19903 0 20426 20428
subst 20412 2830 0 2921 20429
refl 20405
law 20431
subst 20411 19904 0 20430 20432
subst 20410 4984 4990 5022 20433
subst 20410 4990 1745 4991 20434
subst 20409 20405 1745 20435 20432
= 20399 1917
= 19900 1
= 19900 4461
= 19899 221
= 19898 1
= 19898 7547
refl 19898
law 20443
subst 20442 5414 0 7407 20444
subst 20441 7542 7385 7546 20445
subst 20441 7385 1578 7386 20446
refl 19899
law 20448
subst 20440 19898 1578 20447 20449
refl 19900
law 20451
subst 20439 19899 1745 20450 20452
subst 20438 2059 1745 2063 20453
refl 20399
law 20455
subst 20437 19900 1745 20454 20456
subst 20408 5025 2059 5029 20457
subst 20408 2059 1745 2063 20458
subst 20408 1745 20405 20436 20459
mp 20406 20407 20460
intro 20461
mp 20403 20404 20462
intro 20463
mp 19912 1480 20464
+ 19916 1733
= 20466 19922
imp 20467 89
all 20468
imp 20469 89
spec 19927 0 1480
+ 19921 1733
= 20466 20472
spec 20468 0 1480
= 20466 1
= 1 20472
= 20472 1
= 20472 1917
= 19921 1
= 19921 4461
= 19920 1
= 19920 2
= 19919 1
= 19919 7587
= 19918 1
+ 1578 5407
= 20486 1754
refl 20486
law 20488
subst 20487 5407 0 7471 20489
= 19918 7475
refl 19918
law 20492
subst 20491 5413 1578 7431 20493
subst 20485 20486 1862 20490 20494
subst 20485 1862 1578 1866 20495
refl 19919
law 20497
subst 20484 19918 1578 20496 20498
subst 20483 13946 1862 13950 20499
subst 20483 1862 1578 1866 20500
refl 19920
law 20502
subst 20482 19919 1578 20501 20503
subst 20481 7385 1578 7386 20504
refl 19921
law 20506
subst 20480 19920 1578 20505 20507
subst 20479 1862 1578 1866 20508
refl 20472
law 20510
subst 20478 19921 1578 20509 20511
subst 20477 7376 1862 7380 20512
subst 20477 1862 1578 1866 20513
subst 20476 20472 1578 20514 20511
= 20466 1917
= 19916 1
= 19916 4461
= 19915 1
= 19915 2
= 19914 1
= 19914 7547
= 19913 1
= 19913 7411
refl 19913
law 20525
subst 20524 5405 0 7491 20526
subst 20523 11300 2830 11304 20527
subst 20523 2830 0 2921 20528
refl 19914
law 20530
subst 20522 19913 0 20529 20531
subst 20521 7542 7385 7546 20532
subst 20521 7385 1578 7386 20533
refl 19915
law 20535
subst 20520 19914 1578 20534 20536
subst 20519 7385 1578 7386 20537
refl 19916
law 20539
subst 20518 19915 1578 20538 20540
subst 20517 1862 1578 1866 20541
refl 20466
law 20543
subst 20516 19916 1578 20542 20544
subst 20475 7376 1862 7380 20545
subst 20475 1862 1578 1866 20546
subst 20475 1578 20472 20515 20547
mp 20473 20474 20548
intro 20549
mp 20470 20471 20550
intro 20551
mp 19929 20465 20552
intro 20553
mp 19932 20398 20554
mp 5090 5402 20555
intro 20556
intro 20557
intro 20558
mp 420 20559 4488
mp 1469 1480 20560
intro 20561
+ 1583 6600
+ 2186 20563
+ 2188 20563
= 20565 1
+ 2208 20563
+ 2223 20563
= 20568 2677
= 20563 1
+ 51 6600
= 20571 221
refl 20571
law 20573
subst 20572 6600 51 14206 20574
= 20563 14210
refl 20563
law 20577
subst 20576 1583 51 1587 20578
subst 20570 20571 1578 20575 20579
refl 20567
law 20581
subst 20569 20563 1578 20580 20582
+ 1 20563
= 20565 20584
refl 20564
law 20586
subst 20585 2186 2208 2756 20587
subst 20566 20567 19756 20583 20588
subst 20566 19756 2210 19791 20589
subst 20566 2210 19750 19804 20590
+ 1354 20563
+ 20592 288
= 287 20593
imp 20594 89
all 20595
imp 20596 89
imp 20597 89
all 20598
imp 20599 89
imp 16296 14246
imp 20601 89
imp 16307 14258
imp 20603 89
= 2997 20593
imp 20605 89
all 20606
imp 20607 89
imp 20608 89
all 20609
imp 20610 89
imp 20604 20611
spec 16340 6600 16365
spec 20612 2830 20613
imp 16307 14278
imp 20615 89
imp 11524 20616
imp 18765 20617
imp 16326 14088
imp 20619 89
imp 10603 20620
imp 18771 20621
all 20622
imp 16383 14103
imp 20624 89
imp 10647 20625
imp 18778 20626
all 20627
all 20628
spec 18793 0 18859
spec 20629 0 20630
spec 20623 51 20631
spec 20618 0 20632
mp 18763 20633 18865
mp 11522 20634 11553
mp 20602 20614 20635
subst 20600 2832 2188 2944 20636
subst 2199 20564 19750 20591 20637
mp 19734 19747 20638
mp 1365 20639 1480
mp 1619 19725 20640
mp 1619 1641 20641
mp 1611 20642 4469
mp 1606 20643 4481
subst 281 273 0 20644 1598
mp 1568 1602 20645
intro 20646
dne 20647
mp 1469 1480 20648
intro 20649
mp 411 20562 20650
intro 20651
dne 20652
intro 20653
mp 421 20654 5052
mp 1469 1480 20655
intro 20656
mp 401 20657 11707
intro 20658
dne 20659
intro 20660
mp 422 20661 7661
mp 1469 1480 20662
intro 20663
mp 1546 19897 20664
intro 20665
dne 20666
intro 20667
mp 1567 20668 11745
mp 1469 1480 20669
intro 20670
mp 1524 18708 20671
intro 20672
dne 20673
intro 20674
mp 1545 20675 15503
mp 1469 1480 20676
intro 20677
mp 1502 15509 20678
intro 20679
dne 20680
intro 20681
mp 1492 1480 1480
mp 1512 20682 20683
mp 1469 1480 20684
intro 20685
+ 5405 5413
+ 0 20687
+ 20688 0
+ 20689 286
+ 5413 5405
+ 0 20691
+ 20692 0
+ 20693 288
= 20690 20694
imp 20695 89
all 20696
imp 20697 89
imp 20698 89
all 20699
imp 20700 89
+ 5405 5405
+ 20702 5413
+ 273 20703
+ 20704 0
+ 20705 286
+ 5413 5413
+ 20707 5405
+ 0 20708
+ 20709 0
+ 20710 288
= 20706 20711
imp 20712 89
all 20713
imp 20714 89
imp 20715 89
all 20716
imp 20717 89
imp 20718 89
imp 20701 20719
imp 20720 89
+ 5057 20692
+ 20722 286
+ 5061 20688
+ 20724 288
= 20723 20725
imp 20726 89
all 20727
imp 20728 89
imp 20729 89
all 20730
imp 20731 89
+ 5073 20709
+ 20733 286
+ 5078 20704
+ 20735 288
= 20734 20736
imp 20737 89
all 20738
imp 20739 89
imp 20740 89
all 20741
imp 20742 89
imp 20743 89
imp 20732 20744
imp 20745 89
+ 5113 20692
+ 20747 286
+ 5118 20688
+ 20749 288
= 20748 20750
imp 20751 89
all 20752
imp 20753 89
imp 20754 89
all 20755
imp 20756 89
+ 5130 20709
+ 20758 286
+ 5328 20704
+ 20760 288
= 20759 20761
imp 20762 89
all 20763
imp 20764 89
imp 20765 89
all 20766
imp 20767 89
imp 20768 89
imp 20757 20769
imp 20770 89
+ 20704 17
+ 20772 286
= 20773 20711
imp 20774 89
all 20775
imp 20776 89
imp 20777 89
all 20778
imp 20779 89
imp 20780 89
imp 20701 20781
imp 20782 89
imp 20783 5528
imp 20771 20784
+ 1441 20692
+ 20786 286
+ 1438 20688
+ 20788 288
= 20787 20789
imp 20790 89
all 20791
imp 20792 89
imp 20793 89
all 20794
imp 20795 89
+ 1450 20709
+ 20797 286
+ 1446 20704
+ 20799 288
= 20798 20800
imp 20801 89
all 20802
imp 20803 89
imp 20804 89
all 20805
imp 20806 89
imp 20807 89
imp 20796 20808
imp 20809 89
+ 20709 117
+ 20811 288
= 20773 20812
imp 20813 89
all 20814
imp 20815 89
imp 20816 89
all 20817
imp 20818 89
imp 20819 89
imp 20701 20820
imp 20821 89
imp 20822 5588
imp 20810 20823
all 20824
+ 5150 20692
+ 20826 286
+ 5145 20688
+ 20828 288
= 20827 20829
imp 20830 89
all 20831
imp 20832 89
imp 20833 89
all 20834
imp 20835 89
+ 5155 20709
+ 20837 286
+ 5607 20704
+ 20839 288
= 20838 20840
imp 20841 89
all 20842
imp 20843 89
imp 20844 89
all 20845
imp 20846 89
imp 20847 89
imp 20836 20848
imp 20849 89
+ 20688 132
+ 20851 286
= 20852 20694
imp 20853 89
all 20854
imp 20855 89
imp 20856 89
all 20857
imp 20858 89
imp 20859 20820
imp 20860 89
imp 20861 5655
imp 20850 20862
all 20863
all 20864
+ 5197 20692
+ 20866 286
+ 5192 20688
+ 20868 288
= 20867 20869
imp 20870 89
all 20871
imp 20872 89
imp 20873 89
all 20874
imp 20875 89
+ 5673 20709
+ 20877 286
+ 5678 20704
+ 20879 288
= 20878 20880
imp 20881 89
all 20882
imp 20883 89
imp 20884 89
all 20885
imp 20886 89
imp 20887 89
imp 20876 20888
imp 20889 89
+ 20692 318
+ 20891 288
= 20852 20892
imp 20893 89
all 20894
imp 20895 89
imp 20896 89
all 20897
imp 20898 89
imp 20899 20820
imp 20900 89
imp 20901 5726
imp 20890 20902
all 20903
all 20904
all 20905
+ 5232 20692
+ 20907 286
+ 5737 20688
+ 20909 288
= 20908 20910
imp 20911 89
all 20912
imp 20913 89
imp 20914 89
all 20915
imp 20916 89
+ 5754 20704
+ 20918 288
= 5751 20919
imp 20920 89
all 20921
imp 20922 89
imp 20923 89
all 20924
imp 20925 89
imp 20926 89
imp 20917 20927
imp 20928 89
= 20773 695
imp 20930 89
all 20931
imp 20932 89
imp 20933 89
all 20934
imp 20935 89
imp 20936 89
imp 20899 20937
imp 20938 89
imp 20939 5801
imp 20929 20940
all 20941
all 20942
all 20943
all 20944
+ 5811 20692
+ 20946 286
+ 5817 20688
+ 20948 288
= 20947 20949
imp 20950 89
all 20951
imp 20952 89
imp 20953 89
all 20954
imp 20955 89
imp 20956 5844
imp 20957 89
imp 20899 703
imp 20959 89
imp 20960 5873
imp 20958 20961
all 20962
all 20963
all 20964
all 20965
all 20966
+ 5890 20688
+ 20968 288
= 5886 20969
imp 20970 89
all 20971
imp 20972 89
imp 20973 89
all 20974
imp 20975 89
imp 20976 5917
imp 20977 89
= 20852 684
imp 20979 89
all 20980
imp 20981 89
imp 20982 89
all 20983
imp 20984 89
imp 20985 703
imp 20986 89
imp 20987 5953
imp 20978 20988
all 20989
all 20990
all 20991
all 20992
all 20993
all 20994
spec 6034 20688 6244
spec 20995 20692 20996
spec 20967 20704 20997
spec 20945 20709 20998
spec 20906 0 20999
spec 20865 0 21000
spec 20825 0 21001
spec 20785 0 21002
+ 5056 20691
+ 21004 286
+ 5060 20687
+ 21006 288
= 21005 21007
imp 21008 89
all 21009
imp 21010 89
imp 21011 89
all 21012
imp 21013 89
+ 5072 20708
+ 21015 286
+ 5077 20703
+ 21017 288
= 21016 21018
imp 21019 89
all 21020
imp 21021 89
imp 21022 89
all 21023
imp 21024 89
imp 21025 89
imp 21014 21026
imp 21027 89
imp 13430 3277
imp 21029 89
imp 13469 3301
imp 21031 89
+ 5112 20691
+ 21033 286
+ 5117 20687
+ 21035 288
= 21034 21036
imp 21037 89
all 21038
imp 21039 89
imp 21040 89
all 21041
imp 21042 89
+ 5327 20703
+ 21044 288
= 6290 21045
imp 21046 89
all 21047
imp 21048 89
imp 21049 89
all 21050
imp 21051 89
imp 21052 89
imp 21043 21053
imp 21054 89
= 6304 20761
imp 21056 89
all 21057
imp 21058 89
imp 21059 89
all 21060
imp 21061 89
imp 21062 89
imp 20757 21063
imp 21064 89
imp 21055 21065
imp 21032 21066
imp 13514 3353
imp 21068 89
+ 1440 20691
+ 21070 286
+ 1437 20687
+ 21072 288
= 21071 21073
imp 21074 89
all 21075
imp 21076 89
imp 21077 89
all 21078
imp 21079 89
imp 21080 6339
imp 21081 89
imp 20796 6353
imp 21083 89
imp 21082 21084
imp 21069 21085
all 21086
imp 13542 3396
imp 21088 89
+ 5144 20687
+ 21090 288
= 6360 21091
imp 21092 89
all 21093
imp 21094 89
imp 21095 89
all 21096
imp 21097 89
imp 21098 6381
imp 21099 89
= 6385 20829
imp 21101 89
all 21102
imp 21103 89
imp 21104 89
all 21105
imp 21106 89
imp 21107 6404
imp 21108 89
imp 21100 21109
imp 21089 21110
all 21111
all 21112
imp 13571 3458
imp 21114 89
+ 0 318
+ 5192 21116
+ 21117 288
= 6437 21118
imp 21119 89
all 21120
imp 21121 89
imp 21122 89
all 21123
imp 21124 89
imp 21125 6458
imp 21126 89
imp 6435 21127
imp 21115 21128
all 21129
all 21130
all 21131
imp 13601 3503
imp 21133 89
+ 5737 21116
+ 21135 288
= 6490 21136
imp 21137 89
all 21138
imp 21139 89
imp 21140 89
all 21141
imp 21142 89
imp 21143 6509
imp 21144 89
imp 6488 21145
imp 21134 21146
all 21147
all 21148
all 21149
all 21150
imp 13632 3570
imp 21152 89
+ 5817 21116
+ 21154 288
= 6532 21155
imp 21156 89
all 21157
imp 21158 89
imp 21159 89
all 21160
imp 21161 89
imp 21162 3610
imp 21163 89
imp 6530 21164
imp 21153 21165
all 21166
all 21167
all 21168
all 21169
all 21170
= 3621 13657
imp 21172 89
all 21173
imp 21174 89
imp 21175 89
all 21176
imp 21177 89
imp 21178 3631
imp 21179 89
+ 3646 21116
+ 21181 288
= 6563 21182
imp 21183 89
all 21184
imp 21185 89
imp 21186 89
all 21187
imp 21188 89
imp 21189 3669
imp 21190 89
imp 6561 21191
imp 21180 21192
all 21193
all 21194
all 21195
all 21196
all 21197
all 21198
+ 3620 288
= 3681 21200
imp 21201 89
all 21202
imp 21203 89
imp 21204 89
all 21205
imp 21206 89
imp 21207 3691
imp 21208 89
+ 788 21116
+ 21210 288
= 3695 21211
imp 21212 89
all 21213
imp 21214 89
imp 21215 89
all 21216
imp 21217 89
imp 21218 3716
imp 21219 89
imp 705 21220
imp 21209 21221
all 21222
all 21223
all 21224
all 21225
all 21226
all 21227
all 21228
+ 3680 288
= 3729 21230
imp 21231 89
all 21232
imp 21233 89
imp 21234 89
all 21235
imp 21236 89
imp 21237 3748
imp 21238 89
+ 3754 21116
+ 21240 288
= 3753 21241
imp 21242 89
all 21243
imp 21244 89
imp 21245 89
all 21246
imp 21247 89
imp 21248 3777
imp 21249 89
imp 705 21250
imp 21239 21251
all 21252
all 21253
all 21254
all 21255
all 21256
all 21257
all 21258
all 21259
+ 3728 288
= 3792 21261
imp 21262 89
all 21263
imp 21264 89
imp 21265 89
all 21266
imp 21267 89
imp 21268 3813
imp 21269 89
+ 3819 21116
+ 21271 288
= 3818 21272
imp 21273 89
all 21274
imp 21275 89
imp 21276 89
all 21277
imp 21278 89
imp 21279 3842
imp 21280 89
imp 705 21281
imp 21270 21282
all 21283
all 21284
all 21285
all 21286
all 21287
all 21288
all 21289
all 21290
all 21291
+ 3791 288
= 3858 21293
imp 21294 89
all 21295
imp 21296 89
imp 21297 89
all 21298
imp 21299 89
imp 21300 3879
imp 21301 89
+ 3885 21116
+ 21303 288
= 3884 21304
imp 21305 89
all 21306
imp 21307 89
imp 21308 89
all 21309
imp 21310 89
imp 21311 3908
imp 21312 89
imp 705 21313
imp 21302 21314
all 21315
all 21316
all 21317
all 21318
all 21319
all 21320
all 21321
all 21322
all 21323
all 21324
spec 3990 0 4202
spec 21325 0 21326
spec 21292 273 21327
spec 21260 0 21328
spec 21229 5254 21329
spec 21199 5252 21330
spec 21171 5217 21331
spec 21151 5175 21332
spec 21132 20687 21333
spec 21113 20691 21334
spec 21087 20703 21335
spec 21067 20708 21336
imp 13430 1491
imp 1491 13430
imp 21339 89
imp 21338 21340
spec 4240 0 4287
mp 21339 1480 1480
intro 21343
intro 21344
mp 21341 21342 21345
intro 21346
dne 21347
mp 1491 21348 1480
mp 13430 1480 21349
mp 3276 21350 4351
intro 21351
mp 21030 21337 21352
+ 5413 10563
+ 5112 21354
+ 21355 286
+ 5405 10559
+ 5117 21357
+ 21358 288
= 21356 21359
imp 21360 89
all 21361
imp 21362 89
imp 21363 89
all 21364
imp 21365 89
+ 10559 5413
+ 21367 10563
+ 5129 21368
+ 21369 286
+ 10563 5405
+ 21371 10559
+ 5327 21372
+ 21373 288
= 21370 21374
imp 21375 89
all 21376
imp 21377 89
imp 21378 89
all 21379
imp 21380 89
imp 21381 89
imp 21366 21382
imp 21383 89
imp 3326 21384
imp 6612 21385
spec 6692 273 7319
spec 21386 0 21387
mp 6612 21388 7345
mp 3258 21389 4446
mp 21028 21353 21390
mp 20746 21003 21391
+ 20689 1733
= 21393 20694
imp 21394 89
all 21395
imp 21396 89
spec 20699 0 1480
+ 20693 1733
= 21393 21399
spec 21395 0 1480
= 21393 1
= 1 21399
= 21399 1
= 21399 1917
= 20693 1
= 20693 4461
= 20692 1
= 20692 2
= 20691 1
= 20691 7587
refl 20691
law 21412
subst 21411 5413 1578 7431 21413
subst 21410 13946 1862 13950 21414
subst 21410 1862 1578 1866 21415
refl 20692
law 21417
subst 21409 20691 1578 21416 21418
subst 21408 7385 1578 7386 21419
refl 20693
law 21421
subst 21407 20692 1578 21420 21422
subst 21406 1862 1578 1866 21423
refl 21399
law 21425
subst 21405 20693 1578 21424 21426
subst 21404 7376 1862 7380 21427
subst 21404 1862 1578 1866 21428
subst 21403 21399 1578 21429 21426
= 21393 1917
= 20689 1
= 20689 4461
= 20688 1
= 20688 2
= 20687 1
= 20687 7547
refl 20687
law 21438
subst 21437 5405 0 7491 21439
subst 21436 7542 7385 7546 21440
subst 21436 7385 1578 7386 21441
refl 20688
law 21443
subst 21435 20687 1578 21442 21444
subst 21434 7385 1578 7386 21445
refl 20689
law 21447
subst 21433 20688 1578 21446 21448
subst 21432 1862 1578 1866 21449
refl 21393
law 21451
subst 21431 20689 1578 21450 21452
subst 21402 7376 1862 7380 21453
subst 21402 1862 1578 1866 21454
subst 21402 1578 21399 21430 21455
mp 21400 21401 21456
intro 21457
mp 21397 21398 21458
intro 21459
mp 20701 1480 21460
+ 20705 1733
= 21462 20711
imp 21463 89
all 21464
imp 21465 89
spec 20716 0 1480
+ 20710 1733
= 21462 21468
spec 21464 0 1480
= 21462 1
= 1 21468
= 21468 1
= 21468 1917
= 20710 1
= 20710 4461
= 20709 1
+ 0 1746
spec 3 1746 1480
= 20709 2
= 20708 1
+ 1746 5405
= 21482 1952
refl 21482
law 21484
subst 21483 5405 0 7491 21485
= 20708 7587
= 20707 1
+ 1578 5413
= 21489 1754
refl 21489
law 21491
subst 21490 5413 1578 7431 21492
= 20707 7547
refl 20707
law 21495
subst 21494 5413 1578 7431 21496
subst 21488 21489 1779 21493 21497
subst 21488 1779 1746 1780 21498
refl 20708
law 21500
subst 21487 20707 1746 21499 21501
subst 21481 21482 2041 21486 21502
subst 21481 2041 1746 2045 21503
refl 20709
law 21505
subst 21480 20708 1746 21504 21506
subst 21477 21478 1746 21479 21507
refl 20710
law 21509
subst 21476 20709 1746 21508 21510
subst 21475 2041 1746 2045 21511
refl 21468
law 21513
subst 21474 20710 1746 21512 21514
subst 21473 12662 2041 12666 21515
subst 21473 2041 1746 2045 21516
subst 21472 21468 1746 21517 21514
= 21462 1917
= 20705 1
= 20705 4461
= 20704 1
+ 1578 20703
= 21523 1754
= 20703 1
= 20703 7547
= 20702 1
= 20702 7587
refl 20702
law 21529
subst 21528 5405 0 7491 21530
subst 21527 7582 2830 7586 21531
subst 21527 2830 0 2921 21532
refl 20703
law 21534
subst 21526 20702 0 21533 21535
subst 21525 7542 7385 7546 21536
subst 21525 7385 1578 7386 21537
refl 21523
law 21539
subst 21524 20703 1578 21538 21540
+ 1 20703
= 20704 21542
refl 20704
law 21544
subst 21543 273 1578 1596 21545
subst 21522 21523 1779 21541 21546
subst 21522 1779 1746 1780 21547
refl 20705
law 21549
subst 21521 20704 1746 21548 21550
subst 21520 2041 1746 2045 21551
refl 21462
law 21553
subst 21519 20705 1746 21552 21554
subst 21471 12662 2041 12666 21555
subst 21471 2041 1746 2045 21556
subst 21471 1746 21468 21518 21557
mp 21469 21470 21558
intro 21559
mp 21466 21467 21560
intro 21561
mp 20718 21461 21562
intro 21563
mp 20721 21392 21564
mp 5090 5402 21565
intro 21566
intro 21567
intro 21568
mp 420 21569 4488
mp 1469 1480 21570
intro 21571
mp 411 21572 5047
intro 21573
dne 21574
intro 21575
mp 421 21576 5052
mp 1469 1480 21577
intro 21578
+ 14497 8841
+ 2186 21580
+ 2188 21580
= 21582 1
+ 2208 21580
+ 2223 21580
= 21585 2677
= 21580 1
= 21580 8924
refl 21580
law 21589
subst 21588 14497 1578 14513 21590
subst 21587 16166 1779 16177 21591
subst 21587 1779 1746 1780 21592
refl 21584
law 21594
subst 21586 21580 1746 21593 21595
+ 1 21580
= 21582 21597
refl 21581
law 21599
subst 21598 2186 2208 2756 21600
subst 21583 21584 12710 21596 21601
subst 21583 12710 2212 12745 21602
subst 21583 2212 12704 12759 21603
+ 1354 21580
+ 21605 288
= 287 21606
imp 21607 89
all 21608
imp 21609 89
imp 21610 89
all 21611
imp 21612 89
+ 659 14497
+ 21614 288
= 2946 21615
imp 21616 89
all 21617
imp 21618 89
imp 21619 89
all 21620
imp 21621 89
imp 21622 8960
imp 21623 89
+ 655 14497
+ 21625 288
= 2971 21626
imp 21627 89
all 21628
imp 21629 89
imp 21630 89
all 21631
imp 21632 89
imp 21633 8972
imp 21634 89
= 2997 21606
imp 21636 89
all 21637
imp 21638 89
imp 21639 89
all 21640
imp 21641 89
imp 21635 21642
+ 1367 14497
+ 21644 288
= 3007 21645
imp 21646 89
all 21647
imp 21648 89
imp 21649 89
all 21650
imp 21651 89
imp 21652 3028
imp 21653 89
+ 14497 117
+ 2120 21655
+ 21656 288
= 3032 21657
imp 21658 89
all 21659
imp 21660 89
imp 21661 89
all 21662
imp 21663 89
imp 21654 21664
all 21665
+ 1369 14497
+ 21667 288
= 3046 21668
imp 21669 89
all 21670
imp 21671 89
imp 21672 89
all 21673
imp 21674 89
imp 21675 3067
imp 21676 89
+ 2142 21655
+ 21678 288
= 3071 21679
imp 21680 89
all 21681
imp 21682 89
imp 21683 89
all 21684
imp 21685 89
imp 21677 21686
all 21687
all 21688
spec 3125 14497 3233
spec 21689 2830 21690
spec 21666 8841 21691
spec 21643 2830 21692
imp 21633 9033
imp 21694 89
imp 6623 21695
imp 21032 21696
imp 21652 3379
imp 21698 89
imp 3366 21699
imp 21069 21700
all 21701
= 3421 21668
imp 21703 89
all 21704
imp 21705 89
imp 21706 89
all 21707
imp 21708 89
imp 21709 3440
imp 21710 89
imp 3418 21711
imp 21089 21712
all 21713
all 21714
+ 2165 21116
+ 21716 288
= 3462 21717
imp 21718 89
all 21719
imp 21720 89
imp 21721 89
all 21722
imp 21723 89
imp 21724 3484
imp 21725 89
imp 705 21726
imp 21115 21727
all 21728
all 21729
all 21730
+ 3084 21116
+ 21732 288
= 3529 21733
imp 21734 89
all 21735
imp 21736 89
imp 21737 89
all 21738
imp 21739 89
imp 21740 3550
imp 21741 89
imp 3527 21742
imp 21134 21743
all 21744
all 21745
all 21746
all 21747
+ 3126 21116
+ 21749 288
= 3587 21750
imp 21751 89
all 21752
imp 21753 89
imp 21754 89
all 21755
imp 21756 89
imp 21757 3610
imp 21758 89
imp 3585 21759
imp 21153 21760
all 21761
all 21762
all 21763
all 21764
all 21765
= 3645 21182
imp 21767 89
all 21768
imp 21769 89
imp 21770 89
all 21771
imp 21772 89
imp 21773 3669
imp 21774 89
imp 3643 21775
imp 21180 21776
all 21777
all 21778
all 21779
all 21780
all 21781
all 21782
spec 21229 117 21329
spec 21783 17 21784
spec 21766 5 21785
spec 21748 1 21786
spec 21731 273 21787
spec 21715 0 21788
spec 21702 0 21789
spec 21697 0 21790
mp 21030 21791 21352
mp 6599 21792 7360
mp 21624 21693 21793
subst 21613 2832 2188 2944 21794
subst 2199 21581 12704 21604 21795
mp 12688 12701 21796
mp 1365 21797 1480
mp 12609 12679 21798
mp 11775 11788 21799
mp 11767 21800 12349
mp 1606 21801 4481
subst 279 51 0 21802 12353
mp 11752 11762 21803
intro 21804
dne 21805
mp 1469 1480 21806
intro 21807
mp 401 21579 21808
intro 21809
dne 21810
intro 21811
mp 422 21812 7661
intro 21813
mp 1565 21814 7664
mp 1469 1480 21815
intro 21816
+ 6600 4686
+ 2186 21818
+ 2188 21818
= 21820 1
+ 2208 21818
+ 2223 21818
= 21823 2677
= 21818 1
= 21818 4798
refl 21818
law 21827
subst 21826 6600 51 14206 21828
subst 21825 16421 1746 16425 21829
refl 21822
law 21831
subst 21824 21818 1746 21830 21832
+ 1 21818
= 21820 21834
refl 21819
law 21836
subst 21835 2186 2208 2756 21837
subst 21821 21822 12710 21833 21838
subst 21821 12710 2212 12745 21839
subst 21821 2212 12704 12759 21840
+ 1354 21818
+ 21842 288
= 287 21843
imp 21844 89
all 21845
imp 21846 89
imp 21847 89
all 21848
imp 21849 89
+ 659 6600
+ 21851 288
= 2946 21852
imp 21853 89
all 21854
imp 21855 89
imp 21856 89
all 21857
imp 21858 89
imp 21859 8100
imp 21860 89
+ 655 6600
+ 21862 288
= 2971 21863
imp 21864 89
all 21865
imp 21866 89
imp 21867 89
all 21868
imp 21869 89
imp 21870 11460
imp 21871 89
= 2997 21843
imp 21873 89
all 21874
imp 21875 89
imp 21876 89
all 21877
imp 21878 89
imp 21872 21879
+ 1367 6600
+ 21881 288
= 3007 21882
imp 21883 89
all 21884
imp 21885 89
imp 21886 89
all 21887
imp 21888 89
imp 21889 3028
imp 21890 89
+ 6600 117
+ 2120 21892
+ 21893 288
= 3032 21894
imp 21895 89
all 21896
imp 21897 89
imp 21898 89
all 21899
imp 21900 89
imp 21891 21901
all 21902
+ 1369 6600
+ 21904 288
= 3046 21905
imp 21906 89
all 21907
imp 21908 89
imp 21909 89
all 21910
imp 21911 89
imp 21912 3067
imp 21913 89
+ 2142 21892
+ 21915 288
= 3071 21916
imp 21917 89
all 21918
imp 21919 89
imp 21920 89
all 21921
imp 21922 89
imp 21914 21923
all 21924
all 21925
spec 3125 6600 3233
spec 21926 2830 21927
spec 21903 4686 21928
spec 21880 2830 21929
imp 21870 8638
imp 21931 89
imp 8630 21932
imp 21032 21933
imp 21889 3379
imp 21935 89
imp 7730 21936
imp 21069 21937
all 21938
= 3421 21905
imp 21940 89
all 21941
imp 21942 89
imp 21943 89
all 21944
imp 21945 89
imp 21946 3440
imp 21947 89
imp 7751 21948
imp 21089 21949
all 21950
all 21951
spec 21731 51 21787
spec 21952 0 21953
spec 21939 51 21954
spec 21934 0 21955
mp 21030 21956 21352
mp 8628 21957 8667
mp 21861 21930 21958
subst 21850 2832 2188 2944 21959
subst 2199 21819 12704 21841 21960
mp 12688 12701 21961
mp 1365 21962 1480
mp 12609 12679 21963
mp 11775 11788 21964
mp 11767 21965 12349
mp 1606 21966 4481
subst 279 51 0 21967 12353
mp 11752 11762 21968
intro 21969
dne 21970
mp 1469 1480 21971
intro 21972
mp 411 7795 21973
intro 21974
dne 21975
intro 21976
mp 421 21977 5052
mp 1469 1480 21978
intro 21979
+ 0 17958
+ 21981 0
+ 21982 286
+ 0 17953
+ 21984 0
+ 21985 288
= 21983 21986
imp 21987 89
all 21988
imp 21989 89
imp 21990 89
all 21991
imp 21992 89
+ 17941 5414
+ 273 21994
+ 21995 0
+ 21996 286
+ 17937 5407
+ 0 21998
+ 21999 0
+ 22000 288
= 21997 22001
imp 22002 89
all 22003
imp 22004 89
imp 22005 89
all 22006
imp 22007 89
imp 22008 89
imp 21993 22009
imp 22010 89
+ 9075 21984
+ 22012 286
+ 9079 21981
+ 22014 288
= 22013 22015
imp 22016 89
all 22017
imp 22018 89
imp 22019 89
all 22020
imp 22021 89
+ 9091 21999
+ 22023 286
+ 9096 21995
+ 22025 288
= 22024 22026
imp 22027 89
all 22028
imp 22029 89
imp 22030 89
all 22031
imp 22032 89
imp 22033 89
imp 22022 22034
imp 22035 89
+ 9130 21984
+ 22037 286
+ 9133 21981
+ 22039 288
= 22038 22040
imp 22041 89
all 22042
imp 22043 89
imp 22044 89
all 22045
imp 22046 89
+ 9146 21999
+ 22048 286
+ 9337 21995
+ 22050 288
= 22049 22051
imp 22052 89
all 22053
imp 22054 89
imp 22055 89
all 22056
imp 22057 89
imp 22058 89
imp 22047 22059
imp 22060 89
+ 21995 17
+ 22062 286
= 22063 22001
imp 22064 89
all 22065
imp 22066 89
imp 22067 89
all 22068
imp 22069 89
imp 22070 89
imp 21993 22071
imp 22072 89
imp 22073 9531
imp 22061 22074
+ 1404 21984
+ 22076 286
+ 1398 21981
+ 22078 288
= 22077 22079
imp 22080 89
all 22081
imp 22082 89
imp 22083 89
all 22084
imp 22085 89
+ 1418 21999
+ 22087 286
+ 1412 21995
+ 22089 288
= 22088 22090
imp 22091 89
all 22092
imp 22093 89
imp 22094 89
all 22095
imp 22096 89
imp 22097 89
imp 22086 22098
imp 22099 89
+ 21999 117
+ 22101 288
= 22063 22102
imp 22103 89
all 22104
imp 22105 89
imp 22106 89
all 22107
imp 22108 89
imp 22109 89
imp 21993 22110
imp 22111 89
imp 22112 9591
imp 22100 22113
all 22114
+ 9163 21984
+ 22116 286
+ 9160 21981
+ 22118 288
= 22117 22119
imp 22120 89
all 22121
imp 22122 89
imp 22123 89
all 22124
imp 22125 89
+ 9168 21999
+ 22127 286
+ 9610 21995
+ 22129 288
= 22128 22130
imp 22131 89
all 22132
imp 22133 89
imp 22134 89
all 22135
imp 22136 89
imp 22137 89
imp 22126 22138
imp 22139 89
+ 21981 132
+ 22141 286
= 22142 21986
imp 22143 89
all 22144
imp 22145 89
imp 22146 89
all 22147
imp 22148 89
imp 22149 22110
imp 22150 89
imp 22151 9658
imp 22140 22152
all 22153
all 22154
+ 9207 21984
+ 22156 286
+ 9204 21981
+ 22158 288
= 22157 22159
imp 22160 89
all 22161
imp 22162 89
imp 22163 89
all 22164
imp 22165 89
+ 9676 21999
+ 22167 286
+ 9681 21995
+ 22169 288
= 22168 22170
imp 22171 89
all 22172
imp 22173 89
imp 22174 89
all 22175
imp 22176 89
imp 22177 89
imp 22166 22178
imp 22179 89
+ 21984 318
+ 22181 288
= 22142 22182
imp 22183 89
all 22184
imp 22185 89
imp 22186 89
all 22187
imp 22188 89
imp 22189 22110
imp 22190 89
imp 22191 9729
imp 22180 22192
all 22193
all 22194
all 22195
+ 9241 21984
+ 22197 286
+ 9738 21981
+ 22199 288
= 22198 22200
imp 22201 89
all 22202
imp 22203 89
imp 22204 89
all 22205
imp 22206 89
+ 9755 21995
+ 22208 288
= 9752 22209
imp 22210 89
all 22211
imp 22212 89
imp 22213 89
all 22214
imp 22215 89
imp 22216 89
imp 22207 22217
imp 22218 89
= 22063 695
imp 22220 89
all 22221
imp 22222 89
imp 22223 89
all 22224
imp 22225 89
imp 22226 89
imp 22189 22227
imp 22228 89
imp 22229 9802
imp 22219 22230
all 22231
all 22232
all 22233
all 22234
+ 9811 21984
+ 22236 286
+ 9815 21981
+ 22238 288
= 22237 22239
imp 22240 89
all 22241
imp 22242 89
imp 22243 89
all 22244
imp 22245 89
imp 22246 9842
imp 22247 89
imp 22189 703
imp 22249 89
imp 22250 9871
imp 22248 22251
all 22252
all 22253
all 22254
all 22255
all 22256
+ 9885 21981
+ 22258 288
= 9883 22259
imp 22260 89
all 22261
imp 22262 89
imp 22263 89
all 22264
imp 22265 89
imp 22266 9912
imp 22267 89
= 22142 684
imp 22269 89
all 22270
imp 22271 89
imp 22272 89
all 22273
imp 22274 89
imp 22275 703
imp 22276 89
imp 22277 9948
imp 22268 22278
all 22279
all 22280
all 22281
all 22282
all 22283
all 22284
spec 10026 21981 10173
spec 22285 21984 22286
spec 22257 21995 22287
spec 22235 21999 22288
spec 22196 0 22289
spec 22155 0 22290
spec 22115 0 22291
spec 22075 0 22292
+ 9074 17953
+ 22294 286
+ 9078 17958
+ 22296 288
= 22295 22297
imp 22298 89
all 22299
imp 22300 89
imp 22301 89
all 22302
imp 22303 89
+ 9090 21998
+ 22305 286
+ 9095 21994
+ 22307 288
= 22306 22308
imp 22309 89
all 22310
imp 22311 89
imp 22312 89
all 22313
imp 22314 89
imp 22315 89
imp 22304 22316
imp 22317 89
+ 9129 17953
+ 22319 286
+ 9132 17958
+ 22321 288
= 22320 22322
imp 22323 89
all 22324
imp 22325 89
imp 22326 89
all 22327
imp 22328 89
+ 9336 21994
+ 22330 288
= 10219 22331
imp 22332 89
all 22333
imp 22334 89
imp 22335 89
all 22336
imp 22337 89
imp 22338 89
imp 22329 22339
imp 22340 89
= 10233 22051
imp 22342 89
all 22343
imp 22344 89
imp 22345 89
all 22346
imp 22347 89
imp 22348 89
imp 22047 22349
imp 22350 89
imp 22341 22351
imp 21032 22352
+ 1403 17953
+ 22354 286
+ 1397 17958
+ 22356 288
= 22355 22357
imp 22358 89
all 22359
imp 22360 89
imp 22361 89
all 22362
imp 22363 89
imp 22364 10268
imp 22365 89
imp 22086 10282
imp 22367 89
imp 22366 22368
imp 21069 22369
all 22370
+ 9159 17958
+ 22372 288
= 10289 22373
imp 22374 89
all 22375
imp 22376 89
imp 22377 89
all 22378
imp 22379 89
imp 22380 10310
imp 22381 89
= 10314 22119
imp 22383 89
all 22384
imp 22385 89
imp 22386 89
all 22387
imp 22388 89
imp 22389 10333
imp 22390 89
imp 22382 22391
imp 21089 22392
all 22393
all 22394
+ 9204 21116
+ 22396 288
= 10366 22397
imp 22398 89
all 22399
imp 22400 89
imp 22401 89
all 22402
imp 22403 89
imp 22404 10387
imp 22405 89
imp 10364 22406
imp 21115 22407
all 22408
all 22409
all 22410
+ 9738 21116
+ 22412 288
= 10419 22413
imp 22414 89
all 22415
imp 22416 89
imp 22417 89
all 22418
imp 22419 89
imp 22420 10438
imp 22421 89
imp 10417 22422
imp 21134 22423
all 22424
all 22425
all 22426
all 22427
+ 9815 21116
+ 22429 288
= 10461 22430
imp 22431 89
all 22432
imp 22433 89
imp 22434 89
all 22435
imp 22436 89
imp 22437 3610
imp 22438 89
imp 10459 22439
imp 21153 22440
all 22441
all 22442
all 22443
all 22444
all 22445
= 10492 21182
imp 22447 89
all 22448
imp 22449 89
imp 22450 89
all 22451
imp 22452 89
imp 22453 3669
imp 22454 89
imp 10490 22455
imp 21180 22456
all 22457
all 22458
all 22459
all 22460
all 22461
all 22462
spec 21229 9263 21329
spec 22463 9261 22464
spec 22446 9227 22465
spec 22428 9188 22466
spec 22411 17958 22467
spec 22395 17953 22468
spec 22371 21994 22469
spec 22353 21998 22470
mp 21030 22471 21352
+ 17952 6628
+ 9129 22473
+ 22474 286
+ 17952 6624
+ 9132 22476
+ 22477 288
= 22475 22478
imp 22479 89
all 22480
imp 22481 89
imp 22482 89
all 22483
imp 22484 89
+ 5406 892
+ 22486 14630
+ 22487 6628
+ 9145 22488
+ 22489 286
+ 22486 14624
+ 22491 6624
+ 9336 22492
+ 22493 288
= 22490 22494
imp 22495 89
all 22496
imp 22497 89
imp 22498 89
all 22499
imp 22500 89
imp 22501 89
imp 22485 22502
imp 22503 89
imp 9025 22504
imp 10548 22505
spec 19496 0 19534
spec 22506 0 22507
mp 10548 22508 11177
mp 9023 22509 9042
mp 22318 22472 22510
mp 22036 22293 22511
+ 21982 1733
= 22513 21986
imp 22514 89
all 22515
imp 22516 89
spec 21991 0 1480
+ 21985 1733
= 22513 22519
spec 22515 0 1480
= 22513 1
= 1 22519
= 22519 1
= 11687 2
subst 22525 1733 0 1913 11696
= 22519 1917
= 21985 1
= 21985 4461
= 21984 1
= 21984 2
refl 21984
law 22532
subst 22531 17953 0 18646 22533
subst 22530 2830 0 2921 22534
refl 21985
law 22536
subst 22529 21984 0 22535 22537
subst 22528 2830 0 2921 22538
refl 22519
law 22540
subst 22527 21985 0 22539 22541
subst 22524 11687 2830 22526 22542
subst 22524 2830 0 2921 22543
subst 22523 22519 0 22544 22541
= 22513 1917
= 21982 1
= 21982 4461
= 21981 1
= 21981 2
refl 21981
law 22551
subst 22550 17958 0 18613 22552
subst 22549 2830 0 2921 22553
refl 21982
law 22555
subst 22548 21981 0 22554 22556
subst 22547 2830 0 2921 22557
refl 22513
law 22559
subst 22546 21982 0 22558 22560
subst 22522 11687 2830 22526 22561
subst 22522 2830 0 2921 22562
subst 22522 0 22519 22545 22563
mp 22520 22521 22564
intro 22565
mp 22517 22518 22566
intro 22567
mp 21993 1480 22568
+ 21996 1733
= 22570 22001
imp 22571 89
all 22572
imp 22573 89
spec 22006 0 1480
+ 22000 4983
= 22570 22576
spec 22572 51 1480
= 22570 1
= 1 22576
= 22576 1
= 22576 8682
= 22000 1
= 22000 4461
= 21999 1
= 21999 2
= 21998 1
= 21998 7475
refl 21998
law 22589
subst 22588 17937 0 18561 22590
subst 22587 7458 2830 7474 22591
subst 22587 2830 0 2921 22592
refl 21999
law 22594
subst 22586 21998 0 22593 22595
subst 22585 2830 0 2921 22596
refl 22000
law 22598
subst 22584 21999 0 22597 22599
subst 22583 2830 0 2921 22600
refl 22576
law 22602
subst 22582 22000 0 22601 22603
subst 22581 4984 4990 5022 22604
subst 22581 4990 1745 4991 22605
subst 22580 22576 1745 22606 22603
= 22570 1917
= 21996 1
= 21996 4461
= 21995 1
+ 1578 21994
= 22612 1754
= 21994 1
= 21994 7411
refl 21994
law 22616
subst 22615 17941 51 18535 22617
subst 22614 17687 1583 17691 22618
subst 22614 1583 51 1587 22619
refl 22612
law 22621
subst 22613 21994 51 22620 22622
+ 1 21994
= 21995 22624
refl 21995
law 22626
subst 22625 273 1578 1596 22627
subst 22611 22612 1857 22623 22628
subst 22611 1857 1745 1858 22629
refl 21996
law 22631
subst 22610 21995 1745 22630 22632
subst 22609 2059 1745 2063 22633
refl 22570
law 22635
subst 22608 21996 1745 22634 22636
subst 22579 5025 2059 5029 22637
subst 22579 2059 1745 2063 22638
subst 22579 1745 22576 22607 22639
mp 22577 22578 22640
intro 22641
mp 22574 22575 22642
intro 22643
mp 22008 22569 22644
intro 22645
mp 22011 22512 22646
mp 9108 9411 22647
mp 1435 1480 22648
intro 22649
dne 22650
intro 22651
intro 22652
mp 1469 1480 22653
intro 22654
mp 401 21980 22655
intro 22656
dne 22657
intro 22658
mp 422 22659 7661
mp 1469 1480 22660
intro 22661
mp 1556 21817 22662
intro 22663
dne 22664
intro 22665
mp 1566 22666 9070
mp 1469 1480 22667
intro 22668
+ 2830 2200
+ 2186 22670
+ 2188 22670
= 22672 1
+ 2208 22670
+ 2223 22670
= 22675 2677
= 22670 1
+ 0 2200
= 22678 2
refl 22678
law 22680
subst 22679 2200 1746 2799 22681
= 22670 2803
refl 22670
law 22684
subst 22683 2830 0 2921 22685
subst 22677 22678 21478 22682 22686
subst 22677 21478 1746 21479 22687
refl 22674
law 22689
subst 22676 22670 1746 22688 22690
+ 1 22670
= 22672 22692
refl 22671
law 22694
subst 22693 2186 2208 2756 22695
subst 22673 22674 12710 22691 22696
subst 22673 12710 2212 12745 22697
subst 22673 2212 12704 12759 22698
+ 1354 22670
+ 22700 288
= 287 22701
imp 22702 89
all 22703
imp 22704 89
imp 22705 89
all 22706
imp 22707 89
imp 14365 2967
imp 22709 89
imp 14389 2992
imp 22711 89
= 2997 22701
imp 22713 89
all 22714
imp 22715 89
imp 22716 89
all 22717
imp 22718 89
imp 22712 22719
imp 14406 3028
imp 22721 89
+ 2120 8170
+ 22723 288
= 3032 22724
imp 22725 89
all 22726
imp 22727 89
imp 22728 89
all 22729
imp 22730 89
imp 22722 22731
all 22732
= 3046 14417
imp 22734 89
all 22735
imp 22736 89
imp 22737 89
all 22738
imp 22739 89
imp 22740 3067
imp 22741 89
+ 2142 8170
+ 22743 288
= 3071 22744
imp 22745 89
all 22746
imp 22747 89
imp 22748 89
all 22749
imp 22750 89
imp 22742 22751
all 22752
all 22753
spec 3125 2830 3233
spec 22754 2830 22755
spec 22733 2200 22756
spec 22720 2830 22757
imp 14389 3337
imp 22759 89
imp 10558 22760
imp 21032 22761
imp 14406 3379
imp 22763 89
imp 10603 22764
imp 21069 22765
all 22766
= 3421 14417
imp 22768 89
all 22769
imp 22770 89
imp 22771 89
all 22772
imp 22773 89
imp 22774 3440
imp 22775 89
imp 10647 22776
imp 21089 22777
all 22778
all 22779
spec 21731 0 21787
spec 22780 0 22781
spec 22767 273 22782
spec 22762 0 22783
mp 21030 22784 21352
mp 10527 22785 11193
mp 22710 22758 22786
subst 22708 2832 2188 2944 22787
subst 2199 22671 12704 22699 22788
mp 12688 12701 22789
mp 1365 22790 1480
mp 12609 12679 22791
mp 11775 11788 22792
mp 11767 22793 12349
mp 1606 22794 4481
subst 279 51 0 22795 12353
mp 11752 11762 22796
intro 22797
dne 22798
intro 22799
mp 420 22800 4488
mp 1469 1480 22801
intro 22802
imp 14329 8079
imp 22804 89
imp 14365 8100
imp 22806 89
imp 14389 8123
imp 22808 89
imp 14329 8135
imp 22810 89
imp 22811 8155
imp 22809 22812
imp 14406 8167
imp 22814 89
imp 14329 8179
imp 22816 89
imp 22817 8190
imp 22815 22818
all 22819
= 8195 14417
imp 22821 89
all 22822
imp 22823 89
imp 22824 89
all 22825
imp 22826 89
imp 22827 8205
imp 22828 89
+ 2830 132
+ 22830 286
= 22831 8071
imp 22832 89
all 22833
imp 22834 89
imp 22835 89
all 22836
imp 22837 89
imp 22838 8179
imp 22839 89
imp 22840 8228
imp 22829 22841
all 22842
all 22843
+ 8194 288
= 8234 22845
imp 22846 89
all 22847
imp 22848 89
imp 22849 89
all 22850
imp 22851 89
imp 22852 8244
imp 22853 89
= 22831 8248
imp 22855 89
all 22856
imp 22857 89
imp 22858 89
all 22859
imp 22860 89
imp 22861 8179
imp 22862 89
imp 22863 3109
imp 22854 22864
all 22865
all 22866
all 22867
+ 8233 288
= 8264 22869
imp 22870 89
all 22871
imp 22872 89
imp 22873 89
all 22874
imp 22875 89
imp 22876 8283
imp 22877 89
imp 22861 8293
imp 22879 89
imp 22880 8307
imp 22878 22881
all 22882
all 22883
all 22884
all 22885
+ 8263 288
= 8315 22887
imp 22888 89
all 22889
imp 22890 89
imp 22891 89
all 22892
imp 22893 89
imp 22894 8335
imp 22895 89
imp 22861 703
imp 22897 89
imp 22898 8353
imp 22896 22899
all 22900
all 22901
all 22902
all 22903
all 22904
+ 8314 288
= 8362 22906
imp 22907 89
all 22908
imp 22909 89
imp 22910 89
all 22911
imp 22912 89
imp 22913 8382
imp 22914 89
= 22831 684
imp 22916 89
all 22917
imp 22918 89
imp 22919 89
all 22920
imp 22921 89
imp 22922 703
imp 22923 89
imp 22924 8416
imp 22915 22925
all 22926
all 22927
all 22928
all 22929
all 22930
all 22931
spec 8484 2830 8618
spec 22932 2830 22933
spec 22905 4686 22934
spec 22886 2830 22935
spec 22868 0 22936
spec 22844 0 22937
spec 22820 0 22938
spec 22813 0 22939
imp 14389 8638
imp 22941 89
imp 11524 22942
imp 21032 22943
spec 22767 51 22782
spec 22944 0 22945
mp 21030 22946 21352
mp 11522 22947 11553
mp 22807 22940 22948
mp 14329 1480 14472
mp 8078 22950 8712
intro 22951
mp 22805 22949 22952
mp 7818 8067 22953
mp 1389 1480 22954
intro 22955
dne 22956
intro 22957
mp 1469 1480 22958
intro 22959
mp 411 22803 22960
intro 22961
dne 22962
intro 22963
mp 421 22964 5052
mp 1469 1480 22965
intro 22966
mp 401 22967 11707
intro 22968
dne 22969
intro 22970
mp 422 22971 7661
mp 1469 1480 22972
intro 22973
mp 1546 22669 22974
intro 22975
dne 22976
intro 22977
mp 1567 22978 11745
intro 22979
mp 1543 22980 11748
mp 1469 1480 22981
intro 22982
+ 14497 4471
+ 2186 22984
+ 2188 22984
= 22986 1
+ 2208 22984
+ 2223 22984
= 22989 2677
= 22984 1
= 22984 7677
refl 22984
law 22993
subst 22992 14497 1578 14513 22994
subst 22991 12854 8787 12858 22995
subst 22991 8787 1747 8788 22996
refl 22988
law 22998
subst 22990 22984 1747 22997 22999
+ 1 22984
= 22986 23001
refl 22985
law 23003
subst 23002 2186 2208 2756 23004
subst 22987 22988 8850 23000 23005
subst 22987 8850 2213 8885 23006
subst 22987 2213 8844 8899 23007
+ 1354 22984
+ 23009 288
= 287 23010
imp 23011 89
all 23012
imp 23013 89
imp 23014 89
all 23015
imp 23016 89
imp 21622 12020
imp 23018 89
imp 21633 12032
imp 23020 89
= 2997 23010
imp 23022 89
all 23023
imp 23024 89
imp 23025 89
all 23026
imp 23027 89
imp 23021 23028
spec 21666 4471 21691
spec 23029 2830 23030
imp 13430 12045
imp 23032 89
imp 13469 12055
imp 23034 89
imp 21633 12065
imp 23036 89
imp 3326 23037
imp 23035 23038
imp 13514 12077
imp 23040 89
imp 21652 12089
imp 23042 89
imp 3366 23043
imp 23041 23044
all 23045
imp 13542 12104
imp 23047 89
imp 21709 12116
imp 23049 89
imp 3418 23050
imp 23048 23051
all 23052
all 23053
imp 13571 12132
imp 23055 89
imp 21724 12144
imp 23057 89
imp 705 23058
imp 23056 23059
all 23060
all 23061
all 23062
imp 13601 12161
imp 23064 89
imp 21740 12173
imp 23066 89
imp 3527 23067
imp 23065 23068
all 23069
all 23070
all 23071
all 23072
imp 13632 12191
imp 23074 89
imp 21757 12203
imp 23076 89
imp 3585 23077
imp 23075 23078
all 23079
all 23080
all 23081
all 23082
all 23083
imp 21178 12222
imp 23085 89
imp 21773 12234
imp 23087 89
imp 3643 23088
imp 23086 23089
all 23090
all 23091
all 23092
all 23093
all 23094
all 23095
imp 21207 12254
imp 23097 89
imp 21218 12266
imp 23099 89
imp 705 23100
imp 23098 23101
all 23102
all 23103
all 23104
all 23105
all 23106
all 23107
all 23108
imp 21237 12287
imp 23110 89
imp 21248 12299
imp 23112 89
imp 705 23113
imp 23111 23114
all 23115
all 23116
all 23117
all 23118
all 23119
all 23120
all 23121
all 23122
spec 21292 51 21327
spec 23123 0 23124
spec 23109 117 23125
spec 23096 17 23126
spec 23084 5 23127
spec 23073 1 23128
spec 23063 273 23129
spec 23054 0 23130
spec 23046 273 23131
spec 23039 0 23132
mp 7728 21350 12333
intro 23134
mp 23033 23133 23135
mp 3258 23136 4446
mp 23019 23031 23137
subst 23017 2832 2188 2944 23138
subst 2199 22985 8844 23008 23139
mp 8827 8840 23140
mp 1365 23141 1480
mp 8738 8818 23142
mp 1619 1641 23143
mp 1611 23144 4469
mp 1606 23145 4481
subst 281 273 0 23146 1598
mp 1568 1602 23147
intro 23148
dne 23149
intro 23150
mp 420 23151 4488
mp 1469 1480 23152
intro 23153
mp 411 23154 5047
intro 23155
dne 23156
intro 23157
mp 421 23158 5052
mp 1469 1480 23159
intro 23160
+ 0 9434
+ 23162 0
+ 23163 286
+ 0 9429
+ 23165 0
+ 23166 288
= 23164 23167
imp 23168 89
all 23169
imp 23170 89
imp 23171 89
all 23172
imp 23173 89
+ 9417 5414
+ 51 23175
+ 23176 0
+ 23177 286
+ 9413 5407
+ 0 23179
+ 23180 0
+ 23181 288
= 23178 23182
imp 23183 89
all 23184
imp 23185 89
imp 23186 89
all 23187
imp 23188 89
imp 23189 89
imp 23174 23190
imp 23191 89
+ 9075 23165
+ 23193 286
+ 9079 23162
+ 23195 288
= 23194 23196
imp 23197 89
all 23198
imp 23199 89
imp 23200 89
all 23201
imp 23202 89
+ 9091 23180
+ 23204 286
+ 9096 23176
+ 23206 288
= 23205 23207
imp 23208 89
all 23209
imp 23210 89
imp 23211 89
all 23212
imp 23213 89
imp 23214 89
imp 23203 23215
imp 23216 89
+ 9130 23165
+ 23218 286
+ 9133 23162
+ 23220 288
= 23219 23221
imp 23222 89
all 23223
imp 23224 89
imp 23225 89
all 23226
imp 23227 89
+ 9146 23180
+ 23229 286
+ 9337 23176
+ 23231 288
= 23230 23232
imp 23233 89
all 23234
imp 23235 89
imp 23236 89
all 23237
imp 23238 89
imp 23239 89
imp 23228 23240
imp 23241 89
+ 23176 17
+ 23243 286
= 23244 23182
imp 23245 89
all 23246
imp 23247 89
imp 23248 89
all 23249
imp 23250 89
imp 23251 89
imp 23174 23252
imp 23253 89
imp 23254 9531
imp 23242 23255
+ 1404 23165
+ 23257 286
+ 1398 23162
+ 23259 288
= 23258 23260
imp 23261 89
all 23262
imp 23263 89
imp 23264 89
all 23265
imp 23266 89
+ 1418 23180
+ 23268 286
+ 1412 23176
+ 23270 288
= 23269 23271
imp 23272 89
all 23273
imp 23274 89
imp 23275 89
all 23276
imp 23277 89
imp 23278 89
imp 23267 23279
imp 23280 89
+ 23180 117
+ 23282 288
= 23244 23283
imp 23284 89
all 23285
imp 23286 89
imp 23287 89
all 23288
imp 23289 89
imp 23290 89
imp 23174 23291
imp 23292 89
imp 23293 9591
imp 23281 23294
all 23295
+ 9163 23165
+ 23297 286
+ 9160 23162
+ 23299 288
= 23298 23300
imp 23301 89
all 23302
imp 23303 89
imp 23304 89
all 23305
imp 23306 89
+ 9168 23180
+ 23308 286
+ 9610 23176
+ 23310 288
= 23309 23311
imp 23312 89
all 23313
imp 23314 89
imp 23315 89
all 23316
imp 23317 89
imp 23318 89
imp 23307 23319
imp 23320 89
+ 23162 132
+ 23322 286
= 23323 23167
imp 23324 89
all 23325
imp 23326 89
imp 23327 89
all 23328
imp 23329 89
imp 23330 23291
imp 23331 89
imp 23332 9658
imp 23321 23333
all 23334
all 23335
+ 9207 23165
+ 23337 286
+ 9204 23162
+ 23339 288
= 23338 23340
imp 23341 89
all 23342
imp 23343 89
imp 23344 89
all 23345
imp 23346 89
+ 9676 23180
+ 23348 286
+ 9681 23176
+ 23350 288
= 23349 23351
imp 23352 89
all 23353
imp 23354 89
imp 23355 89
all 23356
imp 23357 89
imp 23358 89
imp 23347 23359
imp 23360 89
+ 23165 318
+ 23362 288
= 23323 23363
imp 23364 89
all 23365
imp 23366 89
imp 23367 89
all 23368
imp 23369 89
imp 23370 23291
imp 23371 89
imp 23372 9729
imp 23361 23373
all 23374
all 23375
all 23376
+ 9241 23165
+ 23378 286
+ 9738 23162
+ 23380 288
= 23379 23381
imp 23382 89
all 23383
imp 23384 89
imp 23385 89
all 23386
imp 23387 89
+ 9755 23176
+ 23389 288
= 9752 23390
imp 23391 89
all 23392
imp 23393 89
imp 23394 89
all 23395
imp 23396 89
imp 23397 89
imp 23388 23398
imp 23399 89
= 23244 695
imp 23401 89
all 23402
imp 23403 89
imp 23404 89
all 23405
imp 23406 89
imp 23407 89
imp 23370 23408
imp 23409 89
imp 23410 9802
imp 23400 23411
all 23412
all 23413
all 23414
all 23415
+ 9811 23165
+ 23417 286
+ 9815 23162
+ 23419 288
= 23418 23420
imp 23421 89
all 23422
imp 23423 89
imp 23424 89
all 23425
imp 23426 89
imp 23427 9842
imp 23428 89
imp 23370 703
imp 23430 89
imp 23431 9871
imp 23429 23432
all 23433
all 23434
all 23435
all 23436
all 23437
+ 9885 23162
+ 23439 288
= 9883 23440
imp 23441 89
all 23442
imp 23443 89
imp 23444 89
all 23445
imp 23446 89
imp 23447 9912
imp 23448 89
= 23323 684
imp 23450 89
all 23451
imp 23452 89
imp 23453 89
all 23454
imp 23455 89
imp 23456 703
imp 23457 89
imp 23458 9948
imp 23449 23459
all 23460
all 23461
all 23462
all 23463
all 23464
all 23465
spec 10026 23162 10173
spec 23466 23165 23467
spec 23438 23176 23468
spec 23416 23180 23469
spec 23377 0 23470
spec 23336 0 23471
spec 23296 0 23472
spec 23256 0 23473
+ 9074 9429
+ 23475 286
+ 9078 9434
+ 23477 288
= 23476 23478
imp 23479 89
all 23480
imp 23481 89
imp 23482 89
all 23483
imp 23484 89
+ 9090 23179
+ 23486 286
+ 9095 23175
+ 23488 288
= 23487 23489
imp 23490 89
all 23491
imp 23492 89
imp 23493 89
all 23494
imp 23495 89
imp 23496 89
imp 23485 23497
imp 23498 89
+ 9129 9429
+ 23500 286
+ 9132 9434
+ 23502 288
= 23501 23503
imp 23504 89
all 23505
imp 23506 89
imp 23507 89
all 23508
imp 23509 89
+ 9336 23175
+ 23511 288
= 10219 23512
imp 23513 89
all 23514
imp 23515 89
imp 23516 89
all 23517
imp 23518 89
imp 23519 89
imp 23510 23520
imp 23521 89
= 10233 23232
imp 23523 89
all 23524
imp 23525 89
imp 23526 89
all 23527
imp 23528 89
imp 23529 89
imp 23228 23530
imp 23531 89
imp 23522 23532
imp 23035 23533
+ 1403 9429
+ 23535 286
+ 1397 9434
+ 23537 288
= 23536 23538
imp 23539 89
all 23540
imp 23541 89
imp 23542 89
all 23543
imp 23544 89
imp 23545 10268
imp 23546 89
imp 23267 18337
imp 23548 89
imp 23547 23549
imp 23041 23550
all 23551
+ 9159 9434
+ 23553 288
= 10289 23554
imp 23555 89
all 23556
imp 23557 89
imp 23558 89
all 23559
imp 23560 89
imp 23561 10310
imp 23562 89
= 10314 23300
imp 23564 89
all 23565
imp 23566 89
imp 23567 89
all 23568
imp 23569 89
imp 23570 18370
imp 23571 89
imp 23563 23572
imp 23048 23573
all 23574
all 23575
imp 22404 18395
imp 23577 89
imp 10364 23578
imp 23056 23579
all 23580
all 23581
all 23582
imp 22420 18419
imp 23584 89
imp 10417 23585
imp 23065 23586
all 23587
all 23588
all 23589
all 23590
imp 22437 12203
imp 23592 89
imp 10459 23593
imp 23075 23594
all 23595
all 23596
all 23597
all 23598
all 23599
imp 22453 12234
imp 23601 89
imp 10490 23602
imp 23086 23603
all 23604
all 23605
all 23606
all 23607
all 23608
all 23609
spec 23109 9263 23125
spec 23610 9261 23611
spec 23600 9227 23612
spec 23591 9188 23613
spec 23583 9434 23614
spec 23576 9429 23615
spec 23552 23175 23616
spec 23534 23179 23617
mp 23033 23618 23135
+ 9428 6628
+ 9129 23620
+ 23621 286
+ 9428 6624
+ 9132 23623
+ 23624 288
= 23622 23625
imp 23626 89
all 23627
imp 23628 89
imp 23629 89
all 23630
imp 23631 89
+ 22486 5405
+ 23633 6628
+ 9145 23634
+ 23635 286
+ 22486 5413
+ 23637 6624
+ 9336 23638
+ 23639 288
= 23636 23640
imp 23641 89
all 23642
imp 23643 89
imp 23644 89
all 23645
imp 23646 89
imp 23647 89
imp 23632 23648
imp 23649 89
imp 6623 23650
imp 10548 23651
spec 13781 0 13819
spec 23652 0 23653
mp 10548 23654 11177
mp 6599 23655 7360
mp 23499 23619 23656
mp 23217 23474 23657
+ 23163 1733
= 23659 23167
imp 23660 89
all 23661
imp 23662 89
spec 23172 0 1480
+ 23166 1733
= 23659 23665
spec 23661 0 1480
= 23659 1
= 1 23665
= 23665 1
= 23665 1917
= 23166 1
= 23166 4461
= 23165 1
= 23165 2
refl 23165
law 23676
subst 23675 9429 0 11351 23677
subst 23674 2830 0 2921 23678
refl 23166
law 23680
subst 23673 23165 0 23679 23681
subst 23672 2830 0 2921 23682
refl 23665
law 23684
subst 23671 23166 0 23683 23685
subst 23670 11687 2830 22526 23686
subst 23670 2830 0 2921 23687
subst 23669 23665 0 23688 23685
= 23659 1917
= 23163 1
= 23163 4461
= 23162 1
= 23162 2
refl 23162
law 23695
subst 23694 9434 0 11317 23696
subst 23693 2830 0 2921 23697
refl 23163
law 23699
subst 23692 23162 0 23698 23700
subst 23691 2830 0 2921 23701
refl 23659
law 23703
subst 23690 23163 0 23702 23704
subst 23668 11687 2830 22526 23705
subst 23668 2830 0 2921 23706
subst 23668 0 23665 23689 23707
mp 23666 23667 23708
intro 23709
mp 23663 23664 23710
intro 23711
mp 23174 1480 23712
+ 23177 1733
= 23714 23182
imp 23715 89
all 23716
imp 23717 89
spec 23187 0 1480
+ 23181 4983
= 23714 23720
spec 23716 51 1480
= 23714 1
= 1 23720
= 23720 1
= 23720 8682
= 23181 1
= 23181 4461
= 23180 1
= 23180 2
= 23179 1
= 23179 7475
refl 23179
law 23733
subst 23732 9413 0 11254 23734
subst 23731 7458 2830 7474 23735
subst 23731 2830 0 2921 23736
refl 23180
law 23738
subst 23730 23179 0 23737 23739
subst 23729 2830 0 2921 23740
refl 23181
law 23742
subst 23728 23180 0 23741 23743
subst 23727 2830 0 2921 23744
refl 23720
law 23746
subst 23726 23181 0 23745 23747
subst 23725 4984 4990 5022 23748
subst 23725 4990 1745 4991 23749
subst 23724 23720 1745 23750 23747
= 23714 1917
= 23177 1
= 23177 4461
= 23176 221
= 23175 1
= 23175 7411
refl 23175
law 23758
subst 23757 9417 1578 11227 23759
subst 23756 7389 1862 7410 23760
subst 23756 1862 1578 1866 23761
refl 23176
law 23763
subst 23755 23175 1578 23762 23764
refl 23177
law 23766
subst 23754 23176 1745 23765 23767
subst 23753 2059 1745 2063 23768
refl 23714
law 23770
subst 23752 23177 1745 23769 23771
subst 23723 5025 2059 5029 23772
subst 23723 2059 1745 2063 23773
subst 23723 1745 23720 23751 23774
mp 23721 23722 23775
intro 23776
mp 23718 23719 23777
intro 23778
mp 23189 23713 23779
intro 23780
mp 23192 23658 23781
mp 9108 9411 23782
mp 1435 1480 23783
intro 23784
dne 23785
intro 23786
intro 23787
mp 1469 1480 23788
intro 23789
mp 401 23161 23790
intro 23791
dne 23792
intro 23793
mp 422 23794 7661
intro 23795
mp 1565 23796 7664
mp 1469 1480 23797
intro 23798
+ 14630 14624
+ 0 23800
+ 23801 0
+ 23802 286
+ 14624 14630
+ 0 23804
+ 23805 0
+ 23806 288
= 23803 23807
imp 23808 89
all 23809
imp 23810 89
imp 23811 89
all 23812
imp 23813 89
+ 14630 14630
+ 23815 14624
+ 51 23816
+ 23817 0
+ 23818 286
+ 14624 14624
+ 23820 14630
+ 0 23821
+ 23822 0
+ 23823 288
= 23819 23824
imp 23825 89
all 23826
imp 23827 89
imp 23828 89
all 23829
imp 23830 89
imp 23831 89
imp 23814 23832
imp 23833 89
+ 5057 23805
+ 23835 286
+ 5061 23801
+ 23837 288
= 23836 23838
imp 23839 89
all 23840
imp 23841 89
imp 23842 89
all 23843
imp 23844 89
+ 5073 23822
+ 23846 286
+ 5078 23817
+ 23848 288
= 23847 23849
imp 23850 89
all 23851
imp 23852 89
imp 23853 89
all 23854
imp 23855 89
imp 23856 89
imp 23845 23857
imp 23858 89
+ 5113 23805
+ 23860 286
+ 5118 23801
+ 23862 288
= 23861 23863
imp 23864 89
all 23865
imp 23866 89
imp 23867 89
all 23868
imp 23869 89
+ 5130 23822
+ 23871 286
+ 5328 23817
+ 23873 288
= 23872 23874
imp 23875 89
all 23876
imp 23877 89
imp 23878 89
all 23879
imp 23880 89
imp 23881 89
imp 23870 23882
imp 23883 89
+ 23817 17
+ 23885 286
= 23886 23824
imp 23887 89
all 23888
imp 23889 89
imp 23890 89
all 23891
imp 23892 89
imp 23893 89
imp 23814 23894
imp 23895 89
imp 23896 5528
imp 23884 23897
+ 1441 23805
+ 23899 286
+ 1438 23801
+ 23901 288
= 23900 23902
imp 23903 89
all 23904
imp 23905 89
imp 23906 89
all 23907
imp 23908 89
+ 1450 23822
+ 23910 286
+ 1446 23817
+ 23912 288
= 23911 23913
imp 23914 89
all 23915
imp 23916 89
imp 23917 89
all 23918
imp 23919 89
imp 23920 89
imp 23909 23921
imp 23922 89
+ 23822 117
+ 23924 288
= 23886 23925
imp 23926 89
all 23927
imp 23928 89
imp 23929 89
all 23930
imp 23931 89
imp 23932 89
imp 23814 23933
imp 23934 89
imp 23935 5588
imp 23923 23936
all 23937
+ 5150 23805
+ 23939 286
+ 5145 23801
+ 23941 288
= 23940 23942
imp 23943 89
all 23944
imp 23945 89
imp 23946 89
all 23947
imp 23948 89
+ 5155 23822
+ 23950 286
+ 5607 23817
+ 23952 288
= 23951 23953
imp 23954 89
all 23955
imp 23956 89
imp 23957 89
all 23958
imp 23959 89
imp 23960 89
imp 23949 23961
imp 23962 89
+ 23801 132
+ 23964 286
= 23965 23807
imp 23966 89
all 23967
imp 23968 89
imp 23969 89
all 23970
imp 23971 89
imp 23972 23933
imp 23973 89
imp 23974 5655
imp 23963 23975
all 23976
all 23977
+ 5197 23805
+ 23979 286
+ 5192 23801
+ 23981 288
= 23980 23982
imp 23983 89
all 23984
imp 23985 89
imp 23986 89
all 23987
imp 23988 89
+ 5673 23822
+ 23990 286
+ 5678 23817
+ 23992 288
= 23991 23993
imp 23994 89
all 23995
imp 23996 89
imp 23997 89
all 23998
imp 23999 89
imp 24000 89
imp 23989 24001
imp 24002 89
+ 23805 318
+ 24004 288
= 23965 24005
imp 24006 89
all 24007
imp 24008 89
imp 24009 89
all 24010
imp 24011 89
imp 24012 23933
imp 24013 89
imp 24014 5726
imp 24003 24015
all 24016
all 24017
all 24018
+ 5232 23805
+ 24020 286
+ 5737 23801
+ 24022 288
= 24021 24023
imp 24024 89
all 24025
imp 24026 89
imp 24027 89
all 24028
imp 24029 89
+ 5754 23817
+ 24031 288
= 5751 24032
imp 24033 89
all 24034
imp 24035 89
imp 24036 89
all 24037
imp 24038 89
imp 24039 89
imp 24030 24040
imp 24041 89
= 23886 695
imp 24043 89
all 24044
imp 24045 89
imp 24046 89
all 24047
imp 24048 89
imp 24049 89
imp 24012 24050
imp 24051 89
imp 24052 5801
imp 24042 24053
all 24054
all 24055
all 24056
all 24057
+ 5811 23805
+ 24059 286
+ 5817 23801
+ 24061 288
= 24060 24062
imp 24063 89
all 24064
imp 24065 89
imp 24066 89
all 24067
imp 24068 89
imp 24069 5844
imp 24070 89
imp 24012 703
imp 24072 89
imp 24073 5873
imp 24071 24074
all 24075
all 24076
all 24077
all 24078
all 24079
+ 5890 23801
+ 24081 288
= 5886 24082
imp 24083 89
all 24084
imp 24085 89
imp 24086 89
all 24087
imp 24088 89
imp 24089 5917
imp 24090 89
= 23965 684
imp 24092 89
all 24093
imp 24094 89
imp 24095 89
all 24096
imp 24097 89
imp 24098 703
imp 24099 89
imp 24100 5953
imp 24091 24101
all 24102
all 24103
all 24104
all 24105
all 24106
all 24107
spec 6034 23801 6244
spec 24108 23805 24109
spec 24080 23817 24110
spec 24058 23822 24111
spec 24019 0 24112
spec 23978 0 24113
spec 23938 0 24114
spec 23898 0 24115
+ 5056 23804
+ 24117 286
+ 5060 23800
+ 24119 288
= 24118 24120
imp 24121 89
all 24122
imp 24123 89
imp 24124 89
all 24125
imp 24126 89
+ 5072 23821
+ 24128 286
+ 5077 23816
+ 24130 288
= 24129 24131
imp 24132 89
all 24133
imp 24134 89
imp 24135 89
all 24136
imp 24137 89
imp 24138 89
imp 24127 24139
imp 24140 89
+ 5112 23804
+ 24142 286
+ 5117 23800
+ 24144 288
= 24143 24145
imp 24146 89
all 24147
imp 24148 89
imp 24149 89
all 24150
imp 24151 89
+ 5327 23816
+ 24153 288
= 6290 24154
imp 24155 89
all 24156
imp 24157 89
imp 24158 89
all 24159
imp 24160 89
imp 24161 89
imp 24152 24162
imp 24163 89
= 6304 23874
imp 24165 89
all 24166
imp 24167 89
imp 24168 89
all 24169
imp 24170 89
imp 24171 89
imp 23870 24172
imp 24173 89
imp 24164 24174
imp 23035 24175
+ 1440 23804
+ 24177 286
+ 1437 23800
+ 24179 288
= 24178 24180
imp 24181 89
all 24182
imp 24183 89
imp 24184 89
all 24185
imp 24186 89
imp 24187 6339
imp 24188 89
imp 23909 17422
imp 24190 89
imp 24189 24191
imp 23041 24192
all 24193
+ 5144 23800
+ 24195 288
= 6360 24196
imp 24197 89
all 24198
imp 24199 89
imp 24200 89
all 24201
imp 24202 89
imp 24203 6381
imp 24204 89
= 6385 23942
imp 24206 89
all 24207
imp 24208 89
imp 24209 89
all 24210
imp 24211 89
imp 24212 17455
imp 24213 89
imp 24205 24214
imp 23048 24215
all 24216
all 24217
imp 21125 17480
imp 24219 89
imp 6435 24220
imp 23056 24221
all 24222
all 24223
all 24224
imp 21143 17504
imp 24226 89
imp 6488 24227
imp 23065 24228
all 24229
all 24230
all 24231
all 24232
imp 21162 12203
imp 24234 89
imp 6530 24235
imp 23075 24236
all 24237
all 24238
all 24239
all 24240
all 24241
imp 21189 12234
imp 24243 89
imp 6561 24244
imp 23086 24245
all 24246
all 24247
all 24248
all 24249
all 24250
all 24251
spec 23109 5254 23125
spec 24252 5252 24253
spec 24242 5217 24254
spec 24233 5175 24255
spec 24225 23800 24256
spec 24218 23804 24257
spec 24194 23816 24258
spec 24176 23821 24259
mp 23033 24260 23135
+ 14624 15127
+ 5112 24262
+ 24263 286
+ 14630 15131
+ 5117 24265
+ 24266 288
= 24264 24267
imp 24268 89
all 24269
imp 24270 89
imp 24271 89
all 24272
imp 24273 89
+ 15131 14624
+ 24275 15127
+ 5129 24276
+ 24277 286
+ 15127 14630
+ 24279 15131
+ 5327 24280
+ 24281 288
= 24278 24282
imp 24283 89
all 24284
imp 24285 89
imp 24286 89
all 24287
imp 24288 89
imp 24289 89
imp 24274 24290
imp 24291 89
imp 8630 24292
imp 6612 24293
spec 17623 51 17662
spec 24294 0 24295
mp 6612 24296 7345
mp 8628 24297 8667
mp 24141 24261 24298
mp 23859 24116 24299
+ 23802 1733
= 24301 23807
imp 24302 89
all 24303
imp 24304 89
spec 23812 0 1480
+ 23806 1733
= 24301 24307
spec 24303 0 1480
= 24301 1
= 1 24307
= 24307 1
= 24307 1917
= 23806 1
= 23806 4461
= 23805 1
= 23805 2
= 23804 1
= 23804 15270
refl 23804
law 24320
subst 24319 14624 51 15311 24321
subst 24318 15370 1583 15374 24322
subst 24318 1583 51 1587 24323
refl 23805
law 24325
subst 24317 23804 51 24324 24326
subst 24316 6600 51 14206 24327
refl 23806
law 24329
subst 24315 23805 51 24328 24330
subst 24314 1583 51 1587 24331
refl 24307
law 24333
subst 24313 23806 51 24332 24334
subst 24312 15359 1583 15363 24335
subst 24312 1583 51 1587 24336
subst 24311 24307 51 24337 24334
= 24301 1917
= 23802 1
= 23802 4461
= 23801 1
= 23801 2
= 23800 1
= 23800 15315
refl 23800
law 24346
subst 24345 14630 0 15266 24347
subst 24344 15298 6600 15314 24348
subst 24344 6600 51 14206 24349
refl 23801
law 24351
subst 24343 23800 51 24350 24352
subst 24342 6600 51 14206 24353
refl 23802
law 24355
subst 24341 23801 51 24354 24356
subst 24340 1583 51 1587 24357
refl 24301
law 24359
subst 24339 23802 51 24358 24360
subst 24310 15359 1583 15363 24361
subst 24310 1583 51 1587 24362
subst 24310 51 24307 24338 24363
mp 24308 24309 24364
intro 24365
mp 24305 24306 24366
intro 24367
mp 23814 1480 24368
+ 23818 1733
= 24370 23824
imp 24371 89
all 24372
imp 24373 89
spec 23829 0 1480
+ 23823 1733
= 24370 24376
spec 24372 0 1480
= 24370 1
= 1 24376
= 24376 1
= 24376 1917
= 23823 1
= 23823 4461
= 23822 1
= 23822 2
= 23821 1
+ 1578 14630
= 24388 1754
refl 24388
law 24390
subst 24389 14630 0 15266 24391
= 23821 15270
= 23820 1
+ 51 14624
= 24395 221
refl 24395
law 24397
subst 24396 14624 51 15311 24398
= 23820 15315
refl 23820
law 24401
subst 24400 14624 51 15311 24402
subst 24394 24395 1578 24399 24403
refl 23821
law 24405
subst 24393 23820 1578 24404 24406
subst 24387 24388 1862 24392 24407
subst 24387 1862 1578 1866 24408
refl 23822
law 24410
subst 24386 23821 1578 24409 24411
subst 24385 7385 1578 7386 24412
refl 23823
law 24414
subst 24384 23822 1578 24413 24415
subst 24383 1862 1578 1866 24416
refl 24376
law 24418
subst 24382 23823 1578 24417 24419
subst 24381 7376 1862 7380 24420
subst 24381 1862 1578 1866 24421
subst 24380 24376 1578 24422 24419
= 24370 1917
= 23818 1
= 23818 4461
= 23817 221
= 23816 1
= 23816 15315
= 23815 1
= 23815 15270
refl 23815
law 24432
subst 24431 14630 0 15266 24433
subst 24430 15257 2830 15269 24434
subst 24430 2830 0 2921 24435
refl 23816
law 24437
subst 24429 23815 0 24436 24438
subst 24428 15298 6600 15314 24439
subst 24428 6600 51 14206 24440
refl 23817
law 24442
subst 24427 23816 51 24441 24443
refl 23818
law 24445
subst 24426 23817 1578 24444 24446
subst 24425 1862 1578 1866 24447
refl 24370
law 24449
subst 24424 23818 1578 24448 24450
subst 24379 7376 1862 7380 24451
subst 24379 1862 1578 1866 24452
subst 24379 1578 24376 24423 24453
mp 24377 24378 24454
intro 24455
mp 24374 24375 24456
intro 24457
mp 23831 24369 24458
intro 24459
mp 23834 24300 24460
mp 5090 5402 24461
intro 24462
intro 24463
mp 1469 1480 24464
intro 24465
mp 411 7795 24466
intro 24467
dne 24468
intro 24469
mp 421 24470 5052
mp 1469 1480 24471
intro 24472
+ 6600 1583
+ 2186 24474
+ 2188 24474
= 24476 1
+ 2208 24474
+ 2223 24474
= 24479 2677
= 24474 1
+ 51 1583
= 24482 221
refl 24482
law 24484
subst 24483 1583 51 1587 24485
= 24474 12382
refl 24474
law 24488
subst 24487 6600 51 14206 24489
subst 24481 24482 1578 24486 24490
refl 24478
law 24492
subst 24480 24474 1578 24491 24493
+ 1 24474
= 24476 24495
refl 24475
law 24497
subst 24496 2186 2208 2756 24498
subst 24477 24478 19756 24494 24499
subst 24477 19756 2210 19791 24500
subst 24477 2210 19750 19804 24501
+ 1354 24474
+ 24503 288
= 287 24504
imp 24505 89
all 24506
imp 24507 89
imp 24508 89
all 24509
imp 24510 89
imp 21859 12418
imp 24512 89
imp 21870 12430
imp 24514 89
= 2997 24504
imp 24516 89
all 24517
imp 24518 89
imp 24519 89
all 24520
imp 24521 89
imp 24515 24522
spec 21903 1583 21928
spec 24523 2830 24524
imp 21870 12450
imp 24526 89
imp 9025 24527
imp 23035 24528
imp 21889 12089
imp 24530 89
imp 7730 24531
imp 23041 24532
all 24533
imp 21946 12116
imp 24535 89
imp 7751 24536
imp 23048 24537
all 24538
all 24539
spec 23063 51 23129
spec 24540 0 24541
spec 24534 0 24542
spec 24529 0 24543
mp 23033 24544 23135
mp 9023 24545 9042
mp 24513 24525 24546
subst 24511 2832 2188 2944 24547
subst 2199 24475 19750 24502 24548
mp 19734 19747 24549
mp 1365 24550 1480
mp 1619 19725 24551
mp 1619 1641 24552
mp 1611 24553 4469
mp 1606 24554 4481
subst 281 273 0 24555 1598
mp 1568 1602 24556
intro 24557
dne 24558
mp 1469 1480 24559
intro 24560
mp 401 24473 24561
intro 24562
dne 24563
intro 24564
mp 422 24565 7661
mp 1469 1480 24566
intro 24567
mp 1556 23799 24568
intro 24569
dne 24570
intro 24571
mp 1566 24572 9070
mp 1469 1480 24573
intro 24574
imp 14329 16520
imp 24576 89
imp 14365 12020
imp 24578 89
imp 14389 16532
imp 24580 89
imp 14329 16544
imp 24582 89
imp 24583 8155
imp 24581 24584
imp 14406 16549
imp 24586 89
imp 14329 16559
imp 24588 89
imp 24589 8190
imp 24587 24590
all 24591
imp 22827 16572
imp 24593 89
imp 22838 16559
imp 24595 89
imp 24596 8228
imp 24594 24597
all 24598
all 24599
imp 22852 16599
imp 24601 89
imp 22861 16559
imp 24603 89
imp 24604 3109
imp 24602 24605
all 24606
all 24607
all 24608
imp 22876 16632
imp 24610 89
imp 22861 16642
imp 24612 89
imp 24613 8307
imp 24611 24614
all 24615
all 24616
all 24617
all 24618
spec 22905 4471 22934
spec 24619 2830 24620
spec 24609 0 24621
spec 24600 0 24622
spec 24592 0 24623
spec 24585 0 24624
imp 14389 12065
imp 24626 89
imp 10558 24627
imp 23035 24628
imp 14406 12089
imp 24630 89
imp 10603 24631
imp 23041 24632
all 24633
imp 22774 12116
imp 24635 89
imp 10647 24636
imp 23048 24637
all 24638
all 24639
spec 23063 0 23129
spec 24640 0 24641
spec 24634 273 24642
spec 24629 0 24643
mp 23033 24644 23135
mp 10527 24645 11193
mp 24579 24625 24646
mp 16519 22950 16839
intro 24648
mp 24577 24647 24649
mp 7818 8067 24650
mp 1389 1480 24651
intro 24652
dne 24653
intro 24654
intro 24655
mp 420 24656 4488
mp 1469 1480 24657
intro 24658
+ 2830 1578
+ 2186 24660
+ 2188 24660
= 24662 1
+ 2208 24660
+ 2223 24660
= 24665 2677
= 24660 1
= 24660 12491
refl 24660
law 24669
subst 24668 2830 0 2921 24670
subst 24667 7385 1578 7386 24671
refl 24664
law 24673
subst 24666 24660 1578 24672 24674
+ 1 24660
= 24662 24676
refl 24661
law 24678
subst 24677 2186 2208 2756 24679
subst 24663 24664 19756 24675 24680
subst 24663 19756 2210 19791 24681
subst 24663 2210 19750 19804 24682
+ 1354 24660
+ 24684 288
= 287 24685
imp 24686 89
all 24687
imp 24688 89
imp 24689 89
all 24690
imp 24691 89
imp 14365 12526
imp 24693 89
imp 14389 12538
imp 24695 89
= 2997 24685
imp 24697 89
all 24698
imp 24699 89
imp 24700 89
all 24701
imp 24702 89
imp 24696 24703
spec 22733 1578 22756
spec 24704 2830 24705
imp 14389 12558
imp 24707 89
imp 11524 24708
imp 23035 24709
spec 24634 51 24642
spec 24710 0 24711
mp 23033 24712 23135
mp 11522 24713 11553
mp 24694 24706 24714
subst 24692 2832 2188 2944 24715
subst 2199 24661 19750 24683 24716
mp 19734 19747 24717
mp 1365 24718 1480
mp 1619 19725 24719
mp 1619 1641 24720
mp 1611 24721 4469
mp 1606 24722 4481
subst 281 273 0 24723 1598
mp 1568 1602 24724
intro 24725
dne 24726
mp 1469 1480 24727
intro 24728
mp 411 24659 24729
intro 24730
dne 24731
intro 24732
mp 421 24733 5052
mp 1469 1480 24734
intro 24735
mp 401 24736 11707
intro 24737
dne 24738
intro 24739
mp 422 24740 7661
mp 1469 1480 24741
intro 24742
mp 1546 24575 24743
intro 24744
dne 24745
intro 24746
mp 1567 24747 11745
mp 1469 1480 24748
intro 24749
mp 1534 22983 24750
intro 24751
dne 24752
intro 24753
mp 1544 24754 13032
mp 1469 1480 24755
intro 24756
+ 14497 14497
+ 2186 24758
+ 2188 24758
= 24760 1
+ 2208 24758
+ 2223 24758
= 24763 2677
= 24758 1
= 24758 14517
refl 24758
law 24767
subst 24766 14497 1578 14513 24768
subst 24765 14506 1779 14516 24769
subst 24765 1779 1746 1780 24770
refl 24762
law 24772
subst 24764 24758 1746 24771 24773
+ 1 24758
= 24760 24775
refl 24759
law 24777
subst 24776 2186 2208 2756 24778
subst 24761 24762 12710 24774 24779
subst 24761 12710 2212 12745 24780
subst 24761 2212 12704 12759 24781
+ 1354 24758
+ 24783 288
= 287 24784
imp 24785 89
all 24786
imp 24787 89
imp 24788 89
all 24789
imp 24790 89
imp 21622 14553
imp 24792 89
imp 21633 14565
imp 24794 89
= 2997 24784
imp 24796 89
all 24797
imp 24798 89
imp 24799 89
all 24800
imp 24801 89
imp 24795 24802
spec 21666 14497 21691
spec 24803 2830 24804
imp 13430 13376
imp 24806 89
imp 13469 13386
imp 24808 89
imp 21633 14585
imp 24810 89
imp 3326 24811
imp 24809 24812
imp 13514 13431
imp 24814 89
imp 21652 14088
imp 24816 89
imp 3366 24817
imp 24815 24818
all 24819
imp 13542 13470
imp 24821 89
imp 21709 14103
imp 24823 89
imp 3418 24824
imp 24822 24825
all 24826
all 24827
imp 13571 13515
imp 24829 89
imp 21724 14119
imp 24831 89
imp 705 24832
imp 24830 24833
all 24834
all 24835
all 24836
imp 13601 13543
imp 24838 89
imp 21740 14134
imp 24840 89
imp 3527 24841
imp 24839 24842
all 24843
all 24844
all 24845
all 24846
imp 13632 13572
imp 24848 89
imp 21757 13584
imp 24850 89
imp 3585 24851
imp 24849 24852
all 24853
all 24854
all 24855
all 24856
all 24857
imp 21178 13602
imp 24859 89
imp 21773 13614
imp 24861 89
imp 3643 24862
imp 24860 24863
all 24864
all 24865
all 24866
all 24867
all 24868
all 24869
imp 21207 13633
imp 24871 89
imp 21218 13645
imp 24873 89
imp 705 24874
imp 24872 24875
all 24876
all 24877
all 24878
all 24879
all 24880
all 24881
all 24882
imp 21237 13665
imp 24884 89
imp 21248 13677
imp 24886 89
imp 705 24887
imp 24885 24888
all 24889
all 24890
all 24891
all 24892
all 24893
all 24894
all 24895
all 24896
spec 21292 0 21327
spec 24897 0 24898
spec 24883 117 24899
spec 24870 17 24900
spec 24858 5 24901
spec 24847 1 24902
spec 24837 273 24903
spec 24828 0 24904
spec 24820 273 24905
spec 24813 0 24906
mp 10601 21350 13711
intro 24908
mp 24807 24907 24909
mp 3258 24910 4446
mp 24793 24805 24911
subst 24791 2832 2188 2944 24912
subst 2199 24759 12704 24782 24913
mp 12688 12701 24914
mp 1365 24915 1480
mp 12609 12679 24916
mp 11775 11788 24917
mp 11767 24918 12349
mp 1606 24919 4481
subst 279 51 0 24920 12353
mp 11752 11762 24921
intro 24922
dne 24923
intro 24924
mp 420 24925 4488
mp 1469 1480 24926
intro 24927
mp 411 24928 5047
intro 24929
dne 24930
intro 24931
mp 421 24932 5052
mp 1469 1480 24933
intro 24934
+ 14497 2830
+ 2186 24936
+ 2188 24936
= 24938 1
+ 2208 24936
+ 2223 24936
= 24941 2677
= 24936 1
= 24936 2927
refl 24936
law 24945
subst 24944 14497 1578 14513 24946
subst 24943 19748 1862 19812 24947
subst 24943 1862 1578 1866 24948
refl 24940
law 24950
subst 24942 24936 1578 24949 24951
+ 1 24936
= 24938 24953
refl 24937
law 24955
subst 24954 2186 2208 2756 24956
subst 24939 24940 19756 24952 24957
subst 24939 19756 2210 19791 24958
subst 24939 2210 19750 19804 24959
+ 1354 24936
+ 24961 288
= 287 24962
imp 24963 89
all 24964
imp 24965 89
imp 24966 89
all 24967
imp 24968 89
imp 21622 14043
imp 24970 89
imp 21633 14054
imp 24972 89
= 2997 24962
imp 24974 89
all 24975
imp 24976 89
imp 24977 89
all 24978
imp 24979 89
imp 24973 24980
spec 21666 2830 21691
spec 24981 2830 24982
imp 21633 14074
imp 24984 89
imp 6623 24985
imp 24809 24986
spec 24820 0 24905
spec 24987 0 24988
mp 24807 24989 24909
mp 6599 24990 7360
mp 24971 24983 24991
subst 24969 2832 2188 2944 24992
subst 2199 24937 19750 24960 24993
mp 19734 19747 24994
mp 1365 24995 1480
mp 1619 19725 24996
mp 1619 1641 24997
mp 1611 24998 4469
mp 1606 24999 4481
subst 281 273 0 25000 1598
mp 1568 1602 25001
intro 25002
dne 25003
mp 1469 1480 25004
intro 25005
mp 401 24935 25006
intro 25007
dne 25008
intro 25009
mp 422 25010 7661
intro 25011
mp 1565 25012 7664
mp 1469 1480 25013
intro 25014
+ 6600 6600
+ 2186 25016
+ 2188 25016
= 25018 1
+ 2208 25016
+ 2223 25016
= 25021 2677
= 25016 1
= 25016 14210
refl 25016
law 25025
subst 25024 6600 51 14206 25026
subst 25023 20571 1578 20575 25027
refl 25020
law 25029
subst 25022 25016 1578 25028 25030
+ 1 25016
= 25018 25032
refl 25017
law 25034
subst 25033 2186 2208 2756 25035
subst 25019 25020 19756 25031 25036
subst 25019 19756 2210 19791 25037
subst 25019 2210 19750 19804 25038
+ 1354 25016
+ 25040 288
= 287 25041
imp 25042 89
all 25043
imp 25044 89
imp 25045 89
all 25046
imp 25047 89
imp 21859 14246
imp 25049 89
imp 21870 14258
imp 25051 89
= 2997 25041
imp 25053 89
all 25054
imp 25055 89
imp 25056 89
all 25057
imp 25058 89
imp 25052 25059
spec 21903 6600 21928
spec 25060 2830 25061
imp 21870 14278
imp 25063 89
imp 8630 25064
imp 24809 25065
imp 21889 14088
imp 25067 89
imp 7730 25068
imp 24815 25069
all 25070
imp 21946 14103
imp 25072 89
imp 7751 25073
imp 24822 25074
all 25075
all 25076
spec 24837 51 24903
spec 25077 0 25078
spec 25071 51 25079
spec 25066 0 25080
mp 24807 25081 24909
mp 8628 25082 8667
mp 25050 25062 25083
subst 25048 2832 2188 2944 25084
subst 2199 25017 19750 25039 25085
mp 19734 19747 25086
mp 1365 25087 1480
mp 1619 19725 25088
mp 1619 1641 25089
mp 1611 25090 4469
mp 1606 25091 4481
subst 281 273 0 25092 1598
mp 1568 1602 25093
intro 25094
dne 25095
mp 1469 1480 25096
intro 25097
mp 411 7795 25098
intro 25099
dne 25100
intro 25101
mp 421 25102 5052
mp 1469 1480 25103
intro 25104
= 11768 298
imp 25106 89
all 25107
imp 25108 89
imp 25109 89
all 25110
imp 25111 89
imp 11782 11782
imp 25112 25113
spec 11823 51 11824
spec 25114 0 25115
imp 11782 305
spec 1729 51 1730
spec 25117 51 25118
= 15359 298
imp 25120 89
all 25121
imp 25122 89
spec 25110 0 1480
= 15359 15359
spec 25121 0 1480
mp 25125 25126 15362
intro 25127
mp 25123 25124 25128
intro 25129
mp 25112 25119 25130
mp 25112 25116 25131
+ 1356 51
+ 25133 288
= 1355 25134
imp 25135 89
all 25136
imp 25137 89
imp 25138 89
all 25139
imp 25140 89
+ 1354 51
+ 25142 288
= 2121 25143
imp 25144 89
all 25145
imp 25146 89
imp 25147 89
all 25148
imp 25149 89
imp 2139 11782
imp 25150 25151
spec 2164 51 2190
spec 25152 0 25153
+ 6600 2830
+ 2186 25155
+ 2186 51
+ 2188 25155
= 25158 1
+ 2188 51
= 1 25160
= 25160 1
+ 2208 51
+ 2223 51
= 25164 1
+ 2207 51
+ 1 25166
+ 2222 51
+ 5 25168
= 25169 8
= 25168 1
+ 2206 51
+ 17 25172
+ 2221 51
+ 117 25174
= 25175 118
= 25174 1
+ 132 1525
+ 318 2592
= 25179 863
refl 25178
law 25181
subst 25180 1525 2443 2599 25182
spec 2650 51 2656
subst 25177 25178 2498 25183 25184
subst 25177 2498 2332 2513 25185
refl 25173
law 25187
subst 25176 25172 2332 25186 25188
spec 2665 51 2670
subst 25171 25173 2387 25189 25190
subst 25171 2387 2226 2401 25191
refl 25167
law 25193
subst 25170 25166 2226 25192 25194
spec 2679 51 2681
subst 25165 25167 2281 25195 25196
subst 25165 2281 2209 2290 25197
= 25160 4789
refl 25157
law 25200
subst 25199 2186 2208 2756 25201
subst 25162 25163 2209 25198 25202
subst 25161 25157 2209 25203 25201
+ 2208 25155
+ 2223 25155
= 25206 2677
= 25155 1
+ 51 2830
= 25209 221
refl 25209
law 25211
subst 25210 2830 0 2921 25212
= 25155 2927
refl 25155
law 25215
subst 25214 6600 51 14206 25216
subst 25208 25209 1583 25213 25217
subst 25208 1583 51 1587 25218
refl 25205
law 25220
subst 25207 25155 51 25219 25221
+ 1 25155
= 25158 25223
refl 25156
law 25225
subst 25224 2186 2208 2756 25226
subst 25159 25205 25163 25222 25227
subst 25159 25163 2209 25198 25228
subst 25159 2209 25157 25204 25229
+ 1354 25155
+ 25231 288
= 287 25232
imp 25233 89
all 25234
imp 25235 89
imp 25236 89
all 25237
imp 25238 89
imp 21859 14043
imp 25240 89
imp 21870 14054
imp 25242 89
= 2997 25232
imp 25244 89
all 25245
imp 25246 89
imp 25247 89
all 25248
imp 25249 89
imp 25243 25250
spec 21903 2830 21928
spec 25251 2830 25252
imp 21870 14074
imp 25254 89
imp 9025 25255
imp 24809 25256
spec 25071 0 25079
spec 25257 0 25258
mp 24807 25259 24909
mp 9023 25260 9042
mp 25241 25253 25261
subst 25239 2832 2188 2944 25262
subst 2199 25156 25157 25230 25263
mp 25141 25154 25264
mp 1365 25265 1480
mp 11775 25132 25266
mp 11775 11788 25267
mp 11767 25268 12349
mp 1606 25269 4481
subst 279 51 0 25270 12353
mp 11752 11762 25271
intro 25272
dne 25273
mp 1469 1480 25274
intro 25275
mp 401 25105 25276
intro 25277
dne 25278
intro 25279
mp 422 25280 7661
mp 1469 1480 25281
intro 25282
mp 1556 25015 25283
intro 25284
dne 25285
intro 25286
mp 1566 25287 9070
mp 1469 1480 25288
intro 25289
+ 2830 14497
+ 2186 25291
+ 2188 25291
= 25293 1
+ 2208 25291
+ 2223 25291
= 25296 2677
= 25291 1
+ 0 14497
= 25299 2
refl 25299
law 25301
subst 25300 14497 1578 14513 25302
= 25291 14517
refl 25291
law 25305
subst 25304 2830 0 2921 25306
subst 25298 25299 7385 25303 25307
subst 25298 7385 1578 7386 25308
refl 25295
law 25310
subst 25297 25291 1578 25309 25311
+ 1 25291
= 25293 25313
refl 25292
law 25315
subst 25314 2186 2208 2756 25316
subst 25294 25295 19756 25312 25317
subst 25294 19756 2210 19791 25318
subst 25294 2210 19750 19804 25319
+ 1354 25291
+ 25321 288
= 287 25322
imp 25323 89
all 25324
imp 25325 89
imp 25326 89
all 25327
imp 25328 89
imp 14365 14553
imp 25330 89
imp 14389 14565
imp 25332 89
= 2997 25322
imp 25334 89
all 25335
imp 25336 89
imp 25337 89
all 25338
imp 25339 89
imp 25333 25340
spec 22733 14497 22756
spec 25341 2830 25342
imp 14389 14585
imp 25344 89
imp 10558 25345
imp 24809 25346
imp 14406 14088
imp 25348 89
imp 10603 25349
imp 24815 25350
all 25351
imp 22774 14103
imp 25353 89
imp 10647 25354
imp 24822 25355
all 25356
all 25357
spec 24837 0 24903
spec 25358 0 25359
spec 25352 273 25360
spec 25347 0 25361
mp 24807 25362 24909
mp 10527 25363 11193
mp 25331 25343 25364
subst 25329 2832 2188 2944 25365
subst 2199 25292 19750 25320 25366
mp 19734 19747 25367
mp 1365 25368 1480
mp 1619 19725 25369
mp 1619 1641 25370
mp 1611 25371 4469
mp 1606 25372 4481
subst 281 273 0 25373 1598
mp 1568 1602 25374
intro 25375
dne 25376
intro 25377
mp 420 25378 4488
mp 1469 1480 25379
intro 25380
+ 2830 6600
+ 2186 25382
+ 2188 25382
= 25384 1
+ 2208 25382
+ 2223 25382
= 25387 2677
= 25382 1
+ 0 6600
= 25390 2
refl 25390
law 25392
subst 25391 6600 51 14206 25393
= 25382 14210
refl 25382
law 25396
subst 25395 2830 0 2921 25397
subst 25389 25390 6600 25394 25398
subst 25389 6600 51 14206 25399
refl 25386
law 25401
subst 25388 25382 51 25400 25402
+ 1 25382
= 25384 25404
refl 25383
law 25406
subst 25405 2186 2208 2756 25407
subst 25385 25386 25163 25403 25408
subst 25385 25163 2209 25198 25409
subst 25385 2209 25157 25204 25410
+ 1354 25382
+ 25412 288
= 287 25413
imp 25414 89
all 25415
imp 25416 89
imp 25417 89
all 25418
imp 25419 89
imp 14365 14246
imp 25421 89
imp 14389 14258
imp 25423 89
= 2997 25413
imp 25425 89
all 25426
imp 25427 89
imp 25428 89
all 25429
imp 25430 89
imp 25424 25431
spec 22733 6600 22756
spec 25432 2830 25433
imp 14389 14278
imp 25435 89
imp 11524 25436
imp 24809 25437
spec 25352 51 25360
spec 25438 0 25439
mp 24807 25440 24909
mp 11522 25441 11553
mp 25422 25434 25442
subst 25420 2832 2188 2944 25443
subst 2199 25383 25157 25411 25444
mp 25141 25154 25445
mp 1365 25446 1480
mp 11775 25132 25447
mp 11775 11788 25448
mp 11767 25449 12349
mp 1606 25450 4481
subst 279 51 0 25451 12353
mp 11752 11762 25452
intro 25453
dne 25454
mp 1469 1480 25455
intro 25456
mp 411 25381 25457
intro 25458
dne 25459
intro 25460
mp 421 25461 5052
mp 1469 1480 25462
intro 25463
mp 401 25464 11707
intro 25465
dne 25466
intro 25467
mp 422 25468 7661
mp 1469 1480 25469
intro 25470
mp 1546 25290 25471
intro 25472
dne 25473
intro 25474
mp 1567 25475 11745
mp 1469 1480 25476
intro 25477
mp 1524 24757 25478
intro 25479
dne 25480
intro 25481
mp 1545 25482 15503
mp 1469 1480 25483
intro 25484
mp 1492 20686 25485
intro 25486
dne 25487
intro 25488
= 4228 393
imp 25490 89
all 25491
imp 25492 89
imp 25493 89
all 25494
imp 25495 89
imp 25496 89
= 4228 403
imp 25498 89
all 25499
imp 25500 89
imp 25501 89
all 25502
imp 25503 89
imp 25504 89
= 4228 413
imp 25506 89
all 25507
imp 25508 89
imp 25509 89
all 25510
imp 25511 89
imp 25505 25512
imp 25497 25513
spec 423 634 1480
spec 25514 590 25515
mp 1513 25489 25516
intro 25517
intro 25518
gen 25519
gen 25520
gen 25521
gen 25522
gen 25523
gen 25524
gen 25525
gen 25526
mp 1479 1481 25527
intro 25528
+ 1316 634
+ 1319 633
= 25530 25531
+ 1326 318
+ 1331 590
= 25533 25534
imp 25535 89
imp 25532 25536
imp 25537 89
imp 25538 89
all 25539
imp 25540 89
imp 25541 89
all 25542
imp 25543 89
imp 25544 89
all 25545
imp 25546 89
imp 25547 89
all 25548
imp 25549 89
+ 1316 633
+ 1319 628
= 25551 25552
+ 1326 590
+ 1331 634
= 25554 25555
imp 25556 89
imp 25553 25557
imp 25558 89
imp 25559 89
all 25560
imp 25561 89
imp 25562 89
all 25563
imp 25564 89
imp 25565 89
all 25566
imp 25567 89
imp 25568 89
all 25569
imp 25570 89
+ 1316 628
+ 1319 630
= 25572 25573
+ 1326 634
+ 1331 633
= 25575 25576
imp 25577 89
imp 25574 25578
imp 25579 89
imp 25580 89
all 25581
imp 25582 89
imp 25583 89
all 25584
imp 25585 89
imp 25586 89
all 25587
imp 25588 89
imp 25589 89
all 25590
imp 25591 89
+ 1316 630
+ 1319 750
= 25593 25594
+ 1326 633
+ 1331 628
= 25596 25597
imp 25598 89
imp 25595 25599
imp 25600 89
imp 25601 89
all 25602
imp 25603 89
imp 25604 89
all 25605
imp 25606 89
imp 25607 89
all 25608
imp 25609 89
imp 25610 89
all 25611
imp 25612 89
+ 318 132
* 0 25614
+ 25615 892
+ 25616 1315
+ 25617 628
+ 25616 1318
+ 25619 630
= 25618 25620
+ 25615 1323
+ 1322 25622
+ 25623 1315
+ 25624 634
* 274 25614
+ 25626 892
+ 1322 25627
+ 25628 1318
+ 25629 633
= 25625 25630
imp 25631 89
imp 25621 25632
imp 25633 89
imp 25634 89
all 25635
imp 25636 89
imp 25637 89
all 25638
imp 25639 89
imp 25640 89
all 25641
imp 25642 89
spec 25611 18 1480
* 0 559
* 0 645
+ 25645 25646
+ 25647 1315
+ 25648 633
+ 25647 1318
+ 25650 628
= 25649 25651
* 274 645
+ 25645 25653
+ 1322 25654
+ 25655 1315
+ 25656 590
* 274 559
+ 25658 25646
+ 1322 25659
+ 25660 1318
+ 25661 634
= 25657 25662
imp 25663 89
imp 25652 25664
imp 25665 89
imp 25666 89
all 25667
imp 25668 89
imp 25669 89
all 25670
imp 25671 89
spec 25641 118 1480
* 0 377
* 0 864
+ 25674 25675
+ 1328 48
+ 25676 25677
+ 25678 634
+ 884 288
+ 25676 25680
+ 25681 633
= 25679 25682
+ 884 48
* 274 864
+ 25674 25685
+ 25684 25686
+ 25687 25677
+ 25688 318
* 274 377
+ 25690 25675
+ 25684 25691
+ 25692 25680
+ 25693 590
= 25689 25694
imp 25695 89
imp 25683 25696
imp 25697 89
imp 25698 89
all 25699
imp 25700 89
spec 25670 17 1480
* 0 18
* 0 118
+ 25703 25704
+ 1323 884
+ 25705 25706
+ 25707 590
+ 892 1328
+ 25705 25709
+ 25710 634
= 25708 25711
+ 892 884
* 274 118
+ 25703 25714
+ 25713 25715
+ 25716 25706
+ 25717 132
* 274 18
+ 25719 25704
+ 25713 25720
+ 25721 25709
+ 25722 318
= 25718 25723
imp 25724 89
imp 25712 25725
imp 25726 89
spec 25699 117 1480
+ 25706 590
+ 25709 634
= 25729 25730
+ 25707 25709
+ 25710 25706
= 25732 25733
+ 1328 1395
+ 25676 25735
* 274 132
+ 884 25737
+ 25736 25738
+ 25676 25738
+ 25740 25735
= 25739 25741
+ 25735 1
+ 25738 633
= 25743 25744
+ 25736 1
+ 25740 633
= 25746 25747
imp 25745 25748
imp 25742 25749
+ 25737 1400
+ 25647 25751
* 274 318
+ 1395 25753
+ 25752 25754
+ 25647 25754
+ 25756 25751
= 25755 25757
+ 25751 1
+ 25754 5
= 25759 25760
+ 25752 1
+ 25756 5
= 25762 25763
imp 25761 25764
imp 25758 25765
all 25766
* 0 694
+ 25615 25768
+ 25753 1392
+ 25769 25770
+ 25771 17
* 274 590
+ 1400 25773
+ 25769 25774
+ 25775 25770
= 25772 25776
+ 25770 1
= 25778 18
+ 25771 1
+ 25775 5
= 25780 25781
imp 25779 25782
imp 25777 25783
all 25784
all 25785
* 0 951
* 0 948
+ 25787 25788
+ 25773 1391
+ 25789 25790
+ 25791 17
* 274 634
+ 1392 25793
+ 25789 25794
+ 25795 117
= 25792 25796
+ 25791 1
+ 25795 5
= 25798 25799
imp 862 25800
imp 25797 25801
all 25802
all 25803
all 25804
+ 634 590
* 0 25806
* 0 683
+ 25807 25808
+ 25793 5147
+ 25809 25810
+ 25811 17
= 25812 559
+ 25811 1
= 25814 864
imp 862 25815
imp 25813 25816
all 25817
all 25818
all 25819
all 25820
spec 872 25707 1480
spec 25821 25710 25822
spec 25805 25706 25823
spec 25786 25709 25824
spec 25767 634 25825
spec 25750 590 25826
= 25739 1
+ 117 117
+ 117 25829
+ 17 25830
+ 17 25831
+ 17 25832
= 1 25741
= 25741 1
+ 17 17
+ 17 25836
+ 25830 25837
+ 132 132
+ 132 25839
+ 25840 25830
= 25841 1
+ 17 25829
+ 17 25843
+ 17 25844
+ 117 25845
+ 117 25839
+ 117 25847
+ 117 25848
+ 132 25849
= 25850 1
+ 117 25844
+ 17 25852
+ 132 25848
+ 117 25854
= 25855 118
= 25854 1
+ 117 25843
+ 17 25858
+ 132 25847
+ 117 25860
= 25861 118
+ 132 118
+ 117 133
= 25863 25864
spec 2848 17 2849
spec 25865 25829 25866
refl 25859
law 25868
subst 25862 25858 25831 25867 25869
spec 25865 25843 25866
subst 25857 25859 25832 25870 25871
refl 25853
law 25873
subst 25856 25852 25832 25872 25874
spec 25865 25844 25866
subst 25851 25853 25833 25875 25876
+ 25829 25837
+ 117 25878
+ 25839 25830
+ 132 25880
= 25881 133
= 25880 1
+ 17 483
+ 17 25884
+ 117 25885
+ 117 132
+ 117 25887
+ 117 25888
+ 132 25889
= 25890 1
+ 117 25884
+ 17 25892
+ 132 25888
+ 117 25894
= 25895 118
= 25894 1
+ 117 483
+ 17 25898
+ 132 25887
+ 117 25900
= 25901 118
spec 25865 117 25866
refl 25899
law 25904
subst 25902 25898 25843 25903 25905
spec 25865 483 25866
subst 25897 25899 25844 25906 25907
refl 25893
law 25909
subst 25896 25892 25844 25908 25910
spec 25865 25884 25866
subst 25891 25893 25845 25911 25912
+ 117 25837
+ 117 25914
+ 132 25830
+ 132 25916
= 25917 133
= 25916 1
+ 117 25836
+ 17 25920
+ 132 25829
+ 117 25922
= 25923 118
= 25922 1
+ 17 377
+ 117 559
= 25927 118
spec 4819 17 4820
refl 25926
law 25930
subst 25928 377 483 25929 25931
spec 25865 17 25866
subst 25925 25926 25884 25932 25933
refl 25921
law 25935
subst 25924 25920 25884 25934 25936
spec 25865 25836 25866
subst 25919 25921 25885 25937 25938
refl 25915
law 25940
subst 25918 25914 25885 25939 25941
+ 25839 1
+ 132 133
= 25943 25944
spec 2885 117 2886
spec 25945 25837 25946
subst 25883 25915 25886 25942 25947
subst 25883 25886 25845 25913 25948
refl 25879
law 25950
subst 25882 25878 25845 25949 25951
+ 25840 1
+ 132 25943
= 25953 25954
spec 2885 25829 2886
spec 25955 25837 25956
subst 25842 25879 25846 25952 25957
subst 25842 25846 25833 25877 25958
+ 25830 25706
+ 25840 25735
= 25961 25953
= 25735 1
+ 25837 0
add0 25837
law 25965
+ 25837 884
+ 25830 1395
+ 25830 1
= 25968 25969
spec 49 117 1480
refl 25967
law 25972
subst 25970 884 0 25971 25973
+ 1 1395
= 25735 25975
= 1328 1
* 1745 17
* 1745 117
= 25979 1
* 1578 17
+ 885 25981
* 1578 117
+ 891 25983
= 25984 1
+ 17 25981
+ 117 25983
= 25987 118
= 25983 1
+ 885 885
+ 891 891
= 25991 1
+ 17 885
+ 117 891
= 25994 118
spec 56 17 1480
refl 25993
law 25997
subst 25995 885 17 25996 25998
+ 1 891
= 25991 26000
refl 25990
law 26002
subst 26001 885 17 25996 26003
subst 25992 25993 25836 25999 26004
spec 1823 17 1829
subst 25989 25990 25836 26005 26006
refl 25986
law 26008
subst 25988 25981 25836 26007 26009
+ 1 25983
= 25984 26011
refl 25982
law 26013
subst 26012 885 17 25996 26014
subst 25985 25986 25837 26010 26015
spec 1844 17 1845
subst 25980 25982 25837 26016 26017
* 1 117
= 1328 26019
refl 1323
law 26021
subst 26020 274 1745 1881 26022
subst 25977 25978 25837 26018 26023
refl 25706
law 26025
subst 25976 1323 25837 26024 26026
subst 25963 25967 25964 25974 26027
subst 25963 25964 25837 25966 26028
refl 25960
law 26030
subst 25962 25706 25837 26029 26031
+ 1 25735
= 25741 26033
= 25740 1
+ 0 25830
spec 3 25830 1480
+ 0 25709
+ 0 25738
= 26039 2
= 25738 1
+ 0 1328
+ 0 25737
= 26043 2
= 25737 1
* 1745 132
= 26046 1
* 1578 132
+ 1401 26048
= 26049 1
+ 132 26048
= 26051 133
= 26048 1
+ 1401 1401
= 26054 1
+ 132 1401
= 26056 133
spec 56 117 1480
refl 25994
law 26059
subst 26057 891 117 26058 26060
+ 1 1401
= 26054 26062
refl 25991
law 26064
subst 26063 891 117 26058 26065
subst 26055 25994 25829 26061 26066
spec 1823 117 1829
subst 26053 25991 25829 26067 26068
refl 25987
law 26070
subst 26052 25983 25829 26069 26071
+ 1 26048
= 26049 26073
refl 25984
law 26075
subst 26074 891 117 26058 26076
subst 26050 25987 25830 26072 26077
spec 1844 117 1845
subst 26047 25984 25830 26078 26079
* 1 132
= 25737 26081
refl 1328
law 26083
subst 26082 274 1745 1881 26084
subst 26045 25979 25830 26080 26085
refl 26042
law 26087
subst 26044 1328 25830 26086 26088
+ 1 25737
= 25738 26090
spec 49 17 1480
refl 25709
law 26093
subst 26091 892 0 26092 26094
subst 26041 26042 26036 26089 26095
subst 26041 26036 25830 26037 26096
refl 26038
law 26098
subst 26040 25709 25830 26097 26099
+ 1 25738
= 25740 26101
= 25676 1
+ 0 25704
+ 0 25675
= 26105 2
= 25675 1
* 0 4747
spec 49 4747 1480
= 25675 48
spec 4819 1 4820
refl 25704
law 26112
subst 26110 118 4747 26111 26113
subst 26107 26108 0 26109 26114
refl 26104
law 26116
subst 26106 25704 0 26115 26117
+ 1 25675
= 25676 26119
= 25674 1
+ 5 17
* 0 26122
spec 49 26122 1480
= 25674 48
spec 4748 5 4749
refl 25703
law 26127
subst 26125 18 26122 26126 26128
subst 26121 26123 0 26124 26129
refl 25705
law 26131
subst 26120 25703 0 26130 26132
subst 26103 26104 2830 26118 26133
subst 26103 2830 0 2921 26134
refl 25710
law 26136
subst 26102 25705 0 26135 26137
subst 26035 26038 26036 26100 26138
subst 26035 26036 25830 26037 26139
refl 25733
law 26141
subst 26034 25710 25830 26140 26142
subst 25835 25960 25838 26032 26143
subst 25835 25838 25833 25959 26144
subst 25834 25733 25833 26145 26142
+ 25837 25830
+ 25830 25840
= 26148 1
+ 25836 25830
+ 17 26150
+ 25829 25840
+ 117 26152
= 26153 118
+ 25829 1
+ 117 118
= 26155 26156
spec 2668 17 2669
spec 26157 25830 26158
refl 26151
law 26160
subst 26154 26150 25832 26159 26161
+ 117 26155
= 25969 26163
spec 2668 25836 2669
spec 26164 25830 26165
subst 26149 26151 25833 26162 26166
+ 25837 25709
+ 25830 25738
= 26169 25969
refl 26168
law 26171
subst 26170 25709 25830 26097 26172
= 25739 26101
= 25736 1
+ 0 25837
spec 3 25837 1480
+ 0 25706
+ 0 25735
= 26179 2
refl 26178
law 26181
subst 26180 25706 25837 26029 26182
= 25736 26033
refl 25707
law 26185
subst 26184 25705 0 26135 26186
subst 26175 26178 26176 26183 26187
subst 26175 26176 25837 26177 26188
refl 25732
law 26190
subst 26174 25707 25837 26189 26191
subst 25828 26168 26147 26173 26192
subst 25828 26147 25833 26167 26193
subst 25828 25833 25733 26146 26194
mp 25734 25827 26195
+ 25735 634
= 26197 1
+ 1515 1323
+ 3268 1328
= 26200 1
+ 634 1328
+ 633 25737
= 26203 1
+ 117 2697
+ 117 26205
= 1 25744
= 25744 1
+ 25830 634
+ 25840 633
= 26210 1
+ 25829 634
+ 117 26212
+ 25839 633
+ 132 26214
= 26215 133
spec 25945 634 25946
refl 26213
law 26218
subst 26216 26212 26205 26217 26219
spec 25955 634 25956
subst 26211 26213 26206 26220 26221
= 25744 2858
refl 25730
law 26224
subst 26223 25709 25830 26097 26225
subst 26208 26209 26206 26222 26226
subst 26207 25730 26206 26227 26225
+ 634 25830
+ 633 25840
= 26230 1
+ 634 25829
+ 117 26232
+ 633 25839
+ 132 26234
= 26235 133
= 26234 1
+ 117 660
+ 132 659
= 26239 133
refl 26238
law 26241
subst 26240 660 2697 2902 26242
+ 633 133
= 26244 2881
spec 2872 117 2873
spec 26245 117 26246
subst 26237 26238 26205 26243 26247
refl 26233
law 26249
subst 26236 26232 26205 26248 26250
spec 26245 25829 26246
subst 26231 26233 26206 26251 26252
= 26203 2607
refl 26202
law 26255
subst 26254 1328 25830 26086 26256
subst 26204 26229 26206 26253 26257
subst 26204 26206 25730 26228 26258
= 1 26203
subst 26260 26202 26199 1480 26256
subst 26201 26202 25730 26259 26261
+ 17 2694
+ 17 26263
= 1 26200
+ 590 25837
= 26229 1
+ 590 25836
+ 17 26268
= 26233 118
= 26232 1
+ 17 656
= 26238 118
refl 26272
law 26274
subst 26273 656 2694 2751 26275
+ 634 118
= 26277 2733
spec 2610 17 2611
spec 26278 17 26279
subst 26271 26272 26263 26276 26280
refl 26269
law 26282
subst 26270 26268 26263 26281 26283
spec 26278 25836 26279
subst 26267 26269 26264 26284 26285
+ 590 1323
= 26202 2595
refl 26287
law 26289
subst 26288 1323 25837 26024 26290
+ 1 1328
= 26200 26292
add0 590
law 26294
refl 26199
law 26296
subst 26293 1515 590 26295 26297
subst 26201 26287 26266 26291 26298
subst 26201 26266 26264 26286 26299
subst 26265 26199 26264 26300 26297
+ 25837 590
= 26209 1
+ 25836 590
+ 17 26304
= 26213 118
spec 26157 590 26158
refl 26305
law 26308
subst 26306 26304 26263 26307 26309
spec 26164 590 26165
subst 26303 26305 26264 26310 26311
= 26197 2596
refl 25729
law 26314
subst 26313 25706 25837 26029 26315
subst 26198 26302 26264 26312 26316
subst 26198 26264 26199 26301 26317
subst 26198 26199 25730 26262 26318
mp 25731 26196 26319
mp 25712 1480 26320
+ 288 887
+ 26322 132
+ 48 286
+ 26324 318
= 26323 26325
+ 25717 26324
+ 25722 26322
= 26327 26328
+ 884 1395
+ 26330 25686
+ 26331 25735
+ 887 1323
+ 26332 26333
+ 26330 25691
+ 26335 25738
+ 286 892
+ 26336 26337
= 26334 26338
+ 26337 1
+ 26333 590
= 26340 26341
+ 26332 1
+ 26336 590
= 26343 26344
imp 26342 26345
imp 26339 26346
+ 1395 1400
+ 26348 25654
+ 26349 25751
+ 26350 25709
+ 26348 25659
+ 26352 25754
+ 26353 25706
= 26351 26354
+ 25706 1
+ 25709 5
= 26356 26357
+ 26350 1
+ 26353 5
= 26359 26360
imp 26358 26361
imp 26355 26362
all 26363
+ 1400 1392
* 274 694
+ 25615 26366
+ 26365 26367
+ 26368 25770
+ 26369 17
+ 25626 25768
+ 26365 26371
+ 26372 25774
+ 26373 25735
= 26370 26374
= 25743 18
+ 26369 1
+ 26373 5
= 26377 26378
imp 26376 26379
imp 26375 26380
all 26381
all 26382
+ 1392 1391
* 274 948
+ 25787 26385
+ 26384 26386
+ 26387 25790
+ 26388 17
* 274 951
+ 26390 25788
+ 26384 26391
+ 26392 25794
+ 26393 117
= 26389 26394
+ 26388 1
+ 26393 5
= 26396 26397
imp 862 26398
imp 26395 26399
all 26400
all 26401
all 26402
+ 1391 5147
* 274 683
+ 25807 26405
+ 26404 26406
+ 26407 25810
+ 26408 17
= 26409 559
+ 26408 1
= 26411 864
imp 862 26412
imp 26410 26413
all 26414
all 26415
all 26416
all 26417
spec 872 25717 1480
spec 26418 25722 26419
spec 26403 26322 26420
spec 26383 26324 26421
spec 26364 318 26422
spec 26347 132 26423
= 26334 1
+ 5 25833
+ 5 26426
+ 5 26427
+ 1 26428
+ 1 26429
+ 1 26430
= 1 26338
= 26338 1
+ 1 1
+ 1 26434
+ 26428 26435
+ 117 25840
+ 117 26437
+ 117 26438
+ 17 26439
+ 17 26440
+ 17 26441
+ 5 5
+ 5 26443
+ 26442 26444
= 26445 1
+ 1 26427
+ 1 26447
+ 1 26448
+ 5 26449
+ 5 26441
+ 5 26451
+ 5 26452
+ 17 26453
= 26454 1
+ 5 26448
+ 1 26456
+ 17 26452
+ 5 26458
= 26459 8
= 26458 1
+ 5 26447
+ 1 26462
+ 17 26451
+ 5 26464
= 26465 8
all 2705
spec 34 5 1480
spec 26467 1 26468
spec 32 26427 26469
refl 26463
law 26471
subst 26466 26462 26429 26470 26472
spec 32 26447 26469
subst 26461 26463 26430 26473 26474
refl 26457
law 26476
subst 26460 26456 26430 26475 26477
spec 32 26448 26469
subst 26455 26457 26431 26478 26479
+ 26427 26435
+ 5 26481
+ 26441 26444
+ 17 26483
= 26484 25
= 26483 1
+ 1 26426
+ 1 26487
+ 1 26488
+ 5 26489
+ 5 26440
+ 5 26491
+ 5 26492
+ 17 26493
= 26494 1
+ 5 26488
+ 1 26496
+ 17 26492
+ 5 26498
= 26499 8
= 26498 1
+ 5 26487
+ 1 26502
+ 17 26491
+ 5 26504
= 26505 8
spec 32 26426 26469
refl 26503
law 26508
subst 26506 26502 26447 26507 26509
spec 32 26487 26469
subst 26501 26503 26448 26510 26511
refl 26497
law 26513
subst 26500 26496 26448 26512 26514
spec 32 26488 26469
subst 26495 26497 26449 26515 26516
+ 26426 26435
+ 5 26518
+ 26440 26444
+ 17 26520
= 26521 25
= 26520 1
+ 1 25833
+ 1 26524
+ 1 26525
+ 5 26526
+ 5 26439
+ 5 26528
+ 5 26529
+ 17 26530
= 26531 1
+ 5 26525
+ 1 26533
+ 17 26529
+ 5 26535
= 26536 8
= 26535 1
+ 5 26524
+ 1 26539
+ 17 26528
+ 5 26541
= 26542 8
spec 32 25833 26469
refl 26540
law 26545
subst 26543 26539 26487 26544 26546
spec 32 26524 26469
subst 26538 26540 26488 26547 26548
refl 26534
law 26550
subst 26537 26533 26488 26549 26551
spec 32 26525 26469
subst 26532 26534 26489 26552 26553
+ 25833 26435
+ 5 26555
+ 26439 26444
+ 17 26557
= 26558 25
= 26557 1
+ 1 25832
+ 1 26561
+ 1 26562
+ 17 26563
+ 5 26438
+ 5 26565
+ 5 26566
+ 117 26567
= 26568 1
+ 17 26562
+ 1 26570
+ 117 26566
+ 5 26572
= 26573 8
= 26572 1
+ 17 26561
+ 1 26576
+ 117 26565
+ 5 26578
= 26579 8
spec 2705 25832 2706
refl 26577
law 26582
subst 26580 26576 26524 26581 26583
spec 2705 26561 2706
subst 26575 26577 26525 26584 26585
refl 26571
law 26587
subst 26574 26570 26525 26586 26588
spec 2705 26562 2706
subst 26569 26571 26526 26589 26590
+ 25832 26435
+ 17 26592
+ 26438 26444
+ 117 26594
= 26595 118
= 26594 1
+ 1 25831
+ 1 26598
+ 1 26599
+ 17 26600
+ 5 26437
+ 5 26602
+ 5 26603
+ 117 26604
= 26605 1
+ 17 26599
+ 1 26607
+ 117 26603
+ 5 26609
= 26610 8
= 26609 1
+ 17 26598
+ 1 26613
+ 117 26602
+ 5 26615
= 26616 8
spec 2705 25831 2706
refl 26614
law 26619
subst 26617 26613 26561 26618 26620
spec 2705 26598 2706
subst 26612 26614 26562 26621 26622
refl 26608
law 26624
subst 26611 26607 26562 26623 26625
spec 2705 26599 2706
subst 26606 26608 26563 26626 26627
+ 25831 26435
+ 17 26629
+ 26437 26444
+ 117 26631
= 26632 118
= 26631 1
+ 1 25830
+ 1 26635
+ 1 26636
+ 17 26637
+ 5 25840
+ 5 26639
+ 5 26640
+ 117 26641
= 26642 1
+ 17 26636
+ 1 26644
+ 117 26640
+ 5 26646
= 26647 8
= 26646 1
+ 17 26635
+ 1 26650
+ 117 26639
+ 5 26652
= 26653 8
spec 2705 25830 2706
refl 26651
law 26656
subst 26654 26650 26598 26655 26657
spec 2705 26635 2706
subst 26649 26651 26599 26658 26659
refl 26645
law 26661
subst 26648 26644 26599 26660 26662
spec 2705 26636 2706
subst 26643 26645 26600 26663 26664
+ 25830 26435
+ 17 26666
+ 25840 26444
+ 117 26668
= 26669 118
= 26668 1
+ 1 25829
+ 1 26672
+ 1 26673
+ 117 26674
+ 5 25839
+ 5 26676
+ 5 26677
+ 132 26678
= 26679 1
+ 117 26673
+ 1 26681
+ 132 26677
+ 5 26683
= 26684 8
= 26683 1
+ 117 26672
+ 1 26687
+ 132 26676
+ 5 26689
= 26690 8
spec 2848 1 2849
spec 2397 25829 26692
refl 26688
law 26694
subst 26691 26687 26635 26693 26695
spec 2397 26672 26692
subst 26686 26688 26636 26696 26697
refl 26682
law 26699
subst 26685 26681 26636 26698 26700
spec 2397 26673 26692
subst 26680 26682 26637 26701 26702
+ 25829 26435
+ 117 26704
+ 25839 26444
+ 132 26706
= 26707 133
= 26706 1
+ 1 4747
+ 1 26710
+ 117 26711
+ 5 132
+ 5 26713
+ 5 26714
+ 132 26715
= 26716 1
+ 117 26710
+ 1 26718
+ 132 26714
+ 5 26720
= 26721 8
= 26720 1
+ 117 4747
+ 1 26724
+ 132 26713
+ 5 26726
= 26727 8
spec 2397 117 26692
refl 26725
law 26730
subst 26728 26724 26672 26729 26731
spec 2397 4747 26692
subst 26723 26725 26673 26732 26733
refl 26719
law 26735
subst 26722 26718 26673 26734 26736
spec 2397 26710 26692
subst 26717 26719 26674 26737 26738
+ 117 26435
+ 117 26740
+ 132 26444
+ 132 26742
= 26743 133
= 26742 1
+ 117 26434
+ 1 26746
+ 132 26443
+ 5 26748
= 26749 8
= 26748 1
+ 1 118
+ 5 864
= 26753 8
refl 26752
law 26755
subst 26754 118 4747 26111 26756
spec 2397 1 26692
subst 26751 26752 26710 26757 26758
refl 26747
law 26760
subst 26750 26746 26710 26759 26761
spec 2397 26434 26692
subst 26745 26747 26711 26762 26763
refl 26741
law 26765
subst 26744 26740 26711 26764 26766
spec 25945 26435 25946
subst 26709 26741 26712 26767 26768
subst 26709 26712 26674 26739 26769
refl 26705
law 26771
subst 26708 26704 26674 26770 26772
spec 25955 26435 25956
subst 26671 26705 26675 26773 26774
subst 26671 26675 26637 26703 26775
refl 26667
law 26777
subst 26670 26666 26637 26776 26778
+ 26437 1
+ 117 25953
= 26780 26781
spec 2668 25830 2669
spec 26782 26435 26783
subst 26634 26667 26638 26779 26784
subst 26634 26638 26600 26665 26785
refl 26630
law 26787
subst 26633 26629 26600 26786 26788
+ 26438 1
+ 117 26780
= 26790 26791
spec 2668 25831 2669
spec 26792 26435 26793
subst 26597 26630 26601 26789 26794
subst 26597 26601 26563 26628 26795
refl 26593
law 26797
subst 26596 26592 26563 26796 26798
+ 26439 1
+ 117 26790
= 26800 26801
spec 2668 25832 2669
spec 26802 26435 26803
subst 26560 26593 26564 26799 26804
subst 26560 26564 26526 26591 26805
refl 26556
law 26807
subst 26559 26555 26526 26806 26808
+ 26440 1
+ 17 26800
= 26810 26811
= 164 2703
all 26813
spec 23 5 1480
spec 26814 25833 26815
spec 26812 26435 26816
subst 26523 26556 26527 26809 26817
subst 26523 26527 26489 26554 26818
refl 26519
law 26820
subst 26522 26518 26489 26819 26821
+ 26441 1
+ 17 26810
= 26823 26824
spec 26814 26426 26815
spec 26825 26435 26826
subst 26486 26519 26490 26822 26827
subst 26486 26490 26449 26517 26828
refl 26482
law 26830
subst 26485 26481 26449 26829 26831
+ 26442 1
+ 17 26823
= 26833 26834
spec 26814 26427 26815
spec 26835 26435 26836
subst 26446 26482 26450 26832 26837
subst 26446 26450 26431 26480 26838
+ 26428 26322
+ 26442 26337
= 26841 26833
= 26337 1
+ 26435 0
add0 26435
law 26845
+ 26435 887
+ 26444 892
+ 26444 1
= 26848 26849
spec 49 5 1480
refl 26847
law 26852
subst 26850 887 0 26851 26853
+ 1 892
= 26337 26855
= 286 1
* 1745 5
= 26858 1
* 1578 5
+ 894 26860
= 26861 1
+ 1 1821
+ 5 26860
= 26864 8
= 26860 1
+ 894 894
= 26867 1
+ 1 55
+ 5 894
= 26870 8
spec 56 1 1480
refl 26869
law 26873
subst 26871 55 1 26872 26874
+ 1 894
= 26867 26876
refl 1822
law 26878
subst 26877 55 1 26872 26879
subst 26868 26869 26434 26875 26880
spec 1823 1 1829
subst 26866 1822 26434 26881 26882
refl 26863
law 26884
subst 26865 1821 26434 26883 26885
+ 1 26860
= 26861 26887
refl 1843
law 26889
subst 26888 55 1 26872 26890
subst 26862 26863 26435 26886 26891
spec 1844 1 1845
subst 26859 1843 26435 26892 26893
= 286 64
refl 288
law 26896
subst 26895 274 1745 1881 26897
subst 26857 1842 26435 26894 26898
refl 26322
law 26900
subst 26856 288 26435 26899 26901
subst 26843 26847 26844 26854 26902
subst 26843 26844 26435 26846 26903
refl 26840
law 26905
subst 26842 26322 26435 26904 26906
+ 1 26337
= 26338 26908
= 26336 1
+ 5 25837
+ 5 26911
+ 5 26912
+ 26913 25830
+ 25833 25840
= 26915 1
+ 26912 25830
+ 5 26917
+ 25832 25840
+ 17 26919
= 26920 25
= 26919 1
+ 26911 25830
+ 5 26923
+ 25831 25840
+ 17 26925
= 26926 25
= 26925 1
+ 5 26147
+ 17 26148
= 26930 25
refl 26929
law 26932
subst 26931 26147 25833 26167 26933
+ 25831 1
+ 17 25969
= 26935 26936
spec 26814 25837 26815
spec 26937 25830 26938
subst 26928 26929 26426 26934 26939
refl 26924
law 26941
subst 26927 26923 26426 26940 26942
+ 25832 1
+ 17 26935
= 26944 26945
spec 26814 26911 26815
spec 26946 25830 26947
subst 26922 26924 26427 26943 26948
refl 26918
law 26950
subst 26921 26917 26427 26949 26951
+ 25833 1
+ 17 26944
= 26953 26954
spec 26814 26912 26815
spec 26955 25830 26956
subst 26916 26918 26428 26952 26957
+ 26913 25709
+ 25833 25738
= 26960 26953
refl 26959
law 26962
subst 26961 25709 25830 26097 26963
= 26336 26101
= 26335 1
+ 0 26913
spec 3 26913 1480
+ 0 25720
+ 0 25691
= 26970 2
= 25691 1
+ 26913 0
add0 26913
law 26974
+ 26913 25704
+ 25833 25675
= 26977 26953
refl 26976
law 26979
subst 26978 25704 0 26115 26980
= 25691 26119
= 25690 1
* 1745 26122
* 1745 483
= 26985 1
+ 5 25836
+ 5 26987
+ 26122 26988
+ 483 25844
= 26990 1
+ 17 26988
+ 5 26992
= 25853 25
= 25852 1
+ 17 26987
+ 5 26996
= 25859 25
+ 117 25
+ 17 118
= 26999 27000
spec 2398 5 2399
spec 27001 25836 27002
refl 26997
law 27004
subst 26998 26996 26911 27003 27005
spec 27001 26987 27002
subst 26995 26997 26912 27006 27007
refl 26993
law 27009
subst 26994 26992 26912 27008 27010
= 521 27000
spec 26814 17 26815
spec 27012 26988 27013
subst 26991 26993 26913 27011 27014
* 51 26122
* 1578 26122
+ 27016 27017
* 51 483
* 1578 483
+ 27019 27020
= 27021 1
+ 26122 27017
+ 483 27020
= 27024 521
= 27020 1
+ 26122 26122
+ 483 483
= 27028 1
+ 17 26122
+ 5 27030
= 25899 25
spec 27001 17 27002
refl 27031
law 27034
subst 27032 27030 26987 27033 27035
spec 27012 26122 27013
subst 27029 27031 26988 27036 27037
+ 27016 27016
+ 27019 27019
= 27040 1
+ 26122 27016
+ 483 27019
= 27043 521
= 27019 1
+ 894 885
+ 885 891
= 27047 1
+ 5 885
+ 17 891
= 27050 25
refl 27049
law 27052
subst 27051 885 17 25996 27053
= 27047 26000
spec 56 5 1480
refl 27046
law 27057
subst 27055 894 5 27056 27058
subst 27048 27049 26122 27054 27059
* 51 25
+ 885 55
= 27061 27062
spec 1807 5 1808
spec 27063 17 27064
subst 27045 27046 26122 27060 27065
refl 27042
law 27067
subst 27044 27016 26122 27066 27068
+ 1 27019
= 27040 27070
refl 27039
law 27072
subst 27071 27016 26122 27066 27073
subst 27041 27042 27027 27069 27074
spec 1823 26122 1829
subst 27026 27039 27027 27075 27076
subst 27026 27027 26988 27038 27077
refl 27023
law 27079
subst 27025 27017 26988 27078 27080
+ 1 27020
= 27021 27082
refl 27018
law 27084
subst 27083 27016 26122 27066 27085
subst 27022 27023 26989 27081 27086
spec 1844 26122 1845
subst 26986 27018 26989 27087 27088
subst 26986 26989 26913 27015 27089
* 1745 18
* 1745 377
= 27092 1842
refl 27091
law 27094
subst 27093 18 26122 26126 27095
* 1 377
= 25690 27097
refl 25719
law 27099
subst 27098 274 1745 1881 27100
subst 26983 27091 26984 27096 27101
subst 26983 26984 26913 27090 27102
refl 25720
law 27104
subst 26982 25719 26913 27103 27105
subst 26972 26976 26973 26981 27106
subst 26972 26973 26913 26975 27107
refl 26969
law 27109
subst 26971 25720 26913 27108 27110
+ 1 25691
= 26335 27112
= 26330 1
+ 0 884
+ 0 1395
= 27116 2
refl 27115
law 27118
subst 27117 884 0 25971 27119
= 26330 25975
refl 25713
law 27122
subst 27121 892 0 26092 27123
subst 27114 27115 2830 27120 27124
subst 27114 2830 0 2921 27125
refl 25721
law 27127
subst 27113 25713 0 27126 27128
subst 26966 26969 26967 27111 27129
subst 26966 26967 26913 26968 27130
refl 25722
law 27132
subst 26965 25721 26913 27131 27133
subst 26910 26959 26914 26964 27134
subst 26910 26914 26428 26958 27135
refl 26328
law 27137
subst 26909 25722 26428 27136 27138
subst 26433 26840 26436 26907 27139
subst 26433 26436 26431 26839 27140
subst 26432 26328 26431 27141 27138
+ 26526 26444
+ 26530 25837
= 27144 1
+ 26525 26444
+ 1 27146
+ 26529 25837
+ 5 27148
= 27149 8
= 27148 1
+ 26524 26444
+ 1 27152
+ 26528 25837
+ 5 27154
= 27155 8
= 27154 1
+ 25833 26444
+ 1 27158
+ 26439 25837
+ 5 27160
= 27161 8
= 27160 1
+ 5 25832
+ 5 27164
+ 5 27165
+ 17 27166
+ 17 26438
+ 17 27168
+ 17 27169
+ 117 27170
= 27171 1
+ 17 27165
+ 5 27173
+ 117 27169
+ 17 27175
= 27176 25
= 27175 1
+ 17 27164
+ 5 27179
+ 117 27168
+ 17 27181
= 27182 25
spec 27001 25832 27002
refl 27180
law 27185
subst 27183 27179 26426 27184 27186
spec 27001 27164 27002
subst 27178 27180 26427 27187 27188
refl 27174
law 27190
subst 27177 27173 26427 27189 27191
spec 27001 27165 27002
subst 27172 27174 26428 27192 27193
+ 25832 26444
+ 17 27195
+ 26438 25837
+ 117 27197
= 27198 118
= 27197 1
+ 5 25831
+ 5 27201
+ 5 27202
+ 17 27203
+ 17 26437
+ 17 27205
+ 17 27206
+ 117 27207
= 27208 1
+ 17 27202
+ 5 27210
+ 117 27206
+ 17 27212
= 27213 25
= 27212 1
+ 17 27201
+ 5 27216
+ 117 27205
+ 17 27218
= 27219 25
spec 27001 25831 27002
refl 27217
law 27222
subst 27220 27216 27164 27221 27223
spec 27001 27201 27002
subst 27215 27217 27165 27224 27225
refl 27211
law 27227
subst 27214 27210 27165 27226 27228
spec 27001 27202 27002
subst 27209 27211 27166 27229 27230
+ 25831 26444
+ 17 27232
+ 26437 25837
+ 117 27234
= 27235 118
= 27234 1
+ 5 25830
+ 5 27238
+ 5 27239
+ 17 27240
+ 17 25840
+ 17 27242
+ 17 27243
+ 117 27244
= 27245 1
+ 17 27239
+ 5 27247
+ 117 27243
+ 17 27249
= 27250 25
= 27249 1
+ 17 27238
+ 5 27253
+ 117 27242
+ 17 27255
= 27256 25
spec 27001 25830 27002
refl 27254
law 27259
subst 27257 27253 27201 27258 27260
spec 27001 27238 27002
subst 27252 27254 27202 27261 27262
refl 27248
law 27264
subst 27251 27247 27202 27263 27265
spec 27001 27239 27002
subst 27246 27248 27203 27266 27267
+ 25830 26444
+ 17 27269
+ 25840 25837
+ 117 27271
= 27272 118
= 27271 1
+ 5 25829
+ 5 27275
+ 5 27276
+ 117 27277
+ 17 25839
+ 17 27279
+ 17 27280
+ 132 27281
= 27282 1
+ 117 27276
+ 5 27284
+ 132 27280
+ 17 27286
= 27287 25
= 27286 1
+ 117 27275
+ 5 27290
+ 132 27279
+ 17 27292
= 27293 25
spec 2844 25829 2850
refl 27291
law 27296
subst 27294 27290 27238 27295 27297
spec 2844 27275 2850
subst 27289 27291 27239 27298 27299
refl 27285
law 27301
subst 27288 27284 27239 27300 27302
spec 2844 27276 2850
subst 27283 27285 27240 27303 27304
+ 25829 26444
+ 117 27306
+ 25839 25837
+ 132 27308
= 27309 133
= 27308 1
+ 5 538
+ 5 27312
+ 117 27313
+ 17 481
+ 17 27315
+ 132 27316
= 27317 1
+ 117 27312
+ 5 27319
+ 132 27315
+ 17 27321
= 27322 25
= 27321 1
+ 117 538
+ 5 27325
+ 132 481
+ 17 27327
= 27328 25
spec 2844 117 2850
refl 27326
law 27331
subst 27329 27325 27275 27330 27332
spec 2844 538 2850
subst 27324 27326 27276 27333 27334
refl 27320
law 27336
subst 27323 27319 27276 27335 27337
spec 2844 27312 2850
subst 27318 27320 27277 27338 27339
+ 117 26444
+ 117 27341
+ 132 25837
+ 132 27343
= 27344 133
= 27343 1
+ 117 26443
+ 5 27347
+ 132 25836
+ 17 27349
= 27350 25
= 27349 1
+ 5 140
+ 17 138
= 27354 25
refl 27353
law 27356
subst 27355 140 538 4821 27357
spec 2844 5 2850
subst 27352 27353 27312 27358 27359
refl 27348
law 27361
subst 27351 27347 27312 27360 27362
spec 2844 26443 2850
subst 27346 27348 27313 27363 27364
refl 27342
law 27366
subst 27345 27341 27313 27365 27367
spec 25945 26444 25946
subst 27311 27342 27314 27368 27369
subst 27311 27314 27277 27340 27370
refl 27307
law 27372
subst 27310 27306 27277 27371 27373
spec 25955 26444 25956
subst 27274 27307 27278 27374 27375
subst 27274 27278 27240 27305 27376
refl 27270
law 27378
subst 27273 27269 27240 27377 27379
spec 26782 26444 26783
subst 27237 27270 27241 27380 27381
subst 27237 27241 27203 27268 27382
refl 27233
law 27384
subst 27236 27232 27203 27383 27385
spec 26792 26444 26793
subst 27200 27233 27204 27386 27387
subst 27200 27204 27166 27231 27388
refl 27196
law 27390
subst 27199 27195 27166 27389 27391
spec 26802 26444 26803
subst 27163 27196 27167 27392 27393
subst 27163 27167 26428 27194 27394
refl 27159
law 27396
subst 27162 27158 26428 27395 27397
+ 26528 1
+ 5 26800
= 27399 27400
spec 22 25833 2680
spec 27401 26444 27402
subst 27157 27159 26429 27398 27403
refl 27153
law 27405
subst 27156 27152 26429 27404 27406
+ 26529 1
+ 5 27399
= 27408 27409
spec 22 26524 2680
spec 27410 26444 27411
subst 27151 27153 26430 27407 27412
refl 27147
law 27414
subst 27150 27146 26430 27413 27415
+ 26530 1
+ 5 27408
= 27417 27418
spec 22 26525 2680
spec 27419 26444 27420
subst 27145 27147 26431 27416 27421
+ 26526 26324
+ 26530 26333
= 27424 27417
= 26333 1
+ 0 26444
spec 3 26444 1480
+ 0 1323
= 27429 2
= 1323 1
= 25978 1
= 25982 1
= 25986 25
= 25981 1
= 25990 1
= 25993 25
refl 26870
law 27438
subst 27437 894 5 27056 27439
+ 1 885
= 25990 27441
refl 26867
law 27443
subst 27442 894 5 27056 27444
subst 27436 26870 26443 27440 27445
spec 1823 5 1829
subst 27435 26867 26443 27446 27447
refl 26864
law 27449
subst 27434 26860 26443 27448 27450
+ 1 25981
= 25982 27452
refl 26861
law 27454
subst 27453 894 5 27056 27455
subst 27433 26864 26444 27451 27456
spec 1844 5 1845
subst 27432 26861 26444 27457 27458
* 1 17
= 1323 27460
refl 286
law 27462
subst 27461 274 1745 1881 27463
subst 27431 26858 26444 27459 27464
refl 11577
law 27466
subst 27430 286 26444 27465 27467
+ 1 1323
= 26333 27469
spec 49 1 1480
refl 26324
law 27472
subst 27470 48 0 27471 27473
subst 27426 11577 27427 27468 27474
subst 27426 27427 26444 27428 27475
refl 27423
law 27477
subst 27425 26324 26444 27476 27478
+ 1 26333
= 26334 27480
= 26332 1
+ 26637 25837
+ 26641 25830
= 27484 1
+ 26636 25837
+ 1 27486
+ 26640 25830
+ 5 27488
= 27489 8
= 27488 1
+ 26635 25837
+ 1 27492
+ 26639 25830
+ 5 27494
= 27495 8
= 27494 1
+ 1 25838
+ 5 25841
= 27499 8
refl 27498
law 27501
subst 27500 25838 25833 25959 27502
+ 26639 1
+ 5 25953
= 27504 27505
spec 22 25830 2680
spec 27506 25837 27507
subst 27497 27498 26524 27503 27508
refl 27493
law 27510
subst 27496 27492 26524 27509 27511
+ 26640 1
+ 5 27504
= 27513 27514
spec 22 26635 2680
spec 27515 25837 27516
subst 27491 27493 26525 27512 27517
refl 27487
law 27519
subst 27490 27486 26525 27518 27520
+ 26641 1
+ 5 27513
= 27522 27523
spec 22 26636 2680
spec 27524 25837 27525
subst 27485 27487 26526 27521 27526
+ 26637 25706
+ 26641 25735
= 27529 27522
refl 27528
law 27531
subst 27530 25706 25837 26029 27532
= 26332 26033
= 26331 1
+ 0 26637
spec 3 26637 1480
+ 0 25715
+ 0 25686
= 27539 2
= 25686 1
+ 0 25714
+ 0 25685
= 27543 2
= 25685 1
* 1745 4747
* 1745 26713
= 27547 1
+ 4747 26673
+ 26713 26677
= 27550 1
+ 26713 1
= 27552 2396
spec 22 117 2680
spec 27553 26673 27554
subst 27551 26682 26637 26701 27555
* 51 4747
* 1578 4747
+ 27557 27558
* 51 26713
* 1578 26713
+ 27560 27561
= 27562 1
+ 4747 27558
+ 26713 27561
= 27565 27552
= 27561 1
+ 4747 4747
+ 26713 26713
= 27569 1
spec 27553 4747 27554
subst 27570 26725 26673 26732 27571
+ 27557 27557
+ 27560 27560
= 27574 1
+ 4747 27557
+ 26713 27560
= 27577 27552
= 27560 1
+ 55 891
+ 894 1401
= 27581 1
+ 5 1401
= 27583 8
refl 26000
law 27585
subst 27584 891 117 26058 27586
= 27581 26062
refl 27580
law 27589
subst 27588 55 1 26872 27590
subst 27582 26000 4747 27587 27591
spec 1807 1 1808
spec 1806 117 27593
subst 27579 27580 4747 27592 27594
refl 27576
law 27596
subst 27578 27557 4747 27595 27597
+ 1 27560
= 27574 27599
refl 27573
law 27601
subst 27600 27557 4747 27595 27602
subst 27575 27576 27568 27598 27603
spec 1823 4747 1829
subst 27567 27573 27568 27604 27605
subst 27567 27568 26673 27572 27606
refl 27564
law 27608
subst 27566 27558 26673 27607 27609
+ 1 27561
= 27562 27611
refl 27559
law 27613
subst 27612 27557 4747 27595 27614
subst 27563 27564 27549 27610 27615
spec 1844 4747 1845
subst 27548 27559 27549 27616 27617
subst 27548 27549 26637 27556 27618
* 1745 118
* 1745 864
= 27621 1842
refl 27620
law 27623
subst 27622 118 4747 26111 27624
* 1 864
= 25685 27626
refl 25714
law 27628
subst 27627 274 1745 1881 27629
subst 27545 27620 27546 27625 27630
subst 27545 27546 26637 27619 27631
refl 27542
law 27633
subst 27544 25714 26637 27632 27634
+ 1 25685
= 25686 27636
refl 25715
law 27638
subst 27637 25703 0 26130 27639
subst 27541 27542 27536 27635 27640
subst 27541 27536 26637 27537 27641
refl 27538
law 27643
subst 27540 25715 26637 27642 27644
+ 1 25686
= 26331 27646
refl 25716
law 27648
subst 27647 25713 0 27126 27649
subst 27535 27538 27536 27645 27650
subst 27535 27536 26637 27537 27651
refl 25717
law 27653
subst 27534 25716 26637 27652 27654
subst 27482 27528 27483 27533 27655
subst 27482 27483 26526 27527 27656
refl 26327
law 27658
subst 27481 25717 26526 27657 27659
subst 26425 27423 27143 27479 27660
subst 26425 27143 26431 27422 27661
subst 26425 26431 26328 27142 27662
mp 26329 26424 27663
+ 26337 318
= 27665 1
= 3239 1
= 26287 1
+ 5 2698
+ 5 27669
= 1 26341
= 26341 1
+ 26444 318
= 26302 1
+ 26443 318
+ 5 27675
= 26305 25
+ 25836 1
+ 17 25
= 27678 27679
spec 26814 5 26815
spec 27680 318 27681
refl 27676
law 27683
subst 27677 27675 27669 27682 27684
+ 25837 1
+ 17 27678
= 27686 27687
spec 26814 26443 26815
spec 27688 318 27689
subst 27674 27676 27670 27685 27690
= 26341 2893
refl 26325
law 27693
subst 27692 26324 26444 27476 27694
subst 27672 27673 27670 27691 27695
subst 27671 26325 27670 27696 27694
+ 318 26444
= 26266 1
+ 318 26443
+ 5 27700
= 26269 25
= 26268 1
+ 5 2187
= 26272 25
refl 27704
law 27706
subst 27705 2187 2698 2896 27707
+ 590 25
+ 17 2507
= 27709 27710
all 2725
spec 34 318 1480
spec 27712 5 27713
spec 27711 5 27714
subst 27703 27704 27669 27708 27715
refl 27701
law 27717
subst 27702 27700 27669 27716 27718
spec 27711 26443 27714
subst 27699 27701 27670 27719 27720
= 26287 2507
refl 558
law 27723
subst 27722 286 26444 27465 27724
subst 27668 27698 27670 27721 27725
subst 27668 27670 26325 27697 27726
= 1 26287
subst 27728 558 1304 1480 27724
subst 27667 558 26325 27727 27729
+ 1 2695
+ 1 27731
= 1 3239
+ 132 26435
= 27698 1
+ 132 26434
+ 1 27736
= 27701 8
= 27700 1
+ 1 133
= 27704 8
refl 27740
law 27742
subst 27741 133 2695 2745 27743
spec 2510 1 2511
spec 2847 1 27745
subst 27739 27740 27731 27744 27746
refl 27737
law 27748
subst 27738 27736 27731 27747 27749
spec 2847 26434 27745
subst 27735 27737 27732 27750 27751
+ 132 288
= 558 863
refl 27753
law 27755
subst 27754 288 26435 26899 27756
+ 1 286
= 3239 27758
add0 132
law 27760
refl 1304
law 27762
subst 27759 836 132 27761 27763
subst 27667 27753 27734 27757 27764
subst 27667 27734 27732 27752 27765
subst 27733 1304 27732 27766 27763
+ 26435 132
= 27673 1
+ 26434 132
+ 1 27770
= 27676 8
+ 26443 1
+ 5 8
= 27773 27774
spec 22 1 2680
spec 27775 132 27776
refl 27771
law 27778
subst 27772 27770 27731 27777 27779
+ 5 27773
= 26849 27781
spec 22 26434 2680
spec 27782 132 27783
subst 27769 27771 27732 27780 27784
= 27665 2742
refl 26323
law 27787
subst 27786 26322 26435 26904 27788
subst 27666 27768 27732 27785 27789
subst 27666 27732 1304 27767 27790
subst 27666 1304 26325 27730 27791
mp 26326 27664 27792
mp 25724 26321 27793
intro 27794
mp 25727 25728 27795
intro 27796
mp 25701 25702 27797
intro 27798
mp 25672 25673 27799
intro 27800
mp 25643 25644 27801
intro 27802
mp 25613 1480 27803
intro 27804
gen 27805
mp 1307 1480 27806
intro 27807
dne 27808
mp 25592 1480 27809
intro 27810
gen 27811
mp 1310 1480 27812
intro 27813
dne 27814
mp 25571 1480 27815
intro 27816
gen 27817
mp 1307 1480 27818
intro 27819
dne 27820
mp 25550 1480 27821
intro 27822
gen 27823
mp 1310 1480 27824
intro 27825
dne 27826
intro 27827
mp 400 1480 1480
intro 27829
intro 27830
mp 1312 1480 27831
intro 27832
dne 27833
mp 400 27828 27834
intro 27835
mp 1311 1480 1480
intro 27837
intro 27838
mp 1312 1480 27839
intro 27840
dne 27841
mp 1311 27836 27842
intro 27843
mp 1313 27844 1480
intro 27845
gen 27846
gen 27847
gen 27848
gen 27849
mp 1353 25529 27850
intro 27851
+ 559 319
= 27853 331
imp 27854 89
all 27855
imp 27856 89
imp 27857 89
all 27858
imp 27859 89
= 25 42
spec 15 5 1480
spec 27861 1 27862
+ 17 319
+ 559 321
= 27864 27865
imp 27866 89
all 27867
imp 27868 89
imp 27869 89
all 27870
imp 27871 89
refl 8
law 27873
= 27864 331
imp 27875 89
all 27876
imp 27877 89
imp 27878 89
all 27879
imp 27880 89
spec 1129 17 1480
spec 27881 8 27882
subst 27872 8 8 27874 27883
subst 27860 8 13 27863 27884
gen 27885
gen 27886
gen 27887
mp 1303 27852 27888
intro 27889
+ 1193 1200
+ 27891 732
+ 1209 1216
+ 27893 737
= 27892 27894
imp 27895 89
all 27896
imp 27897 89
imp 27898 89
all 27899
imp 27900 89
+ 1190 1197
+ 27902 732
+ 1206 1213
+ 27904 737
= 27903 27905
imp 27906 89
all 27907
imp 27908 89
imp 27909 89
all 27910
imp 27911 89
* 731 630
+ 27913 1188
* 735 590
* 749 318
+ 27915 27916
+ 27914 27917
* 3790 5
+ 27918 27919
* 728 630
* 731 628
+ 27921 27922
+ 1208 1211
+ 27923 27924
* 3790 1
+ 27925 27926
= 27920 27927
imp 27928 89
all 27929
imp 27930 89
imp 27931 89
all 27932
imp 27933 89
+ 1249 1245
+ 27935 17
+ 27936 27919
+ 1189 1207
+ 1239 1235
+ 27938 27939
+ 27940 27926
= 27937 27941
imp 27942 89
all 27943
imp 27944 89
imp 27945 89
all 27946
imp 27947 89
+ 27914 27935
+ 27917 17
+ 27949 27950
+ 27951 27919
+ 27923 27938
+ 27924 27939
+ 27953 27954
+ 27955 27926
= 27952 27956
imp 27957 89
all 27958
imp 27959 89
imp 27960 89
all 27961
imp 27962 89
imp 27948 27963
imp 27934 27964
* 628 5
+ 27966 952
* 3790 750
+ 27968 27913
+ 27969 1193
* 3856 5
+ 27970 27971
* 731 750
* 3790 630
+ 27973 27974
+ 27975 1209
* 3856 1
+ 27976 27977
= 27972 27978
imp 27979 89
all 27980
imp 27981 89
imp 27982 89
all 27983
imp 27984 89
+ 1206 17
+ 27986 27971
+ 1190 117
+ 27988 27977
= 27987 27989
imp 27990 89
all 27991
imp 27992 89
imp 27993 89
all 27994
imp 27995 89
+ 27969 1206
+ 1193 17
+ 27997 27998
+ 27999 27971
+ 27975 1190
+ 1209 117
+ 28001 28002
+ 28003 27977
= 28000 28004
imp 28005 89
all 28006
imp 28007 89
imp 28008 89
all 28009
imp 28010 89
imp 27996 28011
imp 27985 28012
all 28013
* 628 1
+ 949 28015
* 3856 729
+ 28017 27968
+ 28018 27935
* 3923 5
+ 28019 28020
* 3790 729
* 3856 750
+ 28022 28023
+ 28024 27938
* 3923 1
+ 28025 28026
= 28021 28027
imp 28028 89
all 28029
imp 28030 89
imp 28031 89
all 28032
imp 28033 89
+ 27923 17
+ 28035 28020
+ 559 28026
= 28036 28037
imp 28038 89
all 28039
imp 28040 89
imp 28041 89
all 28042
imp 28043 89
+ 28018 27923
+ 28045 27936
+ 28046 28020
+ 28024 132
+ 27938 117
+ 28048 28049
+ 28050 28026
= 28047 28051
imp 28052 89
all 28053
imp 28054 89
imp 28055 89
all 28056
imp 28057 89
imp 28044 28058
imp 28034 28059
all 28060
all 28061
* 3923 735
+ 28063 28017
+ 28064 1206
* 3991 5
+ 28065 28066
* 3856 735
* 3923 729
+ 28068 28069
+ 28070 1190
* 3991 1
+ 28071 28072
= 28067 28073
imp 28074 89
all 28075
imp 28076 89
imp 28077 89
all 28078
imp 28079 89
+ 645 28066
+ 559 28072
= 28081 28082
imp 28083 89
all 28084
imp 28085 89
imp 28086 89
all 28087
imp 28088 89
+ 28064 318
+ 28090 27986
+ 28091 28066
+ 28070 132
+ 28093 27988
+ 28094 28072
= 28092 28095
imp 28096 89
all 28097
imp 28098 89
imp 28099 89
all 28100
imp 28101 89
imp 28089 28102
imp 28080 28103
all 28104
all 28105
all 28106
* 3991 749
+ 28108 28063
+ 28109 590
* 4057 5
+ 28110 28111
* 3923 749
* 3991 735
+ 28113 28114
+ 28115 27914
* 4057 1
+ 28116 28117
= 28112 28118
imp 28119 89
all 28120
imp 28121 89
imp 28122 89
all 28123
imp 28124 89
+ 645 28111
+ 559 28117
= 28126 28127
imp 28128 89
all 28129
imp 28130 89
imp 28131 89
all 28132
imp 28133 89
+ 28109 318
+ 28135 656
+ 28136 28111
+ 28115 132
+ 27914 117
+ 28138 28139
+ 28140 28117
= 28137 28141
imp 28142 89
all 28143
imp 28144 89
imp 28145 89
all 28146
imp 28147 89
imp 28134 28148
imp 28125 28149
all 28150
all 28151
all 28152
all 28153
* 4057 746
+ 28155 28108
+ 28156 590
* 4119 5
+ 28157 28158
* 3991 746
* 4057 749
+ 28160 28161
+ 28162 634
* 4119 1
+ 28163 28164
= 28159 28165
imp 28166 89
all 28167
imp 28168 89
imp 28169 89
all 28170
imp 28171 89
+ 645 28158
+ 559 28164
= 28173 28174
imp 28175 89
all 28176
imp 28177 89
imp 28178 89
all 28179
imp 28180 89
+ 28156 318
+ 28182 656
+ 28183 28158
+ 28162 132
+ 28185 660
+ 28186 28164
= 28184 28187
imp 28188 89
all 28189
imp 28190 89
imp 28191 89
all 28192
imp 28193 89
imp 28181 28194
imp 28172 28195
all 28196
all 28197
all 28198
all 28199
all 28200
* 4119 734
+ 28202 28155
+ 28203 590
v n25
* 28205 5
+ 28204 28206
* 28205 1
+ 635 28208
= 28207 28209
imp 28210 89
all 28211
imp 28212 89
imp 28213 89
all 28214
imp 28215 89
+ 645 28206
+ 559 28208
= 28217 28218
imp 28219 89
all 28220
imp 28221 89
imp 28222 89
all 28223
imp 28224 89
+ 28203 318
+ 28226 656
+ 28227 28206
+ 661 28208
= 28228 28229
imp 28230 89
all 28231
imp 28232 89
imp 28233 89
all 28234
imp 28235 89
imp 28225 28236
imp 28216 28237
all 28238
all 28239
all 28240
all 28241
all 28242
all 28243
v n26
* 28245 5
+ 629 28246
* 28245 1
+ 635 28248
= 28247 28249
imp 28250 89
all 28251
imp 28252 89
imp 28253 89
all 28254
imp 28255 89
+ 645 28246
+ 559 28248
= 28257 28258
imp 28259 89
all 28260
imp 28261 89
imp 28262 89
all 28263
imp 28264 89
+ 657 28246
+ 661 28248
= 28266 28267
imp 28268 89
all 28269
imp 28270 89
imp 28271 89
all 28272
imp 28273 89
imp 28265 28274
imp 28256 28275
all 28276
all 28277
all 28278
all 28279
all 28280
all 28281
all 28282
spec 679 734 1480
spec 28283 1209 28284
spec 28244 1193 28285
spec 28201 1200 28286
spec 28154 1216 28287
spec 28107 1197 28288
spec 28062 1213 28289
spec 28014 28016 28290
spec 27965 27967 28291
+ 731 735
+ 28293 27919
+ 728 749
+ 28295 27926
= 28294 28296
imp 28297 89
all 28298
imp 28299 89
imp 28300 89
all 28301
imp 28302 89
+ 800 27919
+ 629 27926
= 28304 28305
imp 28306 89
all 28307
imp 28308 89
imp 28309 89
all 28310
imp 28311 89
* 749 17
+ 27915 28313
+ 27914 28314
+ 28315 27919
+ 1208 1236
+ 27923 28317
+ 28318 27926
= 28316 28319
imp 28320 89
all 28321
imp 28322 89
imp 28323 89
all 28324
imp 28325 89
imp 28312 28326
imp 28303 28327
+ 3790 749
+ 28329 27971
+ 731 746
+ 28331 27977
= 28330 28332
imp 28333 89
all 28334
imp 28335 89
imp 28336 89
all 28337
imp 28338 89
+ 1047 27971
+ 1049 27977
= 28340 28341
imp 28342 89
all 28343
imp 28344 89
imp 28345 89
all 28346
imp 28347 89
* 749 117
* 746 17
+ 28349 28350
+ 27969 28351
+ 28352 27971
* 746 117
+ 28354 28313
+ 27975 28355
+ 28356 27977
= 28353 28357
imp 28358 89
all 28359
imp 28360 89
imp 28361 89
all 28362
imp 28363 89
imp 28348 28364
imp 28339 28365
all 28366
+ 3856 746
+ 28368 28020
+ 3790 734
+ 28370 28026
= 28369 28371
imp 28372 89
all 28373
imp 28374 89
imp 28375 89
all 28376
imp 28377 89
+ 729 17
+ 28379 28020
= 28380 28037
imp 28381 89
all 28382
imp 28383 89
imp 28384 89
all 28385
imp 28386 89
* 3790 132
+ 28017 28388
* 734 17
+ 28354 28390
+ 28389 28391
+ 28392 28020
* 3856 132
+ 28022 28394
* 734 117
+ 28396 28350
+ 28395 28397
+ 28398 28026
= 28393 28399
imp 28400 89
all 28401
imp 28402 89
imp 28403 89
all 28404
imp 28405 89
imp 28387 28406
imp 28378 28407
all 28408
all 28409
+ 3923 734
+ 28411 28066
+ 3856 728
+ 28413 28072
= 28412 28414
imp 28415 89
all 28416
imp 28417 89
imp 28418 89
all 28419
imp 28420 89
* 3923 318
+ 28422 28394
* 728 17
+ 28396 28424
+ 28423 28425
+ 28426 28066
* 3856 318
* 3923 132
+ 28428 28429
* 728 117
+ 28431 28390
+ 28430 28432
+ 28433 28072
= 28427 28434
imp 28435 89
all 28436
imp 28437 89
imp 28438 89
all 28439
imp 28440 89
imp 28089 28441
imp 28421 28442
all 28443
all 28444
all 28445
+ 3991 590
+ 28447 28111
+ 3923 731
+ 28449 28117
= 28448 28450
imp 28451 89
all 28452
imp 28453 89
imp 28454 89
all 28455
imp 28456 89
* 3991 318
+ 28458 28429
* 731 17
+ 1099 28460
+ 28459 28461
+ 28462 28111
* 3991 132
+ 28422 28464
* 731 117
+ 28466 1092
+ 28465 28467
+ 28468 28117
= 28463 28469
imp 28470 89
all 28471
imp 28472 89
imp 28473 89
all 28474
imp 28475 89
imp 28134 28476
imp 28457 28477
all 28478
all 28479
all 28480
all 28481
+ 4057 590
+ 28483 28158
+ 3991 634
+ 28485 28164
= 28484 28486
imp 28487 89
all 28488
imp 28489 89
imp 28490 89
all 28491
imp 28492 89
* 4057 318
+ 28494 28464
+ 28495 1101
+ 28496 28158
* 4057 132
+ 28458 28498
+ 28499 1093
+ 28500 28164
= 28497 28501
imp 28502 89
all 28503
imp 28504 89
imp 28505 89
all 28506
imp 28507 89
imp 28181 28508
imp 28493 28509
all 28510
all 28511
all 28512
all 28513
all 28514
+ 4119 590
+ 28516 28206
= 28517 28209
imp 28518 89
all 28519
imp 28520 89
imp 28521 89
all 28522
imp 28523 89
* 4119 318
+ 28525 1146
+ 28526 1101
+ 28527 28206
* 4119 132
+ 1150 28529
+ 28530 1093
+ 28531 28208
= 28528 28532
imp 28533 89
all 28534
imp 28535 89
imp 28536 89
all 28537
imp 28538 89
imp 28225 28539
imp 28524 28540
all 28541
all 28542
all 28543
all 28544
all 28545
all 28546
+ 1148 28246
+ 1153 28248
= 28548 28549
imp 28550 89
all 28551
imp 28552 89
imp 28553 89
all 28554
imp 28555 89
imp 28265 28556
imp 28256 28557
all 28558
all 28559
all 28560
all 28561
all 28562
all 28563
all 28564
spec 1171 734 1480
spec 28565 746 28566
spec 28547 749 28567
spec 28515 750 28568
spec 28482 630 28569
spec 28446 634 28570
spec 28410 590 28571
spec 28367 117 28572
spec 28328 17 28573
mp 745 28574 1480
mp 771 28575 1480
mp 27912 28292 28576
+ 27893 732
+ 27891 737
= 28578 28579
imp 28580 89
all 28581
imp 28582 89
imp 28583 89
all 28584
imp 28585 89
+ 27938 17
+ 28587 27919
+ 1212 1198
+ 27935 28589
+ 28590 27926
= 28588 28591
imp 28592 89
all 28593
imp 28594 89
imp 28595 89
all 28596
imp 28597 89
+ 28590 27919
+ 28587 27926
= 28599 28600
imp 28601 89
all 28602
imp 28603 89
imp 28604 89
all 28605
imp 28606 89
imp 28598 28607
+ 1190 17
+ 28609 27971
+ 1206 117
+ 28611 27977
= 28610 28612
imp 28613 89
all 28614
imp 28615 89
imp 28616 89
all 28617
imp 28618 89
+ 28611 27971
+ 28609 27977
= 28620 28621
imp 28622 89
all 28623
imp 28624 89
imp 28625 89
all 28626
imp 28627 89
imp 28619 28628
all 28629
+ 27914 17
+ 28631 28020
= 28632 28037
imp 28633 89
all 28634
imp 28635 89
imp 28636 89
all 28637
imp 28638 89
+ 559 28020
+ 28631 28026
= 28640 28641
imp 28642 89
all 28643
imp 28644 89
imp 28645 89
all 28646
imp 28647 89
imp 28639 28648
all 28649
all 28650
+ 559 28066
+ 645 28072
= 28652 28653
imp 28654 89
all 28655
imp 28656 89
imp 28657 89
all 28658
imp 28659 89
imp 28089 28660
all 28661
all 28662
all 28663
spec 1186 734 1480
spec 28664 1213 28665
spec 28651 1197 28666
spec 28630 27967 28667
spec 28608 28016 28668
+ 3804 27919
+ 746 729
+ 28671 27926
= 28670 28672
imp 28673 89
all 28674
imp 28675 89
imp 28676 89
all 28677
imp 28678 89
+ 3516 27919
+ 948 27926
= 28680 28681
imp 28682 89
all 28683
imp 28684 89
imp 28685 89
all 28686
imp 28687 89
+ 1239 1254
+ 27938 28689
+ 28690 27919
+ 1212 1215
+ 27935 28692
+ 28693 27926
= 28691 28694
imp 28695 89
all 28696
imp 28697 89
imp 28698 89
all 28699
imp 28700 89
imp 28688 28701
imp 28679 28702
+ 730 27971
+ 736 27977
= 28704 28705
imp 28706 89
all 28707
imp 28708 89
imp 28709 89
all 28710
imp 28711 89
+ 4219 27971
+ 4552 27977
= 28713 28714
imp 28715 89
all 28716
imp 28717 89
imp 28718 89
all 28719
imp 28720 89
+ 1190 1237
+ 28722 27971
+ 1206 1255
+ 28724 27977
= 28723 28725
imp 28726 89
all 28727
imp 28728 89
imp 28729 89
all 28730
imp 28731 89
imp 28721 28732
imp 28712 28733
all 28734
+ 28293 28020
+ 28295 28026
= 28736 28737
imp 28738 89
all 28739
imp 28740 89
imp 28741 89
all 28742
imp 28743 89
+ 800 28020
= 28745 28037
imp 28746 89
all 28747
imp 28748 89
imp 28749 89
all 28750
imp 28751 89
* 728 132
+ 27913 28753
+ 1253 28313
+ 28754 28755
+ 28756 28020
* 731 132
+ 27921 28758
+ 28349 1236
+ 28759 28760
+ 28761 28026
= 28757 28762
imp 28763 89
all 28764
imp 28765 89
imp 28766 89
all 28767
imp 28768 89
imp 28752 28769
imp 28744 28770
all 28771
all 28772
+ 28329 28066
+ 28331 28072
= 28774 28775
imp 28776 89
all 28777
imp 28778 89
imp 28779 89
all 28780
imp 28781 89
* 3790 318
+ 28783 28758
+ 28784 28351
+ 28785 28066
* 731 318
+ 28787 28388
+ 28788 28355
+ 28789 28072
= 28786 28790
imp 28791 89
all 28792
imp 28793 89
imp 28794 89
all 28795
imp 28796 89
imp 28089 28797
imp 28782 28798
all 28799
all 28800
all 28801
+ 3856 590
+ 28803 28111
+ 28370 28117
= 28804 28805
imp 28806 89
all 28807
imp 28808 89
imp 28809 89
all 28810
imp 28811 89
+ 28428 28388
+ 1099 28390
+ 28813 28814
+ 28815 28111
+ 28783 28394
+ 28396 1092
+ 28817 28818
+ 28819 28117
= 28816 28820
imp 28821 89
all 28822
imp 28823 89
imp 28824 89
all 28825
imp 28826 89
imp 28134 28827
imp 28812 28828
all 28829
all 28830
all 28831
all 28832
+ 3923 590
+ 28834 28158
+ 4029 28164
= 28835 28836
imp 28837 89
all 28838
imp 28839 89
imp 28840 89
all 28841
imp 28842 89
+ 28423 1101
+ 28844 28158
+ 28430 1093
+ 28846 28164
= 28845 28847
imp 28848 89
all 28849
imp 28850 89
imp 28851 89
all 28852
imp 28853 89
imp 28181 28854
imp 28843 28855
all 28856
all 28857
all 28858
all 28859
all 28860
+ 28447 28206
= 28862 28209
imp 28863 89
all 28864
imp 28865 89
imp 28866 89
all 28867
imp 28868 89
+ 28458 1146
+ 28870 1101
+ 28871 28206
+ 1150 28464
+ 28873 1093
+ 28874 28208
= 28872 28875
imp 28876 89
all 28877
imp 28878 89
imp 28879 89
all 28880
imp 28881 89
imp 28225 28882
imp 28869 28883
all 28884
all 28885
all 28886
all 28887
all 28888
all 28889
spec 28565 735 28566
spec 28890 729 28891
spec 28861 628 28892
spec 28833 633 28893
spec 28802 318 28894
spec 28773 132 28895
spec 28735 5 28896
spec 28703 1 28897
mp 759 28898 1480
mp 780 28899 1480
mp 28586 28669 28900
mp 27901 28577 28901
mp 1226 1480 28902
+ 1233 1241
+ 28904 732
+ 1251 1259
+ 28906 737
= 28905 28907
imp 28908 89
all 28909
imp 28910 89
imp 28911 89
all 28912
imp 28913 89
* 731 633
+ 28915 1227
* 734 630
+ 28917 1230
+ 28916 28918
+ 1196 28349
* 750 590
+ 28921 1195
+ 28920 28922
+ 28919 28923
+ 28924 27919
* 731 634
+ 1205 28926
* 746 630
+ 28928 1204
+ 28927 28929
* 749 132
+ 28931 1253
* 729 590
+ 28933 1256
+ 28932 28934
+ 28930 28935
+ 28936 27926
= 28925 28937
imp 28938 89
all 28939
imp 28940 89
imp 28941 89
all 28942
imp 28943 89
+ 28919 27935
+ 28923 17
+ 28945 28946
+ 28947 27919
+ 28930 27938
+ 28935 27939
+ 28949 28950
+ 28951 27926
= 28948 28952
imp 28953 89
all 28954
imp 28955 89
imp 28956 89
all 28957
imp 28958 89
imp 27948 28959
imp 28944 28960
* 3790 628
+ 28962 28915
* 728 750
+ 28964 28917
+ 28963 28965
* 746 132
+ 27916 28967
* 729 634
+ 28969 27915
+ 28968 28970
+ 28966 28971
+ 28972 27971
* 3790 633
+ 27922 28974
* 734 750
+ 28976 27921
+ 28975 28977
* 746 318
+ 28979 28931
* 735 634
+ 28981 28933
+ 28980 28982
+ 28978 28983
+ 28984 27977
= 28973 28985
imp 28986 89
all 28987
imp 28988 89
imp 28989 89
all 28990
imp 28991 89
+ 28966 1206
+ 28971 17
+ 28993 28994
+ 28995 27971
+ 28978 1190
+ 28983 117
+ 28997 28998
+ 28999 27977
= 28996 29000
imp 29001 89
all 29002
imp 29003 89
imp 29004 89
all 29005
imp 29006 89
imp 27996 29007
imp 28992 29008
all 29009
* 3856 630
+ 29011 28962
* 731 729
+ 29013 28964
+ 29012 29014
* 734 318
+ 1192 29016
* 735 633
+ 29018 1191
+ 29017 29019
+ 29015 29020
+ 29021 28020
* 3856 628
+ 27974 29023
* 728 729
+ 29025 27973
+ 29024 29026
+ 1228 28979
+ 1231 28981
+ 29028 29029
+ 29027 29030
+ 29031 28026
= 29022 29032
imp 29033 89
all 29034
imp 29035 89
imp 29036 89
all 29037
imp 29038 89
+ 29015 27923
+ 29020 17
+ 29040 29041
+ 29042 28020
+ 29027 132
+ 29030 117
+ 29044 29045
+ 29046 28026
= 29043 29047
imp 29048 89
all 29049
imp 29050 89
imp 29051 89
all 29052
imp 29053 89
imp 28044 29054
imp 29039 29055
all 29056
all 29057
* 3923 750
+ 29059 29011
* 3790 735
+ 29061 29013
+ 29060 29062
+ 29063 1251
+ 29064 28066
* 3923 630
+ 28023 29066
* 731 735
+ 29068 28022
+ 29067 29069
+ 29070 1233
+ 29071 28072
= 29065 29072
imp 29073 89
all 29074
imp 29075 89
imp 29076 89
all 29077
imp 29078 89
+ 29063 318
+ 1251 17
+ 29080 29081
+ 29082 28066
+ 29070 132
+ 1233 117
+ 29084 29085
+ 29086 28072
= 29083 29087
imp 29088 89
all 29089
imp 29090 89
imp 29091 89
all 29092
imp 29093 89
imp 28089 29094
imp 29079 29095
all 29096
all 29097
all 29098
* 3991 729
+ 29100 29059
* 3856 749
+ 29102 29061
+ 29101 29103
+ 29104 590
+ 29105 28111
* 3991 750
+ 28069 29107
* 3790 749
+ 29109 28068
+ 29108 29110
+ 29111 28919
+ 29112 28117
= 29106 29113
imp 29114 89
all 29115
imp 29116 89
imp 29117 89
all 29118
imp 29119 89
+ 29104 318
+ 29121 656
+ 29122 28111
+ 29111 132
+ 28919 117
+ 29124 29125
+ 29126 28117
= 29123 29127
imp 29128 89
all 29129
imp 29130 89
imp 29131 89
all 29132
imp 29133 89
imp 28134 29134
imp 29120 29135
all 29136
all 29137
all 29138
all 29139
* 750 1
+ 631 29141
* 633 117
* 628 17
+ 29143 29144
+ 29142 29145
* 4057 735
+ 29147 29100
* 3923 746
+ 29149 29102
+ 29148 29150
+ 29151 590
+ 29152 28158
* 4057 729
+ 28114 29154
* 3856 746
+ 29156 28113
+ 29155 29157
+ 29158 634
+ 29159 28164
= 29153 29160
imp 29161 89
all 29162
imp 29163 89
imp 29164 89
all 29165
imp 29166 89
+ 29151 318
+ 29168 656
+ 29169 28158
+ 29158 132
+ 29171 660
+ 29172 28164
= 29170 29173
imp 29174 89
all 29175
imp 29176 89
imp 29177 89
all 29178
imp 29179 89
imp 28181 29180
imp 29167 29181
all 29182
all 29183
all 29184
all 29185
all 29186
* 750 5
+ 29188 636
* 628 117
* 633 17
+ 29190 29191
+ 29189 29192
* 4119 749
+ 29194 29147
* 3991 734
+ 29196 29149
+ 29195 29197
+ 29198 590
+ 29199 28206
= 29200 28209
imp 29201 89
all 29202
imp 29203 89
imp 29204 89
all 29205
imp 29206 89
+ 29198 318
+ 29208 656
+ 29209 28206
= 29210 28229
imp 29211 89
all 29212
imp 29213 89
imp 29214 89
all 29215
imp 29216 89
imp 28225 29217
imp 29207 29218
all 29219
all 29220
all 29221
all 29222
all 29223
all 29224
spec 28283 28983 28284
spec 29225 28971 29226
spec 29187 29193 29227
spec 29140 29146 29228
spec 29099 1197 29229
spec 29058 1213 29230
spec 29010 28016 29231
spec 28961 27967 29232
+ 1232 1240
+ 29234 732
+ 1250 1258
+ 29236 737
= 29235 29237
imp 29238 89
all 29239
imp 29240 89
imp 29241 89
all 29242
imp 29243 89
+ 1229 1237
+ 29245 732
+ 1247 1255
+ 29247 737
= 29246 29248
imp 29249 89
all 29250
imp 29251 89
imp 29252 89
all 29253
imp 29254 89
+ 28916 28920
+ 29256 27919
+ 28927 28932
+ 29258 27926
= 29257 29259
imp 29260 89
all 29261
imp 29262 89
imp 29263 89
all 29264
imp 29265 89
+ 28918 17
+ 29267 27919
+ 28929 28934
+ 29269 27926
= 29268 29270
imp 29271 89
all 29272
imp 29273 89
imp 29274 89
all 29275
imp 29276 89
+ 28920 17
+ 28919 29278
+ 29279 27919
= 29280 28937
imp 29281 89
all 29282
imp 29283 89
imp 29284 89
all 29285
imp 29286 89
imp 29277 29287
imp 29266 29288
+ 28963 28968
+ 29290 27971
+ 28975 28980
+ 29292 27977
= 29291 29293
imp 29294 89
all 29295
imp 29296 89
imp 29297 89
all 29298
imp 29299 89
+ 28965 17
+ 29301 27971
+ 28977 117
+ 29303 27977
= 29302 29304
imp 29305 89
all 29306
imp 29307 89
imp 29308 89
all 29309
imp 29310 89
+ 28968 17
+ 28966 29312
+ 29313 27971
+ 28980 117
+ 28978 29315
+ 29316 27977
= 29314 29317
imp 29318 89
all 29319
imp 29320 89
imp 29321 89
all 29322
imp 29323 89
imp 29311 29324
imp 29300 29325
all 29326
+ 29012 29017
+ 29328 28020
+ 29024 29028
+ 29330 28026
= 29329 29331
imp 29332 89
all 29333
imp 29334 89
imp 29335 89
all 29336
imp 29337 89
+ 29014 17
+ 29339 28020
= 29340 28037
imp 29341 89
all 29342
imp 29343 89
imp 29344 89
all 29345
imp 29346 89
+ 29017 17
+ 29015 29348
+ 29349 28020
+ 29024 132
+ 29028 117
+ 29351 29352
+ 29353 28026
= 29350 29354
imp 29355 89
all 29356
imp 29357 89
imp 29358 89
all 29359
imp 29360 89
imp 29347 29361
imp 29338 29362
all 29363
all 29364
+ 29060 1247
+ 29366 28066
+ 29067 1229
+ 29368 28072
= 29367 29369
imp 29370 89
all 29371
imp 29372 89
imp 29373 89
all 29374
imp 29375 89
+ 29060 318
+ 1247 17
+ 29377 29378
+ 29379 28066
+ 29067 132
+ 1229 117
+ 29381 29382
+ 29383 28072
= 29380 29384
imp 29385 89
all 29386
imp 29387 89
imp 29388 89
all 29389
imp 29390 89
imp 28089 29391
imp 29376 29392
all 29393
all 29394
all 29395
+ 29101 590
+ 29397 28111
+ 29108 28916
+ 29399 28117
= 29398 29400
imp 29401 89
all 29402
imp 29403 89
imp 29404 89
all 29405
imp 29406 89
+ 29101 318
+ 29408 656
+ 29409 28111
+ 29108 132
+ 28916 117
+ 29411 29412
+ 29413 28117
= 29410 29414
imp 29415 89
all 29416
imp 29417 89
imp 29418 89
all 29419
imp 29420 89
imp 28134 29421
imp 29407 29422
all 29423
all 29424
all 29425
all 29426
+ 29148 590
+ 29428 28158
+ 29155 634
+ 29430 28164
= 29429 29431
imp 29432 89
all 29433
imp 29434 89
imp 29435 89
all 29436
imp 29437 89
+ 29148 318
+ 29439 656
+ 29440 28158
+ 29155 132
+ 29442 660
+ 29443 28164
= 29441 29444
imp 29445 89
all 29446
imp 29447 89
imp 29448 89
all 29449
imp 29450 89
imp 28181 29451
imp 29438 29452
all 29453
all 29454
all 29455
all 29456
all 29457
+ 29195 590
+ 29459 28206
= 29460 28209
imp 29461 89
all 29462
imp 29463 89
imp 29464 89
all 29465
imp 29466 89
+ 29195 318
+ 29468 656
+ 29469 28206
= 29470 28229
imp 29471 89
all 29472
imp 29473 89
imp 29474 89
all 29475
imp 29476 89
imp 28225 29477
imp 29467 29478
all 29479
all 29480
all 29481
all 29482
all 29483
all 29484
spec 28283 28980 28284
spec 29485 28968 29486
spec 29458 29189 29487
spec 29427 29142 29488
spec 29396 28982 29489
spec 29365 28970 29490
spec 29327 29192 29491
spec 29289 29145 29492
+ 1196 28313
+ 28916 29494
+ 29495 27919
+ 28931 1236
+ 28927 29497
+ 29498 27926
= 29496 29499
imp 29500 89
all 29501
imp 29502 89
imp 29503 89
all 29504
imp 29505 89
imp 28688 29506
imp 28303 29507
+ 28963 28351
+ 29509 27971
+ 28975 28355
+ 29511 27977
= 29510 29512
imp 29513 89
all 29514
imp 29515 89
imp 29516 89
all 29517
imp 29518 89
imp 28721 29519
imp 28339 29520
all 29521
+ 29011 28388
+ 29523 28391
+ 29524 28020
+ 27974 28394
+ 29526 28397
+ 29527 28026
= 29525 29528
imp 29529 89
all 29530
imp 29531 89
imp 29532 89
all 29533
imp 29534 89
imp 28752 29535
imp 28378 29536
all 29537
all 29538
spec 28446 318 28570
spec 29539 132 29540
spec 29522 5 29541
spec 29508 1 29542
mp 745 29543 1480
mp 780 29544 1480
mp 29255 29493 29545
+ 28921 1254
+ 28918 29547
+ 29548 27919
+ 28933 1215
+ 28929 29550
+ 29551 27926
= 29549 29552
imp 29553 89
all 29554
imp 29555 89
imp 29556 89
all 29557
imp 29558 89
imp 28312 29559
imp 28679 29560
+ 28965 1237
+ 29562 27971
+ 28977 1255
+ 29564 27977
= 29563 29565
imp 29566 89
all 29567
imp 29568 89
imp 29569 89
all 29570
imp 29571 89
imp 28348 29572
imp 28712 29573
all 29574
+ 29013 28753
+ 29576 28755
+ 29577 28020
+ 29025 28758
+ 29579 28760
+ 29580 28026
= 29578 29581
imp 29582 89
all 29583
imp 29584 89
imp 29585 89
all 29586
imp 29587 89
imp 28387 29588
imp 28744 29589
all 29590
all 29591
spec 28802 634 28894
spec 29592 590 29593
spec 29575 117 29594
spec 29561 17 29595
mp 759 29596 1480
mp 771 29597 1480
mp 29244 29546 29598
mp 28914 29233 29599
mp 27901 29600 28901
mp 1269 28903 29601
intro 29602
intro 29603
mp 780 1480 1480
intro 29605
intro 29606
mp 782 1480 29607
intro 29608
dne 29609
mp 780 29604 29610
intro 29611
mp 771 1480 1480
intro 29613
intro 29614
mp 782 1480 29615
intro 29616
dne 29617
mp 771 29612 29618
intro 29619
mp 783 29620 1480
intro 29621
mp 759 1480 1480
intro 29623
intro 29624
mp 761 1480 29625
intro 29626
dne 29627
mp 759 29622 29628
intro 29629
mp 745 1480 1480
intro 29631
intro 29632
mp 761 1480 29633
intro 29634
dne 29635
mp 745 29630 29636
intro 29637
mp 762 29638 1480
intro 29639
intro 29640
gen 29641
gen 29642
gen 29643
gen 29644
gen 29645
gen 29646
gen 29647
gen 29648
gen 29649
gen 29650
gen 29651
gen 29652
gen 29653
gen 29654
gen 29655
gen 29656
gen 29657
mp 1291 27890 29658
intro 29659
* 634 5
+ 694 29661
* 634 1
+ 17 29663
= 29662 29664
imp 29665 89
all 29666
imp 29667 89
imp 29668 89
all 29669
imp 29670 89
+ 17 29661
+ 694 29663
= 29672 29673
imp 29674 89
all 29675
imp 29676 89
imp 29677 89
all 29678
imp 29679 89
imp 29671 29680
+ 117 949
+ 17 952
= 29682 29683
imp 29684 89
all 29685
imp 29686 89
imp 29687 89
all 29688
imp 29689 89
+ 17 949
+ 117 952
= 29691 29692
imp 29693 89
all 29694
imp 29695 89
imp 29696 89
all 29697
imp 29698 89
imp 29690 29699
all 29700
spec 374 132 1480
spec 29701 118 29702
spec 29681 18 29703
mp 1138 29704 1480
intro 29705
gen 29706
gen 29707
gen 29708
gen 29709
gen 29710
mp 1187 29660 29711
intro 29712
* 634 318
* 590 132
+ 29714 29715
+ 29716 1101
+ 29717 631
* 590 318
* 634 132
+ 29719 29720
+ 29721 1093
+ 29722 636
= 29718 29723
imp 29724 89
all 29725
imp 29726 89
imp 29727 89
all 29728
imp 29729 89
+ 1147 29721
+ 29731 631
+ 1152 29716
+ 29733 636
= 29732 29734
imp 29735 89
all 29736
imp 29737 89
imp 29738 89
all 29739
imp 29740 89
* 630 590
+ 29742 1145
* 634 590
+ 29744 1150
+ 29743 29745
+ 29746 29188
* 628 590
+ 29748 1238
* 633 590
+ 29750 29714
+ 29749 29751
+ 29752 29141
= 29747 29753
imp 29754 89
all 29755
imp 29756 89
imp 29757 89
all 29758
imp 29759 89
+ 29751 17
+ 29761 29188
+ 1146 1091
+ 29745 29763
+ 29764 29141
= 29762 29765
imp 29766 89
all 29767
imp 29768 89
imp 29769 89
all 29770
imp 29771 89
+ 29743 17
+ 29773 29188
+ 29749 29763
+ 29775 29141
= 29774 29776
imp 29777 89
all 29778
imp 29779 89
imp 29780 89
all 29781
imp 29782 89
imp 29772 29783
imp 29760 29784
+ 352 321
* 750 634
+ 29787 29742
* 633 634
+ 29789 29748
+ 29788 29790
* 729 5
+ 29791 29792
* 630 634
+ 29794 28921
* 628 634
+ 29796 29750
+ 29795 29797
* 729 1
+ 29798 29799
= 29793 29800
imp 29801 89
all 29802
imp 29803 89
imp 29804 89
all 29805
imp 29806 89
+ 29797 17
+ 29808 29792
+ 29790 117
+ 29810 29799
= 29809 29811
imp 29812 89
all 29813
imp 29814 89
imp 29815 89
all 29816
imp 29817 89
+ 29788 17
+ 29819 29792
+ 29795 117
+ 29821 29799
= 29820 29822
imp 29823 89
all 29824
imp 29825 89
imp 29826 89
all 29827
imp 29828 89
imp 29818 29829
imp 29807 29830
all 29831
+ 319 354
* 729 633
+ 29834 29787
+ 29835 132
* 735 5
+ 29836 29837
* 750 633
+ 29839 28969
* 630 633
+ 29841 29796
+ 29840 29842
* 735 1
+ 29843 29844
= 29838 29845
imp 29846 89
all 29847
imp 29848 89
imp 29849 89
all 29850
imp 29851 89
+ 29842 17
+ 29853 29837
+ 559 29844
= 29854 29855
imp 29856 89
all 29857
imp 29858 89
imp 29859 89
all 29860
imp 29861 89
+ 29835 17
+ 29863 29837
+ 29840 117
+ 29865 29844
= 29864 29866
imp 29867 89
all 29868
imp 29869 89
imp 29870 89
all 29871
imp 29872 89
imp 29862 29873
imp 29852 29874
all 29875
all 29876
* 735 628
+ 29878 29834
+ 29879 132
+ 29880 989
* 729 628
+ 29882 29018
+ 29883 318
+ 29884 992
= 29881 29885
imp 29886 89
all 29887
imp 29888 89
imp 29889 89
all 29890
imp 29891 89
+ 645 989
+ 559 992
= 29893 29894
imp 29895 89
all 29896
imp 29897 89
imp 29898 89
all 29899
imp 29900 89
+ 29879 17
+ 29902 989
+ 29883 117
+ 29904 992
= 29903 29905
imp 29906 89
all 29907
imp 29908 89
imp 29909 89
all 29910
imp 29911 89
imp 29901 29912
imp 29892 29913
all 29914
all 29915
all 29916
* 749 630
+ 29918 29878
+ 29919 132
* 746 5
+ 29920 29921
* 746 1
+ 951 29923
= 29922 29924
imp 29925 89
all 29926
imp 29927 89
imp 29928 89
all 29929
imp 29930 89
+ 645 29921
+ 559 29923
= 29932 29933
imp 29934 89
all 29935
imp 29936 89
imp 29937 89
all 29938
imp 29939 89
+ 29919 17
+ 29941 29921
+ 694 29923
= 29942 29943
imp 29944 89
all 29945
imp 29946 89
imp 29947 89
all 29948
imp 29949 89
imp 29940 29950
imp 29931 29951
all 29952
all 29953
all 29954
all 29955
* 734 5
+ 948 29957
* 734 1
+ 951 29959
= 29958 29960
imp 29961 89
all 29962
imp 29963 89
imp 29964 89
all 29965
imp 29966 89
+ 645 29957
+ 559 29959
= 29968 29969
imp 29970 89
all 29971
imp 29972 89
imp 29973 89
all 29974
imp 29975 89
+ 692 29957
+ 694 29959
= 29977 29978
imp 29979 89
all 29980
imp 29981 89
imp 29982 89
all 29983
imp 29984 89
imp 29976 29985
imp 29967 29986
all 29987
all 29988
all 29989
all 29990
all 29991
spec 986 633 1480
spec 29992 1093 29993
spec 29956 1101 29994
spec 29917 1103 29995
spec 29877 1096 29996
spec 29832 29833 29997
spec 29785 29786 29998
+ 1003 29188
+ 628 633
+ 30001 29141
= 30000 30002
imp 30003 89
all 30004
imp 30005 89
imp 30006 89
all 30007
imp 30008 89
+ 29742 29144
+ 29744 29191
+ 30010 30011
+ 30012 29188
+ 29748 1199
+ 29750 1100
+ 30014 30015
+ 30016 29141
= 30013 30017
imp 30018 89
all 30019
imp 30020 89
imp 30021 89
all 30022
imp 30023 89
imp 30009 30024
+ 750 633
+ 30026 29792
+ 630 628
+ 30028 29799
= 30027 30029
imp 30030 89
all 30031
imp 30032 89
imp 30033 89
all 30034
imp 30035 89
+ 1200 29145
+ 30037 29792
+ 1216 29192
+ 30039 29799
= 30038 30040
imp 30041 89
all 30042
imp 30043 89
imp 30044 89
all 30045
imp 30046 89
imp 30036 30047
all 30048
+ 785 29837
+ 750 630
+ 30051 29844
= 30050 30052
imp 30053 89
all 30054
imp 30055 89
imp 30056 89
all 30057
imp 30058 89
+ 1235 1215
+ 1094 1199
+ 30060 30061
+ 30062 29837
+ 1198 1254
+ 1214 151
+ 30064 30065
+ 30066 29844
= 30063 30067
imp 30068 89
all 30069
imp 30070 89
imp 30071 89
all 30072
imp 30073 89
imp 30059 30074
all 30075
all 30076
+ 1255 1096
+ 30078 989
+ 1237 1103
+ 30080 992
= 30079 30081
imp 30082 89
all 30083
imp 30084 89
imp 30085 89
all 30086
imp 30087 89
imp 1046 30088
all 30089
all 30090
all 30091
+ 749 132
+ 30093 29921
= 30094 29924
imp 30095 89
all 30096
imp 30097 89
imp 30098 89
all 30099
imp 30100 89
+ 28349 1092
+ 30102 1096
+ 30103 29921
+ 1099 28313
+ 30105 1103
+ 30106 29923
= 30104 30107
imp 30108 89
all 30109
imp 30110 89
imp 30111 89
all 30112
imp 30113 89
imp 30101 30114
all 30115
all 30116
all 30117
all 30118
+ 1097 29957
+ 1104 29959
= 30120 30121
imp 30122 89
all 30123
imp 30124 89
imp 30125 89
all 30126
imp 30127 89
imp 29967 30128
all 30129
all 30130
all 30131
all 30132
all 30133
spec 1119 633 1480
spec 30134 634 30135
spec 30119 590 30136
spec 30092 318 30137
spec 30077 132 30138
spec 30049 117 30139
spec 30025 17 30140
mp 644 30141 1480
mp 29741 29999 30142
* 318 634
* 132 590
+ 30144 30145
+ 30146 1101
+ 30147 631
* 132 634
* 318 590
+ 30149 30150
+ 30151 1093
+ 30152 636
= 30148 30153
imp 30154 89
all 30155
imp 30156 89
imp 30157 89
all 30158
imp 30159 89
+ 29716 30151
+ 30161 631
+ 29721 30146
+ 30163 636
= 30162 30164
imp 30165 89
all 30166
imp 30167 89
imp 30168 89
all 30169
imp 30170 89
* 318 633
* 590 634
+ 30172 30173
+ 29751 30174
+ 30175 29188
* 590 633
+ 30177 30144
+ 29745 30178
+ 30179 29141
= 30176 30180
imp 30181 89
all 30182
imp 30183 89
imp 30184 89
all 30185
imp 30186 89
+ 30178 17
+ 30188 29188
+ 30174 29763
+ 30190 29141
= 30189 30191
imp 30192 89
all 30193
imp 30194 89
imp 30195 89
all 30196
imp 30197 89
imp 30198 29772
imp 30187 30199
* 590 628
* 634 633
+ 30201 30202
+ 29797 30203
+ 30204 29792
* 634 628
+ 30206 30177
+ 29790 30207
+ 30208 29799
= 30205 30209
imp 30210 89
all 30211
imp 30212 89
imp 30213 89
all 30214
imp 30215 89
+ 30207 17
+ 30217 29792
+ 30203 117
+ 30219 29799
= 30218 30220
imp 30221 89
all 30222
imp 30223 89
imp 30224 89
all 30225
imp 30226 89
imp 30227 29818
imp 30216 30228
all 30229
+ 29842 132
+ 30231 29837
* 628 633
+ 30233 29794
* 633 630
+ 30235 30206
+ 30234 30236
+ 30237 29844
= 30232 30238
imp 30239 89
all 30240
imp 30241 89
imp 30242 89
all 30243
imp 30244 89
+ 30236 17
+ 30246 29837
= 30247 29855
imp 30248 89
all 30249
imp 30250 89
imp 30251 89
all 30252
imp 30253 89
+ 30234 117
+ 30255 29844
= 29854 30256
imp 30257 89
all 30258
imp 30259 89
imp 30260 89
all 30261
imp 30262 89
imp 30254 30263
imp 30245 30264
all 30265
all 30266
* 17 318
* 117 132
+ 30268 30269
* 750 628
+ 30271 29841
+ 30272 132
+ 30273 989
* 630 628
+ 30275 29839
+ 30276 318
+ 30277 992
= 30274 30278
imp 30279 89
all 30280
imp 30281 89
imp 30282 89
all 30283
imp 30284 89
+ 30272 17
+ 30286 989
+ 30276 117
+ 30288 992
= 30287 30289
imp 30290 89
all 30291
imp 30292 89
imp 30293 89
all 30294
imp 30295 89
imp 29901 30296
imp 30285 30297
all 30298
all 30299
all 30300
* 117 318
* 17 132
+ 30302 30303
* 729 630
+ 30305 30271
+ 30306 132
+ 30307 29921
= 30308 29924
imp 30309 89
all 30310
imp 30311 89
imp 30312 89
all 30313
imp 30314 89
+ 30306 17
+ 30316 29921
= 30317 29943
imp 30318 89
all 30319
imp 30320 89
imp 30321 89
all 30322
imp 30323 89
imp 29940 30324
imp 30315 30325
all 30326
all 30327
all 30328
all 30329
spec 29992 1103 29993
spec 30330 1096 30331
spec 30301 30304 30332
spec 30267 30270 30333
spec 30230 29833 30334
spec 30200 29786 30335
+ 1103 30270
+ 1096 30304
= 30337 30338
+ 29715 1102
+ 30340 1
* 318 132
+ 30342 1099
+ 30145 30302
+ 30343 30344
= 30341 30345
= 29762 30180
imp 30347 89
all 30348
imp 30349 89
imp 30350 89
all 30351
imp 30352 89
imp 30346 30353
+ 29716 1
+ 29721 5
= 30355 30356
imp 30357 29818
all 30358
+ 29751 1
= 30360 18
imp 30361 29862
all 30362
all 30363
imp 862 29901
all 30365
all 30366
all 30367
spec 1143 633 1480
spec 30368 1103 30369
spec 30364 1096 30370
spec 30359 30304 30371
spec 30354 30270 30372
* 117 590
* 132 318
+ 30374 30375
+ 30340 30376
= 30377 1
+ 30269 30302
+ 30268 30379
+ 30303 30380
= 1 30345
= 30345 1
+ 30303 30302
+ 30270 30384
+ 30302 30145
+ 30376 30386
= 30387 1
+ 30303 30379
+ 30268 30389
+ 30302 1
+ 30374 30391
+ 30374 1
+ 30302 30393
= 30392 30394
+ 30149 8
+ 30149 1
+ 5 30397
= 30396 30398
all 30399
spec 34 30268 1480
spec 30400 30303 30401
spec 30395 30379 30402
+ 30269 30384
+ 30268 30404
+ 30375 30386
+ 30374 30406
= 30407 30393
+ 30375 30391
+ 30375 1
+ 30302 30410
= 30409 30411
+ 30150 8
+ 30150 1
+ 5 30414
= 30413 30415
all 30416
spec 34 30269 1480
spec 30417 30303 30418
spec 30412 30302 30419
refl 30405
law 30421
subst 30408 30404 30389 30420 30422
+ 30376 1
+ 30374 30410
= 30424 30425
+ 30149 5
+ 30427 1
= 30428 30396
all 30429
spec 23 30268 1480
spec 30430 30269 30431
spec 30426 30384 30432
subst 30388 30405 30390 30423 30433
subst 30388 30390 30381 30403 30434
+ 30270 30304
+ 30376 30344
= 30437 30424
+ 30145 1
+ 1 30145
= 30439 30440
spec 15 30302 1480
spec 30441 30303 30442
refl 30436
law 30444
subst 30438 30304 30384 30443 30445
+ 1 30344
= 30345 30447
= 30343 1
+ 30269 30268
+ 1 30375
= 30410 30451
spec 15 30269 1480
spec 30452 30268 30453
+ 30269 1095
+ 30375 1099
= 30456 30410
* 1 590
= 593 30458
spec 66 318 1480
spec 30459 17 30460
refl 30455
law 30462
subst 30457 1095 30268 30461 30463
+ 1 1099
= 30343 30465
* 1 318
= 321 30467
spec 66 132 1480
spec 30468 117 30469
refl 1096
law 30471
subst 30466 1094 30269 30470 30472
subst 30449 30455 30450 30464 30473
subst 30449 30450 30270 30454 30474
refl 30338
law 30476
subst 30448 1096 30270 30475 30477
subst 30383 30436 30385 30446 30478
subst 30383 30385 30381 30435 30479
subst 30382 30338 30381 30480 30477
+ 30384 30270
+ 30386 30376
= 30483 1
+ 30302 30270
+ 30303 30485
+ 30145 30376
+ 30302 30487
= 30488 30391
= 30487 1
+ 30302 30269
+ 30268 30491
+ 30145 30375
+ 30374 30493
= 30494 30393
spec 30441 30269 30442
refl 30492
law 30497
subst 30495 30491 30379 30496 30498
+ 30145 30393
+ 30374 30439
= 30500 30501
+ 30144 8
+ 30144 1
+ 5 30504
= 30503 30505
all 30506
spec 34 30302 1480
spec 30507 30268 30508
spec 30502 30269 30509
subst 30490 30492 30380 30499 30510
refl 30486
law 30512
subst 30489 30485 30380 30511 30513
+ 30386 1
+ 30302 30439
= 30515 30516
+ 30145 5
+ 30518 1
+ 30145 8
= 30519 30520
all 30521
spec 23 30303 1480
spec 30522 30302 30523
spec 30517 30270 30524
subst 30484 30486 30381 30514 30525
+ 1 30376
= 30377 30527
= 30340 1
+ 30302 151
+ 30145 1102
= 30531 30439
spec 30468 17 30469
refl 30530
law 30534
subst 30532 151 30303 30533 30535
+ 1 1102
= 30340 30537
spec 30459 117 30460
refl 1103
law 30540
subst 30538 1102 30302 30539 30541
subst 30529 30530 30304 30536 30542
subst 30529 30304 30384 30443 30543
refl 30337
law 30545
subst 30528 1103 30384 30544 30546
subst 30378 30482 30381 30526 30547
subst 30378 30381 30338 30481 30548
mp 30339 30373 30549
mp 30171 30336 30550
* 117 634
* 17 590
+ 30552 30553
+ 30554 1101
+ 30555 631
* 17 634
+ 30557 30374
+ 30558 1093
+ 30559 636
= 30556 30560
imp 30561 89
all 30562
imp 30563 89
imp 30564 89
all 30565
imp 30566 89
+ 30146 30558
+ 30568 631
+ 30151 30554
+ 30570 636
= 30569 30571
imp 30572 89
all 30573
imp 30574 89
imp 30575 89
all 30576
imp 30577 89
* 117 633
+ 30579 30149
+ 30178 30580
+ 30581 29188
* 132 633
+ 30583 30552
+ 30174 30584
+ 30585 29141
= 30582 30586
imp 30587 89
all 30588
imp 30589 89
imp 30590 89
all 30591
imp 30592 89
+ 30584 17
+ 30594 29188
+ 30580 29763
+ 30596 29141
= 30595 30597
imp 30598 89
all 30599
imp 30600 89
imp 30601 89
all 30602
imp 30603 89
imp 30604 30198
imp 30593 30605
* 132 628
+ 30607 30172
+ 30207 30608
+ 30609 29792
* 318 628
+ 30611 30583
+ 30203 30612
+ 30613 29799
= 30610 30614
imp 30615 89
all 30616
imp 30617 89
imp 30618 89
all 30619
imp 30620 89
+ 30612 17
+ 30622 29792
+ 30608 117
+ 30624 29799
= 30623 30625
imp 30626 89
all 30627
imp 30628 89
imp 30629 89
all 30630
imp 30631 89
imp 30632 30227
imp 30621 30633
all 30634
+ 30236 132
+ 30636 29837
* 634 630
* 633 628
+ 30638 30639
* 590 630
+ 30641 30611
+ 30640 30642
+ 30643 29844
= 30637 30644
imp 30645 89
all 30646
imp 30647 89
imp 30648 89
all 30649
imp 30650 89
+ 30642 17
+ 30652 29837
= 30653 29855
imp 30654 89
all 30655
imp 30656 89
imp 30657 89
all 30658
imp 30659 89
+ 30640 117
+ 30661 29844
= 30247 30662
imp 30663 89
all 30664
imp 30665 89
imp 30666 89
all 30667
imp 30668 89
imp 30660 30669
imp 30651 30670
all 30671
all 30672
* 5 132
+ 30467 30674
* 628 750
+ 30676 30235
+ 30677 132
+ 30678 989
* 633 750
* 628 630
+ 30680 30681
+ 30682 318
+ 30683 992
= 30679 30684
imp 30685 89
all 30686
imp 30687 89
imp 30688 89
all 30689
imp 30690 89
+ 30677 17
+ 30692 989
+ 30682 117
+ 30694 992
= 30693 30695
imp 30696 89
all 30697
imp 30698 89
imp 30699 89
all 30700
imp 30701 89
imp 29901 30702
imp 30691 30703
all 30704
all 30705
all 30706
* 5 318
+ 30708 26081
* 630 729
+ 30710 30676
+ 30711 132
+ 30712 29921
= 30713 29924
imp 30714 89
all 30715
imp 30716 89
imp 30717 89
all 30718
imp 30719 89
+ 30711 17
+ 30721 29921
= 30722 29943
imp 30723 89
all 30724
imp 30725 89
imp 30726 89
all 30727
imp 30728 89
imp 29940 30729
imp 30720 30730
all 30731
all 30732
all 30733
all 30734
spec 29992 30304 29993
spec 30735 30270 30736
spec 30707 30709 30737
spec 30673 30675 30738
spec 30635 29833 30739
spec 30606 29786 30740
+ 694 29188
+ 25614 29141
= 30742 30743
imp 30744 89
all 30745
imp 30746 89
imp 30747 89
all 30748
imp 30749 89
+ 30177 1095
+ 30579 151
+ 30751 30752
+ 30753 29188
+ 30172 1092
+ 30583 1077
+ 30755 30756
+ 30757 29141
= 30754 30758
imp 30759 89
all 30760
imp 30761 89
imp 30762 89
all 30763
imp 30764 89
imp 30750 30765
+ 948 29792
+ 951 29799
= 30767 30768
imp 30769 89
all 30770
imp 30771 89
imp 30772 89
all 30773
imp 30774 89
+ 1097 29792
+ 1104 29799
= 30776 30777
imp 30778 89
all 30779
imp 30780 89
imp 30781 89
all 30782
imp 30783 89
imp 30775 30784
all 30785
+ 659 29837
+ 25806 29844
= 30787 30788
imp 30789 89
all 30790
imp 30791 89
imp 30792 89
all 30793
imp 30794 89
+ 29143 1100
+ 1094 1092
+ 30796 30797
+ 30798 29837
+ 1091 29191
+ 1099 151
+ 30800 30801
+ 30802 29844
= 30799 30803
imp 30804 89
all 30805
imp 30806 89
imp 30807 89
all 30808
imp 30809 89
imp 30795 30810
all 30811
all 30812
+ 29192 1096
+ 30814 989
+ 29145 1103
+ 30816 992
= 30815 30817
imp 30818 89
all 30819
imp 30820 89
imp 30821 89
all 30822
imp 30823 89
imp 1023 30824
all 30825
all 30826
all 30827
+ 3506 29921
= 30829 29924
imp 30830 89
all 30831
imp 30832 89
imp 30833 89
all 30834
imp 30835 89
+ 1214 1092
+ 30837 1096
+ 30838 29921
+ 1099 1199
+ 30840 1103
+ 30841 29923
= 30839 30842
imp 30843 89
all 30844
imp 30845 89
imp 30846 89
all 30847
imp 30848 89
imp 30836 30849
all 30850
all 30851
all 30852
all 30853
spec 30134 117 30135
spec 30854 17 30855
spec 30828 5 30856
spec 30813 1 30857
spec 30786 318 30858
spec 30766 132 30859
mp 654 30860 1480
mp 30578 30741 30861
+ 30709 29786
+ 30675 29833
= 30863 30864
+ 30553 30708
+ 30866 1
* 5 590
+ 30868 30268
+ 1092 319
+ 30869 30870
= 30867 30871
imp 30872 30604
+ 30554 1
+ 30558 5
= 30874 30875
imp 30876 30632
all 30877
+ 30584 1
= 30879 18
imp 30880 30660
all 30881
all 30882
spec 30368 30709 30369
spec 30883 30675 30884
spec 30878 29833 30885
spec 30873 29786 30886
+ 1095 591
+ 30866 30888
= 30889 1
+ 30674 30708
+ 30467 30891
+ 26081 30892
= 1 30871
= 30871 1
+ 26081 30708
+ 30675 30896
+ 30708 30553
+ 30869 30898
= 30899 1
+ 26081 30891
+ 30467 30901
+ 30708 1
+ 30868 30903
+ 30868 1
+ 30708 30905
= 30904 30906
+ 30557 8
+ 30557 1
+ 5 30909
= 30908 30910
all 30911
spec 34 30467 1480
spec 30912 26081 30913
spec 30907 30891 30914
+ 30674 30896
+ 30467 30916
+ 30268 30898
+ 30868 30918
= 30919 30905
+ 30268 30903
+ 30268 1
+ 30708 30922
= 30921 30923
+ 30374 8
+ 5 30393
= 30925 30926
all 30927
spec 34 30674 1480
spec 30928 26081 30929
spec 30924 30708 30930
refl 30917
law 30932
subst 30920 30916 30901 30931 30933
+ 30869 1
+ 30868 30922
= 30935 30936
+ 30557 5
+ 30938 1
= 30939 30908
all 30940
spec 23 30467 1480
spec 30941 30674 30942
spec 30937 30896 30943
subst 30900 30917 30902 30934 30944
subst 30900 30902 30893 30915 30945
= 30871 30935
= 30870 1
+ 30553 1
+ 1 30553
= 30949 30950
spec 15 30708 1480
spec 30951 26081 30952
+ 30708 354
+ 30553 319
= 30955 30949
spec 30468 1 30469
refl 30954
law 30958
subst 30956 354 26081 30957 30959
+ 1 319
= 30870 30961
spec 30459 5 30460
refl 29833
law 30964
subst 30962 319 30708 30963 30965
subst 30948 30954 30709 30960 30966
subst 30948 30709 30896 30953 30967
refl 30864
law 30969
subst 30947 29833 30896 30968 30970
subst 30895 30897 30893 30946 30971
subst 30894 30864 30893 30972 30970
+ 30896 30675
+ 30898 30869
= 30975 1
+ 30708 30675
+ 26081 30977
+ 30553 30869
+ 30708 30979
= 30980 30903
= 30979 1
+ 30708 30674
+ 30467 30983
+ 30553 30268
+ 30868 30985
= 30986 30905
spec 30951 30674 30952
refl 30984
law 30989
subst 30987 30983 30891 30988 30990
+ 30553 30905
+ 30868 30949
= 30992 30993
+ 30552 8
+ 30552 1
+ 5 30996
= 30995 30997
all 30998
spec 34 30708 1480
spec 30999 30467 31000
spec 30994 30674 31001
subst 30982 30984 30892 30991 31002
refl 30978
law 31004
subst 30981 30977 30892 31003 31005
+ 30898 1
+ 30708 30949
= 31007 31008
+ 30553 5
+ 31010 1
+ 30553 8
= 31011 31012
all 31013
spec 23 26081 1480
spec 31014 30708 31015
spec 31009 30675 31016
subst 30976 30978 30893 31006 31017
+ 30896 29786
+ 30898 30888
= 31020 31007
= 30888 1
+ 30674 30467
+ 1 30268
= 30922 31024
spec 15 30674 1480
spec 31025 30467 31026
+ 30674 321
+ 30268 591
= 31029 30922
spec 30459 1 30460
refl 31028
law 31032
subst 31030 321 30467 31031 31033
+ 1 591
= 30888 31035
spec 30468 5 30469
refl 29786
law 31038
subst 31036 352 30674 31037 31039
subst 31022 31028 31023 31034 31040
subst 31022 31023 30675 31027 31041
refl 31019
law 31043
subst 31021 29786 30675 31042 31044
+ 1 30888
= 30889 31046
refl 30863
law 31048
subst 31047 30709 30896 30953 31049
subst 30890 31019 30974 31045 31050
subst 30890 30974 30893 31018 31051
subst 30890 30893 30864 30973 31052
mp 30865 30887 31053
mp 30567 30862 31054
mp 30160 30551 31055
mp 29730 30143 31056
intro 31057
intro 31058
gen 31059
gen 31060
gen 31061
gen 31062
gen 31063
gen 31064
gen 31065
gen 31066
gen 31067
mp 1172 29713 31068
intro 31069
refl 118
law 31071
= 29672 29664
imp 31073 89
all 31074
imp 31075 89
imp 31076 89
all 31077
imp 31078 89
spec 1129 132 1480
spec 31079 118 31080
subst 29680 118 118 31072 31081
subst 29671 118 18 1480 31082
intro 31083
gen 31084
gen 31085
gen 31086
gen 31087
gen 31088
mp 1144 31070 31089
intro 31090
* 17 0
+ 5 31092
+ 5 70
= 31093 31094
imp 31095 89
all 31096
imp 31097 89
spec 1126 0 1480
* 5 0
+ 1 31100
= 31101 31101
spec 31096 0 1480
refl 31101
law 31104
mp 31102 31103 31105
intro 31106
mp 31098 31099 31107
intro 31108
gen 31109
gen 31110
mp 1130 31091 31111
intro 31112
+ 29763 30343
+ 31114 27966
+ 17 28015
= 31115 31116
imp 31117 89
all 31118
imp 31119 89
imp 31120 89
all 31121
imp 31122 89
* 559 5
* 645 1
+ 31124 31125
+ 153 70
+ 29786 31127
* 25614 17
* 694 5
+ 31129 31130
= 31131 1
* 5 117
+ 31133 30674
+ 30467 31134
+ 27460 31135
+ 151 153
+ 30888 31137
= 1 31138
= 31138 1
+ 27460 31133
+ 30675 31141
+ 31133 30303
+ 30869 31143
= 31144 1
+ 27460 31134
+ 30467 31146
+ 31133 1
+ 30868 31148
+ 31133 30905
= 31149 31150
spec 30912 27460 30913
spec 31151 31134 31152
+ 30674 31141
+ 30467 31154
+ 30268 31143
+ 30868 31156
= 31157 30905
= 31156 1
+ 30674 31133
+ 27460 31160
+ 30268 30303
+ 31133 31162
= 31163 31148
spec 31025 31133 31026
refl 31161
law 31166
subst 31164 31160 31134 31165 31167
+ 30268 31148
+ 31133 30922
= 31169 31170
spec 30928 27460 30929
spec 31171 31133 31172
subst 31159 31161 31146 31168 31173
refl 31155
law 31175
subst 31158 31154 31146 31174 31176
spec 30937 31141 30943
subst 31145 31155 31147 31177 31178
subst 31145 31147 31136 31153 31179
+ 30675 31127
+ 30869 31137
= 31182 30935
= 31137 1
+ 31133 27460
+ 30303 1
+ 1 30303
= 31186 31187
spec 15 31133 1480
spec 31188 27460 31189
+ 31133 70
+ 30303 153
= 31192 31186
= 446 26019
spec 66 17 1480
spec 31194 1 31195
refl 31191
law 31197
subst 31193 70 27460 31196 31198
+ 1 153
= 31137 31200
= 354 26081
spec 66 117 1480
spec 31202 5 31203
refl 31127
law 31205
subst 31201 153 31133 31204 31206
subst 31184 31191 31185 31199 31207
subst 31184 31185 31141 31190 31208
refl 31181
law 31210
subst 31183 31127 31141 31209 31211
+ 1 31137
= 31138 31213
refl 31128
law 31215
subst 31214 29786 30675 31042 31216
subst 31140 31181 31142 31212 31217
subst 31140 31142 31136 31180 31218
subst 31139 31128 31136 31219 31216
+ 27460 30467
+ 31134 31221
+ 30303 30268
+ 31133 30868
+ 31223 31224
= 31225 1
+ 27460 30675
+ 31133 31227
+ 31133 30869
+ 30303 31229
= 31230 1
+ 31133 30675
+ 27460 31232
+ 30303 30869
+ 31133 31234
= 31235 31148
+ 30303 30905
+ 30868 31186
= 31237 31238
+ 30302 8
+ 5 30391
= 31240 31241
all 31242
spec 34 31133 1480
spec 31243 30467 31244
spec 31239 30674 31245
refl 31233
law 31247
subst 31236 31232 31135 31246 31248
+ 30303 31148
+ 31133 31186
= 31250 31251
spec 31243 27460 31244
spec 31252 30675 31253
subst 31231 31233 31136 31249 31254
+ 30674 31221
+ 31133 31256
+ 30268 31224
+ 30303 31258
= 31259 31186
= 31258 1
+ 27460 31023
+ 30268 30868
+ 31133 31263
= 31264 31148
refl 31262
law 31266
subst 31265 31023 30675 31027 31267
spec 31171 30467 31172
subst 31261 31262 31227 31268 31269
refl 31257
law 31271
subst 31260 31256 31227 31270 31272
+ 31223 1
+ 30303 30922
= 31274 31275
+ 30302 5
+ 31277 1
= 31278 31240
all 31279
spec 23 31133 1480
spec 31280 30674 31281
spec 31276 31221 31282
subst 31226 31257 31228 31273 31283
subst 31226 31228 31136 31255 31284
+ 31134 31125
+ 31223 31130
= 31287 31274
= 31130 1
+ 17 318
* 31290 1
+ 117 590
* 31292 5
= 31293 1
+ 70 321
+ 153 591
= 31296 1
+ 27460 321
+ 31133 591
= 31299 31148
refl 31298
law 31301
subst 31300 321 30467 31031 31302
= 31296 31035
refl 31295
law 31305
subst 31304 70 27460 31196 31306
subst 31297 31298 31221 31303 31307
* 31292 1
+ 446 593
= 31309 31310
* 864 1
+ 354 59
= 31312 31313
all 31314
spec 80 17 1480
spec 31315 318 31316
spec 31311 1 31317
subst 31294 31295 31221 31308 31318
= 31130 64
spec 2894 17 2895
refl 31125
law 31322
subst 31320 645 31290 31321 31323
subst 31289 31291 31221 31319 31324
refl 31286
law 31326
subst 31288 31125 31221 31325 31327
+ 1 31130
= 31131 31329
= 31129 1
* 25887 5
+ 132 318
* 31333 17
= 31334 1
+ 153 352
+ 151 1095
= 31337 1
+ 31133 352
+ 30303 1095
= 31340 31186
refl 31339
law 31342
subst 31341 352 30674 31037 31343
+ 1 1095
= 31337 31345
refl 31336
law 31347
subst 31346 153 31133 31204 31348
subst 31338 31339 31134 31344 31349
* 31333 1
+ 354 321
= 31351 31352
* 2187 1
+ 321 59
= 31354 31355
all 31356
spec 80 117 1480
spec 31357 132 31358
spec 31353 5 31359
subst 31335 31336 31134 31350 31360
= 31129 27460
spec 2743 117 2744
refl 31124
law 31364
subst 31362 559 25887 31363 31365
subst 31331 31332 31134 31361 31366
refl 31126
law 31368
subst 31330 31124 31134 31367 31369
subst 31132 31286 31222 31328 31370
subst 31132 31222 31136 31285 31371
subst 31132 31136 31128 31220 31372
+ 17 27966
* 25806 132
* 683 117
+ 31375 31376
+ 31377 28015
= 31374 31378
imp 31379 89
all 31380
imp 31381 89
imp 31382 89
all 31383
imp 31384 89
* 645 5
* 559 1
+ 31386 31387
+ 69 446
+ 29833 31389
* 694 17
* 25614 5
+ 31391 31392
= 31393 1
* 5 17
+ 31395 30708
+ 26081 31396
+ 26019 31397
+ 1077 352
+ 30870 31399
= 1 31400
= 31400 1
+ 26019 31395
+ 30896 31403
* 17 117
+ 30674 31405
+ 30898 31406
= 31407 1
+ 26019 31396
+ 26081 31409
+ 30674 1
+ 30708 31411
+ 30674 30903
= 31412 31413
+ 5 30949
= 31012 31415
all 31416
spec 34 26081 1480
spec 31417 26019 31418
spec 31414 31396 31419
+ 30708 31403
+ 26081 31421
+ 30553 31406
+ 30708 31423
= 31424 30903
= 31423 1
+ 30708 31395
+ 26019 31427
+ 30553 31405
+ 30674 31429
= 31430 31411
spec 30951 31395 30952
refl 31428
law 31433
subst 31431 31427 31396 31432 31434
+ 30553 31411
+ 30674 30949
= 31436 31437
spec 30999 26019 31000
spec 31438 31395 31439
subst 31426 31428 31409 31435 31440
refl 31422
law 31442
subst 31425 31421 31409 31441 31443
spec 31009 31403 31016
subst 31408 31422 31410 31444 31445
subst 31408 31410 31398 31420 31446
+ 30896 31389
+ 30898 31399
= 31449 31007
= 31399 1
+ 31395 26019
+ 31405 1
+ 1 31405
= 31453 31454
spec 15 31395 1480
spec 31455 26019 31456
+ 31395 446
+ 31405 352
= 31459 31453
spec 31202 1 31203
refl 31458
law 31462
subst 31460 446 26019 31461 31463
+ 1 352
= 31399 31465
spec 31194 5 31195
refl 31389
law 31468
subst 31466 69 31395 31467 31469
subst 31451 31458 31452 31464 31470
subst 31451 31452 31403 31457 31471
refl 31448
law 31473
subst 31450 31389 31403 31472 31474
+ 1 31399
= 31400 31476
refl 31390
law 31478
subst 31477 29833 30896 30968 31479
subst 31402 31448 31404 31475 31480
subst 31402 31404 31398 31447 31481
subst 31401 31390 31398 31482 31479
+ 26019 26081
+ 31396 31484
+ 31405 30553
+ 31486 30891
= 31487 1
+ 26019 30896
+ 31395 31489
+ 30674 30898
+ 31405 31491
= 31492 1
+ 31395 30896
+ 26019 31494
+ 31405 30898
+ 30674 31496
= 31497 31411
+ 31405 30903
+ 30708 31453
= 31499 31500
+ 30269 8
+ 30269 1
+ 5 31503
= 31502 31504
all 31505
spec 34 31395 1480
spec 31506 26081 31507
spec 31501 30708 31508
refl 31495
law 31510
subst 31498 31494 31397 31509 31511
+ 31405 31411
+ 30674 31453
= 31513 31514
spec 31506 26019 31507
spec 31515 30896 31516
subst 31493 31495 31398 31512 31517
+ 30708 31484
+ 31395 31519
+ 30553 30891
+ 31405 31521
= 31522 31453
= 31521 1
+ 26019 30709
+ 30674 30866
= 31526 31411
refl 31525
law 31528
subst 31527 30709 30896 30953 31529
spec 31438 26081 31439
subst 31524 31525 31489 31530 31531
refl 31520
law 31533
subst 31523 31519 31489 31532 31534
+ 31486 1
+ 31405 30949
= 31536 31537
+ 30269 5
+ 31539 1
= 31540 31502
all 31541
spec 23 31395 1480
spec 31542 30708 31543
spec 31538 31484 31544
subst 31488 31520 31490 31535 31545
subst 31488 31490 31398 31518 31546
+ 31396 31387
+ 31486 31392
= 31549 31536
= 31392 1
* 25887 1
* 31333 5
= 31553 1
+ 446 354
+ 352 319
= 31556 1
+ 26019 354
+ 30674 319
= 31559 31411
refl 31558
law 31561
subst 31560 354 26081 30957 31562
= 31556 30961
refl 31555
law 31565
subst 31564 446 26019 31461 31566
subst 31557 31558 31484 31563 31567
spec 31353 1 31359
subst 31554 31555 31484 31568 31569
= 31392 64
refl 31387
law 31572
subst 31571 559 25887 31363 31573
subst 31551 31552 31484 31570 31574
refl 31548
law 31576
subst 31550 31387 31484 31575 31577
+ 1 31392
= 31393 31579
= 31391 1
* 31290 5
* 31292 17
= 31583 1
+ 69 319
+ 1077 1092
= 31586 1
+ 31395 319
+ 31405 1092
= 31589 31453
refl 31588
law 31591
subst 31590 319 30708 30963 31592
+ 1 1092
= 31586 31594
refl 31585
law 31596
subst 31595 69 31395 31467 31597
subst 31587 31588 31396 31593 31598
spec 31311 5 31317
subst 31584 31585 31396 31599 31600
= 31391 27460
refl 31386
law 31603
subst 31602 645 31290 31321 31604
subst 31581 31582 31396 31601 31605
refl 31388
law 31607
subst 31580 31386 31396 31606 31608
subst 31394 31548 31485 31578 31609
subst 31394 31485 31398 31547 31610
subst 31394 31398 31390 31483 31611
* 951 17
+ 31613 949
* 948 17
+ 31615 952
= 31614 31616
imp 31617 89
all 31618
imp 31619 89
imp 31620 89
all 31621
imp 31622 89
* 948 117
+ 31624 949
* 951 117
+ 31626 952
= 31625 31627
imp 31628 89
all 31629
imp 31630 89
imp 31631 89
all 31632
imp 31633 89
* 683 132
+ 31635 27966
+ 31375 28015
= 31636 31637
imp 31638 89
all 31639
imp 31640 89
imp 31641 89
all 31642
imp 31643 89
* 25806 117
+ 31645 27966
= 31646 31116
imp 31647 89
all 31648
imp 31649 89
imp 31650 89
all 31651
imp 31652 89
+ 31635 31645
+ 31654 27966
+ 31375 17
+ 31656 28015
= 31655 31657
imp 31658 89
all 31659
imp 31660 89
imp 31661 89
all 31662
imp 31663 89
imp 31653 31664
imp 31644 31665
* 629 318
+ 31667 631
* 635 318
+ 31669 636
= 31668 31670
imp 31671 89
all 31672
imp 31673 89
imp 31674 89
all 31675
imp 31676 89
+ 117 631
+ 17 636
= 31678 31679
imp 31680 89
all 31681
imp 31682 89
imp 31683 89
all 31684
imp 31685 89
+ 31667 117
+ 31687 631
+ 31669 17
+ 31689 636
= 31688 31690
imp 31691 89
all 31692
imp 31693 89
imp 31694 89
all 31695
imp 31696 89
imp 31686 31697
imp 31677 31698
all 31699
* 1003 590
+ 31701 29188
+ 132 29141
= 31702 31703
imp 31704 89
all 31705
imp 31706 89
imp 31707 89
all 31708
imp 31709 89
+ 117 29188
+ 17 29141
= 31711 31712
imp 31713 89
all 31714
imp 31715 89
imp 31716 89
all 31717
imp 31718 89
+ 31701 117
+ 31720 29188
+ 138 29141
= 31721 31722
imp 31723 89
all 31724
imp 31725 89
imp 31726 89
all 31727
imp 31728 89
imp 31719 31729
imp 31710 31730
all 31731
all 31732
+ 318 29792
+ 132 29799
= 31734 31735
imp 31736 89
all 31737
imp 31738 89
imp 31739 89
all 31740
imp 31741 89
+ 117 29792
+ 17 29799
= 31743 31744
imp 31745 89
all 31746
imp 31747 89
imp 31748 89
all 31749
imp 31750 89
+ 611 29792
+ 138 29799
= 31752 31753
imp 31754 89
all 31755
imp 31756 89
imp 31757 89
all 31758
imp 31759 89
imp 31751 31760
imp 31742 31761
all 31762
all 31763
all 31764
spec 626 590 1480
spec 31765 31386 31766
spec 31733 31124 31767
spec 31700 31387 31768
spec 31666 31125 31769
+ 683 27966
+ 25806 28015
= 31771 31772
imp 31773 89
all 31774
imp 31775 89
imp 31776 89
all 31777
imp 31778 89
* 683 17
+ 31780 27966
* 25806 17
+ 31782 28015
= 31781 31783
imp 31784 89
all 31785
imp 31786 89
imp 31787 89
all 31788
imp 31789 89
imp 31779 31790
+ 117 636
= 632 31792
imp 31793 89
all 31794
imp 31795 89
imp 31796 89
all 31797
imp 31798 89
* 629 17
+ 31800 631
+ 1077 636
= 31801 31802
imp 31803 89
all 31804
imp 31805 89
imp 31806 89
all 31807
imp 31808 89
imp 31799 31809
all 31810
+ 132 29188
+ 117 29141
= 31812 31813
imp 31814 89
all 31815
imp 31816 89
imp 31817 89
all 31818
imp 31819 89
+ 151 29188
+ 1077 29141
= 31821 31822
imp 31823 89
all 31824
imp 31825 89
imp 31826 89
all 31827
imp 31828 89
imp 31820 31829
all 31830
all 31831
spec 1089 590 1480
spec 31832 645 31833
spec 31811 559 31834
spec 31791 5 31835
mp 960 31836 1480
mp 31634 31770 31837
+ 951 949
+ 948 952
= 31839 31840
imp 31841 89
all 31842
imp 31843 89
imp 31844 89
all 31845
imp 31846 89
+ 25806 27966
+ 683 28015
= 31848 31849
imp 31850 89
all 31851
imp 31852 89
imp 31853 89
all 31854
imp 31855 89
+ 31782 27966
+ 31780 28015
= 31857 31858
imp 31859 89
all 31860
imp 31861 89
imp 31862 89
all 31863
imp 31864 89
imp 31856 31865
+ 635 631
= 31867 31792
imp 31868 89
all 31869
imp 31870 89
imp 31871 89
all 31872
imp 31873 89
* 635 17
+ 31875 631
= 31876 31802
imp 31877 89
all 31878
imp 31879 89
imp 31880 89
all 31881
imp 31882 89
imp 31874 31883
all 31884
spec 31832 559 31833
spec 31885 645 31886
spec 31866 1 31887
= 31771 31116
imp 31889 89
all 31890
imp 31891 89
imp 31892 89
all 31893
imp 31894 89
= 31374 31849
imp 31896 89
all 31897
imp 31898 89
imp 31899 89
all 31900
imp 31901 89
imp 31895 31902
+ 17 631
= 31904 31792
imp 31905 89
all 31906
imp 31907 89
imp 31908 89
all 31909
imp 31910 89
imp 31686 31911
all 31912
spec 374 590 1480
spec 31913 645 31914
spec 31903 559 31915
mp 960 31916 1480
mp 31847 31888 31917
mp 31623 31838 31918
subst 31385 31388 31390 31612 31919
subst 31123 31126 31128 31373 31920
intro 31921
gen 31922
gen 31923
gen 31924
gen 31925
gen 31926
gen 31927
gen 31928
mp 1120 31113 31929
intro 31930
+ 1102 591
+ 1094 593
= 31932 31933
imp 31934 89
all 31935
imp 31936 89
imp 31937 89
all 31938
imp 31939 89
+ 29715 29661
+ 30342 29663
= 31941 31942
imp 31943 89
all 31944
imp 31945 89
imp 31946 89
all 31947
imp 31948 89
* 590 1077
+ 1102 31950
= 31951 31933
imp 31952 89
all 31953
imp 31954 89
spec 31947 69 1480
* 318 69
+ 151 31957
* 318 70
+ 1077 31959
= 31958 31960
spec 31953 70 1480
= 31951 1
* 320 17
+ 318 1092
* 31965 117
= 31966 1
* 322 17
+ 132 591
* 31969 117
= 31970 1
* 1 30268
+ 31972 31405
* 590 153
+ 1094 31974
= 1 31975
= 31975 1
+ 31405 31972
+ 1 30269
= 31503 31979
spec 15 31405 1480
spec 31980 31972 31981
+ 31405 31959
+ 30269 31974
= 31984 31503
= 31974 1
* 318 27460
* 590 31133
= 31988 1
* 1 1095
* 5 1099
= 31991 59
refl 31990
law 31993
subst 31992 1095 30268 30461 31994
* 30467 17
* 30868 1
* 5 593
= 31997 31998
spec 86 1 1480
spec 85 318 32000
spec 31999 17 32001
* 321 17
* 591 117
= 32004 26019
refl 32003
law 32006
subst 32005 321 30467 31031 32007
= 1 32004
* 591 1
* 590 59
= 32010 32011
* 29661 1
* 634 59
= 32013 32014
all 32015
spec 86 318 1480
spec 32016 1 32017
spec 32012 17 32018
subst 32009 32003 31987 32019 32007
subst 31989 32003 31996 32008 32020
subst 31989 31996 31990 32002 32021
subst 31989 31990 31972 31995 32022
= 31974 593
refl 31959
law 32025
subst 32024 70 27460 31196 32026
subst 31986 31987 31972 32023 32027
refl 31983
law 32029
subst 31985 31959 31972 32028 32030
+ 1 31974
= 31975 32032
spec 31202 17 31203
refl 31960
law 32035
subst 32033 1077 31405 32034 32036
subst 31977 31983 31978 32031 32037
subst 31977 31978 31973 31982 32038
subst 31976 31960 31973 32039 32036
+ 30467 117
* 32041 17
+ 30868 132
* 32043 117
= 32044 1
+ 31996 1077
* 30868 117
+ 32047 1094
= 32048 1
+ 31972 1077
* 5 30374
+ 32051 1094
+ 32051 1
= 32052 32053
refl 32050
law 32055
subst 32054 1077 31405 32034 32056
+ 1 1094
= 32048 32058
= 32047 1
subst 32060 31990 31972 31995 32002
refl 32046
law 32062
subst 32059 31996 31972 32061 32063
subst 32049 32050 31973 32057 32064
* 32043 1
+ 31997 354
= 32066 32067
* 30938 1
* 30557 1
+ 32070 59
= 32069 32071
all 32072
spec 80 30467 1480
spec 32073 117 32074
spec 32068 17 32075
subst 32045 32046 31973 32065 32076
= 31970 26019
= 31969 1
+ 117 30467
spec 4819 30467 4820
= 31969 133
refl 322
law 32083
subst 32082 321 30467 31031 32084
subst 32079 32080 32041 32081 32085
refl 31968
law 32087
subst 32078 322 32041 32086 32088
subst 31971 32042 31973 32077 32089
subst 31971 31973 31960 32040 32090
= 31966 26019
refl 31964
law 32093
subst 32092 320 322 1480 32094
subst 31967 31968 31960 32091 32095
* 5 30268
+ 32097 30303
= 1 31966
+ 30708 132
* 32100 17
+ 30553 318
* 32102 117
= 32103 1
* 30708 17
+ 32105 151
* 30553 117
+ 32107 1102
= 32108 1
+ 32097 151
* 17 30374
+ 32111 1102
+ 32111 1
= 32112 32113
refl 32110
law 32115
subst 32114 151 30303 30533 32116
= 32108 30537
= 32107 1
* 5 1095
* 17 1099
= 32121 70
refl 32120
law 32123
subst 32122 1095 30268 30461 32124
* 30553 1
* 17 593
= 32126 32127
* 153 1
* 117 59
= 32129 32130
all 32131
spec 86 5 1480
spec 32132 318 32133
spec 32128 17 32134
subst 32119 32120 32097 32125 32135
refl 32106
law 32137
subst 32118 32105 32097 32136 32138
subst 32109 32110 32098 32117 32139
* 32102 1
+ 32126 321
= 32141 32142
+ 30552 5
* 32144 1
* 30552 1
+ 32146 59
= 32145 32147
all 32148
spec 80 30708 1480
spec 32149 132 32150
spec 32143 17 32151
subst 32104 32106 32098 32140 32152
= 31965 1
+ 132 30708
spec 2743 30708 2744
= 31965 863
refl 320
law 32158
subst 32157 319 30708 30963 32159
subst 32154 32155 32100 32156 32160
subst 32092 320 32100 32161 32094
subst 31967 32101 32098 32153 32162
subst 32099 31964 32098 32163 32094
+ 30303 32097
+ 1 30302
= 30391 32166
spec 15 30303 1480
spec 32167 32097 32168
+ 30303 31957
+ 30302 31950
= 32171 30391
= 31950 1
* 318 31395
* 590 31405
= 32175 1
* 319 17
* 1092 117
= 32178 26019
refl 32177
law 32180
subst 32179 319 30708 30963 32181
= 1 32178
* 1092 1
* 590 70
= 32184 32185
spec 32016 5 32017
spec 32186 17 32187
subst 32183 32177 32174 32188 32181
subst 32176 32177 32105 32182 32189
subst 32176 32105 32120 32135 32190
subst 32176 32120 32097 32125 32191
= 31950 593
refl 31957
law 32194
subst 32193 69 31395 31467 32195
subst 32173 32174 32097 32192 32196
refl 32170
law 32198
subst 32172 31957 32097 32197 32199
+ 1 31950
= 31951 32201
refl 31958
law 32203
subst 32202 151 30303 30533 32204
subst 31963 32170 32165 32200 32205
subst 31963 32165 32098 32169 32206
subst 31963 32098 31964 32164 32207
subst 31963 31964 31960 32096 32208
mp 31961 31962 32209
intro 32210
mp 31955 31956 32211
intro 32212
mp 31949 1480 32213
intro 32214
gen 32215
mp 325 1480 32216
intro 32217
dne 32218
mp 31940 1480 32219
intro 32220
gen 32221
mp 328 1480 32222
intro 32223
dne 32224
intro 32225
gen 32226
gen 32227
gen 32228
gen 32229
mp 1090 31931 32230
intro 32231
+ 749 628
+ 32233 29921
+ 735 630
+ 32235 29923
= 32234 32236
imp 32237 89
all 32238
imp 32239 89
imp 32240 89
all 32241
imp 32242 89
+ 800 29921
+ 629 29923
= 32244 32245
imp 32246 89
all 32247
imp 32248 89
imp 32249 89
all 32250
imp 32251 89
+ 749 17
+ 32253 29921
+ 3659 29923
= 32254 32255
imp 32256 89
all 32257
imp 32258 89
imp 32259 89
all 32260
imp 32261 89
imp 32252 32262
imp 32243 32263
+ 747 29957
+ 751 29959
= 32265 32266
imp 32267 89
all 32268
imp 32269 89
imp 32270 89
all 32271
imp 32272 89
+ 1047 29957
+ 1049 29959
= 32274 32275
imp 32276 89
all 32277
imp 32278 89
imp 32279 89
all 32280
imp 32281 89
+ 746 17
+ 32283 29957
+ 749 117
+ 32285 29959
= 32284 32286
imp 32287 89
all 32288
imp 32289 89
imp 32290 89
all 32291
imp 32292 89
imp 32282 32293
imp 32273 32294
all 32295
+ 734 132
* 728 5
+ 32297 32298
* 728 1
+ 28671 32300
= 32299 32301
imp 32302 89
all 32303
imp 32304 89
imp 32305 89
all 32306
imp 32307 89
+ 28379 32298
+ 559 32300
= 32309 32310
imp 32311 89
all 32312
imp 32313 89
imp 32314 89
all 32315
imp 32316 89
+ 734 17
+ 32318 32298
+ 746 117
+ 32320 32300
= 32319 32321
imp 32322 89
all 32323
imp 32324 89
imp 32325 89
all 32326
imp 32327 89
imp 32317 32328
imp 32308 32329
all 32330
all 32331
+ 728 132
+ 32333 732
+ 734 318
+ 32335 737
= 32334 32336
imp 32337 89
all 32338
imp 32339 89
imp 32340 89
all 32341
imp 32342 89
+ 645 732
+ 559 737
= 32344 32345
imp 32346 89
all 32347
imp 32348 89
imp 32349 89
all 32350
imp 32351 89
+ 728 17
+ 32353 732
+ 734 117
+ 32355 737
= 32354 32356
imp 32357 89
all 32358
imp 32359 89
imp 32360 89
all 32361
imp 32362 89
imp 32352 32363
imp 32343 32364
all 32365
all 32366
all 32367
+ 731 132
+ 32369 27919
+ 951 27926
= 32370 32371
imp 32372 89
all 32373
imp 32374 89
imp 32375 89
all 32376
imp 32377 89
+ 645 27919
+ 559 27926
= 32379 32380
imp 32381 89
all 32382
imp 32383 89
imp 32384 89
all 32385
imp 32386 89
+ 731 17
+ 32388 27919
+ 694 27926
= 32389 32390
imp 32391 89
all 32392
imp 32393 89
imp 32394 89
all 32395
imp 32396 89
imp 32387 32397
imp 32378 32398
all 32399
all 32400
all 32401
all 32402
+ 948 27971
+ 951 27977
= 32404 32405
imp 32406 89
all 32407
imp 32408 89
imp 32409 89
all 32410
imp 32411 89
+ 645 27971
+ 559 27977
= 32413 32414
imp 32415 89
all 32416
imp 32417 89
imp 32418 89
all 32419
imp 32420 89
+ 692 27971
+ 694 27977
= 32422 32423
imp 32424 89
all 32425
imp 32426 89
imp 32427 89
all 32428
imp 32429 89
imp 32421 32430
imp 32412 32431
all 32432
all 32433
all 32434
all 32435
all 32436
spec 986 729 1480
spec 32437 750 32438
spec 32403 630 32439
spec 32368 634 32440
spec 32332 590 32441
spec 32296 117 32442
spec 32264 17 32443
mp 1000 32444 1480
mp 1023 32445 1480
mp 1046 1480 32446
+ 4934 29921
+ 30026 29923
= 32448 32449
imp 32450 89
all 32451
imp 32452 89
imp 32453 89
all 32454
imp 32455 89
+ 3516 29921
+ 948 29923
= 32457 32458
imp 32459 89
all 32460
imp 32461 89
imp 32462 89
all 32463
imp 32464 89
+ 28379 29921
+ 3573 29923
= 32466 32467
imp 32468 89
all 32469
imp 32470 89
imp 32471 89
all 32472
imp 32473 89
imp 32465 32474
imp 32456 32475
+ 988 29957
+ 991 29959
= 32477 32478
imp 32479 89
all 32480
imp 32481 89
imp 32482 89
all 32483
imp 32484 89
+ 4219 29957
+ 4552 29959
= 32486 32487
imp 32488 89
all 32489
imp 32490 89
imp 32491 89
all 32492
imp 32493 89
+ 735 17
+ 32495 29957
+ 729 117
+ 32497 29959
= 32496 32498
imp 32499 89
all 32500
imp 32501 89
imp 32502 89
all 32503
imp 32504 89
imp 32494 32505
imp 32485 32506
all 32507
+ 30093 32298
+ 32235 32300
= 32509 32510
imp 32511 89
all 32512
imp 32513 89
imp 32514 89
all 32515
imp 32516 89
+ 800 32298
= 32518 32310
imp 32519 89
all 32520
imp 32521 89
imp 32522 89
all 32523
imp 32524 89
+ 32253 32298
+ 735 117
+ 32527 32300
= 32526 32528
imp 32529 89
all 32530
imp 32531 89
imp 32532 89
all 32533
imp 32534 89
imp 32525 32535
imp 32517 32536
all 32537
all 32538
+ 746 132
+ 32540 732
+ 749 318
+ 32542 737
= 32541 32543
imp 32544 89
all 32545
imp 32546 89
imp 32547 89
all 32548
imp 32549 89
+ 32283 732
+ 32285 737
= 32551 32552
imp 32553 89
all 32554
imp 32555 89
imp 32556 89
all 32557
imp 32558 89
imp 32352 32559
imp 32550 32560
all 32561
all 32562
all 32563
+ 32297 27919
= 32565 32371
imp 32566 89
all 32567
imp 32568 89
imp 32569 89
all 32570
imp 32571 89
+ 32318 27919
= 32573 32390
imp 32574 89
all 32575
imp 32576 89
imp 32577 89
all 32578
imp 32579 89
imp 32387 32580
imp 32572 32581
all 32582
all 32583
all 32584
all 32585
spec 32437 628 32438
spec 32586 633 32587
spec 32564 318 32588
spec 32539 132 32589
spec 32508 5 32590
spec 32476 1 32591
mp 1011 32592 1480
mp 1032 32593 1480
mp 1057 32447 32594
intro 32595
intro 32596
mp 1032 1480 1480
intro 32598
intro 32599
mp 1034 1480 32600
intro 32601
dne 32602
mp 1032 32597 32603
intro 32604
mp 1023 1480 1480
intro 32606
intro 32607
mp 1034 1480 32608
intro 32609
dne 32610
mp 1023 32605 32611
intro 32612
mp 1035 32613 1480
intro 32614
mp 1011 1480 1480
intro 32616
intro 32617
mp 1013 1480 32618
intro 32619
dne 32620
mp 1011 32615 32621
intro 32622
mp 1000 1480 1480
intro 32624
intro 32625
mp 1013 1480 32626
intro 32627
dne 32628
mp 1000 32623 32629
intro 32630
mp 1014 32631 1480
intro 32632
intro 32633
gen 32634
gen 32635
gen 32636
gen 32637
gen 32638
gen 32639
gen 32640
gen 32641
gen 32642
gen 32643
gen 32644
gen 32645
gen 32646
mp 1075 32232 32647
intro 32648
+ 132 692
+ 32650 949
+ 132 694
+ 32652 952
= 32651 32653
imp 32654 89
all 32655
imp 32656 89
imp 32657 89
all 32658
imp 32659 89
+ 17 4552
+ 32661 27966
+ 17 948
+ 32663 28015
= 32662 32664
imp 32665 89
all 32666
imp 32667 89
imp 32668 89
all 32669
imp 32670 89
+ 4552 27966
+ 948 28015
= 32672 32673
imp 32674 89
all 32675
imp 32676 89
imp 32677 89
all 32678
imp 32679 89
imp 32671 32680
+ 17 681
+ 32682 631
+ 483 636
= 32683 32684
imp 32685 89
all 32686
imp 32687 89
imp 32688 89
all 32689
imp 32690 89
+ 681 631
= 32692 31792
imp 32693 89
all 32694
imp 32695 89
imp 32696 89
all 32697
imp 32698 89
imp 32691 32699
all 32700
+ 481 29188
+ 483 29141
= 32702 32703
imp 32704 89
all 32705
imp 32706 89
imp 32707 89
all 32708
imp 32709 89
imp 32710 31820
all 32711
all 32712
spec 495 590 1480
spec 32713 863 32714
spec 32701 864 32715
spec 32681 17 32716
+ 318 4552
+ 32718 27966
= 32719 31116
imp 32720 89
all 32721
imp 32722 89
imp 32723 89
all 32724
imp 32725 89
+ 138 5
+ 17 864
= 4617 1
+ 5 481
+ 117 645
= 1 32731
= 32731 1
+ 17 26713
spec 27001 132 27002
= 32731 118
spec 2743 5 2744
refl 32728
law 32738
subst 32736 864 26713 32737 32739
subst 32733 32734 32730 32735 32740
subst 32732 32728 32730 32741 32739
+ 481 5
+ 117 318
+ 32744 17
= 32745 1
+ 32744 1
+ 117 863
= 32747 32748
spec 2668 132 2669
spec 32749 5 32750
subst 32746 32728 32734 32740 32751
subst 32746 32734 32730 32735 32752
= 4617 42
spec 2743 17 2744
refl 32727
law 32756
subst 32754 138 481 32755 32757
subst 32729 32743 32730 32753 32758
subst 32729 32730 32728 32742 32759
+ 2716 132
+ 32761 28015
= 31374 32762
imp 32763 89
all 32764
imp 32765 89
imp 32766 89
all 32767
imp 32768 89
+ 645 1
+ 17 863
+ 694 5
= 32772 1
+ 1 31290
+ 117 2651
= 1 32775
= 32775 1
+ 17 2742
spec 2705 318 2706
= 32775 118
spec 2894 1 2895
refl 32771
law 32782
subst 32780 863 2742 32781 32783
subst 32777 32778 32774 32779 32784
subst 32776 32771 32774 32785 32783
+ 31290 1
+ 31292 5
= 32788 1
+ 31292 1
+ 117 2507
= 32790 32791
spec 2668 318 2669
spec 32792 1 32793
subst 32789 32771 32778 32784 32794
subst 32789 32778 32774 32779 32795
= 32772 13
refl 32770
law 32798
subst 32797 645 31290 31321 32799
subst 32773 32787 32774 32796 32800
subst 32773 32774 32771 32786 32801
+ 951 17
+ 32803 949
+ 4629 952
= 32804 32805
imp 32806 89
all 32807
imp 32808 89
imp 32809 89
all 32810
imp 32811 89
+ 948 17
+ 32813 949
+ 32803 952
= 32814 32815
imp 32816 89
all 32817
imp 32818 89
imp 32819 89
all 32820
imp 32821 89
+ 683 117
+ 32823 27966
+ 25806 117
+ 32825 28015
= 32824 32826
imp 32827 89
all 32828
imp 32829 89
imp 32830 89
all 32831
imp 32832 89
+ 32825 27966
= 32834 31116
imp 32835 89
all 32836
imp 32837 89
imp 32838 89
all 32839
imp 32840 89
= 32824 31116
imp 32842 89
all 32843
imp 32844 89
imp 32845 89
all 32846
imp 32847 89
imp 32841 32848
imp 32833 32849
+ 629 132
+ 32851 631
= 32852 31792
imp 32853 89
all 32854
imp 32855 89
imp 32856 89
all 32857
imp 32858 89
= 32852 31679
imp 32860 89
all 32861
imp 32862 89
imp 32863 89
all 32864
imp 32865 89
imp 31686 32866
imp 32859 32867
all 32868
+ 559 1
= 31812 31712
imp 32871 89
all 32872
imp 32873 89
imp 32874 89
all 32875
imp 32876 89
imp 31719 32877
imp 31820 32878
all 32879
all 32880
spec 350 590 1480
spec 32881 32770 32882
spec 32869 32870 32883
spec 32850 32727 32884
+ 683 17
+ 32886 27966
+ 25806 17
+ 32888 28015
= 32887 32889
imp 32890 89
all 32891
imp 32892 89
imp 32893 89
all 32894
imp 32895 89
imp 31779 32896
+ 629 17
+ 32898 631
+ 377 636
= 32899 32900
imp 32901 89
all 32902
imp 32903 89
imp 32904 89
all 32905
imp 32906 89
imp 31799 32907
all 32908
+ 138 29188
+ 377 29141
= 32910 32911
imp 32912 89
all 32913
imp 32914 89
imp 32915 89
all 32916
imp 32917 89
imp 31820 32918
all 32919
all 32920
spec 389 590 1480
spec 32921 645 32922
spec 32909 559 32923
spec 32897 1 32924
mp 960 32925 1480
mp 32822 32885 32926
+ 132 18
+ 318 377
= 32929 1
= 1 4617
subst 32931 32727 32730 32759 32757
+ 132 26122
+ 318 483
= 32934 1
+ 5 138
+ 17 611
= 32937 25
refl 32936
law 32939
subst 32938 138 481 32755 32940
+ 318 25
= 32942 32771
spec 2510 5 2511
spec 32943 17 32944
subst 32935 32936 32730 32941 32945
= 32929 863
refl 32928
law 32948
subst 32947 18 26122 26126 32949
subst 32930 32933 32730 32946 32950
subst 32930 32730 32727 32932 32951
+ 634 25614
+ 32953 28015
= 31374 32954
imp 32955 89
all 32956
imp 32957 89
imp 32958 89
all 32959
imp 32960 89
+ 318 864
= 32962 1
+ 1 25887
+ 25614 5
= 1 32965
= 32965 1
+ 25887 1
+ 31333 5
= 32969 1
+ 117 2695
spec 2397 132 26692
+ 132 2187
= 32973 133
refl 25864
law 32975
subst 32974 133 2695 2745 32976
+ 31333 1
+ 132 863
= 32978 32979
spec 2885 132 2886
spec 32980 1 32981
subst 32970 25864 32971 32977 32982
subst 32970 32971 32964 32972 32983
= 32965 13
refl 32870
law 32986
subst 32985 559 25887 31363 32987
subst 32967 32968 32964 32984 32988
subst 32966 32870 32964 32989 32987
+ 132 4747
+ 318 26713
= 32992 1
+ 1 559
+ 5 25614
= 32995 8
refl 32994
law 32997
subst 32996 559 25887 31363 32998
spec 2847 117 27745
subst 32993 32994 32964 32999 33000
= 32962 863
refl 25863
law 33003
subst 33002 118 4747 26111 33004
subst 32963 32991 32964 33001 33005
subst 32963 32964 32870 32990 33006
+ 694 27966
+ 25614 28015
= 33008 33009
imp 33010 89
all 33011
imp 33012 89
imp 33013 89
all 33014
imp 33015 89
+ 17 694
+ 33017 27966
+ 17 25614
+ 33019 28015
= 33018 33020
imp 33021 89
all 33022
imp 33023 89
imp 33024 89
all 33025
imp 33026 89
imp 33016 33027
+ 948 631
= 33029 31792
imp 33030 89
all 33031
imp 33032 89
imp 33033 89
all 33034
imp 33035 89
+ 32663 631
= 33037 32684
imp 33038 89
all 33039
imp 33040 89
imp 33041 89
all 33042
imp 33043 89
imp 33036 33044
all 33045
imp 31820 32710
all 33047
all 33048
spec 500 590 1480
spec 33049 118 33050
spec 33046 18 33051
spec 33028 132 33052
mp 969 33053 1480
subst 32961 25863 32870 33007 33054
subst 32841 32928 32727 32952 33055
mp 32812 32927 33056
subst 32769 32770 32771 32802 33057
subst 32726 32727 32728 32760 33058
mp 32660 32717 33059
intro 33060
intro 33061
gen 33062
gen 33063
gen 33064
gen 33065
gen 33066
gen 33067
gen 33068
mp 987 32649 33069
intro 33070
= 1173 613
imp 33072 89
all 33073
imp 33074 89
imp 33075 89
all 33076
imp 33077 89
+ 590 29661
+ 25614 29663
= 33079 33080
imp 33081 89
all 33082
imp 33083 89
imp 33084 89
all 33085
imp 33086 89
+ 25614 29661
= 33088 29664
imp 33089 89
all 33090
imp 33091 89
imp 33092 89
all 33093
imp 33094 89
= 33079 29664
imp 33096 89
all 33097
imp 33098 89
imp 33099 89
all 33100
imp 33101 89
imp 33095 33102
imp 33087 33103
+ 634 949
= 33105 29692
imp 33106 89
all 33107
imp 33108 89
imp 33109 89
all 33110
imp 33111 89
= 33105 29683
imp 33113 89
all 33114
imp 33115 89
imp 33116 89
all 33117
imp 33118 89
imp 29690 33119
imp 33112 33120
all 33121
+ 132 27966
+ 117 28015
= 33123 33124
imp 33125 89
all 33126
imp 33127 89
imp 33128 89
all 33129
imp 33130 89
+ 117 27966
= 33132 31116
imp 33133 89
all 33134
imp 33135 89
imp 33136 89
all 33137
imp 33138 89
= 33123 31116
imp 33140 89
all 33141
imp 33142 89
imp 33143 89
all 33144
imp 33145 89
imp 33139 33146
imp 33131 33147
all 33148
all 33149
spec 350 132 1480
spec 33150 117 33151
spec 33122 18 33152
spec 33104 25 33153
mp 933 33154 1480
+ 132 29661
+ 117 29663
= 33156 33157
imp 33158 89
all 33159
imp 33160 89
imp 33161 89
all 33162
imp 33163 89
+ 481 29661
+ 483 29663
= 33165 33166
imp 33167 89
all 33168
imp 33169 89
imp 33170 89
all 33171
imp 33172 89
imp 33164 33173
+ 318 949
= 33175 29692
imp 33176 89
all 33177
imp 33178 89
imp 33179 89
all 33180
imp 33181 89
+ 31290 949
+ 483 952
= 33183 33184
imp 33185 89
all 33186
imp 33187 89
imp 33188 89
all 33189
imp 33190 89
imp 33182 33191
all 33192
+ 481 27966
+ 483 28015
= 33194 33195
imp 33196 89
all 33197
imp 33198 89
imp 33199 89
all 33200
imp 33201 89
imp 33131 33202
all 33203
all 33204
spec 500 132 1480
spec 33205 5 33206
spec 33193 1 33207
spec 33174 17 33208
mp 610 33209 1480
mp 33078 33155 33210
intro 33211
intro 33212
gen 33213
gen 33214
gen 33215
gen 33216
gen 33217
mp 947 33071 33218
intro 33219
+ 900 318
= 33221 4505
imp 33222 89
imp 4504 33223
imp 33224 89
imp 33225 89
all 33226
imp 33227 89
imp 33228 89
all 33229
imp 33230 89
imp 33231 89
all 33232
imp 33233 89
imp 33234 89
all 33235
imp 33236 89
+ 900 590
+ 903 634
= 33238 33239
imp 33240 89
imp 4535 33241
imp 33242 89
imp 33243 89
all 33244
imp 33245 89
imp 33246 89
all 33247
imp 33248 89
imp 33249 89
all 33250
imp 33251 89
imp 33252 89
all 33253
imp 33254 89
* 0 660
+ 33256 885
+ 33257 888
+ 33258 634
* 51 660
+ 33260 892
+ 33261 895
+ 33262 633
= 33259 33263
+ 888 33261
+ 33265 888
+ 33266 318
+ 895 33257
+ 33268 895
+ 33269 590
= 33267 33270
imp 33271 89
imp 33264 33272
imp 33273 89
imp 33274 89
all 33275
imp 33276 89
imp 33277 89
all 33278
imp 33279 89
imp 33280 89
all 33281
imp 33282 89
spec 33253 133 1480
* 0 656
+ 33285 33260
+ 33286 888
+ 33287 590
* 51 656
+ 33289 33256
+ 33290 895
+ 33291 634
= 33288 33292
+ 888 33290
+ 33294 888
+ 33295 132
+ 895 33286
+ 33297 895
+ 33298 318
= 33296 33299
imp 33300 89
imp 33293 33301
imp 33302 89
imp 33303 89
all 33304
imp 33305 89
imp 33306 89
all 33307
imp 33308 89
spec 33281 2187 1480
* 0 2187
+ 33311 33289
+ 892 55
+ 33312 33313
+ 33314 318
* 51 2187
+ 33316 33285
+ 885 48
+ 33317 33318
+ 33319 590
= 33315 33320
+ 33313 33317
+ 33322 33313
+ 33323 117
+ 33318 33312
+ 33325 33318
+ 33326 132
= 33324 33327
imp 33328 89
imp 33321 33329
imp 33330 89
imp 33331 89
all 33332
imp 33333 89
spec 33307 5 1480
* 0 133
+ 33336 33316
+ 33337 888
+ 33338 132
* 51 133
+ 33340 33311
+ 33341 895
+ 33342 318
= 33339 33343
+ 888 33341
+ 33345 888
+ 33346 17
+ 895 33337
+ 33348 895
+ 33349 117
= 33347 33350
imp 33351 89
imp 33344 33352
imp 33353 89
spec 33332 1 1480
+ 892 894
+ 33312 33356
+ 33357 318
= 33358 1
+ 5 31333
+ 1 33360
+ 885 887
+ 33317 33362
+ 33363 590
= 1 33364
= 33364 1
+ 1 26713
+ 33367 318
+ 5 31290
+ 33369 590
= 33370 1
+ 26713 318
+ 1 33372
+ 31290 590
+ 5 33374
= 33375 8
= 32787 32771
spec 26814 132 26815
spec 33377 318 33378
refl 33373
law 33380
subst 33376 33372 33360 33379 33381
+ 33369 1
+ 5 32787
= 33383 33384
spec 22 26713 2680
spec 33385 318 33386
subst 33371 33373 33361 33382 33387
= 33364 2893
= 33363 1
+ 2695 5
+ 2698 17
= 33392 1
+ 1 864
+ 5 645
= 33395 8
refl 33394
law 33397
subst 33396 864 26713 32737 33398
+ 2698 1
= 33400 2846
spec 22 132 2680
spec 33401 5 33402
subst 33393 33394 33367 33399 33403
+ 2695 895
+ 2698 33362
= 33406 33400
= 33362 1
+ 5 0
add0 5
law 33410
+ 5 48
+ 17 887
= 33413 25
refl 33412
law 33415
subst 33414 48 0 27471 33416
+ 1 887
= 33362 33418
refl 895
law 33420
subst 33419 894 5 27056 33421
subst 33408 33412 33409 33417 33422
subst 33408 33409 5 33411 33423
refl 33405
law 33425
subst 33407 895 5 33424 33426
+ 1 33362
= 33363 33428
= 33317 1
+ 2695 0
add0 2695
law 33432
+ 2695 33311
+ 2698 33285
= 33435 33400
= 33285 1
* 0 2698
spec 49 2698 1480
= 33285 48
refl 33311
law 33441
subst 33440 2187 2698 2896 33442
subst 33437 33438 0 33439 33443
refl 33434
law 33445
subst 33436 33311 0 33444 33446
+ 1 33285
= 33317 33448
= 33316 1
* 51 2695
* 51 2698
= 33452 1
+ 55 1401
+ 894 1394
= 33455 1
+ 5 1394
= 33457 8
spec 56 132 1480
refl 26062
law 33460
subst 33458 1401 132 33459 33461
+ 1 1394
= 33455 33463
refl 33454
law 33465
subst 33464 55 1 26872 33466
subst 33456 26062 2695 33462 33467
spec 1806 132 27593
subst 33453 33454 2695 33468 33469
= 33316 55
refl 33340
law 33472
subst 33471 133 2695 2745 33473
subst 33450 33451 2695 33470 33474
refl 33341
law 33476
subst 33449 33340 2695 33475 33477
subst 33430 33434 33431 33447 33478
subst 33430 33431 2695 33433 33479
refl 33342
law 33481
subst 33429 33341 2695 33480 33482
subst 33390 33405 33391 33427 33483
subst 33390 33391 33367 33404 33484
refl 33343
law 33486
subst 33389 33342 33367 33485 33487
subst 33366 33368 33361 33388 33488
subst 33365 33343 33361 33489 33487
+ 1 2698
+ 33491 132
+ 5 2694
+ 33493 318
= 33494 1
+ 2698 132
+ 1 33496
+ 2694 318
+ 5 33498
= 33499 8
= 33498 1
+ 17 951
= 33502 25
spec 2894 132 2895
refl 32995
law 33505
subst 33503 25614 31333 33504 33506
+ 2694 1
= 33508 27710
spec 26814 318 26815
spec 33509 132 33510
subst 33501 32995 33360 33507 33511
refl 33497
law 33513
subst 33500 33496 33360 33512 33514
+ 33493 1
+ 5 33508
= 33516 33517
spec 22 2698 2680
spec 33518 132 33519
subst 33495 33497 33361 33515 33520
= 33358 2742
= 33357 1
+ 2694 5
= 33524 1
+ 5 2742
spec 32 318 26469
+ 17 2651
= 33528 25
refl 2846
law 33530
subst 33529 863 2742 32781 33531
spec 33509 1 33510
subst 33525 2846 33526 33532 33533
subst 33525 33526 33491 33527 33534
+ 2698 888
+ 2694 33356
= 33537 33508
= 33356 1
spec 3 1 1480
+ 0 55
+ 0 894
= 33542 2
refl 33541
law 33544
subst 33543 55 1 26872 33545
= 33356 26876
refl 888
law 33548
subst 33547 887 0 26851 33549
subst 33539 33541 2 33546 33550
subst 33539 2 1 33540 33551
refl 33536
law 33553
subst 33538 888 1 33552 33554
+ 1 33356
= 33357 33556
= 33312 1
+ 0 2698
spec 3 2698 1480
+ 0 33316
+ 0 33289
= 33562 2
= 33289 1
* 51 2694
= 33565 1
+ 885 1408
= 33567 1
+ 17 1408
= 33569 25
spec 56 318 1480
refl 33457
law 33572
subst 33570 1394 318 33571 33573
+ 1 1408
= 33567 33575
refl 33455
law 33577
subst 33576 894 5 27056 33578
subst 33568 33457 2698 33574 33579
spec 27063 318 27064
subst 33566 33455 2698 33580 33581
= 33289 55
refl 33316
law 33584
subst 33583 2187 2698 2896 33585
subst 33564 33452 2698 33582 33586
refl 33561
law 33588
subst 33563 33316 2698 33587 33589
+ 1 33289
= 33312 33591
= 33311 1
* 0 2695
spec 49 2695 1480
= 33311 48
refl 33336
law 33597
subst 33596 133 2695 2745 33598
subst 33593 33594 0 33595 33599
refl 33337
law 33601
subst 33592 33336 0 33600 33602
subst 33558 33561 33559 33590 33603
subst 33558 33559 2698 33560 33604
refl 33338
law 33606
subst 33557 33337 2698 33605 33607
subst 33523 33536 33400 33555 33608
subst 33523 33400 33491 33535 33609
refl 33339
law 33611
subst 33522 33338 33491 33610 33612
subst 33359 33492 33361 33521 33613
subst 33359 33361 33343 33490 33614
mp 33344 1480 33615
+ 132 1318
+ 33617 17
+ 318 1315
+ 33619 117
= 33618 33620
+ 33346 33619
+ 33349 33617
= 33622 33623
+ 33356 33317
+ 33625 33356
+ 1323 887
+ 590 33627
+ 33626 33628
+ 33362 33312
+ 33630 33362
+ 892 286
+ 318 33632
+ 33631 33633
= 33629 33634
+ 33633 1
+ 33628 132
= 33636 33637
+ 33626 1
+ 33631 132
= 33639 33640
imp 33638 33641
imp 33635 33642
+ 886 33290
+ 33644 886
+ 634 1329
+ 33645 33646
+ 893 33286
+ 33648 893
+ 590 1324
+ 33649 33650
= 33647 33651
+ 33650 1
+ 33646 5
= 33653 33654
+ 33645 1
+ 33649 5
= 33656 33657
imp 33655 33658
imp 33652 33659
all 33660
* 0 659
+ 33260 33662
+ 5116 33663
+ 33664 5116
+ 33665 17
* 51 659
+ 33256 33667
+ 5111 33668
+ 33669 5111
+ 1395 1328
+ 634 33671
+ 33670 33672
= 33666 33673
+ 33672 1
= 33675 18
+ 33665 1
+ 33670 5
= 33677 33678
imp 33676 33679
imp 33674 33680
all 33681
all 33682
* 0 655
+ 33667 33684
+ 1402 33685
+ 33686 1402
+ 33687 17
* 51 655
+ 33662 33689
+ 1396 33690
+ 33691 1396
+ 33692 117
= 33688 33693
+ 33687 1
+ 33692 5
= 33695 33696
imp 862 33697
imp 33694 33698
all 33699
all 33700
all 33701
* 0 1367
+ 33689 33703
+ 5110 33704
+ 33705 5110
+ 33706 17
= 33707 559
+ 33706 1
= 33709 864
imp 862 33710
imp 33708 33711
all 33712
all 33713
all 33714
all 33715
spec 872 33346 1480
spec 33716 33349 33717
spec 33702 33617 33718
spec 33683 33619 33719
spec 33661 117 33720
spec 33643 17 33721
= 33629 1
+ 5 33360
+ 5 33724
+ 1 33725
+ 1 33726
+ 1 33727
= 1 33634
= 33634 1
+ 27670 27732
+ 26264 27670
= 33732 1
+ 1 33724
+ 1 33734
+ 1 33735
+ 5 33736
+ 318 590
+ 17 33738
+ 17 33739
+ 5 33740
+ 5 33741
+ 5 33742
+ 17 33743
= 33744 1
+ 5 33735
+ 1 33746
+ 17 33742
+ 5 33748
= 33749 8
= 33748 1
+ 5 33734
+ 1 33752
+ 17 33741
+ 5 33754
= 33755 8
spec 32 33724 26469
refl 33753
law 33758
subst 33756 33752 33726 33757 33759
spec 32 33734 26469
subst 33751 33753 33727 33760 33761
refl 33747
law 33763
subst 33750 33746 33727 33762 33764
spec 32 33735 26469
subst 33745 33747 33728 33765 33766
+ 27669 27732
+ 5 33768
+ 26263 27670
+ 17 33770
= 33771 25
= 33770 1
+ 1 33361
+ 1 33774
+ 5 33775
+ 5 33739
+ 5 33777
+ 5 33778
+ 17 33779
= 33780 1
+ 5 33774
+ 1 33782
+ 17 33778
+ 5 33784
= 33785 8
= 33784 1
+ 5 33361
+ 1 33788
+ 17 33777
+ 5 33790
= 33791 8
spec 32 33360 26469
refl 33789
law 33794
subst 33792 33788 33734 33793 33795
spec 32 33361 26469
subst 33787 33789 33735 33796 33797
refl 33783
law 33799
subst 33786 33782 33735 33798 33800
spec 32 33774 26469
subst 33781 33783 33736 33801 33802
+ 2698 27732
+ 5 33804
+ 2694 27670
+ 17 33806
= 33807 25
= 33806 1
+ 1 31333
+ 1 33810
+ 1 33811
+ 5 33812
+ 5 33738
+ 5 33814
+ 5 33815
+ 17 33816
= 33817 1
+ 5 33811
+ 1 33819
+ 17 33815
+ 5 33821
= 33822 8
= 33821 1
+ 5 33810
+ 1 33825
+ 17 33814
+ 5 33827
= 33828 8
spec 32 31333 26469
refl 33826
law 33831
subst 33829 33825 33361 33830 33832
spec 32 33810 26469
subst 33824 33826 33774 33833 33834
refl 33820
law 33836
subst 33823 33819 33774 33835 33837
spec 32 33811 26469
subst 33818 33820 33775 33838 33839
+ 318 27732
+ 5 33841
+ 590 27670
+ 17 33843
= 33844 25
= 33843 1
+ 318 27731
+ 1 33847
+ 590 27669
+ 5 33849
= 33850 8
= 33849 1
+ 318 2695
+ 1 33853
+ 590 2698
+ 5 33855
= 33856 8
= 33855 1
+ 1 25614
+ 5 951
= 33860 8
refl 33859
law 33862
subst 33861 25614 31333 33504 33863
spec 27712 1 27713
spec 2509 132 33865
subst 33858 33859 33810 33864 33866
refl 33854
law 33868
subst 33857 33853 33810 33867 33869
spec 2509 2695 33865
subst 33852 33854 33811 33870 33871
refl 33848
law 33873
subst 33851 33847 33811 33872 33874
spec 2509 27731 33865
subst 33846 33848 33812 33875 33876
refl 33842
law 33878
subst 33845 33841 33812 33877 33879
spec 33509 27732 33510
subst 33809 33842 33813 33880 33881
subst 33809 33813 33775 33840 33882
refl 33805
law 33884
subst 33808 33804 33775 33883 33885
+ 26263 1
+ 17 33508
= 33887 33888
spec 26814 2698 26815
spec 33889 27732 33890
subst 33773 33805 33776 33886 33891
subst 33773 33776 33736 33803 33892
refl 33769
law 33894
subst 33772 33768 33736 33893 33895
+ 26264 1
+ 17 33887
= 33897 33898
spec 26814 27669 26815
spec 33899 27732 33900
subst 33733 33769 33737 33896 33901
subst 33733 33737 33728 33767 33902
+ 27670 33617
+ 26264 33633
= 33905 33897
= 33633 1
= 33633 863
= 33632 1
+ 0 26435
spec 3 26435 1480
= 11577 2
refl 289
law 33913
subst 33912 288 26435 26899 33914
= 33632 27758
refl 1318
law 33917
subst 33916 887 0 26851 33918
subst 33909 289 33910 33915 33919
subst 33909 33910 26435 33911 33920
refl 33617
law 33922
subst 33908 1318 26435 33921 33923
subst 33907 27734 27732 27752 33924
refl 33904
law 33926
subst 33906 33617 27732 33925 33927
+ 1 33633
= 33634 33929
= 33631 1
+ 27669 5
+ 26263 17
= 33933 1
+ 2698 5
+ 5 33935
+ 2694 17
+ 17 33937
= 33938 25
= 33937 1
spec 33509 5 33510
subst 33940 27704 27669 27708 33941
refl 33936
law 33943
subst 33939 33935 27669 33942 33944
spec 33889 5 33890
subst 33934 33936 27670 33945 33946
+ 27669 895
+ 26263 33362
= 33949 33887
refl 33948
law 33951
subst 33950 895 5 33424 33952
= 33631 33428
= 33630 1
+ 5 33337
+ 17 33312
= 33957 25
refl 33956
law 33959
subst 33958 33337 2698 33605 33960
+ 1 33312
= 33630 33962
refl 33348
law 33964
subst 33963 895 5 33424 33965
subst 33955 33956 27669 33961 33966
refl 33349
law 33968
subst 33954 33348 27669 33967 33969
subst 33931 33948 33932 33953 33970
subst 33931 33932 27670 33947 33971
refl 33623
law 33973
subst 33930 33349 27670 33972 33974
subst 33730 33904 33731 33928 33975
subst 33730 33731 33728 33903 33976
subst 33729 33623 33728 33977 33974
+ 27732 27670
+ 27670 26264
= 33980 1
+ 27731 27670
+ 1 33982
+ 27669 26264
+ 5 33984
= 33985 8
= 33984 1
+ 2695 27670
+ 1 33988
+ 2698 26264
+ 5 33990
= 33991 8
= 33990 1
+ 132 27670
+ 1 33994
+ 318 26264
+ 5 33996
= 33997 8
= 33996 1
+ 132 27669
+ 5 34000
+ 318 26263
+ 17 34002
= 34003 25
= 34002 1
+ 132 2698
+ 5 34006
+ 318 2694
+ 17 34008
= 34009 25
spec 32943 318 32944
refl 34007
law 34012
subst 34010 34006 33360 34011 34013
spec 32943 2698 32944
subst 34005 34007 33724 34014 34015
refl 34001
law 34017
subst 34004 34000 33724 34016 34018
spec 32943 27669 32944
subst 33999 34001 33725 34019 34020
refl 33995
law 34022
subst 33998 33994 33725 34021 34023
spec 33401 27670 33402
subst 33993 33995 33726 34024 34025
refl 33989
law 34027
subst 33992 33988 33726 34026 34028
+ 27669 1
+ 5 33400
= 34030 34031
spec 22 2695 2680
spec 34032 27670 34033
subst 33987 33989 33727 34029 34034
refl 33983
law 34036
subst 33986 33982 33727 34035 34037
+ 27670 1
+ 5 34030
= 34039 34040
spec 22 27731 2680
spec 34041 27670 34042
subst 33981 33983 33728 34038 34043
+ 27732 33619
+ 27670 33628
= 34046 34039
= 33628 1
= 33628 2507
= 33627 1
+ 26444 0
add0 26444
law 34052
+ 26444 48
+ 25837 887
= 34055 27686
refl 34054
law 34057
subst 34056 48 0 27471 34058
= 33627 33418
refl 1315
law 34061
subst 34060 286 26444 27465 34062
subst 34050 34054 34051 34059 34063
subst 34050 34051 26444 34053 34064
refl 33619
law 34066
subst 34049 1315 26444 34065 34067
subst 34048 27698 27670 27721 34068
refl 34045
law 34070
subst 34047 33619 27670 34069 34071
+ 1 33628
= 33629 34073
= 33626 1
+ 27731 1
= 33932 1
+ 2695 1
+ 1 34078
= 33936 8
= 33935 1
spec 33401 1 33402
subst 34081 27740 27731 27744 34082
refl 34079
law 34084
subst 34080 34078 27731 34083 34085
spec 34032 1 34033
subst 34077 34079 27732 34086 34087
+ 27731 888
+ 27669 33356
= 34090 34030
refl 34089
law 34092
subst 34091 888 1 33552 34093
= 33626 33556
= 33625 1
+ 1 33341
+ 5 33317
= 34098 8
refl 34097
law 34100
subst 34099 33341 2695 33480 34101
+ 1 33317
= 33625 34103
refl 33345
law 34105
subst 34104 888 1 33552 34106
subst 34096 34097 27731 34102 34107
refl 33346
law 34109
subst 34095 33345 27731 34108 34110
subst 34075 34089 34076 34094 34111
subst 34075 34076 27732 34088 34112
refl 33622
law 34114
subst 34074 33346 27732 34113 34115
subst 33723 34045 33979 34072 34116
subst 33723 33979 33728 34044 34117
subst 33723 33728 33623 33978 34118
mp 33624 33722 34119
+ 33633 117
= 34121 1
+ 11585 286
= 34123 1
+ 2714 1323
= 34125 1
+ 5 32744
+ 5 34127
+ 5 34128
= 1 33637
= 33637 1
+ 27670 117
+ 26264 132
= 34133 1
+ 27669 117
+ 5 34135
+ 26263 132
+ 17 34137
= 34138 25
= 34137 1
+ 2698 117
+ 5 34141
+ 2694 132
+ 17 34143
= 34144 25
= 34143 1
+ 5 611
+ 17 2714
= 34148 25
spec 2894 117 2895
refl 34147
law 34151
subst 34149 611 32744 34150 34152
spec 33509 117 33510
subst 34146 34147 34127 34153 34154
refl 34142
law 34156
subst 34145 34141 34127 34155 34157
spec 33889 117 33890
subst 34140 34142 34128 34158 34159
refl 34136
law 34161
subst 34139 34135 34128 34160 34162
spec 33899 117 33900
subst 34134 34136 34129 34163 34164
= 33637 2695
refl 33620
law 34167
subst 34166 33619 27670 34069 34168
subst 34131 34132 34129 34165 34169
subst 34130 33620 34129 34170 34168
+ 32744 26444
+ 2206 25837
= 34173 1
+ 117 27670
+ 132 26264
= 34176 1
+ 117 27669
+ 5 34178
+ 132 26263
+ 17 34180
= 34181 25
= 34180 1
+ 117 2698
+ 5 34184
+ 132 2694
+ 17 34186
= 34187 25
spec 2844 318 2850
refl 34185
law 34190
subst 34188 34184 34127 34189 34191
spec 2844 2698 2850
subst 34183 34185 34128 34192 34193
refl 34179
law 34195
subst 34182 34178 34128 34194 34196
spec 2844 27669 2850
subst 34177 34179 34129 34197 34198
+ 117 27698
+ 132 26266
= 34201 133
refl 34200
law 34203
subst 34202 27698 27670 27721 34204
+ 2206 1
+ 132 2507
= 34206 34207
spec 2885 318 2886
spec 34208 26444 34209
subst 34174 34200 34175 34205 34210
subst 34174 34175 34129 34199 34211
+ 32744 286
+ 2206 1323
= 34214 34206
refl 34213
law 34216
subst 34215 286 26444 27465 34217
= 34125 27469
refl 874
law 34220
subst 34219 611 32744 34150 34221
subst 34126 34213 34172 34218 34222
subst 34126 34172 34129 34212 34223
subst 34126 34129 33620 34171 34224
= 1 34125
subst 34226 874 876 1480 34221
subst 34124 874 33620 34225 34227
+ 1 481
+ 1 34229
+ 1 34230
= 1 34123
+ 481 26435
= 34172 1
+ 17 27732
= 34175 1
+ 17 27731
+ 1 34237
= 34179 8
= 34178 1
+ 17 2695
+ 1 34241
= 34185 8
spec 2705 132 2706
refl 34242
law 34245
subst 34243 34241 34229 34244 34246
spec 2705 2695 2706
subst 34240 34242 34230 34247 34248
refl 34238
law 34250
subst 34239 34237 34230 34249 34251
spec 2705 27731 2706
subst 34236 34238 34231 34252 34253
+ 17 27734
= 34200 118
refl 34255
law 34257
subst 34256 27734 27732 27752 34258
spec 32749 26435 32750
subst 34234 34255 34235 34259 34260
subst 34234 34235 34231 34254 34261
+ 481 288
= 34213 32747
refl 34263
law 34265
subst 34264 288 26435 26899 34266
= 34123 27758
= 11585 1
+ 481 0
add0 481
law 34271
= 11585 4461
refl 875
law 34274
subst 34273 138 481 32755 34275
subst 34269 34270 481 34272 34276
refl 876
law 34278
subst 34268 875 481 34277 34279
subst 34124 34263 34233 34267 34280
subst 34124 34233 34231 34262 34281
subst 34232 876 34231 34282 34279
+ 27732 17
= 34132 1
+ 27731 17
+ 1 34286
= 34136 8
= 34135 1
+ 2695 17
+ 1 34290
= 34142 8
= 34141 1
+ 1 138
= 34147 8
refl 34294
law 34296
subst 34295 138 481 32755 34297
spec 33401 17 33402
subst 34293 34294 34229 34298 34299
refl 34291
law 34301
subst 34292 34290 34229 34300 34302
spec 34032 17 34033
subst 34289 34291 34230 34303 34304
refl 34287
law 34306
subst 34288 34286 34230 34305 34307
spec 34041 17 34042
subst 34285 34287 34231 34308 34309
= 34121 4747
refl 33618
law 34312
subst 34311 33617 27732 33925 34313
subst 34122 34284 34231 34310 34314
subst 34122 34231 876 34283 34315
subst 34122 876 33620 34228 34316
mp 33621 34120 34317
mp 33351 33616 34318
intro 34319
mp 33354 33355 34320
intro 34321
mp 33334 33335 34322
intro 34323
mp 33309 33310 34324
intro 34325
mp 33283 33284 34326
intro 34327
mp 33255 1480 34328
intro 34329
gen 34330
mp 879 1480 34331
intro 34332
dne 34333
mp 33237 1480 34334
intro 34335
gen 34336
mp 882 1480 34337
intro 34338
dne 34339
intro 34340
gen 34341
gen 34342
gen 34343
gen 34344
mp 925 33220 34345
intro 34346
+ 863 377
+ 864 377
= 34348 34349
= 2652 32770
= 2651 645
imp 34351 34352
+ 692 1
= 34354 8
= 692 5
imp 34355 34356
all 34357
spec 40 863 1480
spec 34358 864 34359
spec 34353 377 34360
mp 34350 34361 1480
intro 34362
+ 2651 559
= 34364 1
+ 645 118
+ 694 864
= 34367 1
+ 559 18
+ 25614 377
= 34370 1
+ 17 25887
+ 5 34372
+ 645 559
= 1 34374
= 34374 1
+ 26713 483
+ 31290 25887
= 34378 1
+ 132 483
+ 5 34380
+ 318 25887
+ 17 34382
= 34383 25
= 34382 1
+ 17 559
+ 117 25614
= 34387 118
refl 34386
law 34389
subst 34388 559 25887 31363 34390
+ 318 118
= 34392 32748
spec 2510 17 2511
spec 34393 117 34394
subst 34385 34386 34372 34391 34395
refl 34381
law 34397
subst 34384 34380 34372 34396 34398
spec 33377 483 33378
subst 34379 34381 34373 34399 34400
+ 26713 377
+ 31290 559
= 34403 32787
refl 34402
law 34405
subst 34404 377 483 25929 34406
= 34374 32994
refl 34349
law 34409
subst 34408 864 26713 32737 34410
subst 34376 34402 34377 34407 34411
subst 34376 34377 34373 34401 34412
subst 34375 34349 34373 34413 34410
+ 25887 26122
+ 31333 483
= 34416 1
+ 117 32730
+ 17 32744
+ 132 34419
= 34420 1
+ 117 481
+ 5 34422
+ 132 32744
+ 17 34424
= 34425 25
spec 25865 132 25866
refl 34423
law 34428
subst 34426 34422 34372 34427 34429
spec 2844 481 2850
subst 34421 34423 34373 34430 34431
+ 117 32933
+ 132 32934
= 34434 133
refl 34433
law 34436
subst 34435 32933 32730 32946 34437
spec 32980 26122 32981
subst 34417 34433 34418 34438 34439
subst 34417 34418 34373 34432 34440
+ 25887 18
+ 31333 377
= 34443 32978
refl 34442
law 34445
subst 34444 18 26122 26126 34446
+ 1 377
= 34370 34448
refl 34369
law 34450
subst 34449 559 25887 31363 34451
subst 34371 34442 34415 34447 34452
subst 34371 34415 34373 34441 34453
subst 34371 34373 34349 34414 34454
= 33394 34370
= 1 694
refl 645
law 34458
subst 34457 645 559 1480 34459
+ 25614 1
= 34461 34370
= 1 864
subst 34463 118 18 1480 31072
subst 34462 18 118 34464 34451
subst 34456 559 645 34460 34465
subst 34368 34369 34349 34455 34466
+ 1 34419
= 1 34367
+ 31290 4747
+ 31292 26713
= 34471 1
+ 1 32744
+ 17 34473
spec 2705 32744 2706
+ 318 4747
+ 17 34476
+ 590 26713
+ 117 34478
= 34479 118
= 34478 1
+ 1 611
+ 5 2714
= 34483 8
refl 34482
law 34485
subst 34484 611 32744 34150 34486
spec 2509 117 33865
subst 34481 34482 34473 34487 34488
refl 34477
law 34490
subst 34480 34476 34473 34489 34491
spec 32792 4747 32793
subst 34472 34477 34474 34492 34493
subst 34472 34474 34468 34475 34494
+ 31290 118
+ 31292 864
= 34497 32790
refl 34496
law 34499
subst 34498 118 4747 26111 34500
= 34367 33394
refl 34366
law 34503
subst 34502 645 31290 31321 34504
subst 34368 34496 34470 34501 34505
subst 34368 34470 34468 34495 34506
subst 34469 34366 34468 34507 34504
+ 2742 483
+ 5 590
+ 34510 25887
= 34511 1
+ 1 32934
+ 590 25887
+ 5 34514
= 34515 8
= 34514 1
+ 117 2714
= 34518 118
refl 32937
law 34520
subst 34519 611 32744 34150 34521
+ 590 118
= 34523 32791
spec 27712 17 27713
spec 34524 117 34525
subst 34517 32937 34419 34522 34526
refl 34513
law 34528
subst 34516 32934 34419 34527 34529
+ 34510 1
= 34531 2508
spec 22 318 2680
spec 34532 483 34533
subst 34512 34513 34468 34530 34534
+ 2742 377
+ 34510 559
= 34537 34531
refl 34536
law 34539
subst 34538 377 483 25929 34540
= 34364 32994
refl 34348
law 34543
subst 34542 863 2742 32781 34544
subst 34365 34536 34509 34541 34545
subst 34365 34509 34468 34535 34546
subst 34365 34468 34366 34508 34547
subst 34365 34366 34349 34467 34548
mp 34350 34363 34549
intro 34550
intro 34551
gen 34552
gen 34553
gen 34554
gen 34555
gen 34556
gen 34557
mp 873 34347 34558
intro 34559
= 592 603
imp 34561 89
all 34562
imp 34563 89
imp 34564 89
all 34565
imp 34566 89
+ 17 591
= 34568 926
imp 34569 89
all 34570
imp 34571 89
imp 34572 89
all 34573
imp 34574 89
add0 17
law 34576
subst 34575 392 17 34577 1480
subst 34567 8 8 27874 34578
intro 34579
mp 852 1480 34580
+ 3238 591
= 34582 603
imp 34583 89
all 34584
imp 34585 89
imp 34586 89
all 34587
imp 34588 89
= 1 3247
refl 392
law 34591
subst 34590 392 17 34577 34592
subst 34575 17 392 34593 1480
subst 34589 8 8 27874 34594
intro 34595
mp 853 34581 34596
intro 34597
gen 34598
gen 34599
gen 34600
gen 34601
mp 860 34560 34602
intro 34603
+ 3868 32495
+ 34605 27919
+ 784 803
+ 34607 27926
= 34606 34608
imp 34609 89
all 34610
imp 34611 89
imp 34612 89
all 34613
imp 34614 89
imp 28312 34615
imp 28303 34616
+ 3790 750
+ 34618 32253
+ 34619 27971
+ 3868 32320
+ 34621 27977
= 34620 34622
imp 34623 89
all 34624
imp 34625 89
imp 34626 89
all 34627
imp 34628 89
imp 28348 34629
imp 28339 34630
all 34631
+ 3857 32283
+ 34633 28020
+ 3790 132
+ 34635 32355
+ 34636 28026
= 34634 34637
imp 34638 89
all 34639
imp 34640 89
imp 34641 89
all 34642
imp 34643 89
imp 28387 34644
imp 28378 34645
all 34646
all 34647
+ 3923 318
+ 34649 32318
+ 34650 28066
+ 3856 132
+ 728 117
+ 34652 34653
+ 34654 28072
= 34651 34655
imp 34656 89
all 34657
imp 34658 89
imp 34659 89
all 34660
imp 34661 89
imp 28089 34662
imp 28421 34663
all 34664
all 34665
all 34666
+ 3991 318
+ 34668 656
+ 34669 28111
+ 3923 132
+ 731 117
+ 34671 34672
+ 34673 28117
= 34670 34674
imp 34675 89
all 34676
imp 34677 89
imp 34678 89
all 34679
imp 34680 89
imp 28134 34681
imp 28457 34682
all 34683
all 34684
all 34685
all 34686
+ 4057 318
+ 34688 656
+ 34689 28158
+ 3991 132
+ 34691 660
+ 34692 28164
= 34690 34693
imp 34694 89
all 34695
imp 34696 89
imp 34697 89
all 34698
imp 34699 89
imp 28181 34700
imp 28493 34701
all 34702
all 34703
all 34704
all 34705
all 34706
+ 4119 318
+ 34708 656
+ 34709 28206
= 34710 28229
imp 34711 89
all 34712
imp 34713 89
imp 34714 89
all 34715
imp 34716 89
imp 28225 34717
imp 28524 34718
all 34719
all 34720
all 34721
all 34722
all 34723
all 34724
spec 28283 746 28284
spec 34725 749 34726
spec 34707 750 34727
spec 34687 630 34728
spec 34667 634 34729
spec 34648 590 34730
spec 34632 117 34731
spec 34617 17 34732
mp 745 34733 1480
mp 771 34734 1480
mp 798 1480 34735
+ 788 1047
+ 34737 27919
+ 799 785
+ 34739 27926
= 34738 34740
imp 34741 89
all 34742
imp 34743 89
imp 34744 89
all 34745
imp 34746 89
imp 28688 34747
imp 28679 34748
+ 784 28379
+ 34750 27971
+ 788 32527
+ 34752 27977
= 34751 34753
imp 34754 89
all 34755
imp 34756 89
imp 34757 89
all 34758
imp 34759 89
imp 28721 34760
imp 28712 34761
all 34762
+ 34605 28020
+ 32333 32285
+ 34765 28026
= 34764 34766
imp 34767 89
all 34768
imp 34769 89
imp 34770 89
all 34771
imp 34772 89
imp 28752 34773
imp 28744 34774
all 34775
all 34776
+ 3790 318
+ 34778 32253
+ 34779 28066
+ 32369 32320
+ 34781 28072
= 34780 34782
imp 34783 89
all 34784
imp 34785 89
imp 34786 89
all 34787
imp 34788 89
imp 28089 34789
imp 28782 34790
all 34791
all 34792
all 34793
+ 3856 318
+ 34795 656
+ 34796 28111
+ 34636 28117
= 34797 34798
imp 34799 89
all 34800
imp 34801 89
imp 34802 89
all 34803
imp 34804 89
imp 28134 34805
imp 28812 34806
all 34807
all 34808
all 34809
all 34810
+ 34649 656
+ 34812 28158
+ 34652 660
+ 34814 28164
= 34813 34815
imp 34816 89
all 34817
imp 34818 89
imp 34819 89
all 34820
imp 34821 89
imp 28181 34822
imp 28843 34823
all 34824
all 34825
all 34826
all 34827
all 34828
+ 34669 28206
= 34830 28229
imp 34831 89
all 34832
imp 34833 89
imp 34834 89
all 34835
imp 34836 89
imp 28225 34837
imp 28869 34838
all 34839
all 34840
all 34841
all 34842
all 34843
all 34844
spec 28283 735 28284
spec 34845 729 34846
spec 34829 628 34847
spec 34811 633 34848
spec 34794 318 34849
spec 34777 132 34850
spec 34763 5 34851
spec 34749 1 34852
mp 759 34853 1480
mp 780 34854 1480
mp 813 34736 34855
intro 34856
intro 34857
mp 780 34858 29610
intro 34859
mp 771 34860 29618
intro 34861
mp 783 34862 1480
intro 34863
mp 759 34864 29628
intro 34865
mp 745 34866 29636
intro 34867
mp 762 34868 1480
intro 34869
intro 34870
gen 34871
gen 34872
gen 34873
gen 34874
gen 34875
gen 34876
gen 34877
gen 34878
gen 34879
gen 34880
gen 34881
gen 34882
gen 34883
gen 34884
gen 34885
gen 34886
gen 34887
mp 835 34604 34888
intro 34889
+ 3575 286
+ 629 288
= 34891 34892
imp 34893 89
all 34894
imp 34895 89
imp 34896 89
all 34897
imp 34898 89
+ 948 288
= 3517 34900
imp 34901 89
all 34902
imp 34903 89
imp 34904 89
all 34905
imp 34906 89
+ 4900 645
+ 34908 286
+ 706 2714
+ 34910 288
= 34909 34911
imp 34912 89
all 34913
imp 34914 89
imp 34915 89
all 34916
imp 34917 89
imp 34907 34918
imp 34899 34919
+ 4219 286
+ 4552 288
= 34921 34922
imp 34923 89
all 34924
imp 34925 89
imp 34926 89
all 34927
imp 34928 89
+ 750 628
+ 34930 656
+ 34931 286
+ 4900 660
+ 34933 288
= 34932 34934
imp 34935 89
all 34936
imp 34937 89
imp 34938 89
all 34939
imp 34940 89
imp 34929 34941
imp 6130 34942
all 34943
+ 4934 286
+ 30026 288
= 34945 34946
imp 34947 89
all 34948
imp 34949 89
imp 34950 89
all 34951
imp 34952 89
+ 800 286
= 34954 560
imp 34955 89
all 34956
imp 34957 89
imp 34958 89
all 34959
imp 34960 89
+ 729 630
+ 34962 692
+ 34963 286
+ 3573 4552
+ 34965 288
= 34964 34966
imp 34967 89
all 34968
imp 34969 89
imp 34970 89
all 34971
imp 34972 89
imp 34961 34973
imp 34953 34974
all 34975
all 34976
+ 789 3516
+ 34978 286
+ 628 117
+ 785 34980
+ 34981 288
= 34979 34982
imp 34983 89
all 34984
imp 34985 89
imp 34986 89
all 34987
imp 34988 89
imp 3363 34989
imp 6214 34990
all 34991
all 34992
all 34993
+ 803 286
+ 32235 288
= 34995 34996
imp 34997 89
all 34998
imp 34999 89
imp 35000 89
all 35001
imp 35002 89
+ 32542 656
+ 35004 286
+ 1036 1049
+ 35006 288
= 35005 35007
imp 35008 89
all 35009
imp 35010 89
imp 35011 89
all 35012
imp 35013 89
imp 3363 35014
imp 35003 35015
all 35016
all 35017
all 35018
all 35019
+ 3767 286
+ 3656 288
= 35021 35022
imp 35023 89
all 35024
imp 35025 89
imp 35026 89
all 35027
imp 35028 89
+ 746 318
+ 35030 656
+ 35031 286
+ 30093 660
+ 35033 288
= 35032 35034
imp 35035 89
all 35036
imp 35037 89
imp 35038 89
all 35039
imp 35040 89
imp 3363 35041
imp 35029 35042
all 35043
all 35044
all 35045
all 35046
all 35047
+ 3832 286
+ 635 288
= 35049 35050
imp 35051 89
all 35052
imp 35053 89
imp 35054 89
all 35055
imp 35056 89
+ 32335 656
+ 35058 286
+ 661 288
= 35059 35060
imp 35061 89
all 35062
imp 35063 89
imp 35064 89
all 35065
imp 35066 89
imp 3363 35067
imp 35057 35068
all 35069
all 35070
all 35071
all 35072
all 35073
all 35074
+ 629 286
= 35076 35050
imp 35077 89
all 35078
imp 35079 89
imp 35080 89
all 35081
imp 35082 89
+ 657 286
= 35084 35060
imp 35085 89
all 35086
imp 35087 89
imp 35088 89
all 35089
imp 35090 89
imp 3363 35091
imp 35083 35092
all 35093
all 35094
all 35095
all 35096
all 35097
all 35098
all 35099
spec 679 274 1480
spec 35100 634 35101
spec 35075 590 35102
spec 35048 117 35103
spec 35020 17 35104
spec 34994 318 35105
spec 34977 132 35106
spec 34944 5 35107
spec 34920 1 35108
mp 691 35109 1480
mp 702 35110 1480
intro 35111
mp 702 1480 1480
intro 35113
intro 35114
mp 704 1480 35115
intro 35116
dne 35117
mp 702 35112 35118
intro 35119
mp 691 1480 1480
intro 35121
intro 35122
mp 704 1480 35123
intro 35124
dne 35125
mp 691 35120 35126
intro 35127
mp 705 35128 1480
intro 35129
gen 35130
gen 35131
gen 35132
gen 35133
gen 35134
gen 35135
gen 35136
gen 35137
mp 727 34890 35138
intro 35139
+ 1367 660
+ 35141 29188
= 35142 31712
imp 35143 89
all 35144
imp 35145 89
imp 35146 89
all 35147
imp 35148 89
+ 951 18
+ 656 2187
+ 25806 377
= 35152 1
+ 660 656
= 1 35154
= 35154 1
+ 2694 2698
+ 2697 2694
= 35158 1
spec 27001 33738 27002
+ 17 33855
+ 634 2694
+ 117 35162
= 35163 118
= 35162 1
+ 17 25806
= 35166 25
spec 2597 318 2598
refl 33860
law 35169
subst 35167 951 33738 35168 35170
+ 634 25
+ 17 2595
= 35172 35173
spec 2610 5 2611
spec 35174 318 35175
subst 35165 33860 33814 35171 35176
refl 35161
law 35178
subst 35164 33855 33814 35177 35179
spec 2734 2698 2735
subst 35159 35161 33827 35180 35181
subst 35159 33827 33777 35160 35182
+ 2694 2187
+ 2697 656
= 35185 2732
refl 35184
law 35187
subst 35186 2187 2698 2896 35188
= 35154 2900
refl 35151
law 35191
subst 35190 656 2694 2751 35192
subst 35156 35184 35157 35189 35193
subst 35156 35157 33777 35183 35194
subst 35155 35151 33777 35195 35192
+ 33738 26122
+ 590 634
+ 35198 483
= 35199 1
+ 318 33493
+ 17 2697
+ 590 35202
= 35203 1
+ 5 34008
+ 590 2697
+ 17 35206
= 35207 25
spec 34524 590 34525
refl 35205
law 35210
subst 35208 34008 33739 35209 35211
spec 27711 2694 27714
subst 35204 35205 33777 35212 35213
+ 590 26122
+ 318 35215
+ 634 483
+ 590 35217
= 35218 2507
= 35217 1
+ 5 656
+ 17 660
= 35222 25
refl 35221
law 35224
subst 35223 656 2694 2751 35225
spec 35174 17 35175
subst 35220 35221 33493 35226 35227
refl 35216
law 35229
subst 35219 35215 33493 35228 35230
+ 35198 1
+ 590 2595
= 35232 35233
+ 634 5
+ 35235 1
= 35236 2723
all 35237
spec 23 318 1480
spec 35238 590 35239
spec 35234 26122 35240
subst 35200 35216 35201 35231 35241
subst 35200 35201 33777 35214 35242
+ 33738 18
+ 35198 377
= 35245 35232
refl 35244
law 35247
subst 35246 18 26122 26126 35248
= 35152 34448
refl 35150
law 35251
subst 35250 951 33738 35168 35252
subst 35153 35244 35197 35249 35253
subst 35153 35197 33777 35243 35254
subst 35153 33777 35151 35196 35255
+ 17 29188
+ 30001 25614
+ 35258 29141
= 35257 35259
imp 35260 89
all 35261
imp 35262 89
imp 35263 89
all 35264
imp 35265 89
+ 948 118
+ 660 133
+ 683 864
= 35269 1
+ 132 634
+ 117 35271
+ 1 35272
+ 659 2187
= 1 35274
= 35274 1
+ 2697 2695
+ 2837 2698
= 35278 1
+ 1 35271
+ 117 35280
spec 2397 35271 26692
+ 634 2695
+ 117 35283
+ 633 2698
+ 132 35285
= 35286 133
= 35285 1
+ 1 948
+ 5 683
= 35290 8
spec 2859 132 2860
refl 35289
law 35293
subst 35291 948 35271 35292 35294
spec 2872 1 2873
spec 2609 132 35296
subst 35288 35289 35280 35295 35297
refl 35284
law 35299
subst 35287 35283 35280 35298 35300
spec 2882 2695 2887
subst 35279 35284 35281 35301 35302
subst 35279 35281 35273 35282 35303
+ 2697 133
+ 2837 2187
= 35306 2880
refl 35305
law 35308
subst 35307 133 2695 2745 35309
= 35274 2749
refl 35268
law 35312
subst 35311 660 2697 2902 35313
subst 35276 35305 35277 35310 35314
subst 35276 35277 35273 35304 35315
subst 35275 35268 35273 35316 35313
+ 35271 4747
+ 318 633
+ 35319 26713
= 35320 1
+ 1 2697
+ 132 35322
+ 5 2837
+ 318 35324
= 35325 1
+ 132 2697
+ 1 35327
+ 318 2837
+ 5 35329
= 35330 8
+ 318 133
= 35332 32979
spec 2510 117 2511
spec 35333 634 35334
refl 35328
law 35336
subst 35331 35327 35272 35335 35337
spec 2847 2697 27745
subst 35326 35328 35273 35338 35339
+ 634 4747
+ 132 35341
+ 633 26713
+ 318 35343
= 35344 863
= 35343 1
+ 1 660
+ 5 659
= 35348 8
refl 35347
law 35350
subst 35349 660 2697 2902 35351
spec 2609 117 35296
subst 35346 35347 35322 35352 35353
refl 35342
law 35355
subst 35345 35341 35322 35354 35356
+ 35319 1
+ 318 2607
= 35358 35359
spec 2654 634 2655
spec 35360 4747 35361
subst 35321 35342 35323 35357 35362
subst 35321 35323 35273 35340 35363
+ 35271 118
+ 35319 864
= 35366 35358
refl 35365
law 35368
subst 35367 118 4747 26111 35369
= 35269 33394
refl 35267
law 35372
subst 35371 948 35271 35292 35373
subst 35270 35365 35318 35370 35374
subst 35270 35318 35273 35364 35375
subst 35270 35273 35268 35317 35376
= 30742 31712
imp 35378 89
all 35379
imp 35380 89
imp 35381 89
all 35382
imp 35383 89
+ 1003 694
+ 35385 29188
+ 30001 17
+ 35387 29141
= 35386 35388
imp 35389 89
all 35390
imp 35391 89
imp 35392 89
all 35393
imp 35394 89
imp 35384 35395
imp 30009 35396
+ 30026 117
+ 35398 29792
+ 30028 17
+ 35400 29799
= 35399 35401
imp 35402 89
all 35403
imp 35404 89
imp 35405 89
all 35406
imp 35407 89
imp 31751 35408
imp 30036 35409
all 35410
+ 991 29837
+ 132 29844
= 35412 35413
imp 35414 89
all 35415
imp 35416 89
imp 35417 89
all 35418
imp 35419 89
+ 117 29837
+ 17 29844
= 35421 35422
imp 35423 89
all 35424
imp 35425 89
imp 35426 89
all 35427
imp 35428 89
+ 991 117
+ 35430 29837
+ 138 29844
= 35431 35432
imp 35433 89
all 35434
imp 35435 89
imp 35436 89
all 35437
imp 35438 89
imp 35429 35439
imp 35420 35440
all 35441
all 35442
+ 318 989
+ 132 992
= 35444 35445
imp 35446 89
all 35447
imp 35448 89
imp 35449 89
all 35450
imp 35451 89
+ 117 989
+ 17 992
= 35453 35454
imp 35455 89
all 35456
imp 35457 89
imp 35458 89
all 35459
imp 35460 89
+ 611 989
+ 138 992
= 35462 35463
imp 35464 89
all 35465
imp 35466 89
imp 35467 89
all 35468
imp 35469 89
imp 35461 35470
imp 35452 35471
all 35472
all 35473
all 35474
spec 626 633 1480
spec 35475 948 35476
spec 35443 951 35477
spec 35411 118 35478
spec 35397 18 35479
mp 644 35480 1480
mp 654 35481 1480
subst 35266 35267 35268 35377 35482
subst 35149 35150 35151 35256 35483
intro 35484
intro 35485
gen 35486
gen 35487
gen 35488
gen 35489
gen 35490
gen 35491
gen 35492
gen 35493
gen 35494
mp 680 35140 35495
intro 35496
= 612 926
imp 35498 89
all 35499
imp 35500 89
imp 35501 89
all 35502
imp 35503 89
+ 2714 29661
= 35505 33080
imp 35506 89
all 35507
imp 35508 89
imp 35509 89
all 35510
imp 35511 89
= 35505 29664
imp 35513 89
all 35514
imp 35515 89
imp 35516 89
all 35517
imp 35518 89
imp 33095 35519
imp 35512 35520
+ 2716 949
= 35522 29692
imp 35523 89
all 35524
imp 35525 89
imp 35526 89
all 35527
imp 35528 89
= 35522 29683
imp 35530 89
all 35531
imp 35532 89
imp 35533 89
all 35534
imp 35535 89
imp 29690 35536
imp 35529 35537
all 35538
spec 33150 140 33151
spec 35539 18 35540
spec 35521 25 35541
+ 318 29663
= 33079 35543
imp 35544 89
all 35545
imp 35546 89
imp 35547 89
all 35548
imp 35549 89
+ 656 29661
+ 645 29663
= 35551 35552
imp 35553 89
all 35554
imp 35555 89
imp 35556 89
all 35557
imp 35558 89
imp 35550 35559
+ 377 952
= 970 35561
imp 35562 89
all 35563
imp 35564 89
imp 35565 89
all 35566
imp 35567 89
imp 33112 35568
all 35569
+ 138 27966
+ 377 28015
= 35571 35572
imp 35573 89
all 35574
imp 35575 89
imp 35576 89
all 35577
imp 35578 89
imp 33131 35579
all 35580
all 35581
spec 389 132 1480
spec 35582 117 35583
spec 35570 17 35584
spec 35560 5 35585
mp 601 35586 1480
mp 35504 35542 35587
mp 33078 35588 33210
intro 35589
intro 35590
gen 35591
gen 35592
gen 35593
gen 35594
gen 35595
mp 627 35497 35596
intro 35597
+ 559 286
= 35599 568
imp 35600 89
all 35601
imp 35602 89
imp 35603 89
all 35604
imp 35605 89
+ 481 286
= 35607 7331
imp 35608 89
all 35609
imp 35610 89
imp 35611 89
all 35612
imp 35613 89
imp 35614 1690
+ 31290 286
= 35616 7331
imp 35617 89
all 35618
imp 35619 89
imp 35620 89
all 35621
imp 35622 89
= 558 1672
imp 35624 89
all 35625
imp 35626 89
imp 35627 89
all 35628
imp 35629 89
imp 35623 35630
all 35631
all 35615
all 35633
spec 495 274 1480
spec 35634 5 35635
spec 35632 1 35636
spec 35615 17 35637
+ 318 288
= 35599 35639
imp 35640 89
all 35641
imp 35642 89
imp 35643 89
all 35644
imp 35645 89
+ 25614 286
+ 590 288
= 35647 35648
imp 35649 89
all 35650
imp 35651 89
imp 35652 89
all 35653
imp 35654 89
= 4367 576
imp 35656 89
all 35657
imp 35658 89
imp 35659 89
all 35660
imp 35661 89
= 35647 576
imp 35663 89
all 35664
imp 35665 89
imp 35666 89
all 35667
imp 35668 89
imp 35662 35669
imp 35655 35670
+ 951 286
= 35672 1672
imp 35673 89
all 35674
imp 35675 89
imp 35676 89
all 35677
imp 35678 89
= 35672 576
imp 35680 89
all 35681
imp 35682 89
imp 35683 89
all 35684
imp 35685 89
imp 583 35686
imp 35679 35687
all 35688
spec 1701 18 1702
spec 35689 117 35690
spec 35671 25 35691
= 287 35648
imp 35693 89
all 35694
imp 35695 89
imp 35696 89
all 35697
imp 35698 89
imp 35662 35699
spec 1729 117 1730
spec 35700 18 35701
mp 567 35702 1480
mp 35646 35692 35703
mp 575 35704 1480
mp 35606 35638 35705
intro 35706
intro 35707
gen 35708
gen 35709
gen 35710
gen 35711
mp 589 35598 35712
intro 35713
= 8 117
imp 35715 89
all 35716
imp 35717 89
= 17 1
imp 35718 35719
imp 126 35720
spec 219 5 1480
spec 35721 1 35722
+ 233 1
= 35724 26713
imp 35725 89
all 35726
imp 35727 89
imp 35728 126
imp 345 35729
= 174 2698
imp 35731 89
all 35732
imp 35733 89
imp 35734 113
imp 610 35735
all 35736
spec 546 17 1480
spec 35737 5 35738
spec 35730 1 35739
mp 362 35740 1480
= 118 538
imp 35742 89
all 35743
imp 35744 89
= 35724 132
imp 35746 89
all 35747
imp 35748 89
= 133 5
imp 35750 89
all 35751
imp 35752 89
= 35724 5
imp 35754 89
all 35755
imp 35756 89
imp 35753 35757
imp 35749 35758
s 132
+ 35760 1
= 35761 17
imp 35762 89
all 35763
imp 35764 89
= 35761 5
imp 35766 89
all 35767
imp 35768 89
imp 113 35769
imp 35765 35770
all 35771
spec 130 6 1480
spec 35772 17 35773
spec 35759 42 35774
mp 551 35775 1480
spec 35743 1 1480
mp 27861 35777 4778
intro 35778
mp 35745 35776 35779
mp 542 35741 35780
mp 113 35723 35781
= 7 483
imp 35783 89
all 35784
imp 35785 89
= 174 26713
imp 35787 89
all 35788
imp 35789 89
imp 35790 113
imp 338 35791
spec 35737 1 35738
spec 35792 5 35793
+ 132 321
= 27864 35795
imp 35796 89
all 35797
imp 35798 89
imp 35799 89
all 35800
imp 35801 89
imp 345 35802
+ 117 593
= 34568 35804
imp 35805 89
all 35806
imp 35807 89
imp 35808 89
all 35809
imp 35810 89
imp 610 35811
all 35812
spec 374 17 1480
spec 35813 5 35814
spec 35803 1 35815
mp 362 35816 1480
mp 371 35794 35817
= 118 483
imp 35819 89
all 35820
imp 35821 89
= 174 132
imp 35823 89
all 35824
imp 35825 89
imp 35753 191
imp 35826 35827
= 35724 17
imp 35829 89
all 35830
imp 35831 89
imp 113 35757
imp 35832 35833
all 35834
spec 130 198 1480
spec 35835 17 35836
spec 35828 26122 35837
mp 255 35838 1480
= 18 26122
spec 35820 5 1480
mp 35840 35841 26126
intro 35842
mp 35822 35839 35843
mp 35786 35818 35844
mp 209 35782 35845
intro 35846
intro 35847
intro 35848
gen 35849
gen 35850
gen 35851
mp 557 35714 35852
intro 35853
= 174 17
imp 35855 89
all 35856
imp 35857 89
spec 186 5 1480
= 4764 17
imp 35860 89
all 35861
imp 35862 89
= 35724 481
imp 35864 89
all 35865
imp 35866 89
= 4830 5
imp 35868 89
all 35869
imp 35870 89
imp 35871 35757
imp 35867 35872
spec 35772 42 35773
spec 35873 5 35874
mp 542 35875 1480
imp 191 35871
imp 338 35877
= 32787 5
imp 35879 89
all 35880
imp 35881 89
imp 191 35882
imp 610 35883
all 35884
spec 529 17 1480
spec 35885 1 35886
spec 35878 5 35887
mp 371 35888 35817
imp 126 89
imp 35890 255
spec 536 5 1480
spec 35891 1 35892
mp 205 35893 1480
mp 534 35889 35894
mp 35863 35876 35895
mp 35858 35859 35896
intro 35897
dne 35898
intro 35899
intro 35900
gen 35901
gen 35902
gen 35903
mp 547 35854 35904
intro 35905
= 1 5
imp 35907 89
spec 215 1 1480
spec 214 5 35909
imp 35890 35718
spec 211 5 1480
spec 35911 1 35912
mp 205 35913 1480
mp 209 35910 35914
imp 35719 126
spec 115 5 1480
spec 35916 1 35917
refl 1
law 35919
subst 35907 1 5 1480 35920
mp 109 35918 35921
mp 113 1480 35922
intro 35923
mp 35908 35915 35924
intro 35925
gen 35926
gen 35927
mp 537 35906 35928
intro 35929
= 25 173
imp 35931 89
all 35932
imp 35933 89
= 118 233
imp 35935 89
all 35936
imp 35937 89
imp 35757 126
imp 35938 35939
= 133 17
imp 35941 89
all 35942
imp 35943 89
imp 113 35753
imp 35944 35945
all 35946
spec 130 5 1480
spec 35947 6 35948
spec 35940 1 35949
spec 107 5 1480
mp 35934 35950 35951
mp 191 35952 1480
= 32968 17
imp 35954 89
all 35955
imp 35956 89
= 164 17
imp 35958 89
all 35959
imp 35960 89
= 32968 140
imp 35962 89
all 35963
imp 35964 89
= 32978 138
imp 35966 89
all 35967
imp 35968 89
= 139 5
imp 35970 89
all 35971
imp 35972 89
= 32978 5
imp 35974 89
all 35975
imp 35976 89
imp 35973 35977
imp 35969 35978
+ 33738 1
= 35980 17
imp 35981 89
all 35982
imp 35983 89
= 35980 5
imp 35985 89
all 35986
imp 35987 89
imp 113 35988
imp 35984 35989
all 35990
spec 130 483 1480
spec 35991 25 35992
spec 35979 5 35993
= 118 117
imp 35995 89
all 35996
imp 35997 89
= 133 132
imp 35999 89
all 36000
imp 36001 89
= 863 5
imp 36003 89
all 36004
imp 36005 89
= 32978 864
imp 36007 89
all 36008
imp 36009 89
imp 36006 36010
imp 36002 36011
= 863 318
imp 36013 89
all 36014
imp 36015 89
= 32770 2187
imp 36017 89
all 36018
imp 36019 89
imp 113 36020
imp 36016 36021
all 36022
= 2507 117
imp 36024 89
all 36025
imp 36026 89
+ 656 1
= 36028 140
imp 36029 89
all 36030
imp 36031 89
imp 113 36032
imp 36027 36033
all 36034
all 36035
spec 149 17 1480
spec 36036 17 36037
spec 36023 117 36038
spec 36012 1 36039
spec 97 17 1480
mp 35998 36040 36041
= 354 5
imp 36043 89
all 36044
imp 36045 89
= 321 5
imp 36047 89
all 36048
imp 36049 89
imp 197 36006
imp 36050 36051
spec 438 117 1480
spec 36052 1 36053
+ 138 321
= 320 36055
imp 36056 89
all 36057
imp 36058 89
imp 36059 89
all 36060
imp 36061 89
imp 36062 36046
imp 36046 36062
imp 36064 89
imp 36063 36065
= 592 1174
imp 36067 89
all 36068
imp 36069 89
imp 36070 89
all 36071
imp 36072 89
imp 36073 36050
imp 36050 36073
imp 36075 89
imp 36074 36076
imp 36077 89
+ 117 29661
+ 377 29663
= 36079 36080
imp 36081 89
all 36082
imp 36083 89
imp 36084 89
all 36085
imp 36086 89
= 593 5
imp 36088 89
all 36089
imp 36090 89
imp 36087 36091
imp 36091 36087
imp 36093 89
imp 36092 36094
imp 36095 89
all 36096
spec 519 117 1480
spec 36097 17 36098
spec 36078 1 36099
mp 36063 1480 1480
intro 36101
intro 36102
mp 36066 36100 36103
intro 36104
dne 36105
= 1 140
refl 25
law 36108
subst 36107 25 5 1480 36109
subst 34567 5 25 36110 1480
mp 36062 36106 36111
mp 36046 36054 36112
mp 197 36113 1480
mp 35753 36042 36114
mp 35965 35994 36115
= 140 1
imp 36117 35973
spec 115 25 1480
spec 36118 5 36119
mp 110 36120 1480
mp 35961 36116 36121
intro 36122
= 117 1
imp 36124 89
imp 35769 36125
spec 194 17 1480
spec 36126 5 36127
mp 35832 36128 1480
= 3247 1
= 3247 118
subst 35907 1 0 1480 35920
subst 36131 0 1 36132 34592
subst 36130 25 5 1480 36133
subst 36124 392 5 36134 34593
mp 37 36129 36135
intro 36136
mp 197 36123 36137
mp 35957 1480 36138
intro 36139
gen 36140
mp 112 35953 36141
intro 36142
dne 36143
intro 36144
intro 36145
gen 36146
gen 36147
gen 36148
mp 530 35930 36149
intro 36150
+ 0 354
= 363 36152
imp 36153 89
all 36154
imp 36155 89
imp 36156 89
all 36157
imp 36158 89
+ 0 321
= 27864 36160
imp 36161 89
all 36162
imp 36163 89
imp 36164 89
all 36165
imp 36166 89
imp 36167 36046
spec 479 17 1480
spec 36168 1 36169
+ 3247 354
= 1292 36171
imp 36172 89
all 36173
imp 36174 89
imp 36175 89
all 36176
imp 36177 89
+ 483 319
+ 392 321
= 36179 36180
imp 36181 89
all 36182
imp 36183 89
imp 36184 89
all 36185
imp 36186 89
= 330 36160
imp 36188 89
all 36189
imp 36190 89
imp 36191 89
all 36192
imp 36193 89
imp 36187 36194
+ 481 591
+ 483 593
= 36196 36197
imp 36198 89
all 36199
imp 36200 89
imp 36201 89
all 36202
imp 36203 89
= 31969 35804
imp 36205 89
all 36206
imp 36207 89
imp 36208 89
all 36209
imp 36210 89
imp 36204 36211
all 36212
imp 33173 33164
all 36214
all 36215
spec 495 17 1480
spec 36216 1 36217
spec 36213 0 36218
spec 36195 5 36219
= 1 392
refl 33409
law 36222
subst 36221 33409 5 33411 36223
spec 35803 8 35815
mp 512 36225 1480
subst 35802 8 8 27874 36226
subst 27860 5 33409 36224 36227
mp 36178 36220 36228
mp 36159 36170 36229
intro 36230
mp 513 1480 36231
= 1292 364
imp 36233 89
all 36234
imp 36235 89
imp 36236 89
all 36237
imp 36238 89
imp 27860 27872
spec 35813 8 35814
spec 36240 5 36241
+ 836 321
= 27864 36243
imp 36244 89
all 36245
imp 36246 89
imp 36247 89
all 36248
imp 36249 89
imp 36194 36187
imp 36211 36204
all 36252
all 33174
all 36254
spec 500 17 1480
spec 36255 1 36256
spec 36253 0 36257
spec 36251 5 36258
imp 36046 36167
spec 503 17 1480
spec 36260 1 36261
mp 458 36262 1480
mp 36159 36259 36263
subst 36250 8 8 27874 36264
subst 27860 33409 5 33411 36265
mp 36239 36242 36266
intro 36267
mp 514 36232 36268
intro 36269
gen 36270
gen 36271
gen 36272
mp 520 36151 36273
intro 36274
= 353 36152
imp 36276 89
all 36277
imp 36278 89
imp 36279 89
all 36280
imp 36281 89
* 117 0
+ 17 36283
= 36284 470
imp 36285 89
all 36286
imp 36287 89
spec 36280 0 1480
+ 0 70
= 31093 36290
spec 36286 1 1480
= 36284 1
= 153 1
+ 0 153
= 1 36295
= 36295 1
+ 0 27460
spec 3 27460 1480
= 36295 2
refl 36290
law 36301
subst 36300 70 27460 31196 36302
subst 36297 36298 27460 36299 36303
subst 36296 36290 27460 36304 36302
subst 36294 27460 36290 36305 31196
= 1 153
refl 70
law 36308
subst 36307 70 5 1480 36309
subst 35719 70 36290 36306 36310
= 36284 25
mul0 17
law 36313
refl 31093
law 36315
subst 36312 31092 0 36314 36316
subst 36293 33409 5 33411 36317
subst 36293 5 36290 36311 36318
mp 36291 36292 36319
intro 36320
mp 36288 36289 36321
intro 36322
mp 36282 1480 36323
intro 36324
gen 36325
mp 434 1480 36326
intro 36327
dne 36328
intro 36329
gen 36330
gen 36331
mp 504 36275 36332
intro 36333
+ 32744 591
+ 25887 593
= 36335 36336
imp 36337 89
all 36338
imp 36339 89
imp 36340 89
all 36341
imp 36342 89
+ 2206 29661
+ 31333 29663
= 36344 36345
imp 36346 89
all 36347
imp 36348 89
imp 36349 89
all 36350
imp 36351 89
+ 32744 1092
= 36353 36336
imp 36354 89
all 36355
imp 36356 89
spec 36350 5 1480
spec 36355 1 1480
= 36353 1
+ 17 320
+ 117 31965
= 36362 1
+ 17 322
+ 117 31969
= 36365 1
+ 30467 483
+ 25887 591
= 1 36368
= 36368 1
+ 483 30467
+ 25887 30868
= 36372 1
+ 17 32041
+ 117 30905
+ 30868 118
= 36375 36376
spec 2398 30467 2399
spec 36377 117 36378
+ 17 32080
+ 132 30868
+ 117 36381
= 36382 118
refl 36380
law 36384
subst 36383 32080 32041 32081 36385
= 32968 25864
spec 2668 117 2669
spec 36387 30467 36388
subst 36373 36380 36374 36386 36389
subst 36373 36374 36367 36379 36390
= 36368 32968
refl 484
law 36393
subst 36392 321 30467 31031 36394
subst 36370 36371 36367 36391 36395
subst 36369 484 36367 36396 36394
= 36365 118
refl 36364
law 36399
subst 36398 322 32041 32086 36400
subst 36366 36374 36367 36379 36401
subst 36366 36367 484 36397 36402
= 36362 118
refl 36361
law 36405
subst 36404 320 322 1480 36406
subst 36363 36364 484 36403 36407
+ 30708 481
= 1 36362
+ 17 32100
+ 117 30949
+ 30553 118
= 36412 36413
spec 2398 30708 2399
spec 36414 132 36415
subst 36404 320 32100 32161 36406
subst 36363 36411 36409 36416 36417
subst 36410 36361 36409 36418 36406
+ 481 30708
+ 32744 30553
= 36421 1
+ 17 32155
+ 318 30553
+ 117 36424
= 36425 118
refl 36423
law 36427
subst 36426 32155 32100 32156 36428
spec 32749 30708 32750
subst 36422 36423 36411 36429 36430
subst 36422 36411 36409 36416 36431
= 36353 32747
refl 482
law 36434
subst 36433 319 30708 30963 36435
subst 36360 36420 36409 36432 36436
subst 36360 36409 36361 36419 36437
subst 36360 36361 484 36408 36438
mp 485 36359 36439
intro 36440
mp 36357 36358 36441
intro 36442
mp 36352 1480 36443
intro 36444
gen 36445
mp 325 1480 36446
intro 36447
dne 36448
mp 36343 1480 36449
intro 36450
gen 36451
mp 328 1480 36452
intro 36453
dne 36454
intro 36455
gen 36456
gen 36457
gen 36458
gen 36459
mp 501 36334 36460
intro 36461
= 31965 594
imp 36463 89
all 36464
imp 36465 89
spec 35548 5 1480
spec 36464 1 1480
= 36361 36364
+ 1 31965
+ 1 31969
= 36470 36471
= 31965 31969
imp 36472 36473
+ 590 1091
+ 1 36475
= 36476 13
= 36475 5
imp 36477 36478
all 36479
spec 46 320 1480
spec 36480 322 36481
spec 36474 17 36482
= 1 36365
subst 36484 36364 36367 36402 36400
subst 36370 36367 36364 36485 36396
subst 36360 484 36364 36486 1480
= 1 36353
subst 36488 482 36409 36437 36435
subst 36363 36409 482 36489 36418
subst 36363 482 36364 36487 36490
mp 36469 36483 36491
mp 323 36468 36492
intro 36493
mp 36466 36467 36494
intro 36495
mp 35550 1480 36496
intro 36497
gen 36498
mp 487 1480 36499
intro 36500
dne 36501
mp 601 1480 36502
intro 36503
gen 36504
mp 490 1480 36505
intro 36506
dne 36507
intro 36508
gen 36509
gen 36510
gen 36511
gen 36512
mp 496 36462 36513
intro 36514
= 354 117
imp 36516 89
all 36517
imp 36518 89
+ 117 151
= 354 36520
imp 36521 89
all 36522
imp 36523 89
= 354 151
imp 36525 89
all 36526
imp 36527 89
= 321 864
imp 36529 89
all 36530
imp 36531 89
= 321 132
imp 36533 89
all 36534
imp 36535 89
imp 36532 36536
imp 36050 36537
= 593 18
imp 36539 89
all 36540
imp 36541 89
= 593 17
imp 36543 89
all 36544
imp 36545 89
imp 36542 36546
imp 36091 36547
all 36548
spec 467 117 1480
spec 36549 17 36550
spec 36538 153 36551
= 153 153
spec 36526 5 1480
refl 153
law 36555
mp 36553 36554 36556
intro 36557
mp 36528 36552 36558
= 446 469
spec 36522 1 1480
= 352 1
= 1 36520
refl 469
law 36564
subst 36563 469 470 1480 36565
+ 0 352
= 1 36567
= 36567 1
+ 0 26019
spec 3 26019 1480
= 36567 2
refl 470
law 36573
subst 36572 446 26019 31461 36574
subst 36569 36570 26019 36571 36575
subst 36568 470 26019 36576 36574
subst 36562 26019 470 36577 31461
subst 36562 470 469 36566 36578
mp 36560 36561 36579
intro 36580
mp 36524 36559 36581
mp 36519 1480 36582
intro 36583
gen 36584
mp 473 1480 36585
intro 36586
dne 36587
mp 450 1480 36588
intro 36589
gen 36590
mp 476 1480 36591
intro 36592
dne 36593
intro 36594
gen 36595
gen 36596
mp 480 36515 36597
intro 36598
= 446 26122
imp 36600 89
all 36601
imp 36602 89
= 354 17
imp 36604 89
all 36605
imp 36606 89
= 354 18
imp 36608 89
all 36609
imp 36610 89
imp 36611 36046
imp 36607 36612
= 321 17
imp 36614 89
all 36615
imp 36616 89
= 321 18
imp 36618 89
all 36619
imp 36620 89
imp 36621 36050
imp 36617 36622
all 36623
spec 462 17 1480
spec 36624 1 36625
spec 36613 5 36626
mp 458 36627 1480
subst 36046 8 13 27863 1480
mp 36603 36628 36629
intro 36630
intro 36631
gen 36632
gen 36633
gen 36634
mp 468 36599 36635
intro 36636
= 354 377
imp 36638 89
all 36639
= 321 117
imp 36641 89
all 36642
imp 36643 89
= 32870 132
imp 36645 89
all 36646
imp 36647 89
= 17 0
= 1 117
refl 17
law 36651
subst 36650 17 0 1480 36652
spec 92 132 1480
subst 36091 0 17 36653 36654
intro 36655
= 118 0
imp 36657 89
all 36658
imp 36659 89
spec 444 17 1480
= 32968 3419
imp 36662 89
all 36663
imp 36664 89
+ 0 5
= 2666 36666
imp 36667 89
all 36668
imp 36669 89
= 133 0
imp 36671 89
all 36672
imp 36673 89
imp 36670 36674
= 2883 18
imp 36676 89
all 36677
imp 36678 89
= 863 17
imp 36680 89
all 36681
imp 36682 89
imp 36679 36683
all 36684
spec 171 17 1480
spec 36685 0 36686
spec 36675 117 36687
= 32870 3419
imp 36689 89
all 36690
imp 36691 89
= 32968 559
imp 36693 89
all 36694
imp 36695 89
= 32978 25614
imp 36697 89
all 36698
imp 36699 89
= 34461 5
imp 36701 89
all 36702
imp 36703 89
imp 36704 35977
imp 36700 36705
spec 35991 377 35992
spec 36706 11653 36707
= 483 377
= 25887 1
imp 36710 35977
spec 115 483 1480
spec 36711 377 36712
= 1 559
refl 377
law 36715
subst 36714 377 483 25929 36716
mp 36709 36713 36717
mp 36696 36708 36718
= 133 3419
imp 36720 89
all 36721
imp 36722 89
= 34461 318
imp 36724 89
all 36725
imp 36726 89
imp 36006 36704
imp 36727 36728
+ 951 1
= 36730 17
imp 36731 89
all 36732
imp 36733 89
= 36730 5
imp 36735 89
all 36736
imp 36737 89
imp 113 36738
imp 36734 36739
all 36740
spec 130 377 1480
spec 36741 117 36742
spec 36729 11653 36743
mp 36648 36744 1480
= 117 11653
= 132 1
imp 36747 36006
spec 115 117 1480
spec 36748 11653 36749
= 1 3419
spec 3 117 1480
refl 11653
law 36753
subst 36751 11653 117 36752 36754
mp 36746 36750 36755
mp 36723 36745 36756
mp 36692 36719 36757
mp 36665 36688 36758
mp 36660 36661 36759
mp 36649 36656 36760
intro 36761
+ 319 1
= 36763 132
imp 36764 89
all 36765
imp 36766 89
= 32870 319
imp 36768 89
all 36769
imp 36770 89
= 34461 1092
imp 36772 89
all 36773
imp 36774 89
+ 1092 1
= 36776 5
imp 36777 89
all 36778
imp 36779 89
imp 36780 36704
imp 36775 36781
spec 36741 354 36742
spec 36782 117 36783
= 377 354
= 559 1
imp 36786 36704
spec 115 377 1480
spec 36787 354 36788
= 1 319
refl 354
law 36791
subst 36790 354 377 1480 36792
mp 36785 36789 36793
mp 36771 36784 36794
+ 1095 1
= 36796 132
imp 36797 89
all 36798
imp 36799 89
= 36763 1095
imp 36801 89
all 36802
imp 36803 89
= 36776 1099
imp 36805 89
all 36806
imp 36807 89
+ 1099 1
= 36809 5
imp 36810 89
all 36811
imp 36812 89
imp 36813 36780
imp 36808 36814
+ 1091 1
= 36816 17
imp 36817 89
all 36818
imp 36819 89
= 36816 5
imp 36821 89
all 36822
imp 36823 89
imp 113 36824
imp 36820 36825
all 36826
spec 130 354 1480
spec 36827 352 36828
spec 36815 117 36829
= 2507 590
imp 36831 89
all 36832
imp 36833 89
= 36776 591
imp 36835 89
all 36836
imp 36837 89
imp 113 36838
imp 36834 36839
= 2595 634
imp 36841 89
all 36842
imp 36843 89
+ 1100 1
= 36845 29661
imp 36846 89
all 36847
imp 36848 89
imp 113 36849
imp 36844 36850
all 36851
= 2607 117
imp 36853 89
all 36854
imp 36855 89
+ 29191 1
= 36857 153
imp 36858 89
all 36859
imp 36860 89
imp 113 36861
imp 36856 36862
all 36863
all 36864
spec 162 132 1480
spec 36865 132 36866
spec 36852 1 36867
spec 36840 5 36868
spec 97 132 1480
mp 36016 36869 36870
mp 209 36871 35914
mp 36804 36830 36872
= 352 117
= 1095 1
imp 36875 36813
spec 115 352 1480
spec 36876 117 36877
mp 36874 36878 1480
mp 36800 36873 36879
mp 36767 36795 36880
mp 36648 36762 36881
mp 36644 1480 36882
intro 36883
= 593 132
imp 36885 89
all 36886
imp 36887 89
spec 36886 1 1480
= 35795 559
= 31035 2695
= 591 132
imp 36891 36892
+ 1 1100
= 36894 13
= 1100 5
imp 36895 36896
all 36897
spec 46 321 1480
spec 36898 117 36899
spec 36893 132 36900
= 592 1
+ 1095 321
+ 1099 591
= 36904 1
* 318 25
* 590 140
= 36907 1
= 36907 593
refl 36906
law 36910
subst 36909 25 5 1480 36911
subst 36908 319 559 1480 36912
= 1 36907
* 590 118
+ 1099 593
= 36915 36916
* 634 8
+ 29661 29663
= 36918 36919
all 36920
spec 74 318 1480
spec 36921 17 36922
spec 36917 1 36923
subst 36914 36906 36903 36924 36911
subst 36905 36906 559 36913 36925
= 592 31035
= 1 1099
refl 1095
law 36929
subst 36928 1095 132 1480 36930
refl 35795
law 36932
subst 36927 132 1095 36931 36933
subst 36902 36903 559 36926 36934
mp 36890 36901 36935
mp 36641 36889 36936
intro 36937
mp 36888 1480 36938
intro 36939
gen 36940
mp 112 1480 36941
intro 36942
dne 36943
mp 36644 1480 36944
intro 36945
mp 205 36884 36946
intro 36947
dne 36948
mp 36644 1480 36949
intro 36950
gen 36951
mp 36640 1480 36952
intro 36953
dne 36954
mp 36607 1480 36955
intro 36956
gen 36957
mp 449 1480 36958
intro 36959
dne 36960
intro 36961
intro 36962
gen 36963
gen 36964
gen 36965
mp 463 36637 36966
intro 36967
spec 219 1 1480
spec 218 0 36969
mp 443 36970 1480
spec 102 1 1480
mp 102 36971 36972
intro 36973
gen 36974
mp 445 36968 36975
intro 36976
+ 153 1
= 36978 17
imp 36979 89
all 36980
imp 36981 89
= 118 153
imp 36983 89
all 36984
imp 36985 89
= 133 151
imp 36987 89
all 36988
imp 36989 89
= 152 5
imp 36991 89
all 36992
imp 36993 89
imp 36994 35753
imp 36990 36995
imp 113 36006
imp 36683 36997
all 36998
spec 130 17 1480
spec 36999 70 37000
spec 36996 5 37001
= 133 352
imp 37003 89
all 37004
imp 37005 89
imp 225 37006
spec 430 17 1480
spec 37007 1 37008
imp 1574 225
imp 102 37010
spec 215 0 1480
spec 37011 1 37012
mp 102 37013 36972
refl 0
law 37015
subst 196 0 1 1480 37016
mp 196 1480 37017
intro 37018
mp 1574 37014 37019
mp 225 37009 37020
mp 36986 37002 37021
imp 36294 36994
spec 115 70 1480
spec 37023 5 37024
mp 432 37025 1480
mp 36982 37022 37026
intro 37027
= 5 0
= 153 446
subst 37030 1 0 1480 36309
subst 36294 31092 0 36314 37031
subst 35719 70 0 37032 36310
mp 37029 1480 37033
intro 37034
mp 197 37028 37035
mp 122 1480 37036
intro 37037
gen 37038
mp 434 1480 37039
intro 37040
dne 37041
intro 37042
intro 37043
gen 37044
gen 37045
mp 439 36977 37046
intro 37047
* 17 51
+ 37049 1
= 37050 69
imp 37051 89
all 37052
imp 37053 89
= 25 37049
imp 37055 89
all 37056
imp 37057 89
* 117 51
= 118 37059
imp 37060 89
all 37061
imp 37062 89
+ 37059 1
= 37064 5
imp 37065 89
all 37066
imp 37067 89
imp 37068 126
imp 37063 37069
* 5 51
spec 35947 37071 35948
spec 37070 59 37072
= 5 37071
spec 35916 37071 35917
= 1 37049
spec 53 5 1480
refl 37071
law 37078
subst 37076 37071 5 37077 37079
mp 37074 37075 37080
mp 37058 37073 37081
= 25 17
imp 37083 89
all 37084
imp 37085 89
= 37064 153
imp 37087 89
all 37088
imp 37089 89
imp 225 37090
imp 35998 37091
= 152 352
imp 37093 89
all 37094
imp 37095 89
imp 113 37096
imp 36002 37097
all 37098
= 863 117
imp 37100 89
all 37101
imp 37102 89
= 36796 153
imp 37104 89
all 37105
imp 37106 89
imp 113 37107
imp 37103 37108
all 37109
all 37110
spec 162 5 1480
spec 37111 5 37112
spec 37099 51 37113
spec 37092 1 37114
spec 97 5 1480
mp 37086 37115 37116
mp 225 37117 1480
mp 37054 37082 37118
intro 37119
gen 37120
gen 37121
mp 431 37048 37122
intro 37123
= 391 289
imp 37125 89
all 37126
imp 37127 89
imp 37128 89
all 37129
imp 37130 89
imp 37131 89
= 391 298
imp 37133 89
all 37134
imp 37135 89
imp 37136 89
all 37137
imp 37138 89
imp 37139 89
= 391 307
imp 37141 89
all 37142
imp 37143 89
imp 37144 89
all 37145
imp 37146 89
imp 37140 37147
imp 37132 37148
= 1612 393
imp 37150 89
all 37151
imp 37152 89
imp 37153 89
all 37154
imp 37155 89
= 1683 307
imp 37157 89
all 37158
imp 37159 89
imp 37160 89
all 37161
imp 37162 89
imp 1626 1697
imp 37163 37164
= 558 576
imp 37166 89
all 37167
imp 37168 89
imp 37169 89
all 37170
imp 37171 89
imp 583 37172
imp 35630 37173
all 37174
spec 1701 5 1702
spec 37175 273 37176
spec 37165 4461 37177
mp 37147 37178 1480
+ 8841 286
= 37180 393
imp 37181 89
all 37182
imp 37183 89
imp 37184 89
all 37185
imp 37186 89
+ 8841 288
= 1612 37188
imp 37189 89
all 37190
imp 37191 89
imp 37192 89
all 37193
imp 37194 89
= 37180 576
imp 37196 89
all 37197
imp 37198 89
imp 37199 89
all 37200
imp 37201 89
imp 37202 1626
imp 37195 37203
spec 1682 8841 1703
spec 37204 4461 37205
= 1 8841
subst 37207 8841 1578 8920 8918
subst 1627 1578 8841 37208 1596
subst 314 273 273 1598 19723
subst 1626 273 8841 37209 37210
mp 37195 37206 37211
+ 392 286
= 37213 37188
imp 37214 89
all 37215
imp 37216 89
imp 37217 89
all 37218
imp 37219 89
= 3248 576
imp 37221 89
all 37222
imp 37223 89
imp 37224 89
all 37225
imp 37226 89
= 287 6613
imp 37228 89
all 37229
imp 37230 89
imp 37231 89
all 37232
imp 37233 89
imp 37227 37234
spec 1729 4461 1730
spec 37235 8841 37236
+ 273 17
+ 37238 288
= 7330 37239
imp 37240 89
all 37241
imp 37242 89
imp 37243 89
all 37244
imp 37245 89
imp 37147 37246
= 3314 4241
imp 37248 89
all 37249
imp 37250 89
imp 37251 89
all 37252
imp 37253 89
imp 1690 37254
all 37255
all 37256
spec 389 274 1480
spec 37257 1 37258
spec 37256 273 37259
spec 37247 0 37260
mp 314 37261 1480
mp 37220 37237 37262
mp 37187 37212 37263
mp 37156 37179 37264
mp 400 1480 37265
intro 37266
dne 37267
intro 37268
intro 37269
mp 306 1480 1480
mp 314 37270 37271
mp 422 1480 37272
intro 37273
= 1612 403
imp 37275 89
all 37276
imp 37277 89
imp 37278 89
all 37279
imp 37280 89
spec 37165 4789 37177
mp 37147 37282 1480
+ 1578 286
= 37284 403
imp 37285 89
all 37286
imp 37287 89
imp 37288 89
all 37289
imp 37290 89
+ 1578 288
= 1612 37292
imp 37293 89
all 37294
imp 37295 89
imp 37296 89
all 37297
imp 37298 89
= 37284 576
imp 37300 89
all 37301
imp 37302 89
imp 37303 89
all 37304
imp 37305 89
imp 37306 1626
imp 37299 37307
spec 1682 1578 1703
spec 37308 4789 37309
subst 1626 273 1578 1596 37210
mp 37299 37310 37311
+ 402 286
= 37313 37292
imp 37314 89
all 37315
imp 37316 89
imp 37317 89
all 37318
imp 37319 89
+ 4744 286
= 37321 576
imp 37322 89
all 37323
imp 37324 89
imp 37325 89
all 37326
imp 37327 89
= 287 4852
imp 37329 89
all 37330
imp 37331 89
imp 37332 89
all 37333
imp 37334 89
imp 37328 37335
spec 1729 4789 1730
spec 37336 1578 37337
+ 4700 288
= 7330 37339
imp 37340 89
all 37341
imp 37342 89
imp 37343 89
all 37344
imp 37345 89
imp 37139 37346
spec 37256 51 37259
spec 37347 51 37348
mp 305 37349 1480
mp 37320 37338 37350
mp 37291 37312 37351
mp 37281 37283 37352
mp 410 1480 37353
intro 37354
dne 37355
intro 37356
intro 37357
mp 422 1480 37358
intro 37359
mp 306 37274 37360
intro 37361
dne 37362
intro 37363
mp 297 1480 1480
mp 315 37364 37365
mp 422 1480 37366
intro 37367
= 1612 413
imp 37369 89
all 37370
imp 37371 89
imp 37372 89
all 37373
imp 37374 89
spec 37165 2793 37177
mp 37147 37376 1480
+ 14497 286
= 37378 413
imp 37379 89
all 37380
imp 37381 89
imp 37382 89
all 37383
imp 37384 89
+ 14497 288
= 1612 37386
imp 37387 89
all 37388
imp 37389 89
imp 37390 89
all 37391
imp 37392 89
= 37378 576
imp 37394 89
all 37395
imp 37396 89
imp 37397 89
all 37398
imp 37399 89
imp 37400 1626
imp 37393 37401
spec 1682 14497 1703
spec 37402 2793 37403
= 1 14497
subst 37405 14497 1578 14513 14511
subst 1627 1578 14497 37406 1596
subst 1626 273 14497 37407 37210
mp 37393 37404 37408
+ 412 286
= 37410 37386
imp 37411 89
all 37412
imp 37413 89
imp 37414 89
all 37415
imp 37416 89
+ 3315 286
= 37418 576
imp 37419 89
all 37420
imp 37421 89
imp 37422 89
all 37423
imp 37424 89
= 287 3316
imp 37426 89
all 37427
imp 37428 89
imp 37429 89
all 37430
imp 37431 89
imp 37425 37432
spec 1729 2793 1730
spec 37433 14497 37434
+ 3327 288
= 7330 37436
imp 37437 89
all 37438
imp 37439 89
imp 37440 89
all 37441
imp 37442 89
imp 37131 37443
spec 37256 0 37259
spec 37444 273 37445
mp 296 37446 1480
mp 37417 37435 37447
mp 37385 37409 37448
mp 37375 37377 37449
intro 37450
intro 37451
mp 422 1480 37452
intro 37453
mp 297 37368 37454
intro 37455
dne 37456
intro 37457
spec 316 1 1480
mp 316 37458 37459
intro 37460
mp 37140 1480 1480
mp 37147 37461 37462
mp 422 1480 37463
intro 37464
= 11768 413
imp 37466 89
all 37467
imp 37468 89
imp 37469 89
all 37470
imp 37471 89
= 1683 298
imp 37473 89
all 37474
imp 37475 89
imp 37476 89
all 37477
imp 37478 89
imp 11782 1697
imp 37479 37480
spec 37175 51 37176
spec 37481 2793 37482
mp 37139 37483 1480
+ 2200 286
= 37485 413
imp 37486 89
all 37487
imp 37488 89
imp 37489 89
all 37490
imp 37491 89
+ 2200 288
= 11768 37493
imp 37494 89
all 37495
imp 37496 89
imp 37497 89
all 37498
imp 37499 89
= 37485 576
imp 37501 89
all 37502
imp 37503 89
imp 37504 89
all 37505
imp 37506 89
imp 37507 11782
imp 37500 37508
spec 11823 2200 11824
spec 37509 2793 37510
= 1 2200
subst 37512 2200 1746 2799 2796
subst 2056 1746 2200 37513 2078
= 12652 12610
imp 37515 89
all 37516
imp 37517 89
spec 12615 51 1480
= 12652 12646
spec 37516 0 1480
= 12652 1
= 1 12646
subst 37523 12646 1746 12672 12669
subst 37522 1746 12646 37524 12660
mp 37520 37521 37525
intro 37526
mp 37518 37519 37527
intro 37528
subst 12642 51 51 12353 37529
subst 11782 1642 2200 37514 37530
mp 37500 37511 37531
= 37410 37493
imp 37533 89
all 37534
imp 37535 89
imp 37536 89
all 37537
imp 37538 89
spec 37433 2200 37434
spec 37247 273 37260
mp 314 37541 1480
mp 37539 37540 37542
mp 37492 37532 37543
mp 37472 37484 37544
intro 37545
intro 37546
intro 37547
mp 314 37548 37271
mp 422 1480 37549
intro 37550
= 11768 393
imp 37552 89
all 37553
imp 37554 89
imp 37555 89
all 37556
imp 37557 89
spec 37481 4461 37482
mp 37139 37559 1480
= 10537 393
imp 37561 89
all 37562
imp 37563 89
imp 37564 89
all 37565
imp 37566 89
= 11768 6602
imp 37568 89
all 37569
imp 37570 89
imp 37571 89
all 37572
imp 37573 89
= 10537 576
imp 37575 89
all 37576
imp 37577 89
imp 37578 89
all 37579
imp 37580 89
imp 37581 11782
imp 37574 37582
spec 11823 1583 11824
spec 37583 4461 37584
= 1 1583
refl 1583
law 37587
subst 37586 1583 51 1587 37588
subst 305 51 51 12353 25130
subst 11782 51 1583 37589 37590
mp 37574 37585 37591
= 37213 6602
imp 37593 89
all 37594
imp 37595 89
imp 37596 89
all 37597
imp 37598 89
spec 37235 1583 37236
spec 37347 0 37348
mp 305 37601 1480
mp 37599 37600 37602
mp 37567 37592 37603
mp 37558 37560 37604
mp 400 1480 37605
intro 37606
dne 37607
intro 37608
mp 422 1480 37609
intro 37610
mp 306 37551 37611
intro 37612
dne 37613
intro 37614
mp 315 37615 37365
mp 422 1480 37616
intro 37617
= 11768 403
imp 37619 89
all 37620
imp 37621 89
imp 37622 89
all 37623
imp 37624 89
spec 37481 4789 37482
mp 37139 37626 1480
= 6601 403
imp 37628 89
all 37629
imp 37630 89
imp 37631 89
all 37632
imp 37633 89
= 11768 10538
imp 37635 89
all 37636
imp 37637 89
imp 37638 89
all 37639
imp 37640 89
= 6601 576
imp 37642 89
all 37643
imp 37644 89
imp 37645 89
all 37646
imp 37647 89
imp 37648 11782
imp 37641 37649
spec 11823 6600 11824
spec 37650 4789 37651
= 1 6600
refl 6600
law 37654
subst 37653 6600 51 14206 37655
subst 11782 51 6600 37656 37590
mp 37641 37652 37657
= 37313 10538
imp 37659 89
all 37660
imp 37661 89
imp 37662 89
all 37663
imp 37664 89
spec 37336 6600 37337
spec 37444 51 37445
mp 296 37667 1480
mp 37665 37666 37668
mp 37634 37658 37669
mp 37625 37627 37670
mp 410 1480 37671
intro 37672
dne 37673
intro 37674
intro 37675
mp 422 1480 37676
intro 37677
mp 297 37618 37678
intro 37679
dne 37680
intro 37681
mp 316 37682 37459
mp 422 1480 37683
intro 37684
mp 37140 37465 37685
intro 37686
dne 37687
intro 37688
mp 37132 1480 1480
mp 37148 37689 37690
mp 422 1480 37691
intro 37692
= 11577 403
imp 37694 89
all 37695
imp 37696 89
imp 37697 89
all 37698
imp 37699 89
= 1683 289
imp 37701 89
all 37702
imp 37703 89
imp 37704 89
all 37705
imp 37706 89
imp 11600 1697
imp 37707 37708
spec 37175 0 37176
spec 37709 4789 37710
mp 37131 37711 1480
+ 4686 286
= 37713 403
imp 37714 89
all 37715
imp 37716 89
imp 37717 89
all 37718
imp 37719 89
+ 4686 288
= 11577 37721
imp 37722 89
all 37723
imp 37724 89
imp 37725 89
all 37726
imp 37727 89
= 37713 576
imp 37729 89
all 37730
imp 37731 89
imp 37732 89
all 37733
imp 37734 89
imp 37735 11600
imp 37728 37736
= 11577 1672
imp 37738 89
all 37739
imp 37740 89
imp 37741 89
all 37742
imp 37743 89
imp 583 11600
imp 37744 37745
all 37746
spec 1701 0 1702
spec 37747 4686 37748
spec 37737 4789 37749
= 1 4686
subst 37751 4686 1745 4794 4792
subst 1856 1745 4686 37752 1881
+ 274 288
= 287 37754
imp 37755 89
all 37756
imp 37757 89
imp 37758 89
all 37759
imp 37760 89
= 4984 37754
imp 37762 89
all 37763
imp 37764 89
= 11577 37754
imp 37766 89
all 37767
imp 37768 89
imp 37769 89
spec 37770 51 1480
= 4984 4977
spec 37763 0 1480
= 1 4977
subst 37774 4977 1745 5035 5032
subst 4989 1745 4977 37775 5023
mp 37772 37773 37776
intro 37777
mp 37765 37771 37778
intro 37779
subst 37761 0 0 37016 37780
subst 11600 274 4686 37753 37781
mp 37728 37750 37782
= 37313 37721
imp 37784 89
all 37785
imp 37786 89
imp 37787 89
all 37788
imp 37789 89
spec 37336 4686 37337
spec 37247 51 37260
mp 314 37792 1480
mp 37790 37791 37793
mp 37720 37783 37794
mp 37700 37712 37795
mp 410 1480 37796
intro 37797
dne 37798
intro 37799
intro 37800
intro 37801
mp 314 37802 37271
mp 422 1480 37803
intro 37804
= 11577 413
imp 37806 89
all 37807
imp 37808 89
imp 37809 89
all 37810
imp 37811 89
spec 37709 2793 37710
mp 37131 37813 1480
+ 4471 286
= 37815 413
imp 37816 89
all 37817
imp 37818 89
imp 37819 89
all 37820
imp 37821 89
+ 4471 288
= 11577 37823
imp 37824 89
all 37825
imp 37826 89
imp 37827 89
all 37828
imp 37829 89
= 37815 576
imp 37831 89
all 37832
imp 37833 89
imp 37834 89
all 37835
imp 37836 89
imp 37837 11600
imp 37830 37838
spec 37747 4471 37748
spec 37839 2793 37840
= 1 4471
subst 37842 4471 1745 4478 4477
subst 1856 1745 4471 37843 1881
subst 11600 274 4471 37844 37781
mp 37830 37841 37845
= 37410 37823
imp 37847 89
all 37848
imp 37849 89
imp 37850 89
all 37851
imp 37852 89
spec 37433 4471 37434
spec 37347 273 37348
mp 305 37855 1480
mp 37853 37854 37856
mp 37822 37846 37857
mp 37812 37814 37858
intro 37859
intro 37860
mp 422 1480 37861
intro 37862
mp 306 37805 37863
intro 37864
dne 37865
intro 37866
mp 315 37867 37365
mp 422 1480 37868
intro 37869
= 11577 393
imp 37871 89
all 37872
imp 37873 89
imp 37874 89
all 37875
imp 37876 89
spec 37709 4461 37710
mp 37131 37878 1480
= 10528 393
imp 37880 89
all 37881
imp 37882 89
imp 37883 89
all 37884
imp 37885 89
= 11577 10529
imp 37887 89
all 37888
imp 37889 89
imp 37890 89
all 37891
imp 37892 89
= 10528 576
imp 37894 89
all 37895
imp 37896 89
imp 37897 89
all 37898
imp 37899 89
imp 37900 11600
imp 37893 37901
spec 37747 2830 37748
spec 37902 4461 37903
= 1 2830
refl 2830
law 37906
subst 37905 2830 0 2921 37907
subst 296 0 0 37016 11700
subst 11600 0 2830 37908 37909
mp 37893 37904 37910
= 37213 10529
imp 37912 89
all 37913
imp 37914 89
imp 37915 89
all 37916
imp 37917 89
spec 37235 2830 37236
spec 37444 0 37445
mp 296 37920 1480
mp 37918 37919 37921
mp 37886 37911 37922
mp 37877 37879 37923
mp 400 1480 37924
intro 37925
dne 37926
intro 37927
mp 422 1480 37928
intro 37929
mp 297 37870 37930
intro 37931
dne 37932
intro 37933
mp 316 37934 37459
mp 422 1480 37935
intro 37936
mp 37132 37693 37937
intro 37938
dne 37939
intro 37940
spec 316 5 1480
mp 37149 37941 37942
gen 37943
gen 37944
mp 424 37124 37945
intro 37946
+ 611 1092
= 37948 926
imp 37949 89
all 37950
imp 37951 89
spec 35510 5 1480
spec 37950 1 1480
= 37948 1
+ 320 17
+ 31965 117
= 37957 1
+ 322 17
+ 31969 117
= 37960 1
= 1 1173
= 1173 1
= 1173 31035
refl 378
law 37965
subst 37964 377 483 25929 37966
subst 37963 484 36371 36395 37967
subst 37963 36371 36367 36391 37968
subst 37962 378 36367 37969 37966
+ 32041 17
+ 32043 117
= 37972 1
+ 30467 377
+ 30868 559
= 37975 30905
refl 37974
law 37977
subst 37976 377 483 25929 37978
+ 32043 1
+ 30868 133
= 37980 37981
spec 30941 117 30942
spec 37982 17 37983
subst 37973 37974 36367 37979 37984
= 37960 4747
refl 37959
law 37987
subst 37986 322 32041 32086 37988
subst 37961 37971 36367 37985 37989
subst 37961 36367 378 37970 37990
= 37957 4747
refl 37956
law 37993
subst 37992 320 322 1480 37994
subst 37958 37959 378 37991 37995
= 1 37957
+ 32100 17
+ 32102 117
= 37999 1
+ 30708 138
+ 30553 611
= 38002 30949
refl 38001
law 38004
subst 38003 138 481 32755 38005
+ 32102 1
+ 30553 863
= 38007 38008
+ 32144 1
= 38010 30995
all 38011
spec 23 30708 1480
spec 38012 132 38013
spec 38009 17 38014
subst 38000 38001 36409 38006 38015
subst 37992 320 32100 32161 37994
subst 37958 37998 36409 38016 38017
subst 37997 37956 36409 38018 37994
= 37948 31594
refl 376
law 38021
subst 38020 138 481 32755 38022
subst 37955 482 36420 36436 38023
subst 37955 36420 36409 36432 38024
subst 37955 36409 37956 38019 38025
subst 37955 37956 378 37996 38026
mp 379 37954 38027
intro 38028
mp 37952 37953 38029
intro 38030
mp 35512 1480 38031
intro 38032
gen 38033
mp 325 1480 38034
intro 38035
dne 38036
mp 35504 1480 38037
intro 38038
gen 38039
mp 328 1480 38040
intro 38041
dne 38042
intro 38043
gen 38044
gen 38045
gen 38046
gen 38047
mp 390 37947 38048
intro 38049
= 330 35795
imp 38051 89
all 38052
imp 38053 89
imp 38054 89
all 38055
imp 38056 89
+ 318 593
= 31969 38058
imp 38059 89
all 38060
imp 38061 89
imp 38062 89
all 38063
imp 38064 89
spec 38063 1 1480
= 355 353
spec 38052 5 1480
+ 132 1095
= 1 38069
refl 353
law 38071
subst 38070 353 355 1480 38072
mp 38067 38068 38073
intro 38074
mp 38054 38066 38075
intro 38076
mp 38065 1480 38077
intro 38078
gen 38079
mp 358 1480 38080
intro 38081
dne 38082
mp 38057 1480 38083
intro 38084
gen 38085
mp 361 1480 38086
intro 38087
dne 38088
intro 38089
gen 38090
gen 38091
gen 38092
mp 375 38050 38093
intro 38094
= 592 35804
imp 38096 89
all 38097
imp 38098 89
imp 38099 89
all 38100
imp 38101 89
+ 132 29663
= 33079 38103
imp 38104 89
all 38105
imp 38106 89
imp 38107 89
all 38108
imp 38109 89
+ 318 29661
= 38111 38103
imp 38112 89
all 38113
imp 38114 89
imp 38115 89
all 38116
+ 318 952
= 33105 38118
imp 38119 89
all 38120
imp 38121 89
imp 38122 89
all 38123
imp 38124 89
+ 633 27966
+ 590 28015
= 38126 38127
imp 38128 89
all 38129
imp 38130 89
imp 38131 89
all 38132
imp 38133 89
* 633 138
+ 634 38135
= 38136 38118
imp 38137 89
all 38138
imp 38139 89
spec 38132 140 1480
* 634 140
+ 590 38142
* 634 25
+ 132 38144
= 38143 38145
spec 38138 25 1480
= 38136 1
+ 36475 29661
+ 634 1146
+ 38150 29191
= 38151 1
+ 318 1100
+ 38153 29661
+ 590 29143
+ 38155 29191
= 38156 1
+ 38111 1100
+ 590 29191
+ 38159 29143
= 38160 1
+ 38103 1100
+ 33175 29143
= 38163 1
* 1 634
+ 30557 132
+ 38165 38166
* 633 140
+ 318 38168
= 1 38169
= 38169 1
+ 38165 30557
+ 132 38172
* 5 633
+ 38174 30579
+ 318 38175
= 38176 1
+ 132 30557
+ 38165 38178
+ 318 30579
+ 38174 38180
+ 38174 1
= 38181 38182
spec 2743 30557 2744
refl 38179
law 38185
subst 38183 38178 38166 38184 38186
+ 318 38182
+ 38174 863
= 38188 38189
spec 2510 38165 2511
spec 38190 30557 38191
subst 38177 38179 38167 38187 38192
= 38169 863
= 38168 1
* 634 42
* 633 538
= 38197 1
+ 29663 1100
+ 949 29143
= 38200 1
+ 38165 1100
+ 38174 29143
= 38203 38182
* 1 633
= 952 38205
spec 66 634 1480
spec 38206 17 38207
refl 38202
law 38209
subst 38204 1100 30557 38208 38210
+ 1 29143
= 38200 38212
spec 38206 1 38207
refl 38199
law 38215
subst 38213 29663 38165 38214 38216
subst 38201 38202 38172 38211 38217
* 633 8
+ 949 952
= 38219 38220
* 628 8
+ 27966 28015
= 38222 38223
all 38224
spec 74 634 1480
spec 38225 1 38226
spec 38221 17 38227
subst 38198 38199 38172 38218 38228
= 38168 952
refl 38144
law 38231
subst 38230 25 42 4778 38232
subst 38195 38196 38172 38229 38233
refl 38145
law 38235
subst 38194 38144 38172 38234 38236
subst 38171 38173 38167 38193 38237
subst 38170 38145 38167 38238 38236
+ 38165 132
+ 38240 30557
+ 38174 318
+ 38242 30579
= 38243 1
+ 38242 1
= 38245 38189
* 17 628
+ 38247 5
+ 38248 1
+ 38247 8
= 38249 38250
all 38251
spec 23 38165 1480
spec 38252 132 38253
spec 38246 30557 38254
subst 38244 38179 38167 38187 38255
+ 38240 1100
+ 38242 29143
= 38258 38245
refl 38257
law 38260
subst 38259 1100 30557 38208 38261
= 38163 38212
= 33175 1
+ 132 38165
spec 2743 38165 2744
= 33175 863
refl 38103
law 38268
subst 38267 29663 38165 38214 38269
subst 38264 38265 38240 38266 38270
refl 38162
law 38272
subst 38263 38103 38240 38271 38273
subst 38164 38257 38241 38262 38274
subst 38164 38241 38167 38256 38275
subst 38164 38167 38145 38239 38276
= 38160 38212
refl 38158
law 38279
subst 38278 38111 38103 1480 38280
subst 38161 38162 38145 38277 38281
* 5 634
+ 30557 318
+ 38283 38284
= 1 38160
+ 38283 318
+ 38287 30557
* 17 633
+ 38289 590
+ 38290 30579
= 38291 1
+ 318 30557
+ 38283 38293
+ 590 30579
+ 38289 38295
+ 38289 1
= 38296 38297
spec 2894 30557 2895
refl 38294
law 38300
subst 38298 38293 38284 38299 38301
+ 38290 1
+ 38289 2507
= 38303 38304
* 117 628
+ 38306 5
+ 38307 1
+ 38306 8
= 38308 38309
all 38310
spec 23 38283 1480
spec 38311 318 38312
spec 38305 30557 38313
subst 38292 38294 38285 38302 38314
+ 38287 1100
+ 38290 29143
= 38317 38303
refl 38316
law 38319
subst 38318 1100 30557 38208 38320
= 38159 1
+ 318 38283
spec 2894 38283 2895
= 38159 2507
spec 38206 5 38207
refl 38111
law 38327
subst 38325 29661 38283 38326 38328
subst 38322 38323 38287 38324 38329
subst 38278 38111 38287 38330 38280
subst 38161 38316 38288 38321 38331
subst 38161 38288 38285 38315 38332
subst 38286 38158 38285 38333 38280
+ 38284 38283
+ 30579 590
+ 38336 38289
= 38337 1
+ 30557 38287
+ 30579 38297
+ 30579 1
+ 38289 38341
= 38340 38342
+ 30607 8
+ 30607 1
+ 5 38345
= 38344 38346
all 38347
spec 34 30557 1480
spec 38348 38283 38349
spec 38343 318 38350
+ 30557 38323
+ 590 38289
+ 30579 38353
= 38354 38341
refl 38352
law 38356
subst 38355 38323 38287 38324 38357
+ 38336 1
+ 30579 2507
= 38359 38360
+ 30607 5
+ 38362 1
= 38363 38344
all 38364
spec 23 30557 1480
spec 38365 318 38366
spec 38361 38283 38367
subst 38338 38352 38339 38358 38368
subst 38338 38339 38285 38351 38369
+ 38284 29661
+ 38336 29191
= 38372 38359
refl 38371
law 38374
subst 38373 29661 38283 38326 38375
+ 1 29191
= 38156 38377
= 38155 1
= 38155 2507
refl 38153
law 38381
subst 38380 1100 30557 38208 38382
subst 38379 38293 38284 38299 38383
refl 38154
law 38385
subst 38378 38153 38284 38384 38386
subst 38157 38371 38335 38376 38387
subst 38157 38335 38285 38370 38388
subst 38157 38285 38158 38334 38389
subst 38157 38158 38145 38282 38390
= 38151 38377
refl 38149
law 38393
subst 38392 36475 38153 1480 38394
subst 38152 38154 38145 38391 38395
+ 30552 590
+ 38283 38397
= 1 38151
+ 38397 38283
+ 30583 634
+ 38401 38289
= 38402 1
+ 38283 590
+ 30552 38404
+ 30583 38297
+ 30583 1
+ 38289 38407
= 38406 38408
+ 30611 8
+ 30611 1
+ 5 38411
= 38410 38412
all 38413
spec 34 30552 1480
spec 38414 38283 38415
spec 38409 590 38416
+ 590 38283
+ 30552 38418
+ 634 38289
+ 30583 38420
= 38421 38407
spec 2597 38283 2598
refl 38419
law 38424
subst 38422 38418 38404 38423 38425
+ 38401 1
+ 30583 2595
= 38427 38428
+ 30611 5
+ 38430 1
= 38431 38410
all 38432
spec 23 30552 1480
spec 38433 590 38434
spec 38429 38283 38435
subst 38403 38419 38405 38426 38436
subst 38403 38405 38398 38417 38437
+ 38397 29661
+ 38401 29191
= 38440 38427
refl 38439
law 38442
subst 38441 29661 38283 38326 38443
= 38150 1
+ 590 30552
spec 2597 30552 2598
= 38150 2595
spec 38206 117 38207
refl 36475
law 38450
subst 38448 1091 30552 38449 38451
subst 38445 38446 38397 38447 38452
subst 38392 36475 38397 38453 38394
subst 38152 38439 38400 38444 38454
subst 38152 38400 38398 38438 38455
subst 38399 38149 38398 38456 38394
+ 38283 30552
+ 590 38458
+ 38289 30583
+ 634 38460
= 38461 1
+ 38283 38446
+ 634 30583
+ 38289 38464
= 38465 38297
refl 38463
law 38467
subst 38466 38446 38397 38447 38468
+ 634 38297
+ 38289 2595
= 38470 38471
spec 2610 38283 2611
spec 38472 30552 38473
subst 38462 38463 38398 38469 38474
= 38136 2595
= 38135 1
* 634 538
* 633 481
= 38479 1
+ 29661 1091
+ 29191 1146
= 38482 1
+ 38283 1091
+ 38289 1146
= 38485 38297
refl 38484
law 38487
subst 38486 1091 30552 38449 38488
+ 1 1146
= 38482 38490
refl 38481
law 38492
subst 38491 29661 38283 38326 38493
subst 38483 38484 38458 38489 38494
* 633 25
+ 29191 952
= 38496 38497
spec 38225 5 38226
spec 38498 117 38499
subst 38480 38481 38458 38495 38500
= 38135 952
refl 38142
law 38503
subst 38502 140 538 4821 38504
subst 38477 38478 38458 38501 38505
refl 38143
law 38507
subst 38476 38142 38458 38506 38508
subst 38148 38459 38398 38475 38509
subst 38148 38398 38149 38457 38510
subst 38148 38149 38145 38396 38511
mp 38146 38147 38512
intro 38513
mp 38140 38141 38514
intro 38515
mp 38134 1480 38516
intro 38517
gen 38518
mp 38114 1480 38519
intro 38520
dne 38521
mp 38125 1480 38522
intro 38523
gen 38524
mp 38117 1480 38525
intro 38526
dne 38527
mp 38110 1480 38528
intro 38529
gen 38530
mp 325 1480 38531
intro 38532
dne 38533
mp 38102 1480 38534
intro 38535
gen 38536
mp 328 1480 38537
intro 38538
dne 38539
intro 38540
intro 38541
gen 38542
gen 38543
gen 38544
gen 38545
mp 351 38095 38546
intro 38547
+ 286 1
= 38549 17
imp 38550 89
imp 278 38551
imp 38552 89
imp 38553 89
all 38554
imp 38555 89
imp 38556 89
all 38557
spec 268 1 1480
spec 267 274 38559
mp 1606 38560 4481
imp 37707 89
imp 37479 89
imp 38563 37163
imp 38562 38564
+ 117 1733
= 38566 307
imp 38567 89
all 38568
imp 38569 89
spec 37161 0 1480
+ 17 1733
= 38572 1612
spec 38568 5 1480
= 38566 1
+ 1323 5
= 38576 1
+ 286 273
+ 1323 273
= 38579 1
+ 51 26444
+ 51 38581
+ 273 1323
= 1 38583
= 38583 1
+ 1578 26444
spec 1756 26444 1763
+ 1578 1323
= 38588 1754
refl 37284
law 38590
subst 38589 286 26444 27465 38591
= 38583 27469
refl 1612
law 38594
subst 38593 273 1578 1596 38595
subst 38585 37284 38586 38592 38596
subst 38585 38586 38582 38587 38597
subst 38584 1612 38582 38598 38595
+ 26444 1578
+ 25837 1578
= 38601 1
+ 51 26443
+ 51 38603
+ 5 38604
+ 51 25836
+ 51 38606
+ 17 38607
= 38608 1
+ 5 38603
+ 51 38610
+ 17 38606
+ 51 38612
= 38613 221
+ 17 221
+ 51 25
= 38615 38616
spec 26467 51 26468
spec 38617 26443 38618
refl 38611
law 38620
subst 38614 38610 38581 38619 38621
spec 38617 38603 38618
subst 38609 38611 38582 38622 38623
+ 26443 1578
+ 5 38625
+ 25836 1578
+ 17 38627
= 38628 25
= 38627 1
+ 51 1757
+ 5 38631
+ 17 4701
= 38633 1
+ 5 1757
+ 51 38635
+ 17 4700
+ 51 38637
= 38638 221
spec 38617 5 38618
refl 38636
law 38641
subst 38639 38635 38603 38640 38642
spec 38617 1757 38618
subst 38634 38636 38604 38643 38644
+ 5 1578
+ 5 38646
+ 17 4737
= 38648 25
= 4737 1
+ 5 51
+ 51 38651
= 4743 221
spec 27861 51 27862
refl 38652
law 38655
subst 38653 38651 1757 38654 38656
spec 38617 51 38618
subst 38650 38652 38631 38657 38658
refl 38647
law 38660
subst 38649 38646 38631 38659 38661
spec 27680 1578 27681
subst 38630 38647 38632 38662 38663
subst 38630 38632 38604 38645 38664
refl 38626
law 38666
subst 38629 38625 38604 38665 38667
spec 27688 1578 27689
subst 38602 38626 38605 38668 38669
subst 38602 38605 38582 38624 38670
+ 26444 273
+ 25837 273
= 38673 27686
refl 38672
law 38675
subst 38674 273 1578 1596 38676
= 38579 2793
refl 38578
law 38679
subst 38678 286 26444 27465 38680
subst 38580 38672 38600 38677 38681
subst 38580 38600 38582 38671 38682
subst 38580 38582 1612 38599 38683
+ 1323 1
= 38685 38579
subst 35907 1 273 1480 35920
subst 38686 273 1 38687 38680
subst 38577 38578 1612 38684 38688
= 1 38576
refl 38549
law 38691
subst 38690 38549 17 1480 38692
subst 36124 38549 1612 38689 38693
= 38566 118
refl 38572
law 38696
subst 38695 1733 0 1913 38697
subst 38575 392 17 34577 38698
subst 38575 17 1612 38694 38699
mp 38573 38574 38700
intro 38701
mp 38570 38571 38702
intro 38703
intro 38704
intro 38705
intro 38706
mp 280 1480 1480
mp 281 38707 38708
mp 38565 1480 38709
intro 38710
= 38566 298
imp 38712 89
all 38713
imp 38714 89
spec 37477 0 1480
= 38572 11768
spec 38713 5 1480
+ 286 51
+ 1323 51
= 38720 1
+ 51 1323
= 1 38722
= 38722 221
refl 11768
law 38725
subst 38724 286 26444 27465 38726
subst 38723 11768 38581 38727 38726
+ 26444 51
+ 25837 51
= 38730 1
+ 26443 51
+ 5 38732
+ 25836 51
+ 17 38734
= 38735 25
= 38734 1
+ 5 38651
+ 17 402
= 38739 25
refl 38738
law 38741
subst 38740 38651 1757 38654 38742
spec 27680 51 27681
subst 38737 38738 38635 38743 38744
subst 38737 38635 38603 38640 38745
refl 38733
law 38747
subst 38736 38732 38603 38746 38748
spec 27688 51 27689
subst 38731 38733 38610 38749 38750
subst 38731 38610 38581 38619 38751
= 38720 4789
refl 38719
law 38754
subst 38753 286 26444 27465 38755
subst 38721 38729 38581 38752 38756
subst 38721 38581 11768 38728 38757
= 38685 38720
subst 35907 1 51 1480 35920
subst 38759 51 1 38760 38755
subst 38577 38719 11768 38758 38761
subst 36124 38549 11768 38762 38693
subst 38575 17 11768 38763 38699
mp 38717 38718 38764
intro 38765
mp 38715 38716 38766
intro 38767
mp 37479 1480 38768
intro 38769
dne 38770
intro 38771
intro 38772
mp 38565 1480 38773
intro 38774
mp 280 38711 38775
intro 38776
dne 38777
intro 38778
mp 197 1480 1480
mp 282 38779 38780
mp 38565 1480 38781
intro 38782
= 38566 289
imp 38784 89
all 38785
imp 38786 89
spec 37705 0 1480
= 38572 11577
spec 38785 5 1480
+ 286 0
+ 1323 0
= 38792 1
= 1 27429
= 27429 1
subst 38795 27427 26444 27428 27468
subst 38794 11577 26444 38796 27467
= 38792 4461
refl 38791
law 38799
subst 38798 286 26444 27465 38800
subst 38793 34051 26444 34053 38801
subst 38793 26444 11577 38797 38802
= 38685 38792
subst 38804 0 1 36132 38800
subst 38577 38791 11577 38803 38805
subst 36124 38549 11577 38806 38693
subst 38575 17 11577 38807 38699
mp 38789 38790 38808
intro 38809
mp 38787 38788 38810
intro 38811
mp 37707 1480 38812
intro 38813
dne 38814
intro 38815
mp 38565 1480 38816
intro 38817
mp 197 38783 38818
intro 38819
dne 38820
intro 38821
spec 284 1 1480
mp 278 38823 1480
mp 283 38822 38824
intro 38825
mp 38550 1480 1480
intro 38827
intro 38828
mp 38552 1480 38829
intro 38830
dne 38831
mp 38550 38826 38832
intro 38833
mp 278 1480 1480
intro 38835
intro 38836
mp 38552 1480 38837
intro 38838
dne 38839
mp 278 38834 38840
intro 38841
mp 38553 38842 1480
mp 38565 1480 38843
intro 38844
gen 38845
mp 38555 1480 38846
intro 38847
dne 38848
mp 37149 1480 38849
intro 38850
gen 38851
mp 38558 38561 38852
intro 38853
dne 38854
gen 38855
mp 317 38548 38856
intro 38857
= 11763 5
imp 38859 89
all 38860
imp 38861 89
= 8 273
imp 38863 89
all 38864
imp 38865 89
spec 218 273 36969
spec 271 1 1480
spec 270 273 38868
mp 278 38869 1480
mp 38866 38867 38870
imp 11783 89
imp 38872 38862
imp 225 38873
spec 215 51 1480
spec 38874 1 38875
mp 225 38876 37020
subst 279 51 1 1480 12353
mp 279 1480 38878
intro 38879
mp 38872 38877 38880
mp 38862 38871 38881
intro 38882
intro 38883
mp 283 1480 38884
intro 38885
mp 279 1480 1480
intro 38887
dne 38888
intro 38889
intro 38890
mp 283 1480 38891
intro 38892
mp 280 38886 38893
intro 38894
dne 38895
mp 283 1480 38896
intro 38897
mp 196 1480 1480
intro 38899
dne 38900
intro 38901
mp 283 1480 38902
intro 38903
mp 197 38898 38904
intro 38905
dne 38906
intro 38907
gen 38908
mp 285 38858 38909
intro 38910
+ 402 1
= 38912 38651
imp 38913 89
all 38914
imp 38915 89
= 2666 18
imp 38917 89
all 38918
imp 38919 89
imp 38920 35944
all 38921
spec 171 5 1480
spec 38922 1 38923
spec 169 51 38924
= 174 38651
imp 38926 89
all 38927
imp 38928 89
= 38912 173
imp 38930 89
all 38931
imp 38932 89
+ 4744 1
= 38934 233
imp 38935 89
all 38936
imp 38937 89
= 38934 5
imp 38939 89
all 38940
imp 38941 89
imp 35757 38942
imp 38938 38943
+ 1547 1
= 38945 17
imp 38946 89
all 38947
imp 38948 89
= 38945 5
imp 38950 89
all 38951
imp 38952 89
imp 113 38953
imp 38949 38954
all 38955
spec 130 38651 1480
spec 38956 6 38957
spec 38944 4789 38958
= 38651 6
= 402 1
imp 38961 38942
spec 115 38651 1480
spec 38962 6 38963
= 1 173
= 173 1
= 1 402
s 33409
s 392
= 38969 198
refl 38968
law 38971
subst 38970 33409 5 33411 38972
addS 5 0
law 38974
subst 38961 38968 6 38973 38975
refl 38651
law 38977
subst 38967 38651 6 38976 38978
subst 38966 38651 1757 38654 38979
refl 6
law 38981
subst 38965 6 1757 38980 38982
subst 38961 1757 6 38983 38654
mp 38960 38964 38984
mp 38933 38959 38985
= 7 38651
imp 38987 89
all 38988
imp 38989 89
= 35724 173
imp 38991 89
all 38992
imp 38993 89
imp 191 35757
imp 38994 38995
spec 35772 198 35773
spec 38996 4789 38997
mp 178 38998 1480
= 198 4789
= 6 1
imp 39001 191
spec 115 198 1480
spec 39002 4789 39003
= 1 38651
spec 15 1 1480
spec 14 51 39006
refl 4789
law 39008
subst 39005 4789 221 39007 39009
= 38651 1
s 4461
= 38968 198
add0 1
law 39014
refl 39012
law 39016
subst 39013 4461 1 39015 39017
addS 1 0
law 39019
subst 39011 39012 198 39018 39020
subst 39005 4789 198 39021 39009
subst 39001 4789 221 39007 39022
subst 39001 221 4789 39010 39023
mp 39000 39004 39024
mp 38990 38999 39025
mp 38929 38986 39026
mp 38916 38925 39027
intro 39028
gen 39029
gen 39030
mp 272 38911 39031
intro 39032
spec 226 1 1480
mp 225 39034 1480
= 7 132
imp 39036 89
all 39037
imp 39038 89
= 36978 132
imp 39040 89
imp 39039 39041
imp 39042 89
imp 39043 89
all 39044
imp 39045 89
imp 39046 89
all 39047
imp 39048 89
= 256 318
imp 39050 89
imp 255 39051
imp 39052 89
imp 39053 89
all 39054
imp 39055 89
imp 39056 89
all 39057
imp 39058 89
= 1 17
refl 5
law 39061
subst 39060 5 198 1480 39062
= 7 173
imp 39064 89
all 39065
imp 39066 89
* 173 1
+ 39068 5
= 39069 132
imp 39070 89
all 39071
imp 39072 89
imp 39073 89
imp 39067 39074
imp 39075 89
imp 39076 89
all 39077
spec 250 1 1480
spec 249 17 39079
= 7 35760
imp 39081 89
all 39082
imp 39083 89
* 233 5
+ 39085 1
= 39086 318
imp 39087 89
imp 39084 39088
imp 39089 89
imp 39090 89
all 39091
imp 39092 89
imp 39093 89
all 39094
imp 39095 89
s 318
= 7 39097
imp 39098 89
all 39099
imp 39100 89
* 35760 5
+ 39102 1
= 39103 590
imp 39104 89
imp 39101 39105
imp 39106 89
imp 39107 89
all 39108
imp 39109 89
imp 39110 89
all 39111
imp 39112 89
spec 39111 1 1480
= 174 233
imp 39115 89
all 39116
imp 39117 89
imp 39118 39071
imp 39119 89
spec 39091 5 1480
mp 39118 1480 1480
mp 39070 39122 1480
intro 39123
mp 39120 39121 39124
intro 39125
mp 39093 39114 39126
intro 39127
mp 39113 1480 39128
intro 39129
gen 39130
mp 39072 1480 39131
intro 39132
dne 39133
intro 39134
mp 39073 1480 1480
intro 39136
intro 39137
mp 39075 1480 39138
intro 39139
dne 39140
mp 39073 39135 39141
intro 39142
mp 39067 1480 1480
intro 39144
intro 39145
mp 39075 1480 39146
intro 39147
dne 39148
mp 39067 39143 39149
intro 39150
mp 39076 39151 1480
mp 39096 1480 39152
intro 39153
gen 39154
mp 39078 39080 39155
intro 39156
dne 39157
subst 39059 198 5 39063 39158
mp 39049 1480 39159
intro 39160
gen 39161
mp 201 39035 39162
intro 39163
dne 39164
intro 39165
gen 39166
gen 39167
mp 269 39033 39168
intro 39169
= 239 173
imp 39171 89
all 39172
imp 39173 89
imp 39174 89
imp 237 39175
imp 39176 89
imp 39177 89
all 39178
imp 39179 89
imp 249 39180
all 39181
= 39069 0
imp 39183 89
all 39184
imp 39185 89
imp 39186 89
imp 39067 39187
imp 39188 89
imp 39189 89
all 39190
imp 39191 89
ind 249
+ 58 0
= 39194 0
imp 39195 89
all 39196
imp 39197 89
imp 39198 89
imp 231 39199
imp 39200 89
spec 39190 0 1480
spec 231 1 1480
mp 231 1480 39203
* 198 0
+ 39205 0
= 39206 0
spec 39196 0 1480
* 6 0
+ 39209 0
= 39210 1
mul0 198
law 39212
add0 39205
law 39214
subst 39211 39205 0 39213 39215
mp 39207 39208 39216
intro 39217
mp 39198 39204 39218
intro 39219
mp 39201 39202 39220
intro 39221
mp 39192 39193 39222
* 35760 1
+ 39224 5
= 39225 233
imp 39226 89
all 39227
imp 39228 89
imp 39229 89
imp 39084 39230
imp 39231 89
imp 39232 89
all 39233
imp 39234 89
mp 243 1480 1480
intro 39236
intro 39237
mp 245 1480 39238
intro 39239
dne 39240
* 39097 1
+ 39242 5
= 39243 35760
imp 39244 89
all 39245
imp 39246 89
imp 39247 89
imp 39101 39248
imp 39249 89
imp 39250 89
all 39251
imp 39252 89
= 6 233
imp 39254 89
s 173
+ 39256 1
= 39257 35760
imp 39258 89
all 39259
imp 39260 89
+ 39224 173
= 39262 233
imp 39263 89
all 39264
imp 39265 89
imp 39266 89
imp 39261 39267
imp 39268 89
spec 39251 6 1480
= 174 35760
imp 39271 89
all 39272
imp 39273 89
imp 38966 89
s 233
+ 39276 1
= 39277 5
imp 39278 89
all 39279
imp 39280 89
imp 39275 39281
imp 35757 39282
spec 215 6 1480
spec 39283 233 39284
mp 39274 39285 1480
mp 39255 39286 1480
mp 39261 1480 39287
+ 238 6
= 39289 173
spec 39264 1 1480
+ 39102 173
= 39292 1
s 239
+ 39102 17
s 39295
= 39296 198
refl 39294
law 39298
subst 39297 239 17 1480 39299
addS 238 5
law 39301
subst 39293 39294 173 39300 39302
mp 39290 39291 39303
intro 39304
mp 39266 39288 39305
intro 39306
mp 39269 39270 39307
intro 39308
mp 39253 1480 39309
intro 39310
= 221 35760
imp 39312 89
all 39313
imp 39314 89
+ 39224 0
= 39316 233
imp 39317 89
all 39318
imp 39319 89
imp 39320 89
imp 39315 39321
imp 39322 89
spec 39251 0 1480
spec 231 117 1480
mp 39315 1480 39325
* 233 198
+ 39327 0
= 39328 173
spec 39318 198 1480
* 35760 6
+ 39331 0
= 39332 1
+ 238 233
+ 39102 35760
= 39335 1
+ 64 1
+ 64 173
= 39337 39338
= 1 35760
subst 38965 6 233 1480 38982
refl 233
law 39342
subst 39340 233 6 39341 39343
+ 58 6
refl 39345
law 39346
subst 39339 6 233 39344 39347
subst 39336 39289 173 39303 39348
mulS 233 1
law 39350
add0 39327
law 39352
subst 39333 39327 39334 39351 39353
subst 39333 39334 173 39349 39354
mp 39329 39330 39355
intro 39356
mp 39320 39326 39357
intro 39358
mp 39323 39324 39359
intro 39360
mp 39253 1480 39361
intro 39362
mp 39255 39311 39363
intro 39364
dne 39365
mp 39253 1480 39366
intro 39367
gen 39368
mp 242 39241 39369
intro 39370
dne 39371
intro 39372
mp 237 1480 1480
intro 39374
intro 39375
mp 245 1480 39376
intro 39377
dne 39378
mp 237 39373 39379
mp 39235 1480 39380
intro 39381
gen 39382
mp 248 1480 39383
intro 39384
dne 39385
intro 39386
gen 39387
mp 39182 39223 39388
gen 39389
mp 251 39170 39390
intro 39391
imp 102 231
spec 180 0 1480
spec 39393 1 39394
mp 102 39395 36972
gen 39396
mp 232 39392 39397
intro 39398
spec 203 1 1480
spec 1575 1 1576
mp 225 39401 1480
mp 1573 39402 36132
intro 39403
mp 197 39400 39404
intro 39405
gen 39406
mp 227 39399 39407
intro 39408
spec 35772 1 35773
spec 35834 5 39410
imp 35719 89
imp 39412 35757
imp 126 39413
spec 215 5 1480
spec 39414 1 39415
mp 113 39416 1480
mp 192 39417 1480
mp 191 39411 39418
mp 209 39419 1480
mp 35858 35859 39420
intro 39421
dne 39422
intro 39423
intro 39424
gen 39425
gen 39426
mp 220 39409 39427
intro 39428
mp 197 39400 1480
= 35761 117
imp 39431 89
all 39432
imp 39433 89
spec 39432 1 1480
+ 35760 5
= 39436 1
subst 4818 140 17 1480 4823
subst 36650 17 140 39438 36652
= 39436 133
+ 51 4747
+ 117 198
+ 132 6
= 1 39443
= 39443 1
+ 132 1757
= 39446 1
+ 51 864
= 39448 221
refl 2393
law 39450
subst 39449 118 4747 26111 39451
+ 132 221
+ 51 133
= 39453 39454
spec 2848 51 2849
spec 39455 1 39456
subst 39447 2393 39441 39452 39457
= 39443 133
refl 39442
law 39460
subst 39459 198 221 39023 39461
subst 39445 2392 39441 39458 39462
subst 39444 39442 39441 39463 39461
+ 4704 1
+ 51 132
+ 39466 5
= 39467 1
+ 39466 1
= 39469 39454
spec 1761 117 1762
spec 39470 1 39471
subst 39468 2393 39441 39452 39472
= 39436 13
= 35760 1
spec 4819 51 4820
= 1 1547
= 1547 1
s 3247
s 836
= 39480 198
add0 117
law 39482
refl 39479
law 39484
subst 39481 3247 117 39483 39485
addS 117 0
law 39487
subst 39478 39479 233 39486 39488
refl 4744
law 39490
subst 39477 4744 233 39489 39491
subst 39475 4744 4704 39476 39492
refl 35724
law 39494
subst 39474 233 4704 39493 39495
subst 39437 39465 39441 39473 39496
subst 39437 39441 39442 39464 39497
subst 39440 198 5 39063 39498
subst 39437 140 17 39439 39499
mp 35829 39435 39500
intro 39501
mp 39434 1480 39502
intro 39503
gen 39504
mp 201 39430 39505
intro 39506
dne 39507
mp 35832 1480 39508
intro 39509
= 117 118
subst 39511 0 1 36132 34593
subst 36124 25 5 1480 39512
mp 37 1480 39513
intro 39514
dne 39515
mp 35832 1480 39516
intro 39517
mp 197 39510 39518
intro 39519
dne 39520
mp 35832 1480 39521
intro 39522
gen 39523
mp 112 1480 39524
intro 39525
dne 39526
intro 39527
intro 39528
gen 39529
gen 39530
mp 216 39429 39531
intro 39532
imp 191 89
= 8 173
imp 39535 89
all 39536
imp 39537 89
imp 39534 39538
all 39539
imp 211 39540
all 39541
imp 102 89
imp 39543 443
all 39544
ind 211
mp 102 1480 36972
intro 39547
dne 39548
intro 39549
gen 39550
mp 39545 39546 39551
= 25 233
imp 39553 89
all 39554
imp 39555 89
= 8 35760
imp 39557 89
all 39558
imp 39559 89
spec 180 1 1480
spec 179 17 39561
imp 35753 89
= 8 132
imp 39564 89
all 39565
imp 39566 89
imp 39563 39567
spec 39568 1 1480
= 35761 6
imp 39570 89
all 39571
imp 39572 89
imp 35753 39573
spec 180 17 1480
spec 39574 1 39575
mp 126 39576 1480
subst 35769 198 5 39063 39577
mp 35832 1480 39578
intro 39579
mp 35890 39569 39580
mp 35718 39562 39581
subst 39560 198 5 39063 39582
mp 39556 1480 39583
intro 39584
gen 39585
mp 201 39430 39586
intro 39587
dne 39588
mp 39538 1480 39589
intro 39590
= 8 233
imp 39592 89
all 39593
imp 39594 89
spec 102 6 1480
subst 39595 0 1 36132 39596
mp 39538 1480 39597
intro 39598
mp 197 39591 39599
intro 39600
dne 39601
intro 39602
gen 39603
intro 39604
gen 39605
mp 39542 39552 39606
mp 212 39533 39607
intro 39608
= 198 0
imp 39610 89
= 6 198
imp 39612 89
all 39613
imp 39614 89
imp 39611 39615
imp 203 39616
all 39617
= 0 0
imp 39619 89
= 0 198
imp 39621 89
all 39622
imp 39623 89
imp 39620 39624
ind 203
mp 39619 1480 37016
intro 39627
dne 39628
intro 39629
mp 39625 39626 39630
= 198 198
spec 39613 1 1480
refl 198
law 39634
mp 39632 39633 39635
intro 39636
intro 39637
intro 39638
gen 39639
mp 39618 39631 39640
mp 204 39609 39641
intro 39642
mp 191 39411 1480
spec 115 1 1480
spec 114 5 39645
subst 39060 5 1 1480 39062
mp 35907 39646 39647
mp 209 39644 39648
mp 35858 35859 39649
intro 39650
intro 39651
gen 39652
gen 39653
mp 195 39643 39654
intro 39655
nz 1
law 39657
+ 5 198
= 39659 33409
+ 1 6
= 39661 4461
= 6 0
imp 39662 39663
+ 1 173
= 39665 13
= 173 5
imp 39666 39667
all 39668
spec 46 198 1480
spec 39669 0 39670
spec 39664 5 39671
+ 17 6
= 39673 1
+ 173 5
= 39675 1
subst 39676 5 33409 36224 1480
+ 51 13
= 1 39675
+ 4700 5
= 39680 1
+ 51 18
= 39682 221
refl 1759
law 39684
subst 39683 8 13 27863 39685
+ 4700 1
= 39687 38616
spec 1761 5 1762
spec 39688 1 39689
subst 39681 1759 39678 39686 39690
= 39675 13
refl 7
law 39693
subst 39692 6 1757 38980 39694
subst 39676 1758 39678 39691 39695
subst 39679 7 39678 39696 39694
+ 17 1757
= 39698 1
spec 38617 1 38618
subst 39699 1759 39678 39686 39700
= 39673 25
refl 39659
law 39703
subst 39702 198 221 39023 39704
subst 39674 2286 39678 39701 39705
subst 39674 39678 7 39697 39706
subst 39674 7 33409 39677 39707
mp 39660 39672 39708
mp 39610 39658 39709
mp 89 1480 39710
intro 39711
gen 39712
mp 184 1480 39713
intro 39714
dne 39715
intro 39716
gen 39717
mp 187 39656 39718
intro 39719
spec 38992 1 1480
+ 233 5
= 39722 198
subst 39060 5 25 36110 39062
= 39722 1
s 25
s 140
= 1 39727
= 39727 1
+ 42 51
+ 538 51
= 39731 1
+ 1 402
+ 5 4744
= 39734 8
refl 39733
law 39736
subst 39735 402 4700 4750 39737
spec 4765 51 4766
subst 39732 39733 4715 39738 39739
subst 39732 4715 4691 4720 39740
s 42
= 1 39731
s 11611
s 4825
= 39745 198
refl 39744
law 39747
subst 39746 11611 42 11613 39748
addS 42 0
law 39750
subst 39732 39744 39742 39749 39751
refl 39730
law 39753
subst 39743 39730 39742 39752 39754
= 39727 198
refl 39726
law 39757
subst 39756 25 42 4778 39758
subst 39729 39742 39730 39755 39759
subst 39729 39730 4691 39741 39760
subst 39728 39726 4691 39761 39758
+ 4704 5
= 39763 1
+ 51 140
= 39765 221
refl 38616
law 39767
subst 39766 25 42 4778 39768
= 39465 2393
spec 1761 17 1762
spec 39770 1 39771
subst 39764 38616 4691 39769 39772
= 39722 13
= 233 1
= 1 4744
= 4744 1
= 39479 198
refl 38969
law 39779
subst 39778 392 17 34577 39780
addS 17 0
law 39782
subst 39777 38969 173 39781 39783
refl 402
law 39785
subst 39776 402 173 39784 39786
subst 39775 402 4700 4750 39787
refl 174
law 39789
subst 39774 173 4700 39788 39790
subst 39725 39687 4691 39773 39791
subst 39725 4691 39726 39762 39792
subst 39723 25 5 39724 39793
mp 175 39721 39794
intro 39795
mp 38994 1480 39796
intro 39797
gen 39798
mp 112 1480 39799
intro 39800
dne 39801
intro 39802
gen 39803
gen 39804
mp 181 39720 39805
intro 39806
spec 135 1 1480
+ 118 5
= 39809 18
= 2666 118
= 864 117
imp 39811 39812
= 32770 8
= 645 5
imp 39814 39815
all 39816
spec 40 118 1480
spec 39817 17 39818
spec 39813 5 39819
+ 864 17
= 39821 1
+ 1 538
= 1 32727
= 32727 1
= 32743 1
+ 5 4747
spec 32 117 26469
= 32728 25
refl 2704
law 39830
subst 39829 118 4747 26111 39831
= 4830 2843
spec 26814 117 26815
spec 39833 1 39834
subst 39826 2704 39827 39832 39835
subst 39826 39827 39823 39828 39836
= 32727 13
refl 164
law 39839
subst 39838 140 538 4821 39840
subst 39825 4764 39823 39837 39841
subst 39824 164 39823 39842 39840
+ 4747 5
+ 26713 17
= 39845 1
+ 1 140
= 32936 8
refl 39847
law 39849
subst 39848 140 538 4821 39850
spec 27553 5 27554
subst 39846 39847 39823 39851 39852
= 39821 42
refl 39809
law 39855
subst 39854 118 4747 26111 39856
subst 39822 39844 39823 39853 39857
subst 39822 39823 164 39843 39858
subst 39822 164 18 1480 39859
mp 39810 39820 39860
mp 119 39808 39861
intro 39862
mp 137 1480 39863
intro 39864
gen 39865
mp 167 1480 39866
intro 39867
dne 39868
intro 39869
gen 39870
gen 39871
gen 39872
mp 172 39807 39873
intro 39874
+ 1102 1
= 39876 151
imp 39877 89
all 39878
imp 39879 89
+ 29715 1
= 39881 1102
imp 39882 89
all 39883
imp 39884 89
+ 31133 354
+ 1102 39886
= 39887 151
spec 39883 39886 1480
+ 30303 64
+ 29715 39890
= 39891 26019
= 1 318
= 1 656
refl 2187
law 39895
subst 39894 2187 132 1480 39896
refl 132
law 39898
subst 39893 132 2187 39897 39899
* 656 5
+ 30303 39901
+ 29715 39902
* 656 1
= 39903 39904
subst 34463 118 17 1480 31072
subst 36650 17 118 39906 36652
= 39903 1
+ 31133 30302
+ 30467 39909
+ 64 39910
* 2187 118
* 656 864
= 1 39913
= 39913 1
* 2698 4747
* 2694 26713
= 39917 1
+ 64 31133
+ 30467 30302
+ 39919 39920
+ 31395 30303
+ 30868 30145
+ 39922 39923
= 39924 1
+ 31133 39920
+ 64 39926
+ 30303 39923
+ 31395 39928
+ 31395 1
= 39929 39930
spec 31239 30302 31245
refl 39927
law 39933
subst 39931 39926 39910 39932 39934
+ 39922 1
+ 31395 31186
= 39936 39937
+ 31405 5
+ 39939 1
+ 31405 8
= 39940 39941
all 39942
spec 23 64 1480
spec 39943 31133 39944
spec 39938 39920 39945
subst 39925 39927 39911 39935 39946
* 5 4747
* 318 4747
+ 39948 39949
* 17 26713
* 590 26713
+ 39951 39952
= 39953 1
+ 39919 39949
+ 39922 39952
= 39956 39936
= 39952 1
+ 321 1102
+ 591 29715
= 39960 1
+ 30467 1102
+ 30868 29715
= 39963 30905
refl 39962
law 39965
subst 39964 1102 30302 30539 39966
+ 1 29715
= 39960 39968
refl 39959
law 39970
subst 39969 321 30467 31031 39971
subst 39961 39962 39920 39967 39972
* 590 8
+ 591 593
= 39974 39975
spec 36921 1 36922
spec 39976 117 39977
subst 39958 39959 39920 39973 39978
refl 39955
law 39980
subst 39957 39949 39920 39979 39981
+ 1 39952
= 39953 39983
= 39951 1
+ 59 31133
+ 69 30303
= 39987 31187
= 70 27460
spec 66 5 1480
spec 39989 1 39990
refl 39986
law 39992
subst 39988 59 64 39991 39993
* 117 8
+ 153 446
= 39995 39996
all 39997
spec 74 5 1480
spec 39998 1 39999
spec 72 117 40000
subst 39985 39986 39919 39994 40001
refl 39950
law 40003
subst 39984 39948 39919 40002 40004
subst 39954 39955 39921 39982 40005
* 2694 1
+ 70 593
= 40007 40008
* 140 1
+ 446 59
= 40010 40011
all 40012
spec 80 5 1480
spec 40013 318 40014
spec 40009 4747 40015
subst 39918 39950 39921 40006 40016
subst 39918 39921 39911 39947 40017
* 2698 118
* 2694 864
= 40020 40007
refl 40019
law 40022
subst 40021 118 4747 26111 40023
= 39913 27626
refl 39912
law 40026
subst 40025 2187 2698 2896 40027
subst 39915 40019 39916 40024 40028
subst 39915 39916 39911 40018 40029
subst 39914 39912 39911 40030 40027
+ 30467 31133
+ 64 40032
+ 30302 40033
+ 30868 30303
+ 31395 40035
+ 30145 40036
= 40037 1
+ 30302 40032
+ 64 40039
+ 30145 40035
+ 31395 40041
= 40042 39930
= 40041 1
+ 30302 31133
+ 30467 40045
+ 30145 30303
+ 30868 40047
= 40048 30905
spec 30441 31133 30442
refl 40046
law 40051
subst 40049 40045 39909 40050 40052
+ 30145 30905
+ 30868 30439
= 40054 40055
spec 30507 30467 30508
spec 40056 31133 40057
subst 40044 40046 39910 40053 40058
refl 40040
law 40060
subst 40043 40039 39910 40059 40061
+ 30145 39930
+ 31395 30439
= 40063 40064
spec 30507 64 30508
spec 40065 40032 40066
subst 40038 40040 39911 40062 40067
+ 31133 31354
+ 30302 40069
+ 30145 39902
= 40071 30439
= 39902 1
+ 64 30467
+ 31133 40074
+ 31395 30868
+ 30303 40076
= 40077 1
+ 31133 30467
+ 64 40079
+ 30303 30868
+ 31395 40081
= 40082 39930
spec 31188 30467 31189
refl 40080
law 40085
subst 40083 40079 40032 40084 40086
+ 30303 39930
= 40088 39937
spec 31243 64 31244
spec 40089 30467 40090
subst 40078 40080 40033 40087 40091
= 39902 31186
= 39901 1
* 2698 1
* 2694 5
= 40096 1
+ 59 321
+ 69 591
= 40099 1
+ 64 321
+ 31395 591
= 40102 39930
refl 40101
law 40104
subst 40103 321 30467 31031 40105
= 40099 31035
refl 40098
law 40108
subst 40107 59 64 39991 40109
subst 40100 40101 40074 40106 40110
spec 40009 1 40015
subst 40097 40098 40074 40111 40112
= 39901 64
refl 31354
law 40115
subst 40114 2187 2698 2896 40116
subst 40094 40095 40074 40113 40117
refl 40069
law 40119
subst 40093 31354 40074 40118 40120
subst 40073 40075 40033 40092 40121
refl 40070
law 40123
subst 40072 40069 40033 40122 40124
+ 1 39902
= 39903 40126
+ 1102 40069
refl 40128
law 40129
subst 40127 1102 30302 30539 40130
subst 39908 40070 40034 40125 40131
subst 39908 40034 39911 40068 40132
subst 39908 39911 39912 40031 40133
subst 39905 118 17 39907 40134
subst 39892 2187 132 39900 40135
mp 39888 39889 40136
intro 40137
mp 39885 1480 40138
intro 40139
gen 40140
mp 121 1480 40141
intro 40142
dne 40143
mp 39880 1480 40144
intro 40145
gen 40146
mp 136 1480 40147
intro 40148
dne 40149
intro 40150
intro 40151
gen 40152
gen 40153
gen 40154
gen 40155
mp 163 39875 40156
intro 40157
+ 611 1
= 40159 138
imp 40160 89
all 40161
imp 40162 89
+ 2714 1
= 40164 611
imp 40165 89
all 40166
imp 40167 89
+ 611 8
= 40169 138
spec 40166 8 1480
+ 2714 18
= 40172 4747
= 40172 36028
= 40172 1
+ 1 34127
+ 2187 118
+ 656 864
= 1 40178
= 40178 1
+ 2698 4747
+ 2694 26713
= 40182 1
+ 5 34473
spec 32 32744 26469
+ 5 34476
+ 17 34478
= 40187 25
refl 40186
law 40189
subst 40188 34476 34473 34489 40190
spec 33509 4747 33510
subst 40183 40186 40184 40191 40192
subst 40183 40184 40176 40185 40193
+ 2698 118
+ 2694 864
= 40196 33508
refl 40195
law 40198
subst 40197 118 4747 26111 40199
= 40178 33394
refl 40177
law 40202
subst 40201 2187 2698 2896 40203
subst 40180 40195 40181 40200 40204
subst 40180 40181 40176 40194 40205
subst 40179 40177 40176 40206 40203
+ 32744 13
+ 2206 26122
= 40209 1
+ 117 33491
+ 132 33493
= 40212 1
+ 1 34184
+ 5 34186
= 40215 8
refl 40214
law 40217
subst 40216 34184 34127 34189 40218
spec 2397 2698 26692
subst 40213 40214 40176 40219 40220
+ 318 13
+ 117 40222
+ 132 35215
= 40224 133
= 35215 1
= 35221 8
refl 2749
law 40228
subst 40227 2187 2698 2896 40229
spec 2509 5 33865
subst 40226 2749 33491 40230 40231
refl 40223
law 40233
subst 40225 40222 33491 40232 40234
spec 34208 13 34209
subst 40210 40223 40211 40235 40236
subst 40210 40211 40176 40221 40237
+ 32744 8
+ 2206 18
= 40240 34206
refl 40239
law 40242
subst 40241 8 13 27863 40243
+ 1 18
= 40172 40245
refl 40169
law 40247
subst 40246 611 32744 34150 40248
subst 40175 40239 40208 40244 40249
subst 40175 40208 40176 40238 40250
subst 40175 40176 40177 40207 40251
subst 40174 118 17 39907 40252
subst 40173 2187 132 39900 40253
mp 40170 40171 40254
intro 40255
mp 40168 1480 40256
intro 40257
gen 40258
mp 121 1480 40259
intro 40260
dne 40261
mp 40163 1480 40262
intro 40263
gen 40264
mp 136 1480 40265
intro 40266
dne 40267
intro 40268
intro 40269
gen 40270
gen 40271
gen 40272
gen 40273
mp 150 40158 40274
intro 40275
= 2395 17
spec 37101 8 1480
+ 318 18
= 40279 1
= 40279 13
= 1 132
= 1 645
refl 864
law 40284
subst 40283 864 117 1480 40285
refl 117
law 40287
subst 40282 117 864 40286 40288
+ 645 5
= 1 40290
= 40290 1
+ 31290 5
= 40293 1
+ 5 2695
spec 32 132 26469
+ 17 2187
= 40297 25
refl 2396
law 40299
subst 40298 133 2695 2745 40300
spec 33377 1 33378
subst 40294 2396 40295 40301 40302
subst 40294 40295 33367 40296 40303
= 40290 13
refl 2666
law 40306
subst 40305 864 26713 32737 40307
subst 40292 27552 33367 40304 40308
subst 40291 2666 33367 40309 40307
+ 132 13
+ 318 26122
= 40312 1
spec 2847 5 27745
subst 40313 33394 33367 33399 40314
= 40279 863
refl 2395
law 40317
subst 40316 8 13 27863 40318
subst 40280 40311 33367 40315 40319
subst 40280 33367 2666 40310 40320
subst 40281 864 117 40289 40321
subst 40280 118 17 39907 40322
mp 40277 40278 40323
intro 40324
mp 37103 1480 40325
intro 40326
gen 40327
mp 121 1480 40328
intro 40329
dne 40330
mp 35944 1480 40331
intro 40332
gen 40333
mp 121 1480 40334
intro 40335
dne 40336
intro 40337
intro 40338
gen 40339
gen 40340
gen 40341
mp 131 40276 40342
intro 40343
= 33409 1
spec 111 0 1480
= 392 1
subst 40347 5 1 1480 33411
mp 40345 40346 40348
intro 40349
intro 40350
gen 40351
gen 40352
mp 116 40344 40353
intro 40354
= 4789 198
spec 105 51 1480
= 1 6
subst 40358 198 221 39023 39635
subst 39011 221 198 40359 39007
mp 40356 40357 40360
intro 40361
gen 40362
mp 108 40355 40363
intro 40364
spec 100 1 1480
mp 3 40366 33540
intro 40367
gen 40368
mp 103 40365 40369
intro 40370
= 4461 1
spec 95 0 1480
mp 40372 40373 39015
intro 40374
gen 40375
mp 98 40371 40376
intro 40377
= 1908 0
spec 90 0 1480
mul0 1
law 40381
mp 40379 40380 40382
intro 40383
gen 40384
mp 93 40378 40385
intro 40386
* 69 198
* 5 198
* 17 40389
= 40388 40390
imp 84 40391
all 40392
* 59 0
* 5 1908
= 40394 40395
ind 84
* 69 0
= 40398 1
= 31092 70
= 1 31100
refl 1908
law 40402
subst 40401 1908 0 40382 40403
refl 31100
law 40405
subst 40400 0 1908 40404 40406
= 1 31092
mul0 5
law 40409
subst 40408 31100 0 40410 40406
subst 1573 31100 40395 40407 40411
mul0 59
law 40413
subst 40399 0 40395 40412 40414
mp 40396 40397 40415
* 1077 6
= 40417 1
+ 82 69
* 1077 5
+ 40420 1077
= 40421 1
+ 83 69
* 117 69
+ 40424 1077
= 40425 1
+ 59 5
* 17 40427
+ 69 17
* 117 40429
= 40430 446
* 17 6
= 1 40432
mulS 5 1
law 40434
refl 40389
law 40436
subst 40433 40389 40427 40435 40437
refl 40428
law 40439
subst 40431 40427 40389 40438 40440
= 1 40430
* 117 256
+ 40424 446
= 40443 40444
* 132 8
+ 352 354
= 40446 40447
all 40448
spec 74 17 1480
spec 40449 59 40450
spec 40445 5 40451
subst 40442 40428 40423 40452 40440
subst 40426 40428 40390 40441 40453
+ 1 1077
= 40421 40455
refl 40419
law 40457
subst 40456 82 83 1480 40458
subst 40422 40423 40390 40454 40459
mulS 69 1
law 40461
subst 40418 40419 40390 40460 40462
intro 40463
gen 40464
mp 40393 40416 40465
gen 40466
gen 40467
mp 87 40387 40468
intro 40469
* 377 5
= 40471 1
* 1 18
* 5 377
= 40474 1
+ 27460 64
+ 31133 31395
= 40477 1
+ 70 64
+ 153 31395
= 40480 36978
spec 66 1 1480
spec 65 5 40482
refl 40479
law 40484
subst 40481 64 59 40483 40485
+ 1 31395
= 40477 40487
spec 65 17 40482
refl 40476
law 40490
subst 40488 27460 70 40489 40491
subst 40478 40479 77 40486 40492
* 5 118
+ 31133 59
= 40494 40495
spec 74 1 1480
spec 73 17 40497
spec 40496 5 40498
subst 40475 40476 77 40493 40499
* 377 1
= 40501 27097
spec 66 18 1480
spec 40502 1 40503
subst 40472 40473 77 40500 40504
gen 40505
gen 40506
gen 40507
mp 81 40470 40508
intro 40509
* 17 39659
* 17 198
+ 69 40512
= 40511 40513
imp 72 40514
all 40515
* 5 4461
+ 59 31100
= 40517 40518
ind 72
* 17 33409
= 40521 1
= 69 1
+ 59 0
+ 69 0
= 40525 256
refl 40524
law 40527
subst 40526 0 31100 40411 40528
= 1 40525
add0 59
law 40531
subst 40530 40524 59 40532 40528
subst 40523 40524 40518 40529 40533
= 40521 70
refl 40517
law 40536
subst 40535 4461 1 39015 40537
subst 40522 59 40518 40534 40538
mp 40519 40520 40539
* 117 39673
= 40541 1
* 17 9
s 18
* 117 40544
= 40545 1
+ 68 17
* 117 18
+ 40548 117
= 40549 1
+ 71 17
+ 1077 153
+ 40552 117
= 40553 1
+ 70 17
+ 69 40555
+ 153 117
+ 1077 40557
+ 1077 1
= 40558 40559
* 117 6
= 1 40561
mulS 17 1
law 40563
refl 40512
law 40565
subst 40562 40512 40555 40564 40566
refl 40556
law 40568
subst 40560 40555 40512 40567 40569
+ 40552 1
+ 1077 36978
= 40571 40572
+ 1094 5
+ 40574 1
+ 1094 8
= 40575 40576
all 40577
spec 23 69 1480
spec 40578 70 40579
spec 40573 17 40580
subst 40554 40556 40513 40570 40581
= 40549 4747
refl 40547
law 40584
subst 40583 68 71 1480 40585
subst 40550 40551 40513 40582 40586
mulS 17 8
law 40588
subst 40546 40547 40513 40587 40589
= 40541 446
addS 5 1
law 40592
refl 40511
law 40594
subst 40591 39659 9 40593 40595
subst 40542 40543 40513 40590 40596
intro 40597
gen 40598
mp 40516 40540 40599
gen 40600
gen 40601
mp 75 40510 40602
intro 40603
* 198 5
= 40389 40605
imp 65 40606
all 40607
= 1908 48
ind 65
= 31100 1
= 1 887
refl 48
law 40613
subst 40612 48 0 27471 40614
subst 40611 0 48 40615 40382
mp 40609 40610 40616
= 40432 1
= 40429 1
+ 64 5
* 6 17
= 1 40621
spec 62 1 1480
spec 61 5 40623
refl 40605
law 40625
subst 40622 40605 40620 40624 40626
= 40429 42
refl 40427
law 40629
subst 40628 59 64 1480 40630
subst 40619 40620 40605 40627 40631
subst 40618 40427 40605 40632 40435
intro 40633
gen 40634
mp 40608 40617 40635
gen 40636
mp 67 40604 40637
intro 40638
* 6 198
+ 40389 198
= 40640 40641
imp 61 40642
all 40643
+ 1908 0
= 39205 40645
ind 61
= 39209 1
+ 31100 0
= 1 40649
add0 1908
law 40651
refl 40645
law 40653
subst 40650 40645 1908 40652 40654
subst 1573 1908 40645 40655 40404
subst 40648 0 40645 40656 39213
mp 40646 40647 40657
* 173 6
= 40659 1
* 173 5
+ 40661 173
= 40662 1
+ 60 6
+ 69 5
+ 40665 173
= 40666 1
+ 60 5
s 40668
+ 40665 17
s 40670
= 40671 1
+ 40427 1
s 40673
+ 40429 5
s 40675
= 40676 1
+ 40427 198
+ 40429 6
= 40679 39661
refl 40678
law 40681
subst 40680 40427 40389 40438 40682
= 1 40679
addS 40427 1
law 40685
subst 40684 40678 40674 40686 40682
subst 40677 40678 40641 40683 40687
= 40671 198
+ 40665 1
+ 256 5
= 40690 40691
+ 1077 5
+ 40693 1
+ 40559 5
= 40694 40695
all 40696
spec 29 59 1480
spec 40697 1 40698
spec 40692 5 40699
refl 40669
law 40701
subst 40689 40668 40673 40700 40702
subst 40672 40674 40641 40688 40703
addS 60 5
law 40705
subst 40667 40669 40641 40704 40706
= 40662 39665
subst 40708 58 60 1480 39347
subst 40663 40664 40641 40707 40709
mulS 6 1
law 40711
subst 40660 39345 40641 40710 40712
intro 40713
gen 40714
mp 40644 40658 40715
gen 40716
mp 63 40639 40717
intro 40718
* 51 198
= 40720 198
imp 56 40721
all 40722
= 5404 0
ind 56
mp 40724 40725 7395
* 51 6
= 40727 1
+ 55 51
+ 894 51
= 40730 1
+ 55 0
s 40732
+ 894 0
s 40734
= 40735 1
s 55
s 894
= 40738 198
refl 40737
law 40740
subst 40739 55 1 1480 40741
= 40735 198
add0 55
law 40744
refl 40733
law 40746
subst 40743 40732 55 40745 40747
subst 40736 40737 198 40742 40748
addS 55 0
law 40750
subst 40731 40733 198 40749 40751
mulS 51 1
law 40753
subst 40728 40729 198 40752 40754
intro 40755
gen 40756
mp 40723 40726 40757
mp 57 40719 40758
intro 40759
= 37071 1
+ 1908 1
+ 31100 5
= 40763 1
= 40763 13
refl 40762
law 40766
subst 40765 1908 0 40382 40767
subst 40764 2 1 33540 40768
mulS 1 0
law 40770
subst 40761 40762 1 40769 40771
gen 40772
mp 54 40760 40773
intro 40774
* 0 198
= 40776 0
imp 49 40777
all 40778
= 5406 0
ind 49
mp 40780 40781 7402
* 0 6
= 40783 1
+ 48 0
+ 887 0
= 40786 1
add0 48
law 40788
subst 40787 48 0 1480 40789
mulS 0 1
law 40791
subst 40784 40785 0 40790 40792
intro 40793
gen 40794
mp 40779 40782 40795
mp 50 40775 40796
intro 40797
= 118 25
= 117 17
imp 40799 40800
= 133 8
= 132 5
imp 40802 40803
all 40804
spec 40 17 1480
spec 40805 5 40806
spec 40801 1 40807
= 538 1
spec 14 5 39006
subst 40809 13 8 40810 1480
subst 36117 42 8 40811 4778
mp 36 40808 40812
intro 40813
gen 40814
gen 40815
gen 40816
mp 47 40798 40817
intro 40818
+ 17 198
= 40820 39659
imp 40821 37
imp 38 40822
all 40823
= 33409 4461
imp 40825 109
ind 38
subst 40347 4461 1 39015 1480
subst 35719 33409 1 40828 36224
intro 40829
mp 40826 40827 40830
= 39726 9
inj 25 8
law 40833
+ 117 6
= 40835 1
subst 40836 39659 9 40593 1480
= 1 40835
addS 17 1
law 40839
refl 40820
law 40841
subst 40838 40820 39726 40840 40842
subst 39729 40820 9 40837 40843
mp 40832 40834 40844
mp 36 1480 40845
intro 40846
intro 40847
gen 40848
mp 40824 40831 40849
gen 40850
gen 40851
mp 41 40819 40852
intro 40853
+ 117 18
= 40855 1
+ 377 5
= 40857 1
+ 26122 1
spec 27012 1 27013
= 40857 13
refl 19
law 40862
subst 40861 18 26122 26126 40863
subst 40858 40859 31 40860 40864
= 1 40857
+ 377 1
= 40867 26999
spec 2668 5 2669
spec 40868 1 40869
subst 40866 19 20 40870 40863
subst 40856 19 31 40865 40871
gen 40872
gen 40873
gen 40874
mp 35 40854 40875
intro 40876
+ 17 13
+ 140 17
= 1 40879
spec 2668 1 2669
spec 26813 5 40881
refl 26
law 40883
subst 40880 26 40878 40882 40884
= 40855 118
refl 20
law 40887
subst 40886 8 13 27863 40888
subst 40856 40878 26 40885 40889
subst 40858 20 26 40890 40870
gen 40891
gen 40892
gen 40893
mp 30 40877 40894
intro 40895
+ 18 198
+ 17 39659
= 40897 40898
imp 21 40899
all 40900
+ 8 0
+ 5 4461
= 40902 40903
ind 21
+ 18 0
= 40906 1
= 18 25
= 1 33409
refl 4461
law 40910
subst 40909 4461 1 39015 40911
subst 40908 1 4461 40912 27874
add0 8
law 40914
subst 40907 8 40903 40913 40915
mp 40904 40905 40916
+ 377 6
= 40918 1
s 19
s 40857
= 40921 1
s 20
s 40855
= 40924 1
+ 17 9
+ 117 40544
= 40927 118
= 1 39673
subst 40929 39659 9 40593 39704
refl 40926
law 40931
subst 40928 9 39659 40930 40932
= 1 40927
addS 17 8
law 40935
subst 40934 40926 40923 40936 40932
subst 40925 40926 40898 40933 40937
= 40921 198
refl 40920
law 40940
subst 40939 19 20 1480 40941
subst 40922 40923 40898 40938 40942
addS 18 1
law 40944
subst 40919 40920 40898 40943 40945
intro 40946
gen 40947
mp 40901 40917 40948
gen 40949
gen 40950
mp 24 40896 40951
intro 40952
+ 198 5
= 39659 40954
imp 14 40955
all 40956
= 4461 2
ind 14
= 1 36666
refl 2
law 40961
subst 40960 2 1 33540 40962
subst 40345 1 2 40963 39015
mp 40958 40959 40964
= 40544 1
s 13
+ 6 17
= 1 40968
spec 11 1 1480
spec 10 5 40970
refl 40954
law 40972
subst 40969 40954 40967 40971 40973
= 40544 198
refl 9
law 40976
subst 40975 8 13 1480 40977
subst 40966 40967 40954 40974 40978
subst 39674 9 40954 40979 40593
intro 40980
gen 40981
mp 40957 40965 40982
gen 40983
mp 16 40953 40984
intro 40985
+ 6 198
s 39659
= 40987 40988
imp 10 40989
all 40990
+ 198 0
= 40992 39012
ind 10
+ 6 0
= 40995 1
subst 39612 1 4461 40912 39635
add0 198
law 40998
subst 40996 198 39012 40997 40999
mp 40993 40994 41000
+ 173 6
= 41002 1
s 7
s 39675
= 41005 1
s 9
s 40544
= 41008 198
refl 41007
law 41010
subst 41009 9 39659 40930 41011
= 41005 198
refl 41004
law 41014
subst 41013 7 9 1480 41015
subst 41006 41007 40988 41012 41016
addS 6 1
law 41018
subst 41003 41004 40988 41017 41019
intro 41020
gen 41021
mp 40991 41001 41022
gen 41023
mp 12 40986 41024
intro 41025
+ 0 198
= 41027 198
imp 3 41028
all 41029
= 2830 0
ind 3
mp 41031 41032 2921
+ 0 6
= 41034 1
s 2
s 36666
= 41037 198
refl 41036
law 41039
subst 41038 2 1 1480 41040
addS 0 1
law 41042
subst 41035 41036 198 41041 41043
intro 41044
gen 41045
mp 41030 41033 41046
mp 4 41026 41047"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n0 + n4) + (n2 + n6)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n8)) = ((((n1 + n5) + (n3 + n7)) + 0) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n9))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, ((((((((0 * n8) + ((Nat.succ 0) * n9)) + ((0 * n10) + ((Nat.succ 0) * n11))) + n5) = (((((Nat.succ 0) * n8) + (0 * n9)) + (((Nat.succ 0) * n10) + (0 * n11))) + n4)) → (((((((0 * n10) + ((Nat.succ 0) * n11)) + (((Nat.succ 0) * n8) + (0 * n9))) + ((0 * n10) + ((Nat.succ 0) * n11))) + n7) = ((((((Nat.succ 0) * n10) + (0 * n11)) + ((0 * n8) + ((Nat.succ 0) * n9))) + (((Nat.succ 0) * n10) + (0 * n11))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, ((((((((0 * n8) + (0 * n9)) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n10) + (0 * n11))) + (n1 + n5)) = ((((0 * n8) + (0 * n9)) + ((0 * n10) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11))) + (n0 + n4))) → (((((((0 * n10) + (0 * n11)) + ((0 * n8) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n9))) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n10) + (0 * n11))) + (n3 + n7)) = (((((0 * n10) + (0 * n11)) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n8) + (0 * n9))) + ((0 * n10) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11))) + (n2 + n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, ((((((((0 * n8) + (0 * n9)) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n10) + (0 * n11))) + (n1 + (((0 * n4) + (0 * n5)) + (((Nat.succ 0) * n6) + (0 * n7))))) = ((((0 * n8) + (0 * n9)) + ((0 * n10) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11))) + (n0 + (((0 * n4) + (0 * n5)) + ((0 * n6) + ((Nat.succ 0) * n7)))))) → (((((((0 * n10) + (0 * n11)) + ((0 * n8) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n9))) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n10) + (0 * n11))) + (n3 + ((((0 * n6) + (0 * n7)) + ((0 * n4) + ((Nat.succ 0) * n5))) + (((Nat.succ 0) * n6) + (0 * n7))))) = (((((0 * n10) + (0 * n11)) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n8) + (0 * n9))) + ((0 * n10) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11))) + (n2 + ((((0 * n6) + (0 * n7)) + (((Nat.succ 0) * n4) + (0 * n5))) + ((0 * n6) + ((Nat.succ 0) * n7)))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, ((((((((0 * n8) + (0 * n9)) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n10) + (0 * n11))) + (n1 + ((((Nat.succ 0) * n4) + (0 * n5)) + ((0 * n6) + ((Nat.succ 0) * n7))))) = ((((0 * n8) + (0 * n9)) + ((0 * n10) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11))) + (n0 + (((0 * n4) + ((Nat.succ 0) * n5)) + (((Nat.succ 0) * n6) + (0 * n7)))))) → (((((((0 * n10) + (0 * n11)) + ((0 * n8) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n9))) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n10) + (0 * n11))) + (n3 + (((((Nat.succ 0) * n6) + (0 * n7)) + (((Nat.succ 0) * n4) + (0 * n5))) + ((0 * n6) + ((Nat.succ 0) * n7))))) = (((((0 * n10) + (0 * n11)) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n8) + (0 * n9))) + ((0 * n10) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11))) + (n2 + ((((0 * n6) + ((Nat.succ 0) * n7)) + ((0 * n4) + ((Nat.succ 0) * n5))) + (((Nat.succ 0) * n6) + (0 * n7)))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, ((((n0 + n4) + (n2 + n6)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n8)) = ((((n1 + n5) + (n3 + n7)) + 0) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n9))))) → (((∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, ((((((0 * n8) + ((Nat.succ 0) * n9)) + ((0 * n10) + ((Nat.succ 0) * n11))) + n5) = (((((Nat.succ 0) * n8) + (0 * n9)) + (((Nat.succ 0) * n10) + (0 * n11))) + n4)) ∧ ((((((0 * n10) + ((Nat.succ 0) * n11)) + (((Nat.succ 0) * n8) + (0 * n9))) + ((0 * n10) + ((Nat.succ 0) * n11))) + n7) = ((((((Nat.succ 0) * n10) + (0 * n11)) + ((0 * n8) + ((Nat.succ 0) * n9))) + (((Nat.succ 0) * n10) + (0 * n11))) + n6))))))) → False) → (((∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, ((((((0 * n8) + (0 * n9)) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n10) + (0 * n11))) + (n1 + n5)) = ((((0 * n8) + (0 * n9)) + ((0 * n10) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11))) + (n0 + n4))) ∧ ((((((0 * n10) + (0 * n11)) + ((0 * n8) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n9))) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n10) + (0 * n11))) + (n3 + n7)) = (((((0 * n10) + (0 * n11)) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n8) + (0 * n9))) + ((0 * n10) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11))) + (n2 + n6)))))))) → False) → (((∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, ((((((0 * n8) + (0 * n9)) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n10) + (0 * n11))) + (n1 + (((0 * n4) + (0 * n5)) + (((Nat.succ 0) * n6) + (0 * n7))))) = ((((0 * n8) + (0 * n9)) + ((0 * n10) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11))) + (n0 + (((0 * n4) + (0 * n5)) + ((0 * n6) + ((Nat.succ 0) * n7)))))) ∧ ((((((0 * n10) + (0 * n11)) + ((0 * n8) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n9))) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n10) + (0 * n11))) + (n3 + ((((0 * n6) + (0 * n7)) + ((0 * n4) + ((Nat.succ 0) * n5))) + (((Nat.succ 0) * n6) + (0 * n7))))) = (((((0 * n10) + (0 * n11)) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n8) + (0 * n9))) + ((0 * n10) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11))) + (n2 + ((((0 * n6) + (0 * n7)) + (((Nat.succ 0) * n4) + (0 * n5))) + ((0 * n6) + ((Nat.succ 0) * n7))))))))))) → False) → (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, ((((((0 * n8) + (0 * n9)) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n10) + (0 * n11))) + (n1 + ((((Nat.succ 0) * n4) + (0 * n5)) + ((0 * n6) + ((Nat.succ 0) * n7))))) = ((((0 * n8) + (0 * n9)) + ((0 * n10) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11))) + (n0 + (((0 * n4) + ((Nat.succ 0) * n5)) + (((Nat.succ 0) * n6) + (0 * n7)))))) ∧ ((((((0 * n10) + (0 * n11)) + ((0 * n8) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n9))) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n10) + (0 * n11))) + (n3 + (((((Nat.succ 0) * n6) + (0 * n7)) + (((Nat.succ 0) * n4) + (0 * n5))) + ((0 * n6) + ((Nat.succ 0) * n7))))) = (((((0 * n10) + (0 * n11)) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n8) + (0 * n9))) + ((0 * n10) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11))) + (n2 + ((((0 * n6) + ((Nat.succ 0) * n7)) + ((0 * n4) + ((Nat.succ 0) * n5))) + (((Nat.succ 0) * n6) + (0 * n7))))))))))))))))))))))) :=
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
