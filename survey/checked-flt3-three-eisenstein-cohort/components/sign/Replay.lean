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
s 1
s 2
s 3
s 4
s 5
s 6
s 7
s 8
s 9
v n1
* 10 11
+ 0 12
v n0
* 10 14
+ 1 15
= 13 16
bot
imp 17 18
all 19
imp 20 18
imp 21 18
all 22
imp 23 18
imp 24 18
+ 2 15
= 13 26
imp 27 18
all 28
imp 29 18
imp 30 18
all 31
imp 32 18
imp 33 18
+ 3 15
= 13 35
imp 36 18
all 37
imp 38 18
imp 39 18
all 40
imp 41 18
imp 42 18
+ 4 15
= 13 44
imp 45 18
all 46
imp 47 18
imp 48 18
all 49
imp 50 18
imp 51 18
+ 5 15
= 13 53
imp 54 18
all 55
imp 56 18
imp 57 18
all 58
imp 59 18
imp 60 18
+ 6 15
= 13 62
imp 63 18
all 64
imp 65 18
imp 66 18
all 67
imp 68 18
imp 69 18
+ 7 15
= 13 71
imp 72 18
all 73
imp 74 18
imp 75 18
all 76
imp 77 18
imp 78 18
+ 8 15
= 13 80
imp 81 18
all 82
imp 83 18
imp 84 18
all 85
imp 86 18
imp 87 18
+ 9 15
= 13 89
imp 90 18
all 91
imp 92 18
imp 93 18
all 94
imp 95 18
imp 88 96
imp 79 97
imp 70 98
imp 61 99
imp 52 100
imp 43 101
imp 34 102
imp 25 103
all 104
v n3
+ 106 12
+ 0 1
+ 108 15
= 107 109
imp 110 18
all 111
imp 112 18
imp 113 18
all 114
imp 115 18
imp 116 18
+ 0 2
+ 118 15
= 107 119
imp 120 18
all 121
imp 122 18
imp 123 18
all 124
imp 125 18
imp 126 18
+ 0 3
+ 128 15
= 107 129
imp 130 18
all 131
imp 132 18
imp 133 18
all 134
imp 135 18
imp 136 18
+ 0 4
+ 138 15
= 107 139
imp 140 18
all 141
imp 142 18
imp 143 18
all 144
imp 145 18
imp 146 18
+ 0 5
+ 148 15
= 107 149
imp 150 18
all 151
imp 152 18
imp 153 18
all 154
imp 155 18
imp 156 18
+ 0 6
+ 158 15
= 107 159
imp 160 18
all 161
imp 162 18
imp 163 18
all 164
imp 165 18
imp 166 18
+ 0 7
+ 168 15
= 107 169
imp 170 18
all 171
imp 172 18
imp 173 18
all 174
imp 175 18
imp 176 18
+ 0 8
+ 178 15
= 107 179
imp 180 18
all 181
imp 182 18
imp 183 18
all 184
imp 185 18
imp 186 18
+ 0 9
+ 188 15
= 107 189
imp 190 18
all 191
imp 192 18
imp 193 18
all 194
imp 195 18
imp 187 196
imp 177 197
imp 167 198
imp 157 199
imp 147 200
imp 137 201
imp 127 202
imp 117 203
all 204
all 205
* 1 106
* 2 0
+ 207 208
* 1 11
* 2 14
+ 210 211
+ 209 212
v n14
+ 213 214
* 2 106
* 1 0
+ 216 217
* 2 11
* 1 14
+ 219 220
+ 218 221
v n15
+ 222 223
= 215 224
+ 212 218
+ 226 212
v n12
+ 227 228
+ 221 209
+ 230 221
v n13
+ 231 232
= 229 233
imp 234 18
imp 225 235
imp 236 18
imp 237 18
all 238
imp 239 18
imp 240 18
all 241
imp 242 18
imp 243 18
all 244
imp 245 18
imp 246 18
all 247
imp 248 18
imp 249 18
v n11
* 251 251
v n10
* 253 253
+ 252 254
v n8
v n9
* 256 257
* 257 256
+ 258 259
+ 255 260
v n6
+ 261 262
* 253 251
* 251 253
+ 264 265
* 257 257
* 256 256
+ 267 268
+ 266 269
v n7
+ 270 271
= 263 272
* 251 257
* 253 256
+ 274 275
* 257 251
* 256 253
+ 277 278
+ 276 279
+ 280 260
v n4
+ 281 282
* 253 257
* 251 256
+ 284 285
* 256 251
* 257 253
+ 287 288
+ 286 289
+ 290 269
v n5
+ 291 292
= 283 293
imp 294 18
imp 273 295
imp 296 18
* 271 251
* 262 253
+ 298 299
* 282 257
* 292 256
+ 301 302
+ 300 303
+ 304 0
* 262 251
* 271 253
+ 306 307
* 292 257
* 282 256
+ 309 310
+ 308 311
+ 312 106
= 305 313
* 271 257
* 262 256
+ 315 316
* 292 251
* 282 253
+ 318 319
+ 317 320
+ 321 303
+ 322 14
* 262 257
* 271 256
+ 324 325
* 282 251
* 292 253
+ 327 328
+ 326 329
+ 330 311
+ 331 11
= 323 332
imp 333 18
imp 314 334
imp 335 18
+ 292 1
+ 337 12
+ 282 2
+ 339 15
= 338 340
imp 341 18
all 342
imp 343 18
imp 344 18
all 345
imp 346 18
+ 106 1
+ 348 12
= 349 109
imp 350 18
all 351
imp 352 18
imp 353 18
all 354
imp 355 18
imp 356 18
imp 347 357
imp 358 18
imp 359 18
+ 282 9
+ 361 15
= 338 362
imp 363 18
all 364
imp 365 18
imp 366 18
all 367
imp 368 18
imp 369 357
imp 370 18
imp 360 371
imp 336 372
imp 297 373
imp 250 374
all 375
all 376
all 377
all 378
all 379
all 380
all 381
all 382
all 383
all 384
all 385
all 386
imp 387 18
imp 206 388
imp 389 18
imp 390 18
imp 105 391
imp 392 18
+ 251 1
+ 253 1
= 394 395
+ 257 1
+ 256 1
= 397 398
imp 399 18
imp 396 400
imp 401 18
imp 402 18
* 251 271
* 253 262
+ 404 405
* 256 292
* 257 282
+ 407 408
+ 406 409
* 253 106
* 251 0
+ 411 412
* 257 11
* 256 14
+ 414 415
+ 413 416
+ 410 417
* 253 271
* 251 262
+ 419 420
* 257 292
* 256 282
+ 422 423
+ 421 424
* 251 106
* 253 0
+ 426 427
* 256 11
* 257 14
+ 429 430
+ 428 431
+ 425 432
= 418 433
* 251 292
* 253 282
+ 435 436
* 257 271
* 256 262
+ 438 439
+ 437 440
+ 441 409
* 253 11
* 251 14
+ 443 444
* 256 106
* 257 0
+ 446 447
+ 445 448
+ 449 416
+ 442 450
* 253 292
* 251 282
+ 452 453
* 256 271
* 257 262
+ 455 456
+ 454 457
+ 458 424
* 251 11
* 253 14
+ 460 461
* 257 106
* 256 0
+ 463 464
+ 462 465
+ 466 431
+ 459 467
= 451 468
imp 469 18
imp 434 470
imp 471 18
+ 271 0
+ 262 106
= 473 474
+ 292 14
+ 282 11
= 476 477
imp 478 18
imp 475 479
imp 480 18
imp 472 481
imp 403 482
all 483
all 484
all 485
all 486
all 487
all 488
all 489
all 490
all 491
all 492
all 493
all 494
+ 271 1
+ 262 1
= 496 497
+ 282 1
= 337 499
imp 500 18
imp 498 501
imp 502 18
imp 503 18
= 348 108
+ 11 1
+ 14 1
= 506 507
imp 508 18
imp 505 509
imp 510 18
imp 511 18
* 271 106
* 262 0
+ 513 514
* 282 11
* 292 14
+ 516 517
+ 515 518
+ 519 1
* 262 106
* 271 0
+ 521 522
* 292 11
* 282 14
+ 524 525
+ 523 526
+ 527 1
= 520 528
* 271 11
* 262 14
+ 530 531
* 292 106
* 282 0
+ 533 534
+ 532 535
+ 536 518
+ 537 1
* 262 11
* 271 14
+ 539 540
* 282 106
* 292 0
+ 542 543
+ 541 544
+ 545 526
+ 546 1
= 538 547
imp 548 18
imp 529 549
imp 550 18
imp 551 18
imp 512 552
imp 504 553
all 554
all 555
all 556
all 557
all 558
all 559
all 560
all 561
+ 527 2
= 520 563
imp 564 549
imp 565 18
imp 566 18
all 567
imp 568 18
imp 569 18
all 570
imp 571 18
imp 572 18
all 573
imp 574 18
imp 575 18
all 576
imp 577 18
imp 578 512
all 579
all 580
all 581
all 582
= 348 118
imp 584 509
imp 585 18
imp 586 18
+ 106 2
= 588 108
imp 589 509
imp 590 18
imp 591 18
+ 14 2
= 506 593
imp 594 18
imp 505 595
imp 596 18
imp 597 18
+ 11 2
= 599 507
imp 600 18
imp 505 601
imp 602 18
imp 603 18
imp 584 595
imp 605 18
imp 606 18
imp 589 601
imp 608 18
imp 607 609
imp 604 610
imp 598 611
imp 592 612
imp 587 613
imp 578 614
all 615
all 616
all 617
all 618
imp 619 18
imp 583 620
imp 621 18
imp 622 18
imp 562 623
imp 624 18
imp 625 18
imp 495 626
imp 627 18
+ 446 217
+ 210 220
+ 629 630
+ 631 262
+ 207 464
+ 633 630
+ 634 271
= 632 635
+ 429 220
+ 207 217
+ 637 638
+ 639 630
+ 640 282
+ 210 415
+ 642 638
+ 643 630
+ 644 292
= 641 645
imp 646 18
imp 636 647
imp 648 18
imp 649 18
all 650
imp 651 18
imp 652 18
all 653
imp 654 18
imp 655 18
all 656
imp 657 18
imp 658 18
all 659
imp 660 18
+ 292 539
+ 499 531
= 662 663
imp 664 18
all 665
imp 666 18
imp 667 18
all 668
imp 669 18
+ 106 539
+ 108 531
= 671 672
imp 673 18
all 674
imp 675 18
imp 676 18
all 677
imp 678 18
imp 679 18
imp 670 680
imp 681 18
imp 661 682
imp 682 661
imp 684 18
imp 683 685
imp 686 18
all 687
all 688
all 689
all 690
all 691
* 10 0
+ 207 693
+ 12 220
+ 694 695
+ 696 262
* 10 106
+ 698 217
+ 210 15
+ 699 700
+ 701 271
= 697 702
+ 700 694
+ 704 695
+ 705 282
+ 695 699
+ 707 700
+ 708 292
= 706 709
imp 710 18
imp 703 711
imp 712 18
imp 713 18
all 714
imp 715 18
imp 716 18
all 717
imp 718 18
imp 719 18
all 720
imp 721 18
imp 722 18
all 723
imp 724 18
+ 499 15
= 338 726
imp 727 18
all 728
imp 729 18
imp 730 18
all 731
imp 732 18
imp 733 357
imp 734 18
imp 725 735
imp 735 725
imp 737 18
imp 736 738
imp 739 18
all 740
all 741
all 742
all 743
+ 257 282
+ 745 12
+ 256 292
+ 747 15
= 746 748
imp 749 18
all 750
imp 751 18
imp 752 18
all 753
imp 754 18
+ 473 12
+ 474 15
= 756 757
imp 758 18
all 759
imp 760 18
imp 761 18
all 762
imp 763 18
imp 764 18
imp 755 765
imp 766 18
* 4 11
+ 745 768
* 4 14
+ 747 770
= 769 771
imp 772 18
all 773
imp 774 18
imp 775 18
all 776
imp 777 18
+ 473 768
+ 474 770
= 779 780
imp 781 18
all 782
imp 783 18
imp 784 18
all 785
imp 786 18
imp 787 18
imp 778 788
imp 789 18
imp 767 790
all 791
all 792
all 793
all 794
all 795
all 796
all 797
all 798
+ 497 768
+ 292 0
+ 801 770
= 800 802
imp 803 18
all 804
imp 805 18
imp 806 18
all 807
imp 808 18
+ 499 768
+ 348 770
= 810 811
imp 812 18
all 813
imp 814 18
imp 815 18
all 816
imp 817 18
imp 818 18
imp 809 819
imp 820 18
+ 262 282
+ 822 768
+ 292 106
+ 824 0
+ 825 770
= 823 826
imp 827 18
all 828
imp 829 18
imp 830 18
all 831
imp 832 18
imp 821 833
all 834
all 835
all 836
all 837
all 838
v n22
+ 213 840
v n23
+ 222 842
= 841 843
v n20
+ 227 845
v n21
+ 231 847
= 846 848
imp 849 18
imp 844 850
imp 851 18
imp 852 18
all 853
imp 854 18
imp 855 18
all 856
imp 857 18
imp 858 18
all 859
imp 860 18
imp 861 18
all 862
imp 863 18
imp 864 18
v n18
+ 213 866
v n19
+ 222 868
= 867 869
v n16
+ 227 871
v n17
+ 231 873
= 872 874
imp 875 18
imp 870 876
imp 877 18
imp 878 18
all 879
imp 880 18
imp 881 18
all 882
imp 883 18
imp 884 18
all 885
imp 886 18
imp 887 18
all 888
imp 889 18
imp 890 18
* 842 842
* 840 840
+ 892 893
* 845 847
* 847 845
+ 895 896
+ 894 897
+ 898 0
* 840 842
* 842 840
+ 900 901
* 847 847
* 845 845
+ 903 904
+ 902 905
+ 906 106
= 899 907
* 842 847
* 840 845
+ 909 910
* 847 842
* 845 840
+ 912 913
+ 911 914
+ 915 897
+ 916 14
* 840 847
* 842 845
+ 918 919
* 845 842
* 847 840
+ 921 922
+ 920 923
+ 924 905
+ 925 11
= 917 926
imp 927 18
imp 908 928
imp 929 18
* 106 842
* 0 840
+ 931 932
* 14 847
* 11 845
+ 934 935
+ 933 936
+ 937 214
* 0 842
* 106 840
+ 939 940
* 11 847
* 14 845
+ 942 943
+ 941 944
+ 945 223
= 938 946
* 106 847
* 0 845
+ 948 949
* 11 842
* 14 840
+ 951 952
+ 950 953
+ 954 936
+ 955 228
* 0 847
* 106 845
+ 957 958
* 14 842
* 11 840
+ 960 961
+ 959 962
+ 963 944
+ 964 232
= 956 965
imp 966 18
imp 947 967
imp 968 18
imp 969 18
imp 930 970
imp 971 18
imp 972 18
all 973
imp 974 18
imp 975 18
all 976
imp 977 18
imp 978 18
all 979
imp 980 18
imp 981 18
all 982
imp 983 18
* 868 868
* 866 866
+ 985 986
* 871 873
* 873 871
+ 988 989
+ 987 990
+ 991 0
* 866 868
* 868 866
+ 993 994
* 873 873
* 871 871
+ 996 997
+ 995 998
+ 999 106
= 992 1000
* 868 873
* 866 871
+ 1002 1003
* 873 868
* 871 866
+ 1005 1006
+ 1004 1007
+ 1008 990
+ 1009 14
* 866 873
* 868 871
+ 1011 1012
* 871 868
* 873 866
+ 1014 1015
+ 1013 1016
+ 1017 998
+ 1018 11
= 1010 1019
imp 1020 18
imp 1001 1021
imp 1022 18
* 106 868
* 0 866
+ 1024 1025
* 14 873
* 11 871
+ 1027 1028
+ 1026 1029
+ 1030 253
* 0 868
* 106 866
+ 1032 1033
* 11 873
* 14 871
+ 1035 1036
+ 1034 1037
+ 1038 251
= 1031 1039
* 106 873
* 0 871
+ 1041 1042
* 11 868
* 14 866
+ 1044 1045
+ 1043 1046
+ 1047 1029
+ 1048 256
* 0 873
* 106 871
+ 1050 1051
* 14 868
* 11 866
+ 1053 1054
+ 1052 1055
+ 1056 1037
+ 1057 257
= 1049 1058
imp 1059 18
imp 1040 1060
imp 1061 18
imp 1062 18
imp 1023 1063
imp 1064 18
imp 1065 18
all 1066
imp 1067 18
imp 1068 18
all 1069
imp 1070 18
imp 1071 18
all 1072
imp 1073 18
imp 1074 18
all 1075
imp 1076 18
+ 251 271
+ 1078 0
+ 253 262
+ 1080 106
= 1079 1081
+ 257 292
+ 1083 14
+ 256 282
+ 1085 11
= 1084 1086
imp 1087 18
imp 1082 1088
imp 1089 18
+ 213 262
+ 222 271
= 1091 1092
+ 227 282
+ 231 292
= 1094 1095
imp 1096 18
imp 1093 1097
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
imp 1108 18
all 1109
imp 1110 18
imp 1111 725
imp 1090 1112
imp 1077 1113
imp 984 1114
imp 891 1115
imp 865 1116
all 1117
all 1118
all 1119
all 1120
all 1121
all 1122
all 1123
all 1124
all 1125
all 1126
all 1127
all 1128
all 1129
all 1130
all 1131
all 1132
all 1133
all 1134
all 1135
all 1136
imp 1137 18
imp 839 1138
imp 1139 18
imp 1140 18
imp 799 1141
imp 1142 18
imp 1143 18
imp 744 1144
imp 1145 18
imp 1146 18
imp 692 1147
imp 1148 18
v n26
+ 213 1150
v n27
+ 222 1152
= 1151 1153
v n24
+ 227 1155
v n25
+ 231 1157
= 1156 1158
imp 1159 18
imp 1154 1160
imp 1161 18
imp 1162 18
all 1163
imp 1164 18
imp 1165 18
all 1166
imp 1167 18
imp 1168 18
all 1169
imp 1170 18
imp 1171 18
all 1172
imp 1173 18
imp 1174 18
* 1152 1152
* 1150 1150
+ 1176 1177
* 1155 1157
* 1157 1155
+ 1179 1180
+ 1178 1181
+ 1182 0
* 1150 1152
* 1152 1150
+ 1184 1185
* 1157 1157
* 1155 1155
+ 1187 1188
+ 1186 1189
+ 1190 106
= 1183 1191
* 1152 1157
* 1150 1155
+ 1193 1194
* 1157 1152
* 1155 1150
+ 1196 1197
+ 1195 1198
+ 1199 1181
+ 1200 14
* 1150 1157
* 1152 1155
+ 1202 1203
* 1155 1152
* 1157 1150
+ 1205 1206
+ 1204 1207
+ 1208 1189
+ 1209 11
= 1201 1210
imp 1211 18
imp 1192 1212
imp 1213 18
* 106 1152
* 0 1150
+ 1215 1216
* 14 1157
* 11 1155
+ 1218 1219
+ 1217 1220
+ 1221 866
* 0 1152
* 106 1150
+ 1223 1224
* 11 1157
* 14 1155
+ 1226 1227
+ 1225 1228
+ 1229 868
= 1222 1230
* 106 1157
* 0 1155
+ 1232 1233
* 11 1152
* 14 1150
+ 1235 1236
+ 1234 1237
+ 1238 1220
+ 1239 871
* 0 1157
* 106 1155
+ 1241 1242
* 14 1152
* 11 1150
+ 1244 1245
+ 1243 1246
+ 1247 1228
+ 1248 873
= 1240 1249
imp 1250 18
imp 1231 1251
imp 1252 18
imp 1253 18
imp 1214 1254
imp 1255 18
imp 1256 18
all 1257
imp 1258 18
imp 1259 18
all 1260
imp 1261 18
imp 1262 18
all 1263
imp 1264 18
imp 1265 18
all 1266
imp 1267 18
+ 432 1
+ 417 2
= 1269 1270
+ 467 1
+ 450 1
= 1272 1273
imp 1274 18
imp 1271 1275
imp 1276 18
imp 1277 18
all 1278
imp 1279 18
imp 1280 18
all 1281
imp 1282 18
imp 1283 18
all 1284
imp 1285 18
imp 1286 18
all 1287
imp 1288 18
+ 223 304
+ 1290 0
+ 214 312
+ 1292 106
= 1291 1293
+ 232 322
+ 1295 14
+ 228 331
+ 1297 11
= 1296 1298
imp 1299 18
imp 1294 1300
imp 1301 18
+ 768 220
+ 638 1303
+ 1304 262
+ 210 770
+ 638 1306
+ 1307 271
= 1305 1308
* 4 0
+ 207 1310
+ 630 1311
+ 1312 1303
+ 1313 282
* 4 106
+ 1315 217
+ 630 1316
+ 1317 1306
+ 1318 292
= 1314 1319
imp 1320 18
imp 1309 1321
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
imp 1332 18
all 1333
imp 1334 18
+ 262 2
= 496 1336
imp 1337 501
imp 1338 18
imp 1339 18
+ 271 2
= 1341 497
imp 1342 501
imp 1343 18
imp 1340 1344
imp 1335 1345
imp 1302 1346
imp 1289 1347
imp 984 1348
imp 1268 1349
imp 865 1350
imp 1175 1351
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
all 1369
all 1370
all 1371
all 1372
all 1373
all 1374
all 1375
imp 1149 1376
imp 628 1377
imp 393 1378"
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
s 51
s 221
s 222
s 223
s 224
s 225
s 226
s 227
* 228 5
+ 17 229
* 228 1
+ 0 231
= 230 232
imp 233 89
all 234
imp 235 89
imp 236 89
all 237
imp 238 89
imp 239 89
+ 51 231
= 230 241
imp 242 89
all 243
imp 244 89
imp 245 89
all 246
imp 247 89
imp 248 89
+ 221 231
= 230 250
imp 251 89
all 252
imp 253 89
imp 254 89
all 255
imp 256 89
imp 257 89
+ 222 231
= 230 259
imp 260 89
all 261
imp 262 89
imp 263 89
all 264
imp 265 89
imp 266 89
+ 223 231
= 230 268
imp 269 89
all 270
imp 271 89
imp 272 89
all 273
imp 274 89
imp 275 89
+ 224 231
= 230 277
imp 278 89
all 279
imp 280 89
imp 281 89
all 282
imp 283 89
imp 284 89
+ 225 231
= 230 286
imp 287 89
all 288
imp 289 89
imp 290 89
all 291
imp 292 89
imp 293 89
+ 226 231
= 230 295
imp 296 89
all 297
imp 298 89
imp 299 89
all 300
imp 301 89
imp 302 89
+ 227 231
= 230 304
imp 305 89
all 306
imp 307 89
imp 308 89
all 309
imp 310 89
imp 303 311
imp 294 312
imp 285 313
imp 276 314
imp 267 315
imp 258 316
imp 249 317
imp 240 318
all 319
+ 117 229
+ 17 0
+ 322 231
= 321 323
imp 324 89
all 325
imp 326 89
imp 327 89
all 328
imp 329 89
imp 330 89
+ 17 51
+ 332 231
= 321 333
imp 334 89
all 335
imp 336 89
imp 337 89
all 338
imp 339 89
imp 340 89
+ 17 221
+ 342 231
= 321 343
imp 344 89
all 345
imp 346 89
imp 347 89
all 348
imp 349 89
imp 350 89
+ 17 222
+ 352 231
= 321 353
imp 354 89
all 355
imp 356 89
imp 357 89
all 358
imp 359 89
imp 360 89
+ 17 223
+ 362 231
= 321 363
imp 364 89
all 365
imp 366 89
imp 367 89
all 368
imp 369 89
imp 370 89
+ 17 224
+ 372 231
= 321 373
imp 374 89
all 375
imp 376 89
imp 377 89
all 378
imp 379 89
imp 380 89
+ 17 225
+ 382 231
= 321 383
imp 384 89
all 385
imp 386 89
imp 387 89
all 388
imp 389 89
imp 390 89
+ 17 226
+ 392 231
= 321 393
imp 394 89
all 395
imp 396 89
imp 397 89
all 398
imp 399 89
imp 400 89
+ 17 227
+ 402 231
= 321 403
imp 404 89
all 405
imp 406 89
imp 407 89
all 408
imp 409 89
imp 401 410
imp 391 411
imp 381 412
imp 371 413
imp 361 414
imp 351 415
imp 341 416
imp 331 417
all 418
all 419
* 0 117
* 51 17
+ 421 422
* 0 5
+ 424 55
+ 423 425
v n14
+ 426 427
* 51 117
* 0 17
+ 429 430
* 51 5
+ 432 48
+ 431 433
v n15
+ 434 435
= 428 436
+ 425 431
+ 438 425
v n12
+ 439 440
+ 433 423
+ 442 433
v n13
+ 443 444
= 441 445
imp 446 89
imp 437 447
imp 448 89
imp 449 89
all 450
imp 451 89
imp 452 89
all 453
imp 454 89
imp 455 89
all 456
imp 457 89
imp 458 89
all 459
imp 460 89
imp 461 89
v n11
* 463 463
v n10
* 465 465
+ 464 466
v n8
v n9
* 468 469
* 469 468
+ 470 471
+ 467 472
v n6
+ 473 474
* 465 463
* 463 465
+ 476 477
* 469 469
* 468 468
+ 479 480
+ 478 481
v n7
+ 482 483
= 475 484
* 463 469
* 465 468
+ 486 487
* 469 463
* 468 465
+ 489 490
+ 488 491
+ 492 472
+ 493 132
* 465 469
* 463 468
+ 495 496
* 468 463
* 469 465
+ 498 499
+ 497 500
+ 501 481
v n5
+ 502 503
= 494 504
imp 505 89
imp 485 506
imp 507 89
* 483 463
* 474 465
+ 509 510
* 132 469
* 503 468
+ 512 513
+ 511 514
+ 515 17
* 474 463
* 483 465
+ 517 518
* 503 469
* 132 468
+ 520 521
+ 519 522
+ 523 117
= 516 524
* 483 469
* 474 468
+ 526 527
* 503 463
* 132 465
+ 529 530
+ 528 531
+ 532 514
+ 533 1
* 474 469
* 483 468
+ 535 536
* 132 463
* 503 465
+ 538 539
+ 537 540
+ 541 522
+ 542 5
= 534 543
imp 544 89
imp 525 545
imp 546 89
+ 503 0
+ 548 229
+ 132 51
+ 550 231
= 549 551
imp 552 89
all 553
imp 554 89
imp 555 89
all 556
imp 557 89
+ 117 0
+ 559 229
= 560 323
imp 561 89
all 562
imp 563 89
imp 564 89
all 565
imp 566 89
imp 567 89
imp 558 568
imp 569 89
imp 570 89
+ 132 227
+ 572 231
= 549 573
imp 574 89
all 575
imp 576 89
imp 577 89
all 578
imp 579 89
imp 580 568
imp 581 89
imp 571 582
imp 547 583
imp 508 584
imp 462 585
all 586
all 587
all 588
all 589
all 590
all 591
all 592
all 593
all 594
all 595
all 596
all 597
imp 598 89
imp 420 599
imp 600 89
imp 601 89
imp 320 602
imp 603 89
imp 604 598
+ 463 0
+ 465 0
= 606 607
+ 469 0
+ 468 0
= 609 610
imp 611 89
imp 608 612
imp 613 89
imp 614 89
* 463 483
* 465 474
+ 616 617
* 468 503
* 469 132
+ 619 620
+ 618 621
* 465 117
* 463 17
+ 623 624
* 469 5
* 468 1
+ 626 627
+ 625 628
+ 622 629
* 465 483
* 463 474
+ 631 632
* 469 503
* 468 132
+ 634 635
+ 633 636
* 463 117
* 465 17
+ 638 639
* 468 5
* 469 1
+ 641 642
+ 640 643
+ 637 644
= 630 645
* 463 503
* 465 132
+ 647 648
* 469 483
* 468 474
+ 650 651
+ 649 652
+ 653 621
* 465 5
* 463 1
+ 655 656
* 468 117
* 469 17
+ 658 659
+ 657 660
+ 661 628
+ 654 662
* 465 503
* 463 132
+ 664 665
* 468 483
* 469 474
+ 667 668
+ 666 669
+ 670 636
* 463 5
* 465 1
+ 672 673
* 469 117
* 468 17
+ 675 676
+ 674 677
+ 678 643
+ 671 679
= 663 680
imp 681 89
imp 646 682
imp 683 89
+ 483 17
+ 474 117
= 685 686
+ 503 1
+ 132 5
= 688 689
imp 690 89
imp 687 691
imp 692 89
imp 684 693
imp 615 694
all 695
all 696
all 697
all 698
all 699
all 700
all 701
all 702
all 703
all 704
all 705
all 706
+ 483 0
+ 474 0
= 708 709
+ 132 0
= 548 711
imp 712 89
imp 710 713
imp 714 89
imp 715 89
= 559 322
+ 5 0
+ 1 0
= 718 719
imp 720 89
imp 717 721
imp 722 89
imp 723 89
* 483 117
* 474 17
+ 725 726
* 132 5
* 503 1
+ 728 729
+ 727 730
+ 731 0
* 474 117
* 483 17
+ 733 734
* 503 5
* 132 1
+ 736 737
+ 735 738
+ 739 0
= 732 740
* 483 5
* 474 1
+ 742 743
* 503 117
+ 745 151
+ 744 746
+ 747 730
+ 748 0
* 474 5
* 483 1
+ 750 751
* 132 117
* 503 17
+ 753 754
+ 752 755
+ 756 738
+ 757 0
= 749 758
imp 759 89
imp 741 760
imp 761 89
imp 762 89
imp 724 763
imp 716 764
all 765
all 766
all 767
all 768
all 769
all 770
all 771
all 772
+ 739 51
= 732 774
imp 775 760
imp 776 89
imp 777 89
all 778
imp 779 89
imp 780 89
all 781
imp 782 89
imp 783 89
all 784
imp 785 89
imp 786 89
all 787
imp 788 89
imp 789 724
all 790
all 791
all 792
all 793
= 559 332
imp 795 721
imp 796 89
imp 797 89
+ 117 51
= 799 322
imp 800 721
imp 801 89
imp 802 89
+ 1 51
= 718 804
imp 805 89
imp 717 806
imp 807 89
imp 808 89
+ 5 51
= 810 719
imp 811 89
imp 717 812
imp 813 89
imp 814 89
imp 795 806
imp 816 89
imp 817 89
imp 800 812
imp 819 89
imp 818 820
imp 815 821
imp 809 822
imp 803 823
imp 798 824
imp 789 825
all 826
all 827
all 828
all 829
imp 830 89
imp 794 831
imp 832 89
imp 833 89
imp 773 834
imp 835 89
imp 836 89
imp 707 837
imp 838 89
imp 839 830
+ 51 1
= 841 5
imp 842 89
all 843
imp 844 89
= 25 69
imp 846 89
all 847
imp 848 89
imp 845 849
all 850
all 851
= 70 5
imp 853 89
all 854
imp 855 89
imp 197 113
imp 856 857
all 858
all 859
= 8 0
imp 861 89
all 862
imp 863 89
imp 864 196
all 865
* 117 1
= 867 17
imp 868 89
all 869
imp 870 89
= 867 18
imp 872 89
all 873
imp 874 89
= 867 5
imp 876 89
all 877
imp 878 89
imp 875 879
imp 871 880
all 881
all 882
all 883
imp 875 871
imp 879 885
all 886
all 887
all 888
+ 17 153
+ 0 867
= 890 891
imp 892 89
all 893
imp 894 89
imp 895 89
all 896
imp 897 89
imp 898 856
all 899
all 900
+ 17 132
+ 902 736
+ 17 117
+ 904 729
= 903 905
imp 906 89
all 907
imp 908 89
imp 909 89
all 910
imp 911 89
+ 132 736
+ 117 729
= 913 914
imp 915 89
all 916
imp 917 89
imp 918 89
all 919
imp 920 89
imp 912 921
all 922
all 923
all 924
all 925
+ 117 728
+ 17 737
= 927 928
imp 929 89
all 930
imp 931 89
imp 932 89
all 933
imp 934 89
+ 17 728
+ 117 737
= 936 937
imp 938 89
all 939
imp 940 89
imp 941 89
all 942
imp 943 89
imp 935 944
all 945
all 946
all 947
imp 921 912
all 949
all 950
all 951
all 952
imp 856 898
all 954
all 955
+ 117 17
+ 957 737
= 927 958
imp 959 89
all 960
imp 961 89
imp 962 89
all 963
imp 964 89
imp 965 879
imp 879 965
imp 967 89
imp 966 968
imp 969 89
all 970
all 971
all 972
+ 904 1
= 974 5
imp 975 89
all 976
imp 977 89
imp 191 978
imp 935 979
all 980
all 981
all 982
= 7 17
imp 984 89
all 985
imp 986 89
imp 205 987
all 988
all 989
+ 5 117
= 174 991
imp 992 89
all 993
imp 994 89
imp 995 113
imp 935 996
all 997
all 998
all 999
= 174 117
imp 1001 89
all 1002
imp 1003 89
= 7 117
imp 1005 89
all 1006
imp 1007 89
imp 1008 109
imp 1004 1009
imp 935 1010
all 1011
all 1012
all 1013
+ 117 736
+ 17 729
= 1015 1016
imp 1017 89
all 1018
imp 1019 89
imp 1020 89
all 1021
imp 1022 89
= 913 1016
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
all 1028
imp 1029 89
imp 1023 1030
imp 921 1031
all 1032
all 1033
all 1034
all 1035
* 222 5
+ 503 1037
+ 132 117
* 222 1
+ 1039 1040
= 1038 1041
imp 1042 89
all 1043
imp 1044 89
imp 1045 89
all 1046
imp 1047 89
+ 138 1040
= 1038 1049
imp 1050 89
all 1051
imp 1052 89
imp 1053 89
all 1054
imp 1055 89
+ 117 1037
+ 17 1040
= 1057 1058
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
all 1063
imp 1064 89
imp 1056 1065
imp 1048 1066
all 1067
all 1068
all 1069
all 1070
+ 711 736
+ 957 729
= 1072 1073
imp 1074 89
all 1075
imp 1076 89
imp 1077 89
all 1078
imp 1079 89
= 913 1073
imp 1081 89
all 1082
imp 1083 89
imp 1084 89
all 1085
imp 1086 89
imp 1080 1087
imp 1087 1080
imp 1089 89
imp 1088 1090
imp 1091 89
all 1092
all 1093
all 1094
all 1095
+ 138 736
= 1097 1073
imp 1098 89
all 1099
imp 1100 89
imp 1101 89
all 1102
imp 1103 89
imp 921 1104
all 1105
all 1106
all 1107
all 1108
+ 483 132
+ 1110 641
+ 474 503
+ 1112 627
= 1111 1113
imp 1114 89
all 1115
imp 1116 89
imp 1117 89
all 1118
imp 1119 89
+ 503 17
+ 1121 641
+ 1039 627
= 1122 1123
imp 1124 89
all 1125
imp 1126 89
imp 1127 89
all 1128
imp 1129 89
+ 685 641
+ 686 627
= 1131 1132
imp 1133 89
all 1134
imp 1135 89
imp 1136 89
all 1137
imp 1138 89
imp 1130 1139
imp 1120 1140
all 1141
all 1142
all 1143
all 1144
all 1145
all 1146
all 1147
+ 444 468
* 427 5
+ 1149 1150
+ 440 469
* 427 1
+ 1152 1153
= 1151 1154
imp 1155 89
all 1156
imp 1157 89
imp 1158 89
all 1159
imp 1160 89
+ 463 474
+ 1162 1150
+ 465 483
+ 1164 1153
= 1163 1165
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
all 1170
imp 1171 89
imp 1172 89
imp 1161 1173
imp 1174 89
+ 469 132
+ 1176 1150
+ 468 503
+ 1178 1153
= 1177 1179
imp 1180 89
all 1181
imp 1182 89
imp 1183 89
all 1184
imp 1185 89
+ 685 1150
+ 686 1153
= 1187 1188
imp 1189 89
all 1190
imp 1191 89
imp 1192 89
all 1193
imp 1194 89
imp 1195 89
imp 1186 1196
imp 1197 89
+ 444 132
+ 1199 1150
+ 440 503
+ 1201 1153
= 1200 1202
imp 1203 89
all 1204
imp 1205 89
imp 1206 89
all 1207
imp 1208 89
+ 463 17
+ 1210 1150
+ 465 117
+ 1212 1153
= 1211 1213
imp 1214 89
all 1215
imp 1216 89
imp 1217 89
all 1218
imp 1219 89
imp 1220 89
imp 1209 1221
imp 1222 89
imp 1198 1223
imp 1175 1224
all 1225
all 1226
all 1227
all 1228
all 1229
all 1230
all 1231
all 1232
all 1233
all 1234
all 1235
all 1236
all 1237
+ 1121 750
+ 1039 743
= 1239 1240
imp 1241 89
all 1242
imp 1243 89
imp 1244 89
all 1245
imp 1246 89
+ 117 132
+ 1248 750
+ 17 503
+ 1250 743
= 1249 1251
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
imp 1247 1258
all 1259
all 1260
all 1261
all 1262
all 1263
+ 1176 655
+ 1178 673
= 1265 1266
imp 1267 89
all 1268
imp 1269 89
imp 1270 89
all 1271
imp 1272 89
+ 685 655
+ 686 673
= 1274 1275
imp 1276 89
all 1277
imp 1278 89
imp 1279 89
all 1280
imp 1281 89
imp 1282 89
imp 1273 1283
imp 1284 89
+ 503 468
+ 1286 655
+ 132 469
+ 1288 673
= 1287 1289
imp 1290 89
all 1291
imp 1292 89
imp 1293 89
all 1294
imp 1295 89
+ 117 474
+ 1297 655
+ 17 483
+ 1299 673
= 1298 1300
imp 1301 89
all 1302
imp 1303 89
imp 1304 89
all 1305
imp 1306 89
imp 1307 89
imp 1296 1308
imp 1309 89
imp 1285 1310
all 1311
all 1312
all 1313
all 1314
all 1315
all 1316
all 1317
all 1318
all 1319
+ 17 867
= 890 1321
imp 1322 89
all 1323
imp 1324 89
imp 1325 89
all 1326
imp 1327 89
all 1328
all 1329
= 118 18
imp 1331 1247
all 1332
all 1333
all 1334
all 1335
all 1336
= 1162 1164
= 1176 1178
imp 1339 89
imp 1338 1340
imp 1341 89
imp 1223 1198
imp 1342 1343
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
+ 503 750
+ 132 743
= 1358 1359
imp 1360 89
all 1361
imp 1362 89
imp 1363 89
all 1364
imp 1365 89
+ 117 750
+ 17 743
= 1367 1368
imp 1369 89
all 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
+ 503 117
+ 1376 750
+ 138 743
= 1377 1378
imp 1379 89
all 1380
imp 1381 89
imp 1382 89
all 1383
imp 1384 89
imp 1375 1385
imp 1366 1386
all 1387
all 1388
all 1389
all 1390
all 1391
+ 469 474
+ 1393 655
+ 468 483
+ 1395 673
= 1394 1396
imp 1397 89
all 1398
imp 1399 89
imp 1400 89
all 1401
imp 1402 89
+ 1121 655
+ 1039 673
= 1404 1405
imp 1406 89
all 1407
imp 1408 89
imp 1409 89
all 1410
imp 1411 89
+ 469 503
+ 474 17
+ 1413 1414
+ 1415 655
+ 468 132
+ 483 117
+ 1417 1418
+ 1419 673
= 1416 1420
imp 1421 89
all 1422
imp 1423 89
imp 1424 89
all 1425
imp 1426 89
imp 1412 1427
imp 1403 1428
all 1429
all 1430
all 1431
all 1432
all 1433
all 1434
all 1435
all 1436
all 1437
v n17
+ 1439 440
v n18
* 1441 5
+ 1440 1442
v n16
+ 1444 444
* 1441 1
+ 1445 1446
= 1443 1447
imp 1448 89
all 1449
imp 1450 89
imp 1451 89
all 1452
imp 1453 89
+ 435 465
+ 1455 1442
+ 427 463
+ 1457 1446
= 1456 1458
imp 1459 89
all 1460
imp 1461 89
imp 1462 89
all 1463
imp 1464 89
imp 1465 89
imp 1454 1466
imp 1467 89
+ 1176 1442
+ 1178 1446
= 1469 1470
imp 1471 89
all 1472
imp 1473 89
imp 1474 89
all 1475
imp 1476 89
+ 685 1442
+ 686 1446
= 1478 1479
imp 1480 89
all 1481
imp 1482 89
imp 1483 89
all 1484
imp 1485 89
imp 1486 89
imp 1477 1487
imp 1488 89
+ 1439 469
+ 440 132
+ 1490 1491
+ 1492 1442
+ 1444 468
+ 444 503
+ 1494 1495
+ 1496 1446
= 1493 1497
imp 1498 89
all 1499
imp 1500 89
imp 1501 89
all 1502
imp 1503 89
+ 435 483
+ 465 17
+ 1505 1506
+ 1507 1442
+ 427 474
+ 463 117
+ 1509 1510
+ 1511 1446
= 1508 1512
imp 1513 89
all 1514
imp 1515 89
imp 1516 89
all 1517
imp 1518 89
imp 1519 89
imp 1504 1520
imp 1521 89
imp 1489 1522
imp 1468 1523
all 1524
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
all 1537
all 1538
all 1539
all 1540
+ 658 430
+ 424 48
+ 1542 1543
+ 1544 474
+ 421 676
+ 1546 1543
+ 1547 483
= 1545 1548
+ 641 48
+ 421 430
+ 1550 1551
+ 1552 1543
+ 1553 132
+ 424 627
+ 1555 1551
+ 1556 1543
+ 1557 503
= 1554 1558
imp 1559 89
imp 1549 1560
imp 1561 89
imp 1562 89
all 1563
imp 1564 89
imp 1565 89
all 1566
imp 1567 89
imp 1568 89
all 1569
imp 1570 89
imp 1571 89
all 1572
imp 1573 89
+ 711 743
= 1358 1575
imp 1576 89
all 1577
imp 1578 89
imp 1579 89
all 1580
imp 1581 89
+ 322 743
= 1367 1583
imp 1584 89
all 1585
imp 1586 89
imp 1587 89
all 1588
imp 1589 89
imp 1590 89
imp 1582 1591
imp 1592 89
imp 1574 1593
imp 1593 1574
imp 1595 89
imp 1594 1596
imp 1597 89
all 1598
all 1599
all 1600
all 1601
all 1602
* 228 17
+ 421 1604
+ 229 48
+ 1605 1606
+ 1607 474
* 228 117
+ 1609 430
+ 424 231
+ 1610 1611
+ 1612 483
= 1608 1613
+ 1611 1605
+ 1615 1606
+ 1616 132
+ 1606 1610
+ 1618 1611
+ 1619 503
= 1617 1620
imp 1621 89
imp 1614 1622
imp 1623 89
imp 1624 89
all 1625
imp 1626 89
imp 1627 89
all 1628
imp 1629 89
imp 1630 89
all 1631
imp 1632 89
imp 1633 89
all 1634
imp 1635 89
+ 711 231
= 549 1637
imp 1638 89
all 1639
imp 1640 89
imp 1641 89
all 1642
imp 1643 89
imp 1644 568
imp 1645 89
imp 1636 1646
imp 1646 1636
imp 1648 89
imp 1647 1649
imp 1650 89
all 1651
all 1652
all 1653
all 1654
+ 1176 229
+ 1178 231
= 1656 1657
imp 1658 89
all 1659
imp 1660 89
imp 1661 89
all 1662
imp 1663 89
+ 685 229
+ 686 231
= 1665 1666
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
all 1671
imp 1672 89
imp 1673 89
imp 1664 1674
imp 1675 89
+ 1176 1037
+ 1178 1040
= 1677 1678
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
+ 685 1037
+ 686 1040
= 1686 1687
imp 1688 89
all 1689
imp 1690 89
imp 1691 89
all 1692
imp 1693 89
imp 1694 89
imp 1685 1695
imp 1696 89
imp 1676 1697
all 1698
all 1699
all 1700
all 1701
all 1702
all 1703
all 1704
all 1705
+ 709 1037
+ 1121 1040
= 1707 1708
imp 1709 89
all 1710
imp 1711 89
imp 1712 89
all 1713
imp 1714 89
+ 711 1037
+ 559 1040
= 1716 1717
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
all 1722
imp 1723 89
imp 1724 89
imp 1715 1725
imp 1726 89
+ 474 132
+ 1728 1037
+ 1376 17
+ 1730 1040
= 1729 1731
imp 1732 89
all 1733
imp 1734 89
imp 1735 89
all 1736
imp 1737 89
imp 1727 1738
all 1739
all 1740
all 1741
all 1742
all 1743
v n22
+ 426 1745
v n23
+ 434 1747
= 1746 1748
v n20
+ 439 1750
v n21
+ 443 1752
= 1751 1753
imp 1754 89
imp 1749 1755
imp 1756 89
imp 1757 89
all 1758
imp 1759 89
imp 1760 89
all 1761
imp 1762 89
imp 1763 89
all 1764
imp 1765 89
imp 1766 89
all 1767
imp 1768 89
imp 1769 89
+ 426 1441
v n19
+ 434 1772
= 1771 1773
+ 439 1444
+ 443 1439
= 1775 1776
imp 1777 89
imp 1774 1778
imp 1779 89
imp 1780 89
all 1781
imp 1782 89
imp 1783 89
all 1784
imp 1785 89
imp 1786 89
all 1787
imp 1788 89
imp 1789 89
all 1790
imp 1791 89
imp 1792 89
* 1747 1747
* 1745 1745
+ 1794 1795
* 1750 1752
* 1752 1750
+ 1797 1798
+ 1796 1799
+ 1800 17
* 1745 1747
* 1747 1745
+ 1802 1803
* 1752 1752
* 1750 1750
+ 1805 1806
+ 1804 1807
+ 1808 117
= 1801 1809
* 1747 1752
* 1745 1750
+ 1811 1812
* 1752 1747
* 1750 1745
+ 1814 1815
+ 1813 1816
+ 1817 1799
+ 1818 1
* 1745 1752
* 1747 1750
+ 1820 1821
* 1750 1747
* 1752 1745
+ 1823 1824
+ 1822 1825
+ 1826 1807
+ 1827 5
= 1819 1828
imp 1829 89
imp 1810 1830
imp 1831 89
* 117 1747
* 17 1745
+ 1833 1834
* 1 1752
* 5 1750
+ 1836 1837
+ 1835 1838
+ 1839 427
* 17 1747
* 117 1745
+ 1841 1842
* 5 1752
* 1 1750
+ 1844 1845
+ 1843 1846
+ 1847 435
= 1840 1848
* 117 1752
* 17 1750
+ 1850 1851
* 5 1747
* 1 1745
+ 1853 1854
+ 1852 1855
+ 1856 1838
+ 1857 440
* 17 1752
* 117 1750
+ 1859 1860
* 1 1747
* 5 1745
+ 1862 1863
+ 1861 1864
+ 1865 1846
+ 1866 444
= 1858 1867
imp 1868 89
imp 1849 1869
imp 1870 89
imp 1871 89
imp 1832 1872
imp 1873 89
imp 1874 89
all 1875
imp 1876 89
imp 1877 89
all 1878
imp 1879 89
imp 1880 89
all 1881
imp 1882 89
imp 1883 89
all 1884
imp 1885 89
* 1772 1772
* 1441 1441
+ 1887 1888
* 1444 1439
* 1439 1444
+ 1890 1891
+ 1889 1892
+ 1893 17
* 1441 1772
* 1772 1441
+ 1895 1896
* 1439 1439
* 1444 1444
+ 1898 1899
+ 1897 1900
+ 1901 117
= 1894 1902
* 1772 1439
* 1441 1444
+ 1904 1905
* 1439 1772
* 1444 1441
+ 1907 1908
+ 1906 1909
+ 1910 1892
+ 1911 1
* 1441 1439
* 1772 1444
+ 1913 1914
* 1444 1772
* 1439 1441
+ 1916 1917
+ 1915 1918
+ 1919 1900
+ 1920 5
= 1912 1921
imp 1922 89
imp 1903 1923
imp 1924 89
* 117 1772
* 17 1441
+ 1926 1927
* 1 1439
* 5 1444
+ 1929 1930
+ 1928 1931
+ 1932 465
* 17 1772
* 117 1441
+ 1934 1935
* 5 1439
* 1 1444
+ 1937 1938
+ 1936 1939
+ 1940 463
= 1933 1941
* 117 1439
* 17 1444
+ 1943 1944
* 5 1772
* 1 1441
+ 1946 1947
+ 1945 1948
+ 1949 1931
+ 1950 468
* 17 1439
* 117 1444
+ 1952 1953
* 1 1772
* 5 1441
+ 1955 1956
+ 1954 1957
+ 1958 1939
+ 1959 469
= 1951 1960
imp 1961 89
imp 1942 1962
imp 1963 89
imp 1964 89
imp 1925 1965
imp 1966 89
imp 1967 89
all 1968
imp 1969 89
imp 1970 89
all 1971
imp 1972 89
imp 1973 89
all 1974
imp 1975 89
imp 1976 89
all 1977
imp 1978 89
+ 463 483
+ 1980 17
+ 465 474
+ 1982 117
= 1981 1983
+ 1413 1
+ 1417 5
= 1985 1986
imp 1987 89
imp 1984 1988
imp 1989 89
+ 426 474
+ 434 483
= 1991 1992
+ 439 132
+ 443 503
= 1994 1995
imp 1996 89
imp 1993 1997
imp 1998 89
imp 1999 89
all 2000
imp 2001 89
imp 2002 89
all 2003
imp 2004 89
imp 2005 89
all 2006
imp 2007 89
imp 2008 89
all 2009
imp 2010 89
imp 2011 1636
imp 1990 2012
imp 1979 2013
imp 1886 2014
imp 1793 2015
imp 1770 2016
all 2017
all 2018
all 2019
all 2020
all 2021
all 2022
all 2023
all 2024
all 2025
all 2026
all 2027
all 2028
all 2029
all 2030
all 2031
all 2032
all 2033
all 2034
all 2035
all 2036
imp 2037 89
imp 1744 2038
imp 2039 89
imp 2040 89
imp 1706 2041
imp 2042 89
imp 2043 89
imp 1655 2044
imp 2045 89
imp 2046 89
imp 1603 2047
imp 2048 89
imp 2049 1706
+ 151 736
* 117 17
+ 2052 729
= 2051 2053
imp 2054 89
all 2055
imp 2056 89
imp 2057 89
all 2058
imp 2059 89
imp 921 2060
all 2061
all 2062
all 2063
all 2064
+ 727 755
+ 2066 641
+ 735 746
+ 2068 627
= 2067 2069
imp 2070 89
all 2071
imp 2072 89
imp 2073 89
all 2074
imp 2075 89
imp 1120 2076
all 2077
all 2078
all 2079
all 2080
all 2081
all 2082
all 2083
+ 636 735
+ 2085 655
+ 621 727
+ 2087 673
= 2086 2088
imp 2089 89
all 2090
imp 2091 89
imp 2092 89
all 2093
imp 2094 89
imp 1412 2095
imp 1403 2096
all 2097
all 2098
all 2099
all 2100
all 2101
all 2102
all 2103
all 2104
all 2105
+ 1039 750
+ 1121 743
= 2107 2108
imp 2109 89
all 2110
imp 2111 89
imp 2112 89
all 2113
imp 2114 89
imp 1247 2115
all 2116
all 2117
all 2118
all 2119
all 2120
* 1439 469
* 1444 468
+ 2122 2123
* 427 483
* 435 474
+ 2125 2126
+ 2124 2127
* 440 503
* 444 132
+ 2129 2130
+ 2131 640
+ 2128 2132
+ 2133 1442
* 1444 469
* 1439 468
+ 2135 2136
* 435 483
* 427 474
+ 2138 2139
+ 2137 2140
* 444 503
* 440 132
+ 2142 2143
+ 2144 625
+ 2141 2145
+ 2146 1446
= 2134 2147
imp 2148 89
all 2149
imp 2150 89
imp 2151 89
all 2152
imp 2153 89
* 1439 483
* 1444 474
+ 2155 2156
* 435 469
* 427 468
+ 2158 2159
+ 2157 2160
+ 2161 2127
* 440 117
* 444 17
+ 2163 2164
+ 2165 666
+ 2166 640
+ 2162 2167
+ 2168 1442
* 1444 483
* 1439 474
+ 2170 2171
* 427 469
* 435 468
+ 2173 2174
+ 2172 2175
+ 2176 2140
* 444 117
* 440 17
+ 2178 2179
+ 2180 649
+ 2181 625
+ 2177 2182
+ 2183 1446
= 2169 2184
imp 2185 89
all 2186
imp 2187 89
imp 2188 89
all 2189
imp 2190 89
imp 2191 89
imp 2154 2192
imp 2193 89
imp 1489 2194
imp 1468 2195
all 2196
all 2197
all 2198
all 2199
all 2200
all 2201
all 2202
all 2203
all 2204
all 2205
all 2206
all 2207
all 2208
all 2209
all 2210
all 2211
all 2212
= 689 957
+ 474 742
+ 1121 751
= 2215 2216
imp 2217 89
all 2218
imp 2219 89
imp 2220 89
all 2221
imp 2222 89
+ 132 742
+ 957 751
= 2224 2225
imp 2226 89
all 2227
imp 2228 89
imp 2229 89
all 2230
imp 2231 89
imp 2223 2232
imp 2214 2233
all 2234
all 2235
all 2236
all 2237
all 2238
all 2239
+ 753 430
+ 2241 728
+ 421 151
+ 2243 0
+ 2244 737
= 2242 2245
imp 2246 89
all 2247
imp 2248 89
imp 2249 89
all 2250
imp 2251 89
all 2252
all 2253
all 2254
+ 1037 48
+ 1551 2256
+ 2257 474
+ 424 1040
+ 1551 2259
+ 2260 483
= 2258 2261
* 222 17
+ 421 2263
+ 1543 2264
+ 2265 2256
+ 2266 132
* 222 117
+ 2268 430
+ 1543 2269
+ 2270 2259
+ 2271 503
= 2267 2272
imp 2273 89
imp 2262 2274
imp 2275 89
imp 2276 89
all 2277
imp 2278 89
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
all 2283
imp 2284 89
imp 2285 89
all 2286
imp 2287 89
+ 711 1040
= 1038 2289
imp 2290 89
all 2291
imp 2292 89
imp 2293 89
all 2294
imp 2295 89
+ 322 1040
= 1057 2297
imp 2298 89
all 2299
imp 2300 89
imp 2301 89
all 2302
imp 2303 89
imp 2304 89
imp 2296 2305
imp 2306 89
imp 2288 2307
all 2308
all 2309
all 2310
all 2311
v n26
+ 426 2313
v n27
+ 434 2315
= 2314 2316
v n24
+ 439 2318
v n25
+ 443 2320
= 2319 2321
imp 2322 89
imp 2317 2323
imp 2324 89
imp 2325 89
all 2326
imp 2327 89
imp 2328 89
all 2329
imp 2330 89
imp 2331 89
all 2332
imp 2333 89
imp 2334 89
all 2335
imp 2336 89
imp 2337 89
* 2315 2315
* 2313 2313
+ 2339 2340
* 2318 2320
* 2320 2318
+ 2342 2343
+ 2341 2344
+ 2345 17
* 2313 2315
* 2315 2313
+ 2347 2348
* 2320 2320
* 2318 2318
+ 2350 2351
+ 2349 2352
+ 2353 117
= 2346 2354
* 2315 2320
* 2313 2318
+ 2356 2357
* 2320 2315
* 2318 2313
+ 2359 2360
+ 2358 2361
+ 2362 2344
+ 2363 1
* 2313 2320
* 2315 2318
+ 2365 2366
* 2318 2315
* 2320 2313
+ 2368 2369
+ 2367 2370
+ 2371 2352
+ 2372 5
= 2364 2373
imp 2374 89
imp 2355 2375
imp 2376 89
* 117 2315
* 17 2313
+ 2378 2379
* 1 2320
* 5 2318
+ 2381 2382
+ 2380 2383
+ 2384 1441
* 17 2315
* 117 2313
+ 2386 2387
* 5 2320
* 1 2318
+ 2389 2390
+ 2388 2391
+ 2392 1772
= 2385 2393
* 117 2320
* 17 2318
+ 2395 2396
* 5 2315
* 1 2313
+ 2398 2399
+ 2397 2400
+ 2401 2383
+ 2402 1444
* 17 2320
* 117 2318
+ 2404 2405
* 1 2315
* 5 2313
+ 2407 2408
+ 2406 2409
+ 2410 2391
+ 2411 1439
= 2403 2412
imp 2413 89
imp 2394 2414
imp 2415 89
imp 2416 89
imp 2377 2417
imp 2418 89
imp 2419 89
all 2420
imp 2421 89
imp 2422 89
all 2423
imp 2424 89
imp 2425 89
all 2426
imp 2427 89
imp 2428 89
all 2429
imp 2430 89
+ 644 0
+ 629 51
= 2432 2433
+ 679 0
+ 662 0
= 2435 2436
imp 2437 89
imp 2434 2438
imp 2439 89
imp 2440 89
all 2441
imp 2442 89
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
all 2447
imp 2448 89
imp 2449 89
all 2450
imp 2451 89
+ 435 515
+ 2453 17
+ 427 523
+ 2455 117
= 2454 2456
+ 444 533
+ 2458 1
+ 440 542
+ 2460 5
= 2459 2461
imp 2462 89
imp 2457 2463
imp 2464 89
+ 474 51
= 708 2466
imp 2467 713
imp 2468 89
imp 2469 89
+ 483 51
= 2471 709
imp 2472 713
imp 2473 89
imp 2470 2474
imp 2288 2475
imp 2465 2476
imp 2452 2477
imp 1886 2478
imp 2431 2479
imp 1770 2480
imp 2338 2481
all 2482
all 2483
all 2484
all 2485
all 2486
all 2487
all 2488
all 2489
all 2490
all 2491
all 2492
all 2493
all 2494
all 2495
all 2496
all 2497
all 2498
all 2499
all 2500
all 2501
all 2502
all 2503
all 2504
all 2505
imp 2049 2506
imp 839 2507
imp 604 2508
hyp
mp 604 2510 2510
mp 839 2511 2510
mp 2049 2512 2510
intro 2513
intro 2514
intro 2515
intro 2516
= 610 2471
= 709 548
imp 2519 89
imp 2518 2520
imp 2521 89
imp 2522 89
+ 468 51
= 2524 708
imp 2525 2520
imp 2526 89
imp 2523 2527
= 609 2524
imp 710 89
imp 2529 2530
imp 2531 89
imp 2532 89
+ 469 51
= 2534 610
imp 2535 2530
imp 2536 89
imp 2533 2537
= 607 2534
= 610 708
imp 2540 89
imp 2539 2541
imp 2542 89
imp 2543 89
+ 465 51
= 2545 609
imp 2546 2541
imp 2547 89
imp 2544 2548
= 606 2545
imp 2550 612
imp 2551 89
imp 2552 89
+ 463 51
= 2554 607
imp 2555 612
imp 2556 89
imp 2553 2557
+ 440 0
= 2559 2554
= 607 609
imp 2561 89
imp 2560 2562
imp 2563 89
imp 2564 89
+ 440 51
= 2566 606
imp 2567 2562
imp 2568 89
imp 2565 2569
+ 444 0
= 2571 2566
imp 608 89
imp 2572 2573
imp 2574 89
imp 2575 89
+ 444 51
= 2577 2559
imp 2578 2573
imp 2579 89
imp 2576 2580
+ 427 0
= 2582 2577
= 2559 606
imp 2584 89
imp 2583 2585
imp 2586 89
imp 2587 89
+ 427 51
= 2589 2571
imp 2590 2585
imp 2591 89
imp 2588 2592
+ 435 0
= 2594 2589
= 2571 2559
imp 2596 89
imp 2595 2597
imp 2598 89
imp 2599 89
+ 435 51
= 2601 2582
imp 2602 2597
imp 2603 89
imp 2600 2604
+ 2320 0
+ 2606 229
+ 2318 51
+ 2608 231
= 2607 2609
imp 2610 89
all 2611
imp 2612 89
imp 2613 89
all 2614
imp 2615 89
+ 1747 0
+ 2617 229
+ 1745 0
+ 2619 231
= 2618 2620
imp 2621 89
all 2622
imp 2623 89
imp 2624 89
all 2625
imp 2626 89
imp 2627 89
imp 2616 2628
imp 2629 89
imp 2630 89
+ 2318 227
+ 2632 231
= 2607 2633
imp 2634 89
all 2635
imp 2636 89
imp 2637 89
all 2638
imp 2639 89
imp 2640 2628
imp 2641 89
imp 2631 2642
+ 1752 0
+ 2644 229
+ 1750 51
+ 2646 231
= 2645 2647
imp 2648 89
all 2649
imp 2650 89
imp 2651 89
all 2652
imp 2653 89
+ 1772 0
+ 2655 229
+ 1441 0
+ 2657 231
= 2656 2658
imp 2659 89
all 2660
imp 2661 89
imp 2662 89
all 2663
imp 2664 89
imp 2665 89
imp 2654 2666
imp 2667 89
imp 2668 89
+ 1750 227
+ 2670 231
= 2645 2671
imp 2672 89
all 2673
imp 2674 89
imp 2675 89
all 2676
imp 2677 89
imp 2678 2666
imp 2679 89
imp 2669 2680
imp 2604 89
= 2594 2582
imp 2572 89
imp 2683 2684
imp 2685 89
imp 2686 89
imp 2578 89
imp 2683 2688
imp 2689 89
imp 2690 89
imp 2595 2684
imp 2692 89
imp 2693 89
imp 2602 2688
imp 2695 89
imp 2694 2696
imp 2691 2697
imp 2687 2698
imp 2682 2699
imp 2600 2700
= 0 51
= 841 51
imp 2703 89
all 2704
imp 2705 89
= 0 1
imp 2707 89
imp 845 2708
spec 194 0 2510
spec 2709 51 2710
+ 51 0
= 2712 51
spec 2704 0 2510
add0 51
law 2715
mp 2713 2714 2716
intro 2717
mp 2706 2711 2718
= 1 51
= 841 222
imp 2721 89
all 2722
imp 2723 89
+ 221 1
= 2725 222
imp 2726 89
all 2727
imp 2728 89
+ 51 1037
+ 0 1040
= 2730 2731
imp 2732 89
all 2733
imp 2734 89
imp 2735 89
all 2736
imp 2737 89
= 2730 1058
imp 2739 89
all 2740
imp 2741 89
imp 2742 89
all 2743
imp 2744 89
= 7 222
imp 2746 89
all 2747
imp 2748 89
= 51 1
imp 2749 2750
imp 2729 2751
imp 2745 2752
= 174 222
imp 2754 89
all 2755
imp 2756 89
imp 2749 109
imp 2757 2758
imp 1065 2759
all 2760
spec 1013 222 2510
spec 2761 51 2762
spec 2753 0 2763
+ 463 1037
+ 607 1040
= 2765 2766
imp 2767 89
all 2768
imp 2769 89
imp 2770 89
all 2771
imp 2772 89
+ 2545 1040
= 2765 2774
imp 2775 89
all 2776
imp 2777 89
imp 2778 89
all 2779
imp 2780 89
+ 440 1037
+ 2554 1040
= 2782 2783
imp 2784 89
all 2785
imp 2786 89
imp 2787 89
all 2788
imp 2789 89
+ 1210 1040
= 2782 2791
imp 2792 89
all 2793
imp 2794 89
imp 2795 89
all 2796
imp 2797 89
imp 2798 2745
imp 2790 2799
+ 444 1037
+ 440 117
+ 2802 1040
= 2801 2803
imp 2804 89
all 2805
imp 2806 89
imp 2807 89
all 2808
imp 2809 89
+ 440 17
+ 2811 1040
= 2801 2812
imp 2813 89
all 2814
imp 2815 89
imp 2816 89
all 2817
imp 2818 89
imp 2819 1065
imp 2810 2820
all 2821
+ 427 1037
= 2823 1041
imp 2824 89
all 2825
imp 2826 89
imp 2827 89
all 2828
imp 2829 89
= 2823 1049
imp 2831 89
all 2832
imp 2833 89
imp 2834 89
all 2835
imp 2836 89
imp 2837 1065
imp 2830 2838
all 2839
all 2840
spec 1070 469 2510
spec 2841 468 2842
spec 2822 51 2843
spec 2800 0 2844
+ 606 1037
= 2846 2774
imp 2847 89
all 2848
imp 2849 89
imp 2850 89
all 2851
imp 2852 89
imp 2853 2781
imp 2781 2853
imp 2855 89
imp 2854 2856
+ 2559 1037
= 2858 2791
imp 2859 89
all 2860
imp 2861 89
imp 2862 89
all 2863
imp 2864 89
imp 2865 2798
imp 2798 2865
imp 2867 89
imp 2866 2868
imp 2869 89
+ 2571 1037
+ 957 1040
= 2871 2872
imp 2873 89
all 2874
imp 2875 89
imp 2876 89
all 2877
imp 2878 89
= 2801 2872
imp 2880 89
all 2881
imp 2882 89
imp 2883 89
all 2884
imp 2885 89
imp 2879 2886
imp 2886 2879
imp 2888 89
imp 2887 2889
imp 2890 89
all 2891
= 1716 2872
imp 2893 89
all 2894
imp 2895 89
imp 2896 89
all 2897
imp 2898 89
+ 132 1037
= 2900 2872
imp 2901 89
all 2902
imp 2903 89
imp 2904 89
all 2905
imp 2906 89
imp 2899 2907
imp 2907 2899
imp 2909 89
imp 2908 2910
imp 2911 89
all 2912
all 2913
spec 1095 222 2510
spec 2914 469 2915
spec 2892 468 2916
spec 2870 51 2917
mp 2854 2510 2510
intro 2919
intro 2920
mp 2857 2918 2921
intro 2922
dne 2923
* 0 0
* 51 0
+ 2925 2926
* 0 227
+ 2928 2926
+ 2927 2929
+ 2926 2925
+ 2930 2931
+ 0 2932
+ 2933 0
+ 2934 1037
* 51 227
+ 2936 2925
+ 2931 2937
+ 2938 2927
+ 0 2939
+ 2940 51
+ 2941 1040
= 2935 2942
imp 2943 89
all 2944
imp 2945 89
imp 2946 89
all 2947
imp 2948 89
+ 463 2940
+ 2950 1037
+ 465 2933
+ 2952 1040
= 2951 2953
imp 2954 89
all 2955
imp 2956 89
imp 2957 89
all 2958
imp 2959 89
+ 440 2940
+ 2961 1037
+ 463 2933
+ 2963 1040
= 2962 2964
imp 2965 89
all 2966
imp 2967 89
imp 2968 89
all 2969
imp 2970 89
+ 2933 17
+ 2972 1037
= 2973 2942
imp 2974 89
all 2975
imp 2976 89
imp 2977 89
all 2978
imp 2979 89
+ 2811 1037
= 2981 2783
imp 2982 89
all 2983
imp 2984 89
imp 2985 89
all 2986
imp 2987 89
imp 2980 2988
imp 2971 2989
+ 444 2940
+ 2991 1037
+ 440 2933
+ 2993 1040
= 2992 2994
imp 2995 89
all 2996
imp 2997 89
imp 2998 89
all 2999
imp 3000 89
+ 2940 117
+ 3002 1040
= 2973 3003
imp 3004 89
all 3005
imp 3006 89
imp 3007 89
all 3008
imp 3009 89
+ 444 17
+ 3011 1037
= 3012 2803
imp 3013 89
all 3014
imp 3015 89
imp 3016 89
all 3017
imp 3018 89
imp 3010 3019
imp 3001 3020
all 3021
+ 427 132
+ 3023 1037
+ 444 2933
+ 3025 1040
= 3024 3026
imp 3027 89
all 3028
imp 3029 89
imp 3030 89
all 3031
imp 3032 89
= 2973 1041
imp 3034 89
all 3035
imp 3036 89
imp 3037 89
all 3038
imp 3039 89
+ 427 17
+ 3041 1037
+ 444 117
+ 3043 1040
= 3042 3044
imp 3045 89
all 3046
imp 3047 89
imp 3048 89
all 3049
imp 3050 89
imp 3040 3051
imp 3033 3052
all 3053
all 3054
+ 435 132
+ 3056 1037
+ 427 503
+ 3058 1040
= 3057 3059
imp 3060 89
all 3061
imp 3062 89
imp 3063 89
all 3064
imp 3065 89
+ 1121 1037
= 3067 1041
imp 3068 89
all 3069
imp 3070 89
imp 3071 89
all 3072
imp 3073 89
+ 435 17
+ 3075 1037
+ 427 117
+ 3077 1040
= 3076 3078
imp 3079 89
all 3080
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
imp 3074 3085
imp 3066 3086
all 3087
all 3088
all 3089
+ 1444 132
+ 3091 1037
+ 1112 1040
= 3092 3093
imp 3094 89
all 3095
imp 3096 89
imp 3097 89
all 3098
imp 3099 89
+ 1444 17
+ 3101 1037
= 3102 1687
imp 3103 89
all 3104
imp 3105 89
imp 3106 89
all 3107
imp 3108 89
imp 3074 3109
imp 3100 3110
all 3111
all 3112
all 3113
all 3114
+ 1110 1037
= 3116 3093
imp 3117 89
all 3118
imp 3119 89
imp 3120 89
all 3121
imp 3122 89
imp 3074 1694
imp 3123 3124
all 3125
all 3126
all 3127
all 3128
all 3129
spec 1147 222 2510
spec 3130 469 3131
spec 3115 468 3132
spec 3090 2933 3133
spec 3055 2940 3134
spec 3022 51 3135
spec 2990 0 3136
+ 2937 2927
+ 0 3138
+ 444 3139
+ 3140 1037
+ 2929 2931
+ 227 3142
+ 440 3143
+ 3144 1040
= 3141 3145
imp 3146 89
all 3147
imp 3148 89
imp 3149 89
all 3150
imp 3151 89
imp 2960 89
imp 3152 3153
* 1439 1752
* 1444 1750
+ 3155 3156
* 427 1772
* 435 1441
+ 3158 3159
+ 3157 3160
+ 2320 3161
+ 3162 3139
+ 3163 1037
* 1444 1752
* 1439 1750
+ 3165 3166
* 435 1772
* 427 1441
+ 3168 3169
+ 3167 3170
+ 2318 3171
+ 3172 3143
+ 3173 1040
= 3164 3174
imp 3175 89
all 3176
imp 3177 89
imp 3178 89
all 3179
imp 3180 89
* 435 1752
* 427 1750
+ 3182 3183
+ 1909 3184
+ 3185 3160
+ 1747 3186
+ 3187 2940
+ 3188 1037
* 427 1752
* 435 1750
+ 3190 3191
+ 1918 3192
+ 3193 3170
+ 1745 3194
+ 3195 2933
+ 3196 1040
= 3189 3197
imp 3198 89
all 3199
imp 3200 89
imp 3201 89
all 3202
imp 3203 89
imp 3204 89
imp 3181 3205
imp 3206 89
* 440 1439
* 444 1444
+ 3208 3209
+ 3170 3210
+ 1747 3211
+ 3212 465
* 444 1439
* 440 1444
+ 3214 3215
+ 3160 3216
+ 1745 3217
+ 3218 463
= 3213 3219
* 435 1439
* 427 1444
+ 3221 3222
* 444 1772
* 440 1441
+ 3224 3225
+ 3223 3226
+ 3227 3210
+ 1752 3228
+ 3229 468
* 427 1439
* 435 1444
+ 3231 3232
* 440 1772
* 444 1441
+ 3234 3235
+ 3233 3236
+ 3237 3216
+ 1750 3238
+ 3239 469
= 3230 3240
imp 3241 89
imp 3220 3242
imp 3243 89
+ 3156 3168
+ 3235 3231
+ 3245 3246
+ 2318 3247
+ 3248 463
+ 3191 1916
+ 3169 3214
+ 3250 3251
+ 1747 3252
+ 3253 440
= 3249 3254
+ 1908 3221
+ 3183 3224
+ 3256 3257
+ 3258 3246
+ 1745 3259
+ 3260 469
+ 3159 1890
* 444 1750
+ 3263 3158
+ 3262 3264
+ 3265 3251
+ 1752 3266
+ 3267 465
= 3261 3268
imp 3269 89
imp 3255 3270
imp 3271 89
* 1441 1745
+ 3273 3155
+ 3274 3250
+ 2313 3275
+ 3276 3139
+ 3277 1037
* 1439 1745
* 1441 1752
+ 3279 3280
+ 3281 3245
+ 2320 3282
+ 3283 3143
+ 3284 1040
= 3278 3285
imp 3286 89
all 3287
imp 3288 89
imp 3289 89
all 3290
imp 3291 89
* 1441 1750
+ 3293 1907
* 1444 1745
+ 3295 3182
+ 3294 3296
+ 3297 3250
+ 2318 3298
+ 3299 17
+ 3300 1037
+ 3166 1895
* 435 1745
+ 3303 3165
+ 3302 3304
+ 3305 3245
+ 1747 3306
+ 3307 2933
+ 3308 1040
= 3301 3309
imp 3310 89
all 3311
imp 3312 89
imp 3313 89
all 3314
imp 3315 89
imp 3316 89
imp 3292 3317
imp 3318 89
+ 427 3139
+ 3320 1037
+ 444 3143
+ 3322 1040
= 3321 3323
imp 3324 89
all 3325
imp 3326 89
imp 3327 89
all 3328
imp 3329 89
= 2981 2964
imp 3331 89
all 3332
imp 3333 89
imp 3334 89
all 3335
imp 3336 89
imp 3337 89
imp 3330 3338
imp 3339 89
imp 3319 3340
imp 3272 3341
+ 3162 440
+ 3172 444
= 3343 3344
+ 3187 465
+ 3195 463
= 3346 3347
imp 3348 89
imp 3345 3349
imp 3350 89
* 1772 1747
+ 3352 3273
+ 3353 3167
+ 2315 3354
+ 3355 3139
+ 3356 1037
* 1441 1747
* 1772 1745
+ 3358 3359
+ 3360 3157
+ 2313 3361
+ 3362 3143
+ 3363 1040
= 3357 3364
imp 3365 89
all 3366
imp 3367 89
imp 3368 89
all 3369
imp 3370 89
* 1772 1752
+ 3372 3293
* 1439 1747
+ 3374 3295
+ 3373 3375
+ 3376 3167
+ 2320 3377
+ 3378 17
+ 3379 1037
* 1772 1750
+ 3280 3381
* 1444 1747
+ 3383 3279
+ 3382 3384
+ 3385 3157
+ 2318 3386
+ 3387 117
+ 3388 1040
= 3380 3389
imp 3390 89
all 3391
imp 3392 89
imp 3393 89
all 3394
imp 3395 89
imp 3396 89
imp 3371 3397
imp 3398 89
+ 435 3139
+ 3400 1037
+ 427 3143
+ 3402 1040
= 3401 3403
imp 3404 89
all 3405
imp 3406 89
imp 3407 89
all 3408
imp 3409 89
imp 3019 89
imp 3410 3411
imp 3412 89
imp 3399 3413
imp 3351 3414
all 3415
+ 3276 444
+ 3283 427
= 3417 3418
+ 3299 463
+ 3307 440
= 3420 3421
imp 3422 89
imp 3419 3423
imp 3424 89
v n28
* 1750 2318
+ 3427 3352
+ 3428 3281
+ 3426 3429
+ 3430 132
+ 3431 1037
* 1772 2318
+ 3433 1823
+ 3434 3274
+ 2315 3435
+ 3436 3143
+ 3437 1040
= 3432 3438
imp 3439 89
all 3440
imp 3441 89
imp 3442 89
all 3443
imp 3444 89
+ 1815 3372
* 1441 2318
+ 3447 3374
+ 3446 3448
+ 3449 3281
+ 2313 3450
+ 3451 17
+ 3452 1037
+ 3359 1797
* 1439 2318
+ 3455 3358
+ 3454 3456
+ 3457 3274
+ 2320 3458
+ 3459 117
+ 3460 1040
= 3453 3461
imp 3462 89
all 3463
imp 3464 89
imp 3465 89
all 3466
imp 3467 89
imp 3468 89
imp 3445 3469
imp 3470 89
+ 435 3143
+ 3472 1040
= 3092 3473
imp 3474 89
all 3475
imp 3476 89
imp 3477 89
all 3478
imp 3479 89
imp 3051 89
imp 3480 3481
imp 3482 89
imp 3471 3483
imp 3425 3484
all 3485
all 3486
+ 3355 427
+ 3362 435
= 3488 3489
+ 3378 440
+ 3387 444
= 3491 3492
imp 3493 89
imp 3490 3494
imp 3495 89
v n29
* 1752 2320
+ 3498 3427
+ 3499 3360
+ 3497 3500
+ 3501 132
+ 3502 1037
* 1750 2320
* 1752 2318
+ 3504 3505
+ 3506 3353
+ 3426 3507
+ 3508 503
+ 3509 1040
= 3503 3510
imp 3511 89
all 3512
imp 3513 89
imp 3514 89
all 3515
imp 3516 89
* 1772 2320
+ 3518 3447
+ 1816 3519
+ 3520 3360
+ 2315 3521
+ 3522 17
+ 3523 1037
* 1441 2320
+ 3525 3433
+ 1825 3526
+ 3527 3353
+ 2313 3528
+ 3529 117
+ 3530 1040
= 3524 3531
imp 3532 89
all 3533
imp 3534 89
imp 3535 89
all 3536
imp 3537 89
imp 3538 89
imp 3517 3539
imp 3540 89
+ 1439 132
+ 3542 1037
+ 1444 503
+ 3544 1040
= 3543 3545
imp 3546 89
all 3547
imp 3548 89
imp 3549 89
all 3550
imp 3551 89
imp 3085 89
imp 3552 3553
imp 3554 89
imp 3541 3555
imp 3496 3556
all 3557
all 3558
all 3559
+ 3430 435
+ 3436 1444
= 3561 3562
+ 3451 132
+ 3459 427
= 3564 3565
imp 3566 89
imp 3563 3567
imp 3568 89
v n30
* 1745 2313
+ 3571 3498
+ 3572 3434
+ 3570 3573
+ 3574 132
+ 3575 1037
* 1752 2313
* 1745 2320
+ 3577 3578
+ 3579 3428
+ 3497 3580
+ 3581 503
+ 3582 1040
= 3576 3583
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
all 3588
imp 3589 89
* 1745 2318
+ 3591 1814
* 1750 2313
+ 3593 3518
+ 3592 3594
+ 3595 3434
+ 3426 3596
+ 3597 17
+ 3598 1037
+ 3505 1802
* 1772 2313
+ 3601 3504
+ 3600 3602
+ 3603 3428
+ 2315 3604
+ 3605 117
+ 3606 1040
= 3599 3607
imp 3608 89
all 3609
imp 3610 89
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
imp 3590 3615
imp 3616 89
+ 1441 132
+ 3618 1037
+ 1439 503
+ 3620 1040
= 3619 3621
imp 3622 89
all 3623
imp 3624 89
imp 3625 89
all 3626
imp 3627 89
imp 3109 89
imp 3628 3629
imp 3630 89
imp 3617 3631
imp 3569 3632
all 3633
all 3634
all 3635
all 3636
+ 3501 1444
+ 3508 1439
= 3638 3639
+ 3522 132
+ 3529 503
= 3641 3642
imp 3643 89
imp 3640 3644
imp 3645 89
v n31
* 1747 2315
+ 3648 3571
+ 3649 3506
+ 3647 3650
+ 3651 132
+ 3652 1037
* 1745 2315
* 1747 2313
+ 3654 3655
+ 3656 3499
+ 3570 3657
+ 3658 503
+ 3659 1040
= 3653 3660
imp 3661 89
all 3662
imp 3663 89
imp 3664 89
all 3665
imp 3666 89
* 1747 2320
+ 3668 3591
* 1752 2315
+ 3670 3593
+ 3669 3671
+ 3672 3506
+ 3497 3673
+ 3674 17
+ 3675 1037
* 1747 2318
+ 3578 3677
* 1750 2315
+ 3679 3577
+ 3678 3680
+ 3681 3499
+ 3426 3682
+ 3683 117
+ 3684 1040
= 3676 3685
imp 3686 89
all 3687
imp 3688 89
imp 3689 89
all 3690
imp 3691 89
imp 3692 89
imp 3667 3693
imp 3694 89
+ 1772 132
+ 3696 1037
+ 1441 503
+ 3698 1040
= 3697 3699
imp 3700 89
all 3701
imp 3702 89
imp 3703 89
all 3704
imp 3705 89
imp 3706 1695
imp 3707 89
imp 3695 3708
imp 3646 3709
all 3710
all 3711
all 3712
all 3713
all 3714
+ 3574 474
+ 3581 1441
= 3716 3717
+ 3597 132
+ 3605 503
= 3719 3720
imp 3721 89
imp 3718 3722
imp 3723 89
v n32
* 2318 3426
+ 3726 3648
+ 3727 3579
+ 3725 3728
+ 3729 132
+ 3730 1037
* 1747 3426
+ 3732 2368
+ 3733 3572
+ 3647 3734
+ 3735 503
+ 3736 1040
= 3731 3737
imp 3738 89
all 3739
imp 3740 89
imp 3741 89
all 3742
imp 3743 89
+ 2360 3668
* 1745 3426
+ 3746 3670
+ 3745 3747
+ 3748 3579
+ 3570 3749
+ 3750 17
+ 3751 1037
+ 3655 2342
* 1752 3426
+ 3754 3654
+ 3753 3755
+ 3756 3572
+ 3497 3757
+ 3758 117
+ 3759 1040
= 3752 3760
imp 3761 89
all 3762
imp 3763 89
imp 3764 89
all 3765
imp 3766 89
imp 3767 89
imp 3744 3768
imp 3769 89
+ 1750 132
+ 3771 1037
= 3772 1678
imp 3773 89
all 3774
imp 3775 89
imp 3776 89
all 3777
imp 3778 89
imp 3779 1695
imp 3780 89
imp 3770 3781
imp 3724 3782
all 3783
all 3784
all 3785
all 3786
all 3787
all 3788
+ 3651 474
+ 3658 483
= 3790 3791
+ 3674 132
+ 3683 503
= 3793 3794
imp 3795 89
imp 3792 3796
imp 3797 89
v n33
* 2320 3497
+ 3800 3726
+ 3801 3656
+ 3799 3802
+ 3803 132
+ 3804 1037
* 2318 3497
* 2320 3426
+ 3806 3807
+ 3808 3649
+ 3725 3809
+ 3810 503
+ 3811 1040
= 3805 3812
imp 3813 89
all 3814
imp 3815 89
imp 3816 89
all 3817
imp 3818 89
* 1747 3497
+ 3820 3746
+ 2361 3821
+ 3822 3656
+ 3647 3823
+ 3824 17
+ 3825 1037
* 1745 3497
+ 3827 3732
+ 2370 3828
+ 3829 3649
+ 3570 3830
+ 3831 117
+ 3832 1040
= 3826 3833
imp 3834 89
all 3835
imp 3836 89
imp 3837 89
all 3838
imp 3839 89
imp 3840 89
imp 3819 3841
imp 3842 89
imp 3843 1697
imp 3798 3844
all 3845
all 3846
all 3847
all 3848
all 3849
all 3850
all 3851
+ 3729 474
+ 3735 483
= 3853 3854
+ 3750 132
= 3856 1178
imp 3857 89
imp 3855 3858
imp 3859 89
v n34
* 2313 3570
+ 3862 3800
+ 3863 3733
+ 3861 3864
+ 3865 132
+ 3866 1037
* 2320 3570
* 2313 3497
+ 3868 3869
+ 3870 3727
+ 3799 3871
+ 3872 503
+ 3873 1040
= 3867 3874
imp 3875 89
all 3876
imp 3877 89
imp 3878 89
all 3879
imp 3880 89
* 2313 3426
+ 3882 2359
* 2318 3570
+ 3884 3820
+ 3883 3885
+ 3886 3733
+ 3725 3887
+ 3888 17
+ 3889 1037
+ 1212 1040
= 3890 3891
imp 3892 89
all 3893
imp 3894 89
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
imp 3881 3899
imp 3900 89
imp 3901 1697
imp 3860 3902
all 3903
all 3904
all 3905
all 3906
all 3907
all 3908
all 3909
all 3910
+ 3803 474
+ 3810 483
= 3912 3913
imp 3914 1340
imp 3915 89
v n35
* 2315 3647
+ 3918 3862
+ 3919 3808
+ 3917 3920
+ 3921 132
+ 3922 1037
* 2313 3647
* 2315 3570
+ 3924 3925
+ 3926 3801
+ 3861 3927
+ 3928 503
+ 3929 1040
= 3923 3930
imp 3931 89
all 3932
imp 3933 89
imp 3934 89
all 3935
imp 3936 89
+ 1210 1037
= 3938 3891
imp 3939 89
all 3940
imp 3941 89
imp 3942 89
all 3943
imp 3944 89
imp 3945 89
imp 3937 3946
imp 3947 89
imp 3948 1697
imp 3916 3949
all 3950
all 3951
all 3952
all 3953
all 3954
all 3955
all 3956
all 3957
all 3958
+ 3865 474
= 3960 1164
imp 3961 1340
imp 3962 89
v n36
* 3426 3725
+ 3965 3918
+ 3966 3870
+ 3964 3967
+ 3968 132
+ 3969 1037
+ 1201 1040
= 3970 3971
imp 3972 89
all 3973
imp 3974 89
imp 3975 89
all 3976
imp 3977 89
imp 3978 3946
imp 3979 89
imp 3980 1697
imp 3963 3981
all 3982
all 3983
all 3984
all 3985
all 3986
all 3987
all 3988
all 3989
all 3990
all 3991
+ 1199 1037
= 3993 3971
imp 3994 89
all 3995
imp 3996 89
imp 3997 89
all 3998
imp 3999 89
imp 4000 3946
imp 4001 89
imp 4002 1697
imp 1342 4003
all 4004
all 4005
all 4006
all 4007
all 4008
all 4009
all 4010
all 4011
all 4012
all 4013
all 4014
spec 1356 222 2510
spec 4015 3212 4016
spec 3992 3218 4017
spec 3959 3229 4018
spec 3911 3239 4019
spec 3852 463 4020
spec 3789 465 4021
spec 3715 469 4022
spec 3637 468 4023
spec 3560 3143 4024
spec 3487 3139 4025
spec 3416 2933 4026
spec 3342 2940 4027
mp 3244 4028 2510
+ 3161 3138
+ 4030 1037
+ 3171 3142
+ 4032 1040
= 4031 4033
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
all 4038
imp 4039 89
+ 3186 2939
+ 4041 1037
+ 3194 2932
+ 4043 1040
= 4042 4044
imp 4045 89
all 4046
imp 4047 89
imp 4048 89
all 4049
imp 4050 89
imp 4051 89
imp 4040 4052
imp 4053 89
+ 2606 1037
+ 2632 1040
= 4055 4056
imp 4057 89
all 4058
imp 4059 89
imp 4060 89
all 4061
imp 4062 89
+ 2617 1037
+ 2619 1040
= 4064 4065
imp 4066 89
all 4067
imp 4068 89
imp 4069 89
all 4070
imp 4071 89
imp 4072 89
imp 4063 4073
imp 4074 89
+ 2313 0
+ 4076 1037
+ 2320 227
+ 4078 1040
= 4077 4079
imp 4080 89
all 4081
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
+ 2318 0
+ 4087 1037
+ 2617 1040
= 4088 4089
imp 4090 89
all 4091
imp 4092 89
imp 4093 89
all 4094
imp 4095 89
imp 4096 89
imp 4086 4097
imp 4098 89
+ 3275 3138
+ 4100 1037
+ 3282 3142
+ 4102 1040
= 4101 4103
imp 4104 89
all 4105
imp 4106 89
imp 4107 89
all 4108
imp 4109 89
+ 3298 17
+ 4111 1037
+ 3306 2932
+ 4113 1040
= 4112 4114
imp 4115 89
all 4116
imp 4117 89
imp 4118 89
all 4119
imp 4120 89
imp 4121 89
imp 4110 4122
imp 4123 89
+ 0 17
+ 3299 4125
+ 4126 1037
= 4127 3309
imp 4128 89
all 4129
imp 4130 89
imp 4131 89
all 4132
imp 4133 89
imp 4134 89
imp 3292 4135
imp 4136 89
imp 4124 4137
imp 4099 4138
+ 2315 0
+ 4140 1037
+ 2313 227
+ 4142 1040
= 4141 4143
imp 4144 89
all 4145
imp 4146 89
imp 4147 89
all 4148
imp 4149 89
+ 4087 1040
= 4055 4151
imp 4152 89
all 4153
imp 4154 89
imp 4155 89
all 4156
imp 4157 89
imp 4158 89
imp 4150 4159
imp 4160 89
+ 3354 3138
+ 4162 1037
+ 3361 3142
+ 4164 1040
= 4163 4165
imp 4166 89
all 4167
imp 4168 89
imp 4169 89
all 4170
imp 4171 89
+ 3377 17
+ 4173 1037
+ 3386 117
+ 4175 1040
= 4174 4176
imp 4177 89
all 4178
imp 4179 89
imp 4180 89
all 4181
imp 4182 89
imp 4183 89
imp 4172 4184
imp 4185 89
+ 3378 4125
+ 4187 1037
+ 0 117
+ 3387 4189
+ 4190 1040
= 4188 4191
imp 4192 89
all 4193
imp 4194 89
imp 4195 89
all 4196
imp 4197 89
imp 4198 89
imp 3371 4199
imp 4200 89
imp 4186 4201
imp 4161 4202
all 4203
+ 3426 0
+ 4205 1037
+ 2315 227
+ 4207 1040
= 4206 4208
imp 4209 89
all 4210
imp 4211 89
imp 4212 89
all 4213
imp 4214 89
+ 2606 1040
= 4077 4216
imp 4217 89
all 4218
imp 4219 89
imp 4220 89
all 4221
imp 4222 89
imp 4223 89
imp 4215 4224
imp 4225 89
+ 3429 132
+ 4227 1037
+ 3435 3142
+ 4229 1040
= 4228 4230
imp 4231 89
all 4232
imp 4233 89
imp 4234 89
all 4235
imp 4236 89
+ 3450 17
+ 4238 1037
+ 3458 117
+ 4240 1040
= 4239 4241
imp 4242 89
all 4243
imp 4244 89
imp 4245 89
all 4246
imp 4247 89
imp 4248 89
imp 4237 4249
imp 4250 89
+ 0 132
+ 3430 4252
+ 4253 1037
= 4254 3438
imp 4255 89
all 4256
imp 4257 89
imp 4258 89
all 4259
imp 4260 89
+ 3451 4125
+ 4262 1037
+ 3459 4189
+ 4264 1040
= 4263 4265
imp 4266 89
all 4267
imp 4268 89
imp 4269 89
all 4270
imp 4271 89
imp 4272 89
imp 4261 4273
imp 4274 89
imp 4251 4275
imp 4226 4276
all 4277
all 4278
+ 3497 0
+ 4280 1037
+ 3426 227
+ 4282 1040
= 4281 4283
imp 4284 89
all 4285
imp 4286 89
imp 4287 89
all 4288
imp 4289 89
+ 4076 1040
= 4141 4291
imp 4292 89
all 4293
imp 4294 89
imp 4295 89
all 4296
imp 4297 89
imp 4298 89
imp 4290 4299
imp 4300 89
+ 3500 132
+ 4302 1037
+ 3507 503
+ 4304 1040
= 4303 4305
imp 4306 89
all 4307
imp 4308 89
imp 4309 89
all 4310
imp 4311 89
+ 3521 17
+ 4313 1037
+ 3528 117
+ 4315 1040
= 4314 4316
imp 4317 89
all 4318
imp 4319 89
imp 4320 89
all 4321
imp 4322 89
imp 4323 89
imp 4312 4324
imp 4325 89
+ 3501 4252
+ 4327 1037
+ 227 503
+ 3508 4329
+ 4330 1040
= 4328 4331
imp 4332 89
all 4333
imp 4334 89
imp 4335 89
all 4336
imp 4337 89
+ 3522 4125
+ 4339 1037
+ 3529 4189
+ 4341 1040
= 4340 4342
imp 4343 89
all 4344
imp 4345 89
imp 4346 89
all 4347
imp 4348 89
imp 4349 89
imp 4338 4350
imp 4351 89
imp 4326 4352
imp 4301 4353
all 4354
all 4355
all 4356
+ 3570 0
+ 4358 1037
+ 3497 227
+ 4360 1040
= 4359 4361
imp 4362 89
all 4363
imp 4364 89
imp 4365 89
all 4366
imp 4367 89
+ 4140 1040
= 4206 4369
imp 4370 89
all 4371
imp 4372 89
imp 4373 89
all 4374
imp 4375 89
imp 4376 89
imp 4368 4377
imp 4378 89
+ 3573 132
+ 4380 1037
+ 3580 503
+ 4382 1040
= 4381 4383
imp 4384 89
all 4385
imp 4386 89
imp 4387 89
all 4388
imp 4389 89
+ 3596 17
+ 4391 1037
= 4392 1687
imp 4393 89
all 4394
imp 4395 89
imp 4396 89
all 4397
imp 4398 89
imp 4399 89
imp 4390 4400
imp 4401 89
+ 3574 4252
+ 4403 1037
+ 3581 4329
+ 4405 1040
= 4404 4406
imp 4407 89
all 4408
imp 4409 89
imp 4410 89
all 4411
imp 4412 89
+ 3597 4125
+ 4414 1037
+ 2315 474
+ 4416 4189
+ 4417 1040
= 4415 4418
imp 4419 89
all 4420
imp 4421 89
imp 4422 89
all 4423
imp 4424 89
imp 4425 89
imp 4413 4426
imp 4427 89
imp 4402 4428
imp 4379 4429
all 4430
all 4431
all 4432
all 4433
+ 3647 0
+ 4435 1037
+ 3570 227
+ 4437 1040
= 4436 4438
imp 4439 89
all 4440
imp 4441 89
imp 4442 89
all 4443
imp 4444 89
+ 4205 1040
= 4281 4446
imp 4447 89
all 4448
imp 4449 89
imp 4450 89
all 4451
imp 4452 89
imp 4453 89
imp 4445 4454
imp 4455 89
+ 3650 132
+ 4457 1037
+ 3657 503
+ 4459 1040
= 4458 4460
imp 4461 89
all 4462
imp 4463 89
imp 4464 89
all 4465
imp 4466 89
imp 4467 1695
imp 4468 89
+ 3651 4252
+ 4470 1037
+ 3658 4329
+ 4472 1040
= 4471 4473
imp 4474 89
all 4475
imp 4476 89
imp 4477 89
all 4478
imp 4479 89
+ 3497 483
+ 4481 4125
+ 4482 1037
+ 3426 474
+ 4484 4189
+ 4485 1040
= 4483 4486
imp 4487 89
all 4488
imp 4489 89
imp 4490 89
all 4491
imp 4492 89
imp 4493 89
imp 4480 4494
imp 4495 89
imp 4469 4496
imp 4456 4497
all 4498
all 4499
all 4500
all 4501
all 4502
+ 3725 0
+ 4504 1037
+ 3647 227
+ 4506 1040
= 4505 4507
imp 4508 89
all 4509
imp 4510 89
imp 4511 89
all 4512
imp 4513 89
+ 4280 1040
= 4359 4515
imp 4516 89
all 4517
imp 4518 89
imp 4519 89
all 4520
imp 4521 89
imp 4522 89
imp 4514 4523
imp 4524 89
+ 3728 132
+ 4526 1037
= 4527 1678
imp 4528 89
all 4529
imp 4530 89
imp 4531 89
all 4532
imp 4533 89
imp 4534 1695
imp 4535 89
+ 3729 4252
+ 4537 1037
+ 3647 468
+ 4539 4329
+ 4540 1040
= 4538 4541
imp 4542 89
all 4543
imp 4544 89
imp 4545 89
all 4546
imp 4547 89
+ 3570 483
+ 4549 4125
+ 4550 1037
+ 3497 474
+ 4552 4189
+ 4553 1040
= 4551 4554
imp 4555 89
all 4556
imp 4557 89
imp 4558 89
all 4559
imp 4560 89
imp 4561 89
imp 4548 4562
imp 4563 89
imp 4536 4564
imp 4525 4565
all 4566
all 4567
all 4568
all 4569
all 4570
all 4571
+ 3799 0
+ 4573 1037
+ 3725 227
+ 4575 1040
= 4574 4576
imp 4577 89
all 4578
imp 4579 89
imp 4580 89
all 4581
imp 4582 89
+ 4358 1040
= 4436 4584
imp 4585 89
all 4586
imp 4587 89
imp 4588 89
all 4589
imp 4590 89
imp 4591 89
imp 4583 4592
imp 4593 89
+ 3799 469
+ 4595 4252
+ 4596 1037
+ 3725 468
+ 4598 4329
+ 4599 1040
= 4597 4600
imp 4601 89
all 4602
imp 4603 89
imp 4604 89
all 4605
imp 4606 89
+ 3647 483
+ 4608 4125
+ 4609 1037
+ 3570 474
+ 4611 4189
+ 4612 1040
= 4610 4613
imp 4614 89
all 4615
imp 4616 89
imp 4617 89
all 4618
imp 4619 89
imp 4620 89
imp 4607 4621
imp 4622 89
imp 1697 4623
imp 4594 4624
all 4625
all 4626
all 4627
all 4628
all 4629
all 4630
all 4631
+ 3861 0
+ 4633 1037
+ 3799 227
+ 4635 1040
= 4634 4636
imp 4637 89
all 4638
imp 4639 89
imp 4640 89
all 4641
imp 4642 89
+ 3725 465
+ 4644 1037
+ 4435 1040
= 4645 4646
imp 4647 89
all 4648
imp 4649 89
imp 4650 89
all 4651
imp 4652 89
imp 4653 89
imp 4643 4654
imp 4655 89
+ 3861 469
+ 4657 4252
+ 4658 1037
+ 3799 468
+ 4660 4329
+ 4661 1040
= 4659 4662
imp 4663 89
all 4664
imp 4665 89
imp 4666 89
all 4667
imp 4668 89
+ 3725 483
+ 4670 1506
+ 4671 1037
+ 3647 474
+ 4673 4189
+ 4674 1040
= 4672 4675
imp 4676 89
all 4677
imp 4678 89
imp 4679 89
all 4680
imp 4681 89
imp 4682 89
imp 4669 4683
imp 4684 89
imp 1697 4685
imp 4656 4686
all 4687
all 4688
all 4689
all 4690
all 4691
all 4692
all 4693
all 4694
+ 3917 0
+ 4696 1037
+ 3861 227
+ 4698 1040
= 4697 4699
imp 4700 89
all 4701
imp 4702 89
imp 4703 89
all 4704
imp 4705 89
+ 3799 465
+ 4707 1037
+ 3725 463
+ 4709 1040
= 4708 4710
imp 4711 89
all 4712
imp 4713 89
imp 4714 89
all 4715
imp 4716 89
imp 4717 89
imp 4706 4718
imp 4719 89
+ 3917 469
+ 4721 4252
+ 4722 1037
+ 3861 468
+ 4724 4329
+ 4725 1040
= 4723 4726
imp 4727 89
all 4728
imp 4729 89
imp 4730 89
all 4731
imp 4732 89
+ 3799 483
+ 4734 1506
+ 4735 1037
+ 3725 474
+ 4737 1510
+ 4738 1040
= 4736 4739
imp 4740 89
all 4741
imp 4742 89
imp 4743 89
all 4744
imp 4745 89
imp 4746 89
imp 4733 4747
imp 4748 89
imp 1697 4749
imp 4720 4750
all 4751
all 4752
all 4753
all 4754
all 4755
all 4756
all 4757
all 4758
all 4759
+ 3964 440
+ 4761 1037
+ 3917 227
+ 4763 1040
= 4762 4764
imp 4765 89
all 4766
imp 4767 89
imp 4768 89
all 4769
imp 4770 89
+ 3861 465
+ 4772 1037
+ 3799 463
+ 4774 1040
= 4773 4775
imp 4776 89
all 4777
imp 4778 89
imp 4779 89
all 4780
imp 4781 89
imp 4782 89
imp 4771 4783
imp 4784 89
+ 3964 469
+ 4786 1491
+ 4787 1037
+ 3917 468
+ 4789 4329
+ 4790 1040
= 4788 4791
imp 4792 89
all 4793
imp 4794 89
imp 4795 89
all 4796
imp 4797 89
+ 3861 483
+ 4799 1506
+ 4800 1037
+ 3799 474
+ 4802 1510
+ 4803 1040
= 4801 4804
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
all 4809
imp 4810 89
imp 4811 89
imp 4798 4812
imp 4813 89
imp 1697 4814
imp 4785 4815
all 4816
all 4817
all 4818
all 4819
all 4820
all 4821
all 4822
all 4823
all 4824
all 4825
v n37
+ 4827 440
+ 4828 1037
+ 3964 444
+ 4830 1040
= 4829 4831
imp 4832 89
all 4833
imp 4834 89
imp 4835 89
all 4836
imp 4837 89
+ 3917 465
+ 4839 1037
+ 3861 463
+ 4841 1040
= 4840 4842
imp 4843 89
all 4844
imp 4845 89
imp 4846 89
all 4847
imp 4848 89
imp 4849 89
imp 4838 4850
imp 4851 89
+ 4827 469
+ 4853 1491
+ 4854 1037
+ 3964 468
+ 4856 1495
+ 4857 1040
= 4855 4858
imp 4859 89
all 4860
imp 4861 89
imp 4862 89
all 4863
imp 4864 89
+ 3917 483
+ 4866 1506
+ 4867 1037
+ 3861 474
+ 4869 1510
+ 4870 1040
= 4868 4871
imp 4872 89
all 4873
imp 4874 89
imp 4875 89
all 4876
imp 4877 89
imp 4878 89
imp 4865 4879
imp 4880 89
imp 1697 4881
imp 4852 4882
all 4883
all 4884
all 4885
all 4886
all 4887
all 4888
all 4889
all 4890
all 4891
all 4892
all 4893
v n38
+ 4895 440
+ 4896 1037
+ 4827 444
+ 4898 1040
= 4897 4899
imp 4900 89
all 4901
imp 4902 89
imp 4903 89
all 4904
imp 4905 89
+ 3964 465
+ 4907 1037
+ 1457 1040
= 4908 4909
imp 4910 89
all 4911
imp 4912 89
imp 4913 89
all 4914
imp 4915 89
imp 4916 89
imp 4906 4917
imp 4918 89
+ 4895 469
+ 4920 1491
+ 4921 1037
+ 4827 468
+ 4923 1495
+ 4924 1040
= 4922 4925
imp 4926 89
all 4927
imp 4928 89
imp 4929 89
all 4930
imp 4931 89
+ 3964 483
+ 4933 1506
+ 4934 1037
+ 1511 1040
= 4935 4936
imp 4937 89
all 4938
imp 4939 89
imp 4940 89
all 4941
imp 4942 89
imp 4943 89
imp 4932 4944
imp 4945 89
imp 1697 4946
imp 4919 4947
all 4948
all 4949
all 4950
all 4951
all 4952
all 4953
all 4954
all 4955
all 4956
all 4957
all 4958
all 4959
v n39
+ 4961 440
+ 4962 1037
+ 4895 444
+ 4964 1040
= 4963 4965
imp 4966 89
all 4967
imp 4968 89
imp 4969 89
all 4970
imp 4971 89
+ 1455 1037
= 4973 4909
imp 4974 89
all 4975
imp 4976 89
imp 4977 89
all 4978
imp 4979 89
imp 4980 89
imp 4972 4981
imp 4982 89
+ 4961 469
+ 4984 1491
+ 4985 1037
+ 4895 468
+ 4987 1495
+ 4988 1040
= 4986 4989
imp 4990 89
all 4991
imp 4992 89
imp 4993 89
all 4994
imp 4995 89
+ 1507 1037
= 4997 4936
imp 4998 89
all 4999
imp 5000 89
imp 5001 89
all 5002
imp 5003 89
imp 5004 89
imp 4996 5005
imp 5006 89
imp 1697 5007
imp 4983 5008
all 5009
all 5010
all 5011
all 5012
all 5013
all 5014
all 5015
all 5016
all 5017
all 5018
all 5019
all 5020
all 5021
v n40
+ 5023 440
+ 5024 1037
+ 1445 1040
= 5025 5026
imp 5027 89
all 5028
imp 5029 89
imp 5030 89
all 5031
imp 5032 89
imp 5033 4981
imp 5034 89
+ 5023 469
+ 5036 1491
+ 5037 1037
+ 1496 1040
= 5038 5039
imp 5040 89
all 5041
imp 5042 89
imp 5043 89
all 5044
imp 5045 89
imp 5046 5005
imp 5047 89
imp 1697 5048
imp 5035 5049
all 5050
all 5051
all 5052
all 5053
all 5054
all 5055
all 5056
all 5057
all 5058
all 5059
all 5060
all 5061
all 5062
all 5063
+ 1440 1037
= 5065 5026
imp 5066 89
all 5067
imp 5068 89
imp 5069 89
all 5070
imp 5071 89
imp 5072 4981
imp 5073 89
+ 1492 1037
= 5075 5039
imp 5076 89
all 5077
imp 5078 89
imp 5079 89
all 5080
imp 5081 89
imp 5082 5005
imp 5083 89
imp 1697 5084
imp 5074 5085
all 5086
all 5087
all 5088
all 5089
all 5090
all 5091
all 5092
all 5093
all 5094
all 5095
all 5096
all 5097
all 5098
all 5099
all 5100
spec 1540 222 2510
spec 5101 1747 5102
spec 5064 1745 5103
spec 5022 1752 5104
spec 4960 1750 5105
spec 4894 227 5106
spec 4826 0 5107
spec 4760 0 5108
spec 4695 0 5109
spec 4632 3211 5110
spec 4572 3217 5111
spec 4503 3228 5112
spec 4434 3238 5113
spec 4357 3142 5114
spec 4279 3138 5115
spec 4204 2932 5116
spec 4139 2939 5117
+ 4076 229
+ 4078 231
= 5119 5120
imp 5121 89
all 5122
imp 5123 89
imp 5124 89
all 5125
imp 5126 89
+ 2318 17
+ 5128 229
+ 2617 231
= 5129 5130
imp 5131 89
all 5132
imp 5133 89
imp 5134 89
all 5135
imp 5136 89
imp 5137 89
imp 5127 5138
imp 5139 89
+ 5128 1037
= 5141 4089
imp 5142 89
all 5143
imp 5144 89
imp 5145 89
all 5146
imp 5147 89
imp 5148 89
imp 4086 5149
imp 5150 89
imp 5140 5151
+ 4140 229
+ 4142 231
= 5153 5154
imp 5155 89
all 5156
imp 5157 89
imp 5158 89
all 5159
imp 5160 89
+ 2320 17
+ 5162 229
+ 2318 117
+ 5164 231
= 5163 5165
imp 5166 89
all 5167
imp 5168 89
imp 5169 89
all 5170
imp 5171 89
imp 5172 89
imp 5161 5173
imp 5174 89
+ 5162 1037
+ 5164 1040
= 5176 5177
imp 5178 89
all 5179
imp 5180 89
imp 5181 89
all 5182
imp 5183 89
imp 5184 89
imp 4150 5185
imp 5186 89
imp 5175 5187
all 5188
+ 3426 132
+ 5190 229
+ 4207 231
= 5191 5192
imp 5193 89
all 5194
imp 5195 89
imp 5196 89
all 5197
imp 5198 89
+ 2313 17
+ 5200 229
+ 2320 117
+ 5202 231
= 5201 5203
imp 5204 89
all 5205
imp 5206 89
imp 5207 89
all 5208
imp 5209 89
imp 5210 89
imp 5199 5211
imp 5212 89
+ 5190 1037
= 5214 4208
imp 5215 89
all 5216
imp 5217 89
imp 5218 89
all 5219
imp 5220 89
+ 5200 1037
+ 5202 1040
= 5222 5223
imp 5224 89
all 5225
imp 5226 89
imp 5227 89
all 5228
imp 5229 89
imp 5230 89
imp 5221 5231
imp 5232 89
imp 5213 5233
all 5234
all 5235
+ 3497 132
+ 5237 229
+ 3426 503
+ 5239 231
= 5238 5240
imp 5241 89
all 5242
imp 5243 89
imp 5244 89
all 5245
imp 5246 89
+ 2315 17
+ 5248 229
+ 2313 117
+ 5250 231
= 5249 5251
imp 5252 89
all 5253
imp 5254 89
imp 5255 89
all 5256
imp 5257 89
imp 5258 89
imp 5247 5259
imp 5260 89
+ 5237 1037
+ 5239 1040
= 5262 5263
imp 5264 89
all 5265
imp 5266 89
imp 5267 89
all 5268
imp 5269 89
+ 5248 1037
+ 5250 1040
= 5271 5272
imp 5273 89
all 5274
imp 5275 89
imp 5276 89
all 5277
imp 5278 89
imp 5279 89
imp 5270 5280
imp 5281 89
imp 5261 5282
all 5283
all 5284
all 5285
+ 3570 132
+ 5287 229
+ 3497 503
+ 5289 231
= 5288 5290
imp 5291 89
all 5292
imp 5293 89
imp 5294 89
all 5295
imp 5296 89
+ 3426 17
+ 5298 229
= 5299 1666
imp 5300 89
all 5301
imp 5302 89
imp 5303 89
all 5304
imp 5305 89
imp 5306 89
imp 5297 5307
imp 5308 89
+ 5287 1037
+ 5289 1040
= 5310 5311
imp 5312 89
all 5313
imp 5314 89
imp 5315 89
all 5316
imp 5317 89
+ 5298 1037
= 5319 1687
imp 5320 89
all 5321
imp 5322 89
imp 5323 89
all 5324
imp 5325 89
imp 5326 89
imp 5318 5327
imp 5328 89
imp 5309 5329
all 5330
all 5331
all 5332
all 5333
+ 3647 132
+ 5335 229
+ 3570 503
+ 5337 231
= 5336 5338
imp 5339 89
all 5340
imp 5341 89
imp 5342 89
all 5343
imp 5344 89
imp 5345 1674
imp 5346 89
+ 5335 1037
+ 5337 1040
= 5348 5349
imp 5350 89
all 5351
imp 5352 89
imp 5353 89
all 5354
imp 5355 89
imp 5356 1695
imp 5357 89
imp 5347 5358
all 5359
all 5360
all 5361
all 5362
all 5363
+ 3725 132
+ 5365 229
= 5366 1657
imp 5367 89
all 5368
imp 5369 89
imp 5370 89
all 5371
imp 5372 89
imp 5373 1674
imp 5374 89
+ 5365 1037
= 5376 1678
imp 5377 89
all 5378
imp 5379 89
imp 5380 89
all 5381
imp 5382 89
imp 5383 1695
imp 5384 89
imp 5375 5385
all 5386
all 5387
all 5388
all 5389
all 5390
all 5391
mp 2049 2510 2510
spec 1705 1747 5393
spec 5392 1745 5394
spec 5364 1752 5395
spec 5334 1750 5396
spec 5286 227 5397
spec 5236 0 5398
spec 5189 0 5399
spec 5152 0 5400
mp 2642 5401 2510
mp 4075 5118 5402
+ 2644 1037
+ 2670 1040
= 5404 5405
imp 5406 89
all 5407
imp 5408 89
imp 5409 89
all 5410
imp 5411 89
+ 2655 1037
+ 2657 1040
= 5413 5414
imp 5415 89
all 5416
imp 5417 89
imp 5418 89
all 5419
imp 5420 89
imp 5421 89
imp 5412 5422
imp 5423 89
+ 1439 51
+ 5425 1037
+ 1444 0
+ 5427 1040
= 5426 5428
imp 5429 89
all 5430
imp 5431 89
imp 5432 89
all 5433
imp 5434 89
+ 2601 1037
+ 2582 1040
= 5436 5437
imp 5438 89
all 5439
imp 5440 89
imp 5441 89
all 5442
imp 5443 89
imp 5444 89
imp 5435 5445
imp 5446 89
+ 1441 51
+ 5448 1037
+ 1439 0
+ 5450 1040
= 5449 5451
imp 5452 89
all 5453
imp 5454 89
imp 5455 89
all 5456
imp 5457 89
+ 1444 51
+ 5459 1037
+ 2594 1040
= 5460 5461
imp 5462 89
all 5463
imp 5464 89
imp 5465 89
all 5466
imp 5467 89
imp 5468 89
imp 5458 5469
imp 5470 89
+ 2619 1037
+ 1752 227
+ 5473 1040
= 5472 5474
imp 5475 89
all 5476
imp 5477 89
imp 5478 89
all 5479
imp 5480 89
+ 1750 17
+ 5482 1037
+ 2655 1040
= 5483 5484
imp 5485 89
all 5486
imp 5487 89
imp 5488 89
all 5489
imp 5490 89
imp 5491 89
imp 5481 5492
imp 5493 89
+ 2925 422
+ 2937 5495
+ 3275 5496
+ 5497 1037
+ 2926 430
+ 2929 5499
+ 3282 5500
+ 5501 1040
= 5498 5502
imp 5503 89
all 5504
imp 5505 89
imp 5506 89
all 5507
imp 5508 89
+ 5499 2937
+ 5510 5495
+ 3298 5511
+ 5512 1037
+ 5495 2929
+ 5514 5499
+ 3306 5515
+ 5516 1040
= 5513 5517
imp 5518 89
all 5519
imp 5520 89
imp 5521 89
all 5522
imp 5523 89
imp 5524 89
imp 5509 5525
imp 5526 89
imp 5494 5527
imp 5471 5528
+ 1772 51
+ 5530 1037
= 5531 5414
imp 5532 89
all 5533
imp 5534 89
imp 5535 89
all 5536
imp 5537 89
imp 5435 89
imp 5538 5539
imp 5540 89
+ 1745 227
+ 5542 1040
= 4064 5543
imp 5544 89
all 5545
imp 5546 89
imp 5547 89
all 5548
imp 5549 89
+ 1752 17
+ 5551 1037
+ 1750 117
+ 5553 1040
= 5552 5554
imp 5555 89
all 5556
imp 5557 89
imp 5558 89
all 5559
imp 5560 89
imp 5561 89
imp 5550 5562
imp 5563 89
+ 2937 423
+ 3354 5565
+ 5566 1037
+ 2929 431
+ 3361 5568
+ 5569 1040
= 5567 5570
imp 5571 89
all 5572
imp 5573 89
imp 5574 89
all 5575
imp 5576 89
+ 431 2937
+ 5578 423
+ 3377 5579
+ 5580 1037
+ 423 2929
+ 5582 431
+ 3386 5583
+ 5584 1040
= 5581 5585
imp 5586 89
all 5587
imp 5588 89
imp 5589 89
all 5590
imp 5591 89
imp 5592 89
imp 5577 5593
imp 5594 89
imp 5564 5595
imp 5541 5596
all 5597
+ 2646 1037
= 5599 5484
imp 5600 89
all 5601
imp 5602 89
imp 5603 89
all 5604
imp 5605 89
imp 5458 89
imp 5606 5607
imp 5608 89
+ 2318 132
+ 5610 1037
+ 1747 227
+ 5612 1040
= 5611 5613
imp 5614 89
all 5615
imp 5616 89
imp 5617 89
all 5618
imp 5619 89
+ 1745 17
+ 5621 1037
+ 1752 117
+ 5623 1040
= 5622 5624
imp 5625 89
all 5626
imp 5627 89
imp 5628 89
all 5629
imp 5630 89
imp 5631 89
imp 5620 5632
imp 5633 89
* 0 132
+ 2936 5635
+ 5636 423
+ 3429 5637
+ 5638 1037
* 51 132
+ 2928 5640
+ 5641 431
+ 3435 5642
+ 5643 1040
= 5639 5644
imp 5645 89
all 5646
imp 5647 89
imp 5648 89
all 5649
imp 5650 89
+ 431 5636
+ 5652 423
+ 3450 5653
+ 5654 1037
+ 423 5641
+ 5656 431
+ 3458 5657
+ 5658 1040
= 5655 5659
imp 5660 89
all 5661
imp 5662 89
imp 5663 89
all 5664
imp 5665 89
imp 5666 89
imp 5651 5667
imp 5668 89
imp 5634 5669
imp 5609 5670
all 5671
all 5672
+ 1752 51
+ 5674 1037
+ 1750 0
+ 5676 1040
= 5675 5677
imp 5678 89
all 5679
imp 5680 89
imp 5681 89
all 5682
imp 5683 89
imp 5538 89
imp 5684 5685
imp 5686 89
+ 2320 132
+ 5688 1037
+ 2318 503
+ 5690 1040
= 5689 5691
imp 5692 89
all 5693
imp 5694 89
imp 5695 89
all 5696
imp 5697 89
+ 1747 17
+ 5699 1037
+ 1745 117
+ 5701 1040
= 5700 5702
imp 5703 89
all 5704
imp 5705 89
imp 5706 89
all 5707
imp 5708 89
imp 5709 89
imp 5698 5710
imp 5711 89
* 51 503
+ 5713 5635
+ 5714 423
+ 3500 5715
+ 5716 1037
* 0 503
+ 5718 5640
+ 5719 431
+ 3507 5720
+ 5721 1040
= 5717 5722
imp 5723 89
all 5724
imp 5725 89
imp 5726 89
all 5727
imp 5728 89
+ 431 5714
+ 5730 423
+ 3521 5731
+ 5732 1037
+ 423 5719
+ 5734 431
+ 3528 5735
+ 5736 1040
= 5733 5737
imp 5738 89
all 5739
imp 5740 89
imp 5741 89
all 5742
imp 5743 89
imp 5744 89
imp 5729 5745
imp 5746 89
imp 5712 5747
imp 5687 5748
all 5749
all 5750
all 5751
+ 1745 51
+ 5753 1037
+ 2644 1040
= 5754 5755
imp 5756 89
all 5757
imp 5758 89
imp 5759 89
all 5760
imp 5761 89
imp 5606 89
imp 5762 5763
imp 5764 89
+ 2313 132
+ 5766 1037
+ 2320 503
+ 5768 1040
= 5767 5769
imp 5770 89
all 5771
imp 5772 89
imp 5773 89
all 5774
imp 5775 89
= 5141 1687
imp 5777 89
all 5778
imp 5779 89
imp 5780 89
all 5781
imp 5782 89
imp 5783 89
imp 5776 5784
imp 5785 89
* 1750 474
+ 3433 5787
+ 3572 5788
+ 5789 5715
+ 5790 1037
* 1772 474
+ 3427 5792
+ 3579 5793
+ 5794 5720
+ 5795 1040
= 5791 5796
imp 5797 89
all 5798
imp 5799 89
imp 5800 89
all 5801
imp 5802 89
* 1752 474
+ 3591 5804
+ 5805 3594
+ 5806 5788
+ 5807 5731
+ 5808 1037
* 1745 474
+ 3505 5810
+ 5811 3602
+ 5812 5793
+ 5813 5735
+ 5814 1040
= 5809 5815
imp 5816 89
all 5817
imp 5818 89
imp 5819 89
all 5820
imp 5821 89
imp 5822 89
imp 5803 5823
imp 5824 89
imp 5786 5825
imp 5765 5826
all 5827
all 5828
all 5829
all 5830
+ 1747 51
+ 5832 1037
= 5833 4065
imp 5834 89
all 5835
imp 5836 89
imp 5837 89
all 5838
imp 5839 89
imp 5684 89
imp 5840 5841
imp 5842 89
+ 2315 132
+ 5844 1037
+ 2313 503
+ 5846 1040
= 5845 5847
imp 5848 89
all 5849
imp 5850 89
imp 5851 89
all 5852
imp 5853 89
imp 5854 1695
imp 5855 89
* 1750 483
+ 5857 5804
+ 3649 5858
+ 5859 5715
+ 5860 1037
* 1752 483
+ 5862 5787
+ 3656 5863
+ 5864 5720
+ 5865 1040
= 5861 5866
imp 5867 89
all 5868
imp 5869 89
imp 5870 89
all 5871
imp 5872 89
* 1747 483
+ 5874 5810
+ 5875 3671
+ 5876 5858
+ 5877 5731
+ 5878 1037
* 1745 483
* 1747 474
+ 5880 5881
+ 5882 3680
+ 5883 5863
+ 5884 5735
+ 5885 1040
= 5879 5886
imp 5887 89
all 5888
imp 5889 89
imp 5890 89
all 5891
imp 5892 89
imp 5893 89
imp 5873 5894
imp 5895 89
imp 5856 5896
imp 5843 5897
all 5898
all 5899
all 5900
all 5901
all 5902
+ 2608 1037
= 5904 4089
imp 5905 89
all 5906
imp 5907 89
imp 5908 89
all 5909
imp 5910 89
imp 5762 89
imp 5911 5912
imp 5913 89
= 5214 1678
imp 5915 89
all 5916
imp 5917 89
imp 5918 89
all 5919
imp 5920 89
imp 5921 1695
imp 5922 89
* 1747 468
+ 3726 5924
+ 5862 5810
+ 5925 5926
+ 5927 5715
+ 5928 1037
* 2318 468
+ 3732 5930
+ 5880 5804
+ 5931 5932
+ 5933 5720
+ 5934 1040
= 5929 5935
imp 5936 89
all 5937
imp 5938 89
imp 5939 89
all 5940
imp 5941 89
* 2318 483
+ 5943 5881
* 1752 468
+ 3746 5945
+ 5944 5946
+ 5947 5926
+ 5948 5731
+ 5949 1037
* 2318 474
+ 5874 5951
* 1745 468
+ 3754 5953
+ 5952 5954
+ 5955 5932
+ 5956 5735
+ 5957 1040
= 5950 5958
imp 5959 89
all 5960
imp 5961 89
imp 5962 89
all 5963
imp 5964 89
imp 5965 89
imp 5942 5966
imp 5967 89
imp 5923 5968
imp 5914 5969
all 5970
all 5971
all 5972
all 5973
all 5974
all 5975
+ 2320 51
+ 5977 1037
= 5978 4151
imp 5979 89
all 5980
imp 5981 89
imp 5982 89
all 5983
imp 5984 89
imp 5840 89
imp 5985 5986
imp 5987 89
* 2320 469
+ 5989 5930
+ 5990 5882
+ 5991 5715
+ 5992 1037
* 2318 469
* 2320 468
+ 5994 5995
+ 5996 5875
+ 5997 5720
+ 5998 1040
= 5993 5999
imp 6000 89
all 6001
imp 6002 89
imp 6003 89
all 6004
imp 6005 89
* 2320 483
+ 6007 5951
* 1747 469
+ 6009 5953
+ 6008 6010
+ 6011 5882
+ 6012 5731
+ 6013 1037
* 2320 474
+ 5943 6015
* 1745 469
+ 6017 5924
+ 6016 6018
+ 6019 5875
+ 6020 5735
+ 6021 1040
= 6014 6022
imp 6023 89
all 6024
imp 6025 89
imp 6026 89
all 6027
imp 6028 89
imp 6029 89
imp 6006 6030
imp 6031 89
imp 1697 6032
imp 5988 6033
all 6034
all 6035
all 6036
all 6037
all 6038
all 6039
all 6040
+ 2313 51
+ 6042 1037
= 6043 4216
imp 6044 89
all 6045
imp 6046 89
imp 6047 89
all 6048
imp 6049 89
+ 2318 465
+ 6051 1037
= 6052 4089
imp 6053 89
all 6054
imp 6055 89
imp 6056 89
all 6057
imp 6058 89
imp 6059 89
imp 6050 6060
imp 6061 89
* 2313 469
+ 6063 5995
+ 6064 5952
+ 421 639
+ 5714 6066
+ 6065 6067
+ 6068 1037
* 2313 468
+ 5989 6070
+ 6071 5944
+ 623 430
+ 5719 6073
+ 6072 6074
+ 6075 1040
= 6069 6076
imp 6077 89
all 6078
imp 6079 89
imp 6080 89
all 6081
imp 6082 89
* 2313 483
+ 6084 6015
+ 5994 5924
+ 6085 6086
+ 6087 5952
+ 664 5635
+ 431 6089
+ 6090 6066
+ 6088 6091
+ 6092 1037
* 2313 474
+ 6007 6094
+ 6009 5930
+ 6095 6096
+ 6097 5944
+ 5718 648
+ 423 6099
+ 6100 6073
+ 6098 6101
+ 6102 1040
= 6093 6103
imp 6104 89
all 6105
imp 6106 89
imp 6107 89
all 6108
imp 6109 89
imp 6110 89
imp 6083 6111
imp 6112 89
imp 1697 6113
imp 6062 6114
all 6115
all 6116
all 6117
all 6118
all 6119
all 6120
all 6121
all 6122
+ 2315 51
+ 6124 1037
= 6125 4291
imp 6126 89
all 6127
imp 6128 89
imp 6129 89
all 6130
imp 6131 89
+ 2320 465
+ 6133 1037
+ 2318 463
+ 6135 1040
= 6134 6136
imp 6137 89
all 6138
imp 6139 89
imp 6140 89
all 6141
imp 6142 89
imp 6143 89
imp 6132 6144
imp 6145 89
* 2315 469
+ 6147 6070
+ 6148 6016
+ 5714 640
+ 6149 6150
+ 6151 1037
* 2315 468
+ 6063 6153
+ 6154 6008
+ 5719 625
+ 6155 6156
+ 6157 1040
= 6152 6158
imp 6159 89
all 6160
imp 6161 89
imp 6162 89
all 6163
imp 6164 89
* 2315 483
+ 6166 6094
+ 6167 5990
+ 6168 6016
+ 431 666
+ 6170 640
+ 6169 6171
+ 6172 1037
* 2315 474
+ 6084 6174
+ 6175 5996
+ 6176 6008
+ 423 649
+ 6178 625
+ 6177 6179
+ 6180 1040
= 6173 6181
imp 6182 89
all 6183
imp 6184 89
imp 6185 89
all 6186
imp 6187 89
imp 6188 89
imp 6165 6189
imp 6190 89
imp 1697 6191
imp 6146 6192
all 6193
all 6194
all 6195
all 6196
all 6197
all 6198
all 6199
all 6200
all 6201
+ 3426 440
+ 6203 1037
= 6204 4369
imp 6205 89
all 6206
imp 6207 89
imp 6208 89
all 6209
imp 6210 89
+ 2313 465
+ 6212 1037
+ 2320 463
+ 6214 1040
= 6213 6215
imp 6216 89
all 6217
imp 6218 89
imp 6219 89
all 6220
imp 6221 89
imp 6222 89
imp 6211 6223
imp 6224 89
* 3426 469
+ 6226 6153
+ 6227 6095
+ 2129 5635
+ 6229 640
+ 6228 6230
+ 6231 1037
* 3426 468
+ 6147 6233
+ 6234 6085
+ 5718 2143
+ 6236 625
+ 6235 6237
+ 6238 1040
= 6232 6239
imp 6240 89
all 6241
imp 6242 89
imp 6243 89
all 6244
imp 6245 89
* 3426 483
+ 6247 6174
+ 6248 6064
+ 6249 6095
+ 2163 430
+ 6251 666
+ 6252 640
+ 6250 6253
+ 6254 1037
* 3426 474
+ 6166 6256
+ 6257 6071
+ 6258 6085
+ 421 2179
+ 6260 649
+ 6261 625
+ 6259 6262
+ 6263 1040
= 6255 6264
imp 6265 89
all 6266
imp 6267 89
imp 6268 89
all 6269
imp 6270 89
imp 6271 89
imp 6246 6272
imp 6273 89
imp 1697 6274
imp 6225 6275
all 6276
all 6277
all 6278
all 6279
all 6280
all 6281
all 6282
all 6283
all 6284
all 6285
+ 3497 440
+ 6287 1037
+ 3426 444
+ 6289 1040
= 6288 6290
imp 6291 89
all 6292
imp 6293 89
imp 6294 89
all 6295
imp 6296 89
+ 2315 465
+ 6298 1037
+ 2313 463
+ 6300 1040
= 6299 6301
imp 6302 89
all 6303
imp 6304 89
imp 6305 89
all 6306
imp 6307 89
imp 6308 89
imp 6297 6309
imp 6310 89
* 3497 469
+ 6312 6233
+ 6313 6175
+ 6314 2132
+ 6315 1037
* 3497 468
+ 6226 6317
+ 6318 6167
+ 6319 2145
+ 6320 1040
= 6316 6321
imp 6322 89
all 6323
imp 6324 89
imp 6325 89
all 6326
imp 6327 89
* 3497 483
+ 6329 6256
+ 6330 6148
+ 6331 6175
+ 6332 2167
+ 6333 1037
* 3497 474
+ 6247 6335
+ 6336 6154
+ 6337 6167
+ 6338 2182
+ 6339 1040
= 6334 6340
imp 6341 89
all 6342
imp 6343 89
imp 6344 89
all 6345
imp 6346 89
imp 6347 89
imp 6328 6348
imp 6349 89
imp 1697 6350
imp 6311 6351
all 6352
all 6353
all 6354
all 6355
all 6356
all 6357
all 6358
all 6359
all 6360
all 6361
all 6362
+ 3570 440
+ 6364 1037
+ 3497 444
+ 6366 1040
= 6365 6367
imp 6368 89
all 6369
imp 6370 89
imp 6371 89
all 6372
imp 6373 89
+ 3426 465
+ 6375 1037
= 6376 4909
imp 6377 89
all 6378
imp 6379 89
imp 6380 89
all 6381
imp 6382 89
imp 6383 89
imp 6374 6384
imp 6385 89
* 3570 469
+ 6387 6317
+ 2125 6256
+ 6388 6389
+ 6390 2132
+ 6391 1037
* 3570 468
+ 6312 6393
+ 6247 2139
+ 6394 6395
+ 6396 2145
+ 6397 1040
= 6392 6398
imp 6399 89
all 6400
imp 6401 89
imp 6402 89
all 6403
imp 6404 89
* 3570 483
+ 6406 6335
+ 6226 2159
+ 6407 6408
+ 6409 6389
+ 6410 2167
+ 6411 1037
* 3570 474
+ 6329 6413
+ 2173 6233
+ 6414 6415
+ 6416 6395
+ 6417 2182
+ 6418 1040
= 6412 6419
imp 6420 89
all 6421
imp 6422 89
imp 6423 89
all 6424
imp 6425 89
imp 6426 89
imp 6405 6427
imp 6428 89
imp 1697 6429
imp 6386 6430
all 6431
all 6432
all 6433
all 6434
all 6435
all 6436
all 6437
all 6438
all 6439
all 6440
all 6441
all 6442
+ 3647 440
+ 6444 1037
+ 3570 444
+ 6446 1040
= 6445 6447
imp 6448 89
all 6449
imp 6450 89
imp 6451 89
all 6452
imp 6453 89
imp 6454 4981
imp 6455 89
* 3647 469
+ 6457 6393
+ 6458 2127
+ 6459 2132
+ 6460 1037
* 3647 468
+ 6387 6462
+ 6463 2140
+ 6464 2145
+ 6465 1040
= 6461 6466
imp 6467 89
all 6468
imp 6469 89
imp 6470 89
all 6471
imp 6472 89
* 3647 483
+ 6474 6413
+ 6475 2160
+ 6476 2127
+ 6477 2167
+ 6478 1037
* 3647 474
+ 6406 6480
+ 6481 2175
+ 6482 2140
+ 6483 2182
+ 6484 1040
= 6479 6485
imp 6486 89
all 6487
imp 6488 89
imp 6489 89
all 6490
imp 6491 89
imp 6492 89
imp 6473 6493
imp 6494 89
imp 1697 6495
imp 6456 6496
all 6497
all 6498
all 6499
all 6500
all 6501
all 6502
all 6503
all 6504
all 6505
all 6506
all 6507
all 6508
all 6509
+ 3725 440
+ 6511 1037
= 6512 5026
imp 6513 89
all 6514
imp 6515 89
imp 6516 89
all 6517
imp 6518 89
imp 6519 4981
imp 6520 89
* 3725 469
+ 6522 2123
+ 6523 2127
+ 6524 2132
+ 6525 1037
* 3725 468
+ 2135 6527
+ 6528 2140
+ 6529 2145
+ 6530 1040
= 6526 6531
imp 6532 89
all 6533
imp 6534 89
imp 6535 89
all 6536
imp 6537 89
* 3725 483
+ 6539 2156
+ 6540 2160
+ 6541 2127
+ 6542 2167
+ 6543 1037
* 3725 474
+ 2170 6545
+ 6546 2175
+ 6547 2140
+ 6548 2182
+ 6549 1040
= 6544 6550
imp 6551 89
all 6552
imp 6553 89
imp 6554 89
all 6555
imp 6556 89
imp 6557 89
imp 6538 6558
imp 6559 89
imp 1697 6560
imp 6521 6561
all 6562
all 6563
all 6564
all 6565
all 6566
all 6567
all 6568
all 6569
all 6570
all 6571
all 6572
all 6573
all 6574
all 6575
+ 2133 1037
+ 2146 1040
= 6577 6578
imp 6579 89
all 6580
imp 6581 89
imp 6582 89
all 6583
imp 6584 89
+ 2168 1037
+ 2183 1040
= 6586 6587
imp 6588 89
all 6589
imp 6590 89
imp 6591 89
all 6592
imp 6593 89
imp 6594 89
imp 6585 6595
imp 6596 89
imp 1697 6597
imp 5074 6598
all 6599
all 6600
all 6601
all 6602
all 6603
all 6604
all 6605
all 6606
all 6607
all 6608
all 6609
all 6610
all 6611
all 6612
all 6613
spec 2212 222 2510
spec 6614 435 6615
spec 6576 427 6616
spec 6510 444 6617
spec 6443 440 6618
spec 6363 0 6619
spec 6286 51 6620
spec 6202 0 6621
spec 6123 51 6622
spec 6041 1772 6623
spec 5976 1441 6624
spec 5903 1439 6625
spec 5831 1444 6626
spec 5752 227 6627
spec 5673 0 6628
spec 5598 0 6629
spec 5529 0 6630
+ 1444 1
= 6632 2594
+ 1441 17
+ 6634 1037
= 6635 5451
imp 6636 89
all 6637
imp 6638 89
imp 6639 89
all 6640
imp 6641 89
imp 6633 6642
+ 1439 1
+ 1444 5
= 6644 6645
+ 1772 17
+ 6647 1037
+ 1441 117
+ 6649 1040
= 6648 6650
imp 6651 89
all 6652
imp 6653 89
imp 6654 89
all 6655
imp 6656 89
imp 6646 6657
all 6658
+ 1441 1
= 6660 18
= 5483 1041
imp 6662 89
all 6663
imp 6664 89
imp 6665 89
all 6666
imp 6667 89
imp 6661 6668
all 6669
all 6670
imp 1331 3074
all 6672
all 6673
all 6674
spec 1336 222 2510
spec 6675 435 6676
spec 6671 427 6677
spec 6659 0 6678
spec 6643 51 6679
mp 2602 6680 2510
mp 5435 2510 6681
+ 427 1
= 6683 2571
= 3102 5461
imp 6685 89
all 6686
imp 6687 89
imp 6688 89
all 6689
imp 6690 89
imp 6684 6691
+ 435 1
+ 427 5
= 6693 6694
+ 1439 17
+ 6696 1037
+ 1444 117
+ 6698 1040
= 6697 6699
imp 6700 89
all 6701
imp 6702 89
imp 6703 89
all 6704
imp 6705 89
imp 6695 6706
all 6707
= 6632 18
= 6635 1041
imp 6710 89
all 6711
imp 6712 89
imp 6713 89
all 6714
imp 6715 89
imp 6709 6716
all 6717
all 6718
spec 6675 444 6676
spec 6719 440 6720
spec 6708 0 6721
spec 6692 51 6722
mp 2578 6723 2510
mp 5444 6682 6724
intro 6725
intro 6726
mp 2578 2510 2510
intro 6728
intro 6729
mp 2695 2510 6730
intro 6731
dne 6732
mp 2578 6727 6733
intro 6734
mp 2602 2510 2510
intro 6736
intro 6737
mp 2695 2510 6738
intro 6739
dne 6740
mp 2602 6735 6741
intro 6742
mp 2696 6743 2510
mp 5447 6631 6744
+ 2619 229
+ 5473 231
= 6746 6747
imp 6748 89
all 6749
imp 6750 89
imp 6751 89
all 6752
imp 6753 89
+ 5482 229
+ 2655 231
= 6755 6756
imp 6757 89
all 6758
imp 6759 89
imp 6760 89
all 6761
imp 6762 89
imp 6763 89
imp 6754 6764
imp 6765 89
imp 6766 5494
+ 5542 231
= 2618 6768
imp 6769 89
all 6770
imp 6771 89
imp 6772 89
all 6773
imp 6774 89
+ 5551 229
+ 5553 231
= 6776 6777
imp 6778 89
all 6779
imp 6780 89
imp 6781 89
all 6782
imp 6783 89
imp 6784 89
imp 6775 6785
imp 6786 89
imp 6787 5564
all 6788
+ 5610 229
+ 5612 231
= 6790 6791
imp 6792 89
all 6793
imp 6794 89
imp 6795 89
all 6796
imp 6797 89
+ 5621 229
+ 5623 231
= 6799 6800
imp 6801 89
all 6802
imp 6803 89
imp 6804 89
all 6805
imp 6806 89
imp 6807 89
imp 6798 6808
imp 6809 89
imp 6810 5634
all 6811
all 6812
+ 5688 229
+ 5690 231
= 6814 6815
imp 6816 89
all 6817
imp 6818 89
imp 6819 89
all 6820
imp 6821 89
+ 5699 229
+ 5701 231
= 6823 6824
imp 6825 89
all 6826
imp 6827 89
imp 6828 89
all 6829
imp 6830 89
imp 6831 89
imp 6822 6832
imp 6833 89
imp 6834 5712
all 6835
all 6836
all 6837
+ 5766 229
+ 5768 231
= 6839 6840
imp 6841 89
all 6842
imp 6843 89
imp 6844 89
all 6845
imp 6846 89
= 5129 1666
imp 6848 89
all 6849
imp 6850 89
imp 6851 89
all 6852
imp 6853 89
imp 6854 89
imp 6847 6855
imp 6856 89
imp 6857 5786
all 6858
all 6859
all 6860
all 6861
+ 5844 229
+ 5846 231
= 6863 6864
imp 6865 89
all 6866
imp 6867 89
imp 6868 89
all 6869
imp 6870 89
imp 6871 1674
imp 6872 89
imp 6873 5856
all 6874
all 6875
all 6876
all 6877
all 6878
= 5191 1657
imp 6880 89
all 6881
imp 6882 89
imp 6883 89
all 6884
imp 6885 89
imp 6886 1674
imp 6887 89
imp 6888 5923
all 6889
all 6890
all 6891
all 6892
all 6893
all 6894
spec 1705 1772 5393
spec 6895 1441 6896
spec 6879 1439 6897
spec 6862 1444 6898
spec 6838 227 6899
spec 6813 0 6900
spec 6789 0 6901
spec 6767 0 6902
mp 2680 6903 2510
mp 5424 6745 6904
mp 4054 5403 6905
mp 3207 4029 6906
mp 2960 2510 2510
intro 6908
intro 6909
mp 3154 6907 6910
intro 6911
dne 6912
mp 2960 3137 6913
* 222 222
+ 2934 6915
= 6916 2942
imp 6917 89
all 6918
imp 6919 89
spec 2947 222 2510
* 222 0
+ 2941 6922
= 6916 6923
spec 6918 0 2510
= 6916 1
+ 51 51
+ 51 6927
+ 51 6928
+ 51 6929
+ 51 6930
+ 51 6931
+ 51 6932
+ 51 6933
= 1 6923
= 6923 1
+ 6934 0
add0 6934
law 6938
+ 6934 6922
+ 6934 1
= 6940 6941
= 6922 1
* 6928 0
mul0 6928
law 6945
* 1 0
= 6922 6947
= 222 1
+ 6927 51
+ 6927 1
+ 51 841
= 6951 6952
+ 51 5
+ 6954 1
+ 51 8
= 6955 6956
all 6957
spec 23 51 2510
spec 6958 51 6959
spec 6953 51 6960
s 6927
= 1 6950
= 6950 1
+ 6927 0
s 6965
= 6966 198
add0 6927
law 6968
refl 6966
law 6970
subst 6967 6965 6927 6969 6971
addS 6927 0
law 6973
subst 6964 6966 6962 6972 6974
refl 6950
law 6976
subst 6963 6950 6962 6975 6977
= 222 198
= 1 6927
= 6927 1
s 2712
= 6982 198
refl 6982
law 6984
subst 6983 2712 51 2716 6985
addS 51 0
law 6987
subst 6981 6982 221 6986 6988
refl 6927
law 6990
subst 6980 6927 221 6989 6991
refl 222
law 6993
subst 6979 221 6927 6992 6994
subst 6949 6962 6950 6978 6995
subst 6949 6950 6928 6961 6996
refl 6922
law 6998
subst 6948 222 6928 6997 6999
subst 6943 6944 0 6946 7000
refl 6940
law 7002
subst 6942 6922 0 7001 7003
+ 1 6922
= 6923 7005
= 2941 1
+ 6933 51
= 7008 1
+ 6932 51
+ 51 7010
= 7011 841
= 7010 1
+ 6931 51
+ 51 7014
= 7015 841
= 7014 1
+ 6930 51
+ 51 7018
= 7019 841
= 7018 1
+ 6929 51
+ 51 7022
= 7023 841
= 7022 1
+ 6928 51
+ 51 7026
= 7027 841
= 7026 1
+ 51 6950
= 7030 841
refl 7030
law 7032
subst 7031 6950 6928 6961 7033
+ 6928 1
+ 51 6951
= 7035 7036
spec 6958 6927 6959
spec 7037 51 7038
subst 7029 7030 6929 7034 7039
refl 7027
law 7041
subst 7028 7026 6929 7040 7042
+ 6929 1
+ 51 7035
= 7044 7045
spec 6958 6928 6959
spec 7046 51 7047
subst 7025 7027 6930 7043 7048
refl 7023
law 7050
subst 7024 7022 6930 7049 7051
+ 6930 1
+ 51 7044
= 7053 7054
spec 6958 6929 6959
spec 7055 51 7056
subst 7021 7023 6931 7052 7057
refl 7019
law 7059
subst 7020 7018 6931 7058 7060
+ 6931 1
+ 51 7053
= 7062 7063
spec 6958 6930 6959
spec 7064 51 7065
subst 7017 7019 6932 7061 7066
refl 7015
law 7068
subst 7016 7014 6932 7067 7069
+ 6932 1
+ 51 7062
= 7071 7072
spec 6958 6931 6959
spec 7073 51 7074
subst 7013 7015 6933 7070 7075
refl 7011
law 7077
subst 7012 7010 6933 7076 7078
+ 6933 1
+ 51 7071
= 7080 7081
spec 6958 6932 6959
spec 7082 51 7083
subst 7009 7011 6934 7079 7084
= 2941 804
= 2940 1
+ 0 6933
spec 3 6933 2510
= 2940 2
= 2939 1
+ 6933 0
add0 6933
law 7093
+ 6933 2927
= 7095 7080
= 2927 1
+ 0 0
add0 0
law 7099
+ 0 2926
= 7101 2
mul0 51
law 7103
refl 7101
law 7105
subst 7102 2926 0 7104 7106
+ 1 2926
= 2927 7108
mul0 0
law 7110
refl 2927
law 7112
subst 7109 2925 0 7111 7113
subst 7097 7101 7098 7107 7114
subst 7097 7098 0 7100 7115
refl 7095
law 7117
subst 7096 2927 0 7116 7118
+ 1 2927
= 2939 7120
= 2938 1
+ 0 2937
= 7123 2
= 2937 1
+ 6933 2925
= 7126 7080
refl 7126
law 7128
subst 7127 2925 0 7111 7129
+ 1 2925
= 2937 7131
= 2936 1
* 51 6933
= 7134 1
* 51 51
* 51 6932
+ 7136 7137
= 7138 1
+ 51 7137
= 7140 841
= 7137 1
* 51 6931
+ 7136 7143
= 7144 1
+ 51 7143
= 7146 841
= 7143 1
* 51 6930
+ 7136 7149
= 7150 1
+ 51 7149
= 7152 841
= 7149 1
* 51 6929
+ 7136 7155
= 7156 1
+ 51 7155
= 7158 841
= 7155 1
* 51 6928
+ 7136 7161
= 7162 1
+ 51 7161
= 7164 841
= 7161 1
* 51 6927
+ 7136 7167
= 7168 1
+ 51 7167
= 7170 841
= 7167 1
+ 7136 7136
= 7173 1
+ 51 7136
= 7175 841
spec 56 51 2510
refl 7175
law 7178
subst 7176 7136 51 7177 7179
+ 1 7136
= 7173 7181
refl 7173
law 7183
subst 7182 7136 51 7177 7184
subst 7174 7175 6927 7180 7185
* 51 841
+ 7136 55
= 7187 7188
* 51 8
+ 432 55
= 7190 7191
all 7192
spec 74 51 2510
spec 7193 51 7194
spec 7189 51 7195
subst 7172 7173 6927 7186 7196
refl 7170
law 7198
subst 7171 7167 6927 7197 7199
+ 1 7167
= 7168 7201
refl 7168
law 7203
subst 7202 7136 51 7177 7204
subst 7169 7170 6928 7200 7205
spec 7189 6927 7195
subst 7166 7168 6928 7206 7207
refl 7164
law 7209
subst 7165 7161 6928 7208 7210
+ 1 7161
= 7162 7212
refl 7162
law 7214
subst 7213 7136 51 7177 7215
subst 7163 7164 6929 7211 7216
spec 7189 6928 7195
subst 7160 7162 6929 7217 7218
refl 7158
law 7220
subst 7159 7155 6929 7219 7221
+ 1 7155
= 7156 7223
refl 7156
law 7225
subst 7224 7136 51 7177 7226
subst 7157 7158 6930 7222 7227
spec 7189 6929 7195
subst 7154 7156 6930 7228 7229
refl 7152
law 7231
subst 7153 7149 6930 7230 7232
+ 1 7149
= 7150 7234
refl 7150
law 7236
subst 7235 7136 51 7177 7237
subst 7151 7152 6931 7233 7238
spec 7189 6930 7195
subst 7148 7150 6931 7239 7240
refl 7146
law 7242
subst 7147 7143 6931 7241 7243
+ 1 7143
= 7144 7245
refl 7144
law 7247
subst 7246 7136 51 7177 7248
subst 7145 7146 6932 7244 7249
spec 7189 6931 7195
subst 7142 7144 6932 7250 7251
refl 7140
law 7253
subst 7141 7137 6932 7252 7254
+ 1 7137
= 7138 7256
refl 7138
law 7258
subst 7257 7136 51 7177 7259
subst 7139 7140 6933 7255 7260
spec 7189 6932 7195
subst 7135 7138 6933 7261 7262
= 2936 55
= 227 1
s 6932
= 1 7010
+ 6932 0
s 7268
= 7269 198
add0 6932
law 7271
refl 7269
law 7273
subst 7270 7268 6932 7272 7274
addS 6932 0
law 7276
subst 7013 7269 7266 7275 7277
refl 7010
law 7279
subst 7267 7010 7266 7278 7280
= 227 198
= 226 1
s 6931
= 1 7014
+ 6931 0
s 7286
= 7287 198
add0 6931
law 7289
refl 7287
law 7291
subst 7288 7286 6931 7290 7292
addS 6931 0
law 7294
subst 7017 7287 7284 7293 7295
refl 7014
law 7297
subst 7285 7014 7284 7296 7298
= 226 198
= 225 1
s 6930
= 1 7018
+ 6930 0
s 7304
= 7305 198
add0 6930
law 7307
refl 7305
law 7309
subst 7306 7304 6930 7308 7310
addS 6930 0
law 7312
subst 7021 7305 7302 7311 7313
refl 7018
law 7315
subst 7303 7018 7302 7314 7316
= 225 198
= 224 1
s 6929
= 1 7022
+ 6929 0
s 7322
= 7323 198
add0 6929
law 7325
refl 7323
law 7327
subst 7324 7322 6929 7326 7328
addS 6929 0
law 7330
subst 7025 7323 7320 7329 7331
refl 7022
law 7333
subst 7321 7022 7320 7332 7334
= 224 198
= 223 1
s 6928
= 1 7026
+ 6928 0
s 7340
= 7341 198
add0 6928
law 7343
refl 7341
law 7345
subst 7342 7340 6928 7344 7346
addS 6928 0
law 7348
subst 7029 7341 7338 7347 7349
refl 7026
law 7351
subst 7339 7026 7338 7350 7352
= 223 198
refl 223
law 7355
subst 7354 222 6928 6997 7356
subst 7337 7338 7026 7353 7357
subst 7337 7026 6929 7040 7358
refl 224
law 7360
subst 7336 223 6929 7359 7361
subst 7319 7320 7022 7335 7362
subst 7319 7022 6930 7049 7363
refl 225
law 7365
subst 7318 224 6930 7364 7366
subst 7301 7302 7018 7317 7367
subst 7301 7018 6931 7058 7368
refl 226
law 7370
subst 7300 225 6931 7369 7371
subst 7283 7284 7014 7299 7372
subst 7283 7014 6932 7067 7373
refl 227
law 7375
subst 7282 226 6932 7374 7376
subst 7265 7266 7010 7281 7377
subst 7265 7010 6933 7076 7378
refl 2936
law 7380
subst 7264 227 6933 7379 7381
subst 7133 7134 6933 7263 7382
refl 2937
law 7384
subst 7132 2936 6933 7383 7385
subst 7125 7126 7092 7130 7386
subst 7125 7092 6933 7094 7387
refl 7123
law 7389
subst 7124 2937 6933 7388 7390
+ 1 2937
= 2938 7392
= 2931 1
+ 0 2925
= 7395 2
refl 7395
law 7397
subst 7396 2925 0 7111 7398
= 2931 7131
refl 2931
law 7401
subst 7400 2926 0 7104 7402
subst 7394 7395 7098 7399 7403
subst 7394 7098 0 7100 7404
refl 2938
law 7406
subst 7393 2931 0 7405 7407
subst 7122 7123 7088 7391 7408
subst 7122 7088 6933 7089 7409
refl 2939
law 7411
subst 7121 2938 6933 7410 7412
subst 7091 7095 7092 7119 7413
subst 7091 7092 6933 7094 7414
refl 2940
law 7416
subst 7090 2939 6933 7415 7417
subst 7087 7088 6933 7089 7418
refl 2941
law 7420
subst 7086 2940 6933 7419 7421
subst 7007 7008 6934 7085 7422
refl 6923
law 7424
subst 7006 2941 6934 7423 7425
subst 6936 6940 6937 7004 7426
subst 6936 6937 6934 6939 7427
subst 6935 6923 6934 7428 7425
+ 0 6934
spec 3 6934 2510
+ 0 6915
= 7432 2
= 6915 1
* 6928 6928
= 7435 1
+ 6928 6931
= 7437 1
+ 6927 6931
+ 51 7439
= 7440 841
spec 6953 6931 6960
refl 7440
law 7443
subst 7441 7439 6933 7442 7444
spec 7037 6931 7038
subst 7438 7440 6934 7445 7446
* 6927 6928
+ 7161 7448
= 7449 1
+ 6928 7448
= 7451 7035
= 7448 1
+ 6928 6928
= 7454 1
+ 6927 6928
+ 51 7456
= 7457 841
spec 6953 6928 6960
refl 7457
law 7460
subst 7458 7456 6930 7459 7461
spec 7037 6928 7038
subst 7455 7457 6931 7462 7463
+ 7161 7161
= 7465 1
+ 6928 7161
= 7467 7035
refl 7467
law 7469
subst 7468 7161 6928 7208 7470
= 7465 7212
refl 7465
law 7473
subst 7472 7161 6928 7208 7474
subst 7466 7467 7454 7471 7475
* 6927 1
+ 55 55
= 7477 7478
* 6954 1
+ 55 59
= 7480 7481
all 7482
spec 80 51 2510
spec 7483 51 7484
spec 7479 6928 7485
subst 7453 7465 7454 7476 7486
subst 7453 7454 6931 7464 7487
refl 7451
law 7489
subst 7452 7448 6931 7488 7490
+ 1 7448
= 7449 7492
refl 7449
law 7494
subst 7493 7161 6928 7208 7495
subst 7450 7451 7437 7491 7496
* 6928 1
+ 55 7477
= 7498 7499
spec 7483 6927 7484
spec 7500 6928 7501
subst 7436 7449 7437 7497 7502
subst 7436 7437 6934 7447 7503
* 6928 222
= 7505 7498
refl 7505
law 7507
subst 7506 222 6928 6997 7508
* 1 222
= 6915 7510
refl 6915
law 7512
subst 7511 222 6928 6997 7513
subst 7434 7505 7435 7509 7514
subst 7434 7435 6934 7504 7515
refl 7432
law 7517
subst 7433 6915 6934 7516 7518
+ 1 6915
= 6916 7520
= 2934 1
= 2934 719
= 2933 1
= 2933 2
= 2932 1
+ 0 2931
= 7527 2
refl 7527
law 7529
subst 7528 2931 0 7405 7530
+ 1 2931
= 2932 7532
= 2930 1
+ 0 2929
= 7535 2
= 2929 1
= 2929 7108
= 2928 1
* 0 6933
spec 49 6933 2510
= 2928 48
refl 2928
law 7543
subst 7542 227 6933 7379 7544
subst 7539 7540 0 7541 7545
refl 2929
law 7547
subst 7538 2928 0 7546 7548
subst 7537 7101 7098 7107 7549
subst 7537 7098 0 7100 7550
refl 7535
law 7552
subst 7536 2929 0 7551 7553
+ 1 2929
= 2930 7555
refl 2930
law 7557
subst 7556 2927 0 7116 7558
subst 7534 7535 7098 7554 7559
subst 7534 7098 0 7100 7560
refl 2932
law 7562
subst 7533 2930 0 7561 7563
subst 7526 7527 7098 7531 7564
subst 7526 7098 0 7100 7565
refl 2933
law 7567
subst 7525 2932 0 7566 7568
subst 7524 7098 0 7100 7569
refl 2934
law 7571
subst 7523 2933 0 7570 7572
subst 7522 7098 0 7100 7573
refl 6916
law 7575
subst 7521 2934 0 7574 7576
subst 6926 7432 7430 7519 7577
subst 6926 7430 6934 7431 7578
subst 6926 6934 6923 7429 7579
mp 6924 6925 7580
intro 7581
mp 6920 6921 7582
intro 7583
mp 2949 6914 7584
mp 2853 2924 7585
mp 2781 2845 7586
+ 2559 1040
= 2801 7588
imp 7589 89
all 7590
imp 7591 89
imp 7592 89
all 7593
imp 7594 89
imp 2773 89
imp 7595 7596
+ 2257 427
+ 2260 435
= 7598 7599
+ 2266 440
+ 2271 444
= 7601 7602
imp 7603 89
imp 7600 7604
imp 7605 89
imp 7606 89
all 7607
imp 7608 89
imp 7609 89
all 7610
imp 7611 89
imp 7612 89
all 7613
imp 7614 89
imp 7615 89
all 7616
imp 7617 89
+ 2257 435
+ 2260 1444
= 7619 7620
+ 2271 427
= 2267 7622
imp 7623 89
imp 7621 7624
imp 7625 89
imp 7626 89
all 7627
imp 7628 89
imp 7629 89
all 7630
imp 7631 89
imp 7632 89
all 7633
imp 7634 89
imp 7635 89
all 7636
imp 7637 89
+ 2571 1040
= 2823 7639
imp 7640 89
all 7641
imp 7642 89
imp 7643 89
all 7644
imp 7645 89
= 2782 2297
imp 7647 89
all 7648
imp 7649 89
imp 7650 89
all 7651
imp 7652 89
imp 7653 89
imp 7646 7654
imp 7655 89
imp 7638 7656
+ 2257 1444
+ 2260 1439
= 7658 7659
imp 7660 2274
imp 7661 89
imp 7662 89
all 7663
imp 7664 89
imp 7665 89
all 7666
imp 7667 89
imp 7668 89
all 7669
imp 7670 89
imp 7671 89
all 7672
imp 7673 89
+ 435 1037
= 7675 5437
imp 7676 89
all 7677
imp 7678 89
imp 7679 89
all 7680
imp 7681 89
imp 7682 2305
imp 7683 89
imp 7674 7684
all 7685
+ 2260 1441
= 2258 7687
imp 7688 2274
imp 7689 89
imp 7690 89
all 7691
imp 7692 89
imp 7693 89
all 7694
imp 7695 89
imp 7696 89
all 7697
imp 7698 89
imp 7699 89
all 7700
imp 7701 89
+ 1444 1037
= 7703 2289
imp 7704 89
all 7705
imp 7706 89
imp 7707 89
all 7708
imp 7709 89
imp 7710 2305
imp 7711 89
imp 7702 7712
all 7713
all 7714
spec 2311 463 2510
spec 7715 465 7716
spec 7686 469 7717
spec 7657 468 7718
mp 7618 7719 2510
mp 2773 2510 2510
intro 7721
intro 7722
mp 7597 7720 7723
intro 7724
dne 7725
mp 2773 7587 7726
mp 2738 2764 7727
+ 221 51
= 7729 222
spec 2727 51 2510
= 7729 1
= 1 222
subst 7733 222 6928 6997 6994
= 7729 804
refl 7729
law 7736
subst 7735 221 6927 6992 7737
subst 7732 6950 6928 6961 7738
subst 7732 6928 222 7734 7739
mp 7730 7731 7740
intro 7741
mp 2729 7728 7742
+ 51 221
= 7744 222
spec 2722 221 2510
= 7744 1
= 7744 841
refl 7744
law 7749
subst 7748 221 6927 6992 7750
subst 7747 6928 222 7734 7751
mp 7745 7746 7752
intro 7753
mp 2724 7743 7754
refl 51
law 7756
subst 2720 51 0 7755 7757
mp 2702 2719 7758
intro 7759
dne 7760
intro 7761
mp 2694 2510 2510
mp 2696 7762 7763
mp 2605 2510 7764
intro 7765
= 0 221
= 841 221
imp 7768 89
all 7769
imp 7770 89
spec 2709 221 2710
= 6927 221
spec 7769 51 2510
= 1 221
refl 221
law 7776
subst 7775 221 6927 6992 7777
mp 7773 7774 7778
intro 7779
mp 7771 7772 7780
+ 222 1
= 7782 222
imp 7783 89
all 7784
imp 7785 89
+ 221 1037
= 7787 2731
imp 7788 89
all 7789
imp 7790 89
imp 7791 89
all 7792
imp 7793 89
= 7787 1058
imp 7795 89
all 7796
imp 7797 89
imp 7798 89
all 7799
imp 7800 89
= 221 1
imp 2749 7802
imp 7786 7803
imp 7801 7804
spec 2761 221 2762
spec 7805 0 7806
+ 465 221
+ 7808 1040
= 2765 7809
imp 7810 89
all 7811
imp 7812 89
imp 7813 89
all 7814
imp 7815 89
+ 463 221
+ 7817 1040
= 2782 7818
imp 7819 89
all 7820
imp 7821 89
imp 7822 89
all 7823
imp 7824 89
imp 2798 7801
imp 7825 7826
spec 2822 221 2843
spec 7827 0 7828
= 2846 7809
imp 7830 89
all 7831
imp 7832 89
imp 7833 89
all 7834
imp 7835 89
imp 7836 7816
imp 7816 7836
imp 7838 89
imp 7837 7839
spec 2870 221 2917
mp 7837 2510 2510
intro 7842
intro 7843
mp 7840 7841 7844
intro 7845
dne 7846
+ 2940 0
+ 7848 1037
+ 2933 221
+ 7850 1040
= 7849 7851
imp 7852 89
all 7853
imp 7854 89
imp 7855 89
all 7856
imp 7857 89
+ 2963 1037
+ 465 2940
+ 7860 1040
= 7859 7861
imp 7862 89
all 7863
imp 7864 89
imp 7865 89
all 7866
imp 7867 89
+ 2993 1037
+ 2950 1040
= 7869 7870
imp 7871 89
all 7872
imp 7873 89
imp 7874 89
all 7875
imp 7876 89
+ 2940 17
+ 7878 1037
= 7879 7851
imp 7880 89
all 7881
imp 7882 89
imp 7883 89
all 7884
imp 7885 89
= 2981 7818
imp 7887 89
all 7888
imp 7889 89
imp 7890 89
all 7891
imp 7892 89
imp 7886 7893
imp 7877 7894
+ 3025 1037
+ 2961 1040
= 7896 7897
imp 7898 89
all 7899
imp 7900 89
imp 7901 89
all 7902
imp 7903 89
+ 2933 117
+ 7905 1040
= 7879 7906
imp 7907 89
all 7908
imp 7909 89
imp 7910 89
all 7911
imp 7912 89
imp 7913 3019
imp 7904 7914
all 7915
+ 2991 1040
= 3024 7917
imp 7918 89
all 7919
imp 7920 89
imp 7921 89
all 7922
imp 7923 89
= 7879 1041
imp 7925 89
all 7926
imp 7927 89
imp 7928 89
all 7929
imp 7930 89
imp 7931 3051
imp 7924 7932
all 7933
all 7934
spec 3090 2940 3133
spec 7935 2933 7936
spec 7916 221 7937
spec 7895 0 7938
+ 0 3142
+ 444 7940
+ 7941 1037
+ 227 3138
+ 440 7943
+ 7944 1040
= 7942 7945
imp 7946 89
all 7947
imp 7948 89
imp 7949 89
all 7950
imp 7951 89
imp 7868 89
imp 7952 7953
+ 3162 7940
+ 7955 1037
+ 3172 7943
+ 7957 1040
= 7956 7958
imp 7959 89
all 7960
imp 7961 89
imp 7962 89
all 7963
imp 7964 89
+ 3187 2933
+ 7966 1037
+ 3195 2940
+ 7968 1040
= 7967 7969
imp 7970 89
all 7971
imp 7972 89
imp 7973 89
all 7974
imp 7975 89
imp 7976 89
imp 7965 7977
imp 7978 89
+ 3276 7940
+ 7980 1037
+ 3283 7943
+ 7982 1040
= 7981 7983
imp 7984 89
all 7985
imp 7986 89
imp 7987 89
all 7988
imp 7989 89
+ 3307 2940
+ 7991 1040
= 3301 7992
imp 7993 89
all 7994
imp 7995 89
imp 7996 89
all 7997
imp 7998 89
imp 7999 89
imp 7990 8000
imp 8001 89
+ 427 7940
+ 8003 1037
+ 444 7943
+ 8005 1040
= 8004 8006
imp 8007 89
all 8008
imp 8009 89
imp 8010 89
all 8011
imp 8012 89
= 2981 7870
imp 8014 89
all 8015
imp 8016 89
imp 8017 89
all 8018
imp 8019 89
imp 8020 89
imp 8013 8021
imp 8022 89
imp 8002 8023
imp 3272 8024
+ 3355 7940
+ 8026 1037
+ 3362 7943
+ 8028 1040
= 8027 8029
imp 8030 89
all 8031
imp 8032 89
imp 8033 89
all 8034
imp 8035 89
imp 8036 3397
imp 8037 89
+ 435 7940
+ 8039 1037
+ 427 7943
+ 8041 1040
= 8040 8042
imp 8043 89
all 8044
imp 8045 89
imp 8046 89
all 8047
imp 8048 89
imp 8049 3411
imp 8050 89
imp 8038 8051
imp 3351 8052
all 8053
+ 3436 7943
+ 8055 1040
= 3432 8056
imp 8057 89
all 8058
imp 8059 89
imp 8060 89
all 8061
imp 8062 89
imp 8063 3469
imp 8064 89
+ 435 7943
+ 8066 1040
= 3092 8067
imp 8068 89
all 8069
imp 8070 89
imp 8071 89
all 8072
imp 8073 89
imp 8074 3481
imp 8075 89
imp 8065 8076
imp 3425 8077
all 8078
all 8079
spec 3560 7943 4024
spec 8080 7940 8081
spec 8054 2940 8082
spec 8025 2933 8083
mp 3244 8084 2510
+ 3161 3142
+ 8086 1037
+ 3171 3138
+ 8088 1040
= 8087 8089
imp 8090 89
all 8091
imp 8092 89
imp 8093 89
all 8094
imp 8095 89
+ 3186 2932
+ 8097 1037
+ 3194 2939
+ 8099 1040
= 8098 8100
imp 8101 89
all 8102
imp 8103 89
imp 8104 89
all 8105
imp 8106 89
imp 8107 89
imp 8096 8108
imp 8109 89
+ 3275 3142
+ 8111 1037
+ 3282 3138
+ 8113 1040
= 8112 8114
imp 8115 89
all 8116
imp 8117 89
imp 8118 89
all 8119
imp 8120 89
+ 3306 2939
+ 8122 1040
= 4112 8123
imp 8124 89
all 8125
imp 8126 89
imp 8127 89
all 8128
imp 8129 89
imp 8130 89
imp 8121 8131
imp 8132 89
= 4127 7992
imp 8134 89
all 8135
imp 8136 89
imp 8137 89
all 8138
imp 8139 89
imp 8140 89
imp 7990 8141
imp 8142 89
imp 8133 8143
imp 4099 8144
+ 3354 3142
+ 8146 1037
+ 3361 3138
+ 8148 1040
= 8147 8149
imp 8150 89
all 8151
imp 8152 89
imp 8153 89
all 8154
imp 8155 89
imp 8156 4184
imp 8157 89
imp 8036 4199
imp 8159 89
imp 8158 8160
imp 4161 8161
all 8162
+ 3435 3138
+ 8164 1040
= 4228 8165
imp 8166 89
all 8167
imp 8168 89
imp 8169 89
all 8170
imp 8171 89
imp 8172 4249
imp 8173 89
= 4254 8056
imp 8175 89
all 8176
imp 8177 89
imp 8178 89
all 8179
imp 8180 89
imp 8181 4273
imp 8182 89
imp 8174 8183
imp 4226 8184
all 8185
all 8186
spec 4357 3138 5114
spec 8187 3142 8188
spec 8163 2939 8189
spec 8145 2932 8190
mp 4075 8191 5402
+ 5450 1037
+ 5459 1040
= 8193 8194
imp 8195 89
all 8196
imp 8197 89
imp 8198 89
all 8199
imp 8200 89
+ 2594 1037
+ 2589 1040
= 8202 8203
imp 8204 89
all 8205
imp 8206 89
imp 8207 89
all 8208
imp 8209 89
imp 8210 89
imp 8201 8211
imp 8212 89
+ 2657 1037
+ 5425 1040
= 8214 8215
imp 8216 89
all 8217
imp 8218 89
imp 8219 89
all 8220
imp 8221 89
+ 5427 1037
+ 2601 1040
= 8223 8224
imp 8225 89
all 8226
imp 8227 89
imp 8228 89
all 8229
imp 8230 89
imp 8231 89
imp 8222 8232
imp 8233 89
+ 3275 5500
+ 8235 1037
+ 3282 5496
+ 8237 1040
= 8236 8238
imp 8239 89
all 8240
imp 8241 89
imp 8242 89
all 8243
imp 8244 89
+ 3298 5515
+ 8246 1037
+ 3306 5511
+ 8248 1040
= 8247 8249
imp 8250 89
all 8251
imp 8252 89
imp 8253 89
all 8254
imp 8255 89
imp 8256 89
imp 8245 8257
imp 8258 89
imp 5494 8259
imp 8234 8260
+ 5448 1040
= 5413 8262
imp 8263 89
all 8264
imp 8265 89
imp 8266 89
all 8267
imp 8268 89
imp 8201 89
imp 8269 8270
imp 8271 89
+ 3354 5568
+ 8273 1037
+ 3361 5565
+ 8275 1040
= 8274 8276
imp 8277 89
all 8278
imp 8279 89
imp 8280 89
all 8281
imp 8282 89
+ 3377 5583
+ 8284 1037
+ 3386 5579
+ 8286 1040
= 8285 8287
imp 8288 89
all 8289
imp 8290 89
imp 8291 89
all 8292
imp 8293 89
imp 8294 89
imp 8283 8295
imp 8296 89
imp 5564 8297
imp 8272 8298
all 8299
+ 5676 1037
+ 5530 1040
= 8301 8302
imp 8303 89
all 8304
imp 8305 89
imp 8306 89
all 8307
imp 8308 89
imp 8222 89
imp 8309 8310
imp 8311 89
+ 3429 5642
+ 8313 1037
+ 3435 5637
+ 8315 1040
= 8314 8316
imp 8317 89
all 8318
imp 8319 89
imp 8320 89
all 8321
imp 8322 89
+ 3450 5657
+ 8324 1037
+ 3458 5653
+ 8326 1040
= 8325 8327
imp 8328 89
all 8329
imp 8330 89
imp 8331 89
all 8332
imp 8333 89
imp 8334 89
imp 8323 8335
imp 8336 89
imp 5634 8337
imp 8312 8338
all 8339
all 8340
+ 2646 1040
= 5404 8342
imp 8343 89
all 8344
imp 8345 89
imp 8346 89
all 8347
imp 8348 89
imp 8269 89
imp 8349 8350
imp 8351 89
+ 3500 5720
+ 8353 1037
+ 3507 5715
+ 8355 1040
= 8354 8356
imp 8357 89
all 8358
imp 8359 89
imp 8360 89
all 8361
imp 8362 89
+ 3521 5735
+ 8364 1037
+ 3528 5731
+ 8366 1040
= 8365 8367
imp 8368 89
all 8369
imp 8370 89
imp 8371 89
all 8372
imp 8373 89
imp 8374 89
imp 8363 8375
imp 8376 89
imp 5712 8377
imp 8352 8378
all 8379
all 8380
all 8381
+ 5674 1040
= 5472 8383
imp 8384 89
all 8385
imp 8386 89
imp 8387 89
all 8388
imp 8389 89
imp 8309 89
imp 8390 8391
imp 8392 89
+ 5789 5720
+ 8394 1037
+ 5794 5715
+ 8396 1040
= 8395 8397
imp 8398 89
all 8399
imp 8400 89
imp 8401 89
all 8402
imp 8403 89
+ 5807 5735
+ 8405 1037
+ 5813 5731
+ 8407 1040
= 8406 8408
imp 8409 89
all 8410
imp 8411 89
imp 8412 89
all 8413
imp 8414 89
imp 8415 89
imp 8404 8416
imp 8417 89
imp 5786 8418
imp 8393 8419
all 8420
all 8421
all 8422
all 8423
+ 5753 1040
= 4064 8425
imp 8426 89
all 8427
imp 8428 89
imp 8429 89
all 8430
imp 8431 89
imp 8349 89
imp 8432 8433
imp 8434 89
+ 5859 5720
+ 8436 1037
+ 5864 5715
+ 8438 1040
= 8437 8439
imp 8440 89
all 8441
imp 8442 89
imp 8443 89
all 8444
imp 8445 89
+ 5877 5735
+ 8447 1037
+ 5884 5731
+ 8449 1040
= 8448 8450
imp 8451 89
all 8452
imp 8453 89
imp 8454 89
all 8455
imp 8456 89
imp 8457 89
imp 8446 8458
imp 8459 89
imp 5856 8460
imp 8435 8461
all 8462
all 8463
all 8464
all 8465
all 8466
+ 5832 1040
= 4088 8468
imp 8469 89
all 8470
imp 8471 89
imp 8472 89
all 8473
imp 8474 89
imp 8390 89
imp 8475 8476
imp 8477 89
+ 5927 5720
+ 8479 1037
+ 5933 5715
+ 8481 1040
= 8480 8482
imp 8483 89
all 8484
imp 8485 89
imp 8486 89
all 8487
imp 8488 89
+ 5948 5735
+ 8490 1037
+ 5956 5731
+ 8492 1040
= 8491 8493
imp 8494 89
all 8495
imp 8496 89
imp 8497 89
all 8498
imp 8499 89
imp 8500 89
imp 8489 8501
imp 8502 89
imp 5923 8503
imp 8478 8504
all 8505
all 8506
all 8507
all 8508
all 8509
all 8510
+ 2608 1040
= 4055 8512
imp 8513 89
all 8514
imp 8515 89
imp 8516 89
all 8517
imp 8518 89
imp 8432 89
imp 8519 8520
imp 8521 89
+ 5991 5720
+ 8523 1037
+ 5997 5715
+ 8525 1040
= 8524 8526
imp 8527 89
all 8528
imp 8529 89
imp 8530 89
all 8531
imp 8532 89
+ 6012 5735
+ 8534 1037
+ 6020 5731
+ 8536 1040
= 8535 8537
imp 8538 89
all 8539
imp 8540 89
imp 8541 89
all 8542
imp 8543 89
imp 8544 89
imp 8533 8545
imp 8546 89
imp 1697 8547
imp 8522 8548
all 8549
all 8550
all 8551
all 8552
all 8553
all 8554
all 8555
+ 5977 1040
= 4077 8557
imp 8558 89
all 8559
imp 8560 89
imp 8561 89
all 8562
imp 8563 89
= 6052 8468
imp 8565 89
all 8566
imp 8567 89
imp 8568 89
all 8569
imp 8570 89
imp 8571 89
imp 8564 8572
imp 8573 89
+ 429 639
+ 5719 8575
+ 6065 8576
+ 8577 1037
+ 623 422
+ 5714 8579
+ 6072 8580
+ 8581 1040
= 8578 8582
imp 8583 89
all 8584
imp 8585 89
imp 8586 89
all 8587
imp 8588 89
+ 664 5640
+ 423 8590
+ 8591 8575
+ 6088 8592
+ 8593 1037
+ 5713 648
+ 431 8595
+ 8596 8579
+ 6098 8597
+ 8598 1040
= 8594 8599
imp 8600 89
all 8601
imp 8602 89
imp 8603 89
all 8604
imp 8605 89
imp 8606 89
imp 8589 8607
imp 8608 89
imp 1697 8609
imp 8574 8610
all 8611
all 8612
all 8613
all 8614
all 8615
all 8616
all 8617
all 8618
+ 6042 1040
= 4141 8620
imp 8621 89
all 8622
imp 8623 89
imp 8624 89
all 8625
imp 8626 89
imp 8627 6144
imp 8628 89
+ 5719 640
+ 6149 8630
+ 8631 1037
+ 5714 625
+ 6155 8633
+ 8634 1040
= 8632 8635
imp 8636 89
all 8637
imp 8638 89
imp 8639 89
all 8640
imp 8641 89
+ 423 666
+ 8643 640
+ 6169 8644
+ 8645 1037
+ 431 649
+ 8647 625
+ 6177 8648
+ 8649 1040
= 8646 8650
imp 8651 89
all 8652
imp 8653 89
imp 8654 89
all 8655
imp 8656 89
imp 8657 89
imp 8642 8658
imp 8659 89
imp 1697 8660
imp 8629 8661
all 8662
all 8663
all 8664
all 8665
all 8666
all 8667
all 8668
all 8669
all 8670
+ 6124 1040
= 6204 8672
imp 8673 89
all 8674
imp 8675 89
imp 8676 89
all 8677
imp 8678 89
imp 8679 6223
imp 8680 89
+ 2129 5640
+ 8682 640
+ 6228 8683
+ 8684 1037
+ 5713 2143
+ 8686 625
+ 6235 8687
+ 8688 1040
= 8685 8689
imp 8690 89
all 8691
imp 8692 89
imp 8693 89
all 8694
imp 8695 89
+ 2163 422
+ 8697 666
+ 8698 640
+ 6250 8699
+ 8700 1037
+ 429 2179
+ 8702 649
+ 8703 625
+ 6259 8704
+ 8705 1040
= 8701 8706
imp 8707 89
all 8708
imp 8709 89
imp 8710 89
all 8711
imp 8712 89
imp 8713 89
imp 8696 8714
imp 8715 89
imp 1697 8716
imp 8681 8717
all 8718
all 8719
all 8720
all 8721
all 8722
all 8723
all 8724
all 8725
all 8726
all 8727
spec 6363 51 6619
spec 8728 0 8729
spec 8671 51 8730
spec 8619 0 8731
spec 8556 1772 8732
spec 8511 1441 8733
spec 8467 1439 8734
spec 8424 1444 8735
spec 8382 227 8736
spec 8341 0 8737
spec 8300 0 8738
spec 8261 0 8739
= 6632 2601
= 6635 8215
imp 8742 89
all 8743
imp 8744 89
imp 8745 89
all 8746
imp 8747 89
imp 8741 8748
spec 6659 51 6678
spec 8749 0 8750
mp 2595 8751 2510
mp 8201 2510 8752
= 6683 2577
= 3102 8224
imp 8755 89
all 8756
imp 8757 89
imp 8758 89
all 8759
imp 8760 89
imp 8754 8761
spec 6708 51 6721
spec 8762 0 8763
mp 2572 8764 2510
mp 8210 8753 8765
intro 8766
intro 8767
mp 2572 2510 2510
intro 8769
intro 8770
mp 2692 2510 8771
intro 8772
dne 8773
mp 2572 8768 8774
intro 8775
mp 2595 2510 2510
intro 8777
intro 8778
mp 2692 2510 8779
intro 8780
dne 8781
mp 2595 8776 8782
intro 8783
mp 2693 8784 2510
mp 8213 8740 8785
mp 5424 8786 6904
mp 8110 8192 8787
mp 7979 8085 8788
mp 7868 2510 2510
intro 8790
intro 8791
mp 7954 8789 8792
intro 8793
dne 8794
mp 7868 7939 8795
+ 7848 6922
= 8797 7851
imp 8798 89
all 8799
imp 8800 89
spec 7856 0 2510
* 222 221
+ 7850 8803
= 8797 8804
spec 8799 221 2510
= 8797 1
= 1 8804
= 8804 1
+ 6927 8803
= 8810 6951
= 8803 1
* 6928 6927
= 8813 1
+ 6927 6929
spec 6953 6929 6960
* 6927 6927
+ 7167 8817
= 8818 1
+ 6927 8817
= 8820 6951
= 8817 1
+ 6927 6927
spec 6953 6927 6960
+ 7167 7167
= 8825 1
+ 6927 7167
= 8827 6951
refl 8827
law 8829
subst 8828 7167 6927 7197 8830
= 8825 7201
refl 8825
law 8833
subst 8832 7167 6927 7197 8834
subst 8826 8827 8823 8831 8835
spec 7479 6927 7485
subst 8822 8825 8823 8836 8837
subst 8822 8823 6929 8824 8838
refl 8820
law 8840
subst 8821 8817 6929 8839 8841
+ 1 8817
= 8818 8843
refl 8818
law 8845
subst 8844 7167 6927 7197 8846
subst 8819 8820 8815 8842 8847
spec 7500 6927 7501
subst 8814 8818 8815 8848 8849
subst 8814 8815 6931 8816 8850
* 6928 221
= 8852 7498
refl 8852
law 8854
subst 8853 221 6927 6992 8855
* 1 221
= 8803 8857
refl 8803
law 8859
subst 8858 222 6928 6997 8860
subst 8812 8852 8813 8856 8861
subst 8812 8813 6931 8851 8862
refl 8810
law 8864
subst 8811 8803 6931 8863 8865
+ 1 8803
= 8804 8867
= 7850 1
+ 0 6927
spec 3 6927 2510
+ 0 221
= 8872 2
refl 8872
law 8874
subst 8873 221 6927 6992 8875
+ 1 221
= 7850 8877
refl 7850
law 8879
subst 8878 2933 0 7570 8880
subst 8869 8872 8870 8876 8881
subst 8869 8870 6927 8871 8882
refl 8804
law 8884
subst 8868 7850 6927 8883 8885
subst 8809 8810 7439 8866 8886
subst 8809 7439 6933 7442 8887
subst 8808 8804 6933 8888 8885
+ 6933 6922
= 8890 7080
refl 8890
law 8892
subst 8891 6922 0 7001 8893
= 8797 7005
= 7848 1
= 7848 719
refl 7848
law 8898
subst 8897 2940 6933 7419 8899
subst 8896 7092 6933 7094 8900
refl 8797
law 8902
subst 8895 7848 6933 8901 8903
subst 8807 8890 7092 8894 8904
subst 8807 7092 6933 7094 8905
subst 8807 6933 8804 8889 8906
mp 8805 8806 8907
intro 8908
mp 8801 8802 8909
intro 8910
mp 7858 8796 8911
mp 7836 7847 8912
mp 7816 7829 8913
mp 2773 8914 7726
mp 7794 7807 8915
+ 222 0
= 8917 222
spec 7784 0 2510
= 8917 1
= 8917 719
refl 8917
law 8922
subst 8921 222 6928 6997 8923
subst 8920 7340 6928 7344 8924
subst 8920 6928 222 7734 8925
mp 8918 8919 8926
intro 8927
mp 7786 8916 8928
mp 2724 8929 7754
subst 7775 221 0 8930 7777
mp 7767 7781 8931
intro 8932
dne 8933
mp 2605 2510 8934
intro 8935
mp 2694 7766 8936
intro 8937
dne 8938
intro 8939
mp 2691 2510 2510
mp 2697 8940 8941
mp 2605 2510 8942
intro 8943
+ 2925 2925
+ 8945 2929
+ 8946 2931
+ 0 8947
+ 8948 0
+ 8949 1037
+ 8945 2937
+ 8951 2927
+ 0 8952
+ 8953 51
+ 8954 1040
= 8950 8955
imp 8956 89
all 8957
imp 8958 89
imp 8959 89
all 8960
imp 8961 89
+ 463 8953
+ 8963 1037
+ 465 8948
+ 8965 1040
= 8964 8966
imp 8967 89
all 8968
imp 8969 89
imp 8970 89
all 8971
imp 8972 89
+ 440 8953
+ 8974 1037
+ 463 8948
+ 8976 1040
= 8975 8977
imp 8978 89
all 8979
imp 8980 89
imp 8981 89
all 8982
imp 8983 89
+ 8948 17
+ 8985 1037
= 8986 8955
imp 8987 89
all 8988
imp 8989 89
imp 8990 89
all 8991
imp 8992 89
imp 8993 2988
imp 8984 8994
+ 444 8953
+ 8996 1037
+ 440 8948
+ 8998 1040
= 8997 8999
imp 9000 89
all 9001
imp 9002 89
imp 9003 89
all 9004
imp 9005 89
+ 8953 117
+ 9007 1040
= 8986 9008
imp 9009 89
all 9010
imp 9011 89
imp 9012 89
all 9013
imp 9014 89
imp 9015 3019
imp 9006 9016
all 9017
+ 444 8948
+ 9019 1040
= 3024 9020
imp 9021 89
all 9022
imp 9023 89
imp 9024 89
all 9025
imp 9026 89
= 8986 1041
imp 9028 89
all 9029
imp 9030 89
imp 9031 89
all 9032
imp 9033 89
imp 9034 3051
imp 9027 9035
all 9036
all 9037
spec 3090 8948 3133
spec 9038 8953 9039
spec 9018 51 9040
spec 8995 0 9041
+ 2928 2925
+ 9043 2927
+ 0 9044
+ 444 9045
+ 9046 1037
+ 9043 2931
+ 227 9048
+ 440 9049
+ 9050 1040
= 9047 9051
imp 9052 89
all 9053
imp 9054 89
imp 9055 89
all 9056
imp 9057 89
imp 8973 89
imp 9058 9059
+ 3162 9045
+ 9061 1037
+ 3172 9049
+ 9063 1040
= 9062 9064
imp 9065 89
all 9066
imp 9067 89
imp 9068 89
all 9069
imp 9070 89
+ 3187 8953
+ 9072 1037
+ 3195 8948
+ 9074 1040
= 9073 9075
imp 9076 89
all 9077
imp 9078 89
imp 9079 89
all 9080
imp 9081 89
imp 9082 89
imp 9071 9083
imp 9084 89
+ 3276 9045
+ 9086 1037
+ 3283 9049
+ 9088 1040
= 9087 9089
imp 9090 89
all 9091
imp 9092 89
imp 9093 89
all 9094
imp 9095 89
+ 3307 8948
+ 9097 1040
= 3301 9098
imp 9099 89
all 9100
imp 9101 89
imp 9102 89
all 9103
imp 9104 89
imp 9105 89
imp 9096 9106
imp 9107 89
+ 427 9045
+ 9109 1037
+ 444 9049
+ 9111 1040
= 9110 9112
imp 9113 89
all 9114
imp 9115 89
imp 9116 89
all 9117
imp 9118 89
= 2981 8977
imp 9120 89
all 9121
imp 9122 89
imp 9123 89
all 9124
imp 9125 89
imp 9126 89
imp 9119 9127
imp 9128 89
imp 9108 9129
imp 3272 9130
+ 3355 9045
+ 9132 1037
+ 3362 9049
+ 9134 1040
= 9133 9135
imp 9136 89
all 9137
imp 9138 89
imp 9139 89
all 9140
imp 9141 89
imp 9142 3397
imp 9143 89
+ 435 9045
+ 9145 1037
+ 427 9049
+ 9147 1040
= 9146 9148
imp 9149 89
all 9150
imp 9151 89
imp 9152 89
all 9153
imp 9154 89
imp 9155 3411
imp 9156 89
imp 9144 9157
imp 3351 9158
all 9159
+ 3436 9049
+ 9161 1040
= 3432 9162
imp 9163 89
all 9164
imp 9165 89
imp 9166 89
all 9167
imp 9168 89
imp 9169 3469
imp 9170 89
+ 435 9049
+ 9172 1040
= 3092 9173
imp 9174 89
all 9175
imp 9176 89
imp 9177 89
all 9178
imp 9179 89
imp 9180 3481
imp 9181 89
imp 9171 9182
imp 3425 9183
all 9184
all 9185
spec 3560 9049 4024
spec 9186 9045 9187
spec 9160 8948 9188
spec 9131 8953 9189
mp 3244 9190 2510
+ 3161 9044
+ 9192 1037
+ 3171 9048
+ 9194 1040
= 9193 9195
imp 9196 89
all 9197
imp 9198 89
imp 9199 89
all 9200
imp 9201 89
+ 3186 8952
+ 9203 1037
+ 3194 8947
+ 9205 1040
= 9204 9206
imp 9207 89
all 9208
imp 9209 89
imp 9210 89
all 9211
imp 9212 89
imp 9213 89
imp 9202 9214
imp 9215 89
+ 3275 9044
+ 9217 1037
+ 3282 9048
+ 9219 1040
= 9218 9220
imp 9221 89
all 9222
imp 9223 89
imp 9224 89
all 9225
imp 9226 89
+ 3306 8947
+ 9228 1040
= 4112 9229
imp 9230 89
all 9231
imp 9232 89
imp 9233 89
all 9234
imp 9235 89
imp 9236 89
imp 9227 9237
imp 9238 89
= 4127 9098
imp 9240 89
all 9241
imp 9242 89
imp 9243 89
all 9244
imp 9245 89
imp 9246 89
imp 9096 9247
imp 9248 89
imp 9239 9249
imp 4099 9250
+ 3354 9044
+ 9252 1037
+ 3361 9048
+ 9254 1040
= 9253 9255
imp 9256 89
all 9257
imp 9258 89
imp 9259 89
all 9260
imp 9261 89
imp 9262 4184
imp 9263 89
imp 9142 4199
imp 9265 89
imp 9264 9266
imp 4161 9267
all 9268
+ 3435 9048
+ 9270 1040
= 4228 9271
imp 9272 89
all 9273
imp 9274 89
imp 9275 89
all 9276
imp 9277 89
imp 9278 4249
imp 9279 89
= 4254 9162
imp 9281 89
all 9282
imp 9283 89
imp 9284 89
all 9285
imp 9286 89
imp 9287 4273
imp 9288 89
imp 9280 9289
imp 4226 9290
all 9291
all 9292
spec 4357 9048 5114
spec 9293 9044 9294
spec 9269 8947 9295
spec 9251 8952 9296
mp 4075 9297 5402
= 8193 5428
imp 9299 89
all 9300
imp 9301 89
imp 9302 89
all 9303
imp 9304 89
imp 9305 5445
imp 9306 89
= 8214 5451
imp 9308 89
all 9309
imp 9310 89
imp 9311 89
all 9312
imp 9313 89
imp 9314 5469
imp 9315 89
+ 9043 5495
+ 3275 9317
+ 9318 1037
+ 9043 5499
+ 3282 9320
+ 9321 1040
= 9319 9322
imp 9323 89
all 9324
imp 9325 89
imp 9326 89
all 9327
imp 9328 89
+ 2925 430
+ 9330 2937
+ 9331 5495
+ 3298 9332
+ 9333 1037
+ 9330 2929
+ 9335 5499
+ 3306 9336
+ 9337 1040
= 9334 9338
imp 9339 89
all 9340
imp 9341 89
imp 9342 89
all 9343
imp 9344 89
imp 9345 89
imp 9329 9346
imp 9347 89
imp 5494 9348
imp 9316 9349
imp 5421 5539
imp 9351 89
+ 9043 423
+ 3354 9353
+ 9354 1037
+ 9043 431
+ 3361 9356
+ 9357 1040
= 9355 9358
imp 9359 89
all 9360
imp 9361 89
imp 9362 89
all 9363
imp 9364 89
+ 1551 2937
+ 9366 423
+ 3377 9367
+ 9368 1037
+ 1551 2929
+ 9370 431
+ 3386 9371
+ 9372 1040
= 9369 9373
imp 9374 89
all 9375
imp 9376 89
imp 9377 89
all 9378
imp 9379 89
imp 9380 89
imp 9365 9381
imp 9382 89
imp 5564 9383
imp 9352 9384
all 9385
= 8301 5484
imp 9387 89
all 9388
imp 9389 89
imp 9390 89
all 9391
imp 9392 89
imp 9393 5607
imp 9394 89
+ 2928 5635
+ 9396 423
+ 3429 9397
+ 9398 1037
+ 9396 431
+ 3435 9400
+ 9401 1040
= 9399 9402
imp 9403 89
all 9404
imp 9405 89
imp 9406 89
all 9407
imp 9408 89
+ 1551 5636
+ 9410 423
+ 3450 9411
+ 9412 1037
+ 1551 5641
+ 9414 431
+ 3458 9415
+ 9416 1040
= 9413 9417
imp 9418 89
all 9419
imp 9420 89
imp 9421 89
all 9422
imp 9423 89
imp 9424 89
imp 9409 9425
imp 9426 89
imp 5634 9427
imp 9395 9428
all 9429
all 9430
= 5404 5677
imp 9432 89
all 9433
imp 9434 89
imp 9435 89
all 9436
imp 9437 89
imp 9438 5685
imp 9439 89
+ 5718 5635
+ 9441 423
+ 3500 9442
+ 9443 1037
+ 9441 431
+ 3507 9445
+ 9446 1040
= 9444 9447
imp 9448 89
all 9449
imp 9450 89
imp 9451 89
all 9452
imp 9453 89
+ 1551 5714
+ 9455 423
+ 3521 9456
+ 9457 1037
+ 1551 5719
+ 9459 431
+ 3528 9460
+ 9461 1040
= 9458 9462
imp 9463 89
all 9464
imp 9465 89
imp 9466 89
all 9467
imp 9468 89
imp 9469 89
imp 9454 9470
imp 9471 89
imp 5712 9472
imp 9440 9473
all 9474
all 9475
all 9476
= 5472 5755
imp 9478 89
all 9479
imp 9480 89
imp 9481 89
all 9482
imp 9483 89
imp 9484 5763
imp 9485 89
+ 5789 9442
+ 9487 1037
+ 5794 9445
+ 9489 1040
= 9488 9490
imp 9491 89
all 9492
imp 9493 89
imp 9494 89
all 9495
imp 9496 89
+ 5807 9456
+ 9498 1037
+ 5813 9460
+ 9500 1040
= 9499 9501
imp 9502 89
all 9503
imp 9504 89
imp 9505 89
all 9506
imp 9507 89
imp 9508 89
imp 9497 9509
imp 9510 89
imp 5786 9511
imp 9486 9512
all 9513
all 9514
all 9515
all 9516
imp 4072 5841
imp 9518 89
+ 5859 9442
+ 9520 1037
+ 5864 9445
+ 9522 1040
= 9521 9523
imp 9524 89
all 9525
imp 9526 89
imp 9527 89
all 9528
imp 9529 89
+ 5877 9456
+ 9531 1037
+ 5884 9460
+ 9533 1040
= 9532 9534
imp 9535 89
all 9536
imp 9537 89
imp 9538 89
all 9539
imp 9540 89
imp 9541 89
imp 9530 9542
imp 9543 89
imp 5856 9544
imp 9519 9545
all 9546
all 9547
all 9548
all 9549
all 9550
imp 4096 5912
imp 9552 89
+ 5927 9442
+ 9554 1037
+ 5933 9445
+ 9556 1040
= 9555 9557
imp 9558 89
all 9559
imp 9560 89
imp 9561 89
all 9562
imp 9563 89
+ 5948 9456
+ 9565 1037
+ 5956 9460
+ 9567 1040
= 9566 9568
imp 9569 89
all 9570
imp 9571 89
imp 9572 89
all 9573
imp 9574 89
imp 9575 89
imp 9564 9576
imp 9577 89
imp 5923 9578
imp 9553 9579
all 9580
all 9581
all 9582
all 9583
all 9584
all 9585
imp 4158 5986
imp 9587 89
+ 5991 9442
+ 9589 1037
+ 5997 9445
+ 9591 1040
= 9590 9592
imp 9593 89
all 9594
imp 9595 89
imp 9596 89
all 9597
imp 9598 89
+ 6012 9456
+ 9600 1037
+ 6020 9460
+ 9602 1040
= 9601 9603
imp 9604 89
all 9605
imp 9606 89
imp 9607 89
all 9608
imp 9609 89
imp 9610 89
imp 9599 9611
imp 9612 89
imp 1697 9613
imp 9588 9614
all 9615
all 9616
all 9617
all 9618
all 9619
all 9620
all 9621
imp 4223 6060
imp 9623 89
+ 9441 6066
+ 6065 9625
+ 9626 1037
+ 9441 6073
+ 6072 9628
+ 9629 1040
= 9627 9630
imp 9631 89
all 9632
imp 9633 89
imp 9634 89
all 9635
imp 9636 89
+ 1551 6089
+ 9638 6066
+ 6088 9639
+ 9640 1037
+ 1551 6099
+ 9642 6073
+ 6098 9643
+ 9644 1040
= 9641 9645
imp 9646 89
all 9647
imp 9648 89
imp 9649 89
all 9650
imp 9651 89
imp 9652 89
imp 9637 9653
imp 9654 89
imp 1697 9655
imp 9624 9656
all 9657
all 9658
all 9659
all 9660
all 9661
all 9662
all 9663
all 9664
imp 4298 6144
imp 9666 89
+ 9441 640
+ 6149 9668
+ 9669 1037
+ 9441 625
+ 6155 9671
+ 9672 1040
= 9670 9673
imp 9674 89
all 9675
imp 9676 89
imp 9677 89
all 9678
imp 9679 89
+ 1551 666
+ 9681 640
+ 6169 9682
+ 9683 1037
+ 1551 649
+ 9685 625
+ 6177 9686
+ 9687 1040
= 9684 9688
imp 9689 89
all 9690
imp 9691 89
imp 9692 89
all 9693
imp 9694 89
imp 9695 89
imp 9680 9696
imp 9697 89
imp 1697 9698
imp 9667 9699
all 9700
all 9701
all 9702
all 9703
all 9704
all 9705
all 9706
all 9707
all 9708
spec 6286 0 6620
spec 9709 0 9710
spec 9665 51 9711
spec 9622 1772 9712
spec 9586 1441 9713
spec 9551 1439 9714
spec 9517 1444 9715
spec 9477 227 9716
spec 9431 0 9717
spec 9386 0 9718
spec 9350 0 9719
spec 6643 0 6679
mp 2683 9721 2510
mp 9305 2510 9722
mp 5444 9723 6724
intro 9724
intro 9725
mp 2689 2510 6730
intro 9727
dne 9728
mp 2578 9726 9729
intro 9730
mp 2683 2510 2510
intro 9732
intro 9733
mp 2689 2510 9734
intro 9735
dne 9736
mp 2683 9731 9737
intro 9738
mp 2690 9739 2510
mp 9307 9720 9740
mp 5424 9741 6904
mp 9216 9298 9742
mp 9085 9191 9743
mp 8973 2510 2510
intro 9745
intro 9746
mp 9060 9744 9747
intro 9748
dne 9749
mp 8973 9042 9750
+ 8949 6915
= 9752 8955
imp 9753 89
all 9754
imp 9755 89
spec 8960 222 2510
+ 8954 6922
= 9752 9758
spec 9754 0 2510
= 9752 1
= 1 9758
= 9758 1
= 9758 7005
= 8954 1
= 8954 804
= 8953 1
= 8953 2
= 8952 1
= 8952 7120
= 8951 1
= 8951 7392
= 8945 1
= 8945 7131
refl 8945
law 9775
subst 9774 2925 0 7111 9776
subst 9773 7395 7098 7399 9777
subst 9773 7098 0 7100 9778
refl 8951
law 9780
subst 9772 8945 0 9779 9781
subst 9771 7123 7088 7391 9782
subst 9771 7088 6933 7089 9783
refl 8952
law 9785
subst 9770 8951 6933 9784 9786
subst 9769 7095 7092 7119 9787
subst 9769 7092 6933 7094 9788
refl 8953
law 9790
subst 9768 8952 6933 9789 9791
subst 9767 7088 6933 7089 9792
refl 8954
law 9794
subst 9766 8953 6933 9793 9795
subst 9765 7008 6934 7085 9796
refl 9758
law 9798
subst 9764 8954 6934 9797 9799
subst 9763 6940 6937 7004 9800
subst 9763 6937 6934 6939 9801
subst 9762 9758 6934 9802 9799
= 9752 7520
= 8949 1
= 8949 719
= 8948 1
= 8948 2
= 8947 1
= 8947 7532
= 8946 1
= 8946 7555
refl 8946
law 9813
subst 9812 8945 0 9779 9814
subst 9811 7535 7098 7554 9815
subst 9811 7098 0 7100 9816
refl 8947
law 9818
subst 9810 8946 0 9817 9819
subst 9809 7527 7098 7531 9820
subst 9809 7098 0 7100 9821
refl 8948
law 9823
subst 9808 8947 0 9822 9824
subst 9807 7098 0 7100 9825
refl 8949
law 9827
subst 9806 8948 0 9826 9828
subst 9805 7098 0 7100 9829
refl 9752
law 9831
subst 9804 8949 0 9830 9832
subst 9761 7432 7430 7519 9833
subst 9761 7430 6934 7431 9834
subst 9761 6934 9758 9803 9835
mp 9759 9760 9836
intro 9837
mp 9756 9757 9838
intro 9839
mp 8962 9751 9840
mp 2853 2924 9841
mp 2781 2845 9842
mp 2773 9843 7726
mp 2738 2764 9844
mp 2729 9845 7742
mp 2724 9846 7754
subst 2720 51 0 9847 7757
mp 2702 2719 9848
intro 9849
dne 9850
mp 2605 2510 9851
intro 9852
mp 2691 8944 9853
intro 9854
dne 9855
intro 9856
mp 2687 2510 2510
mp 2698 9857 9858
mp 2605 2510 9859
intro 9860
+ 8953 0
+ 9862 1037
+ 8948 221
+ 9864 1040
= 9863 9865
imp 9866 89
all 9867
imp 9868 89
imp 9869 89
all 9870
imp 9871 89
+ 8976 1037
+ 465 8953
+ 9874 1040
= 9873 9875
imp 9876 89
all 9877
imp 9878 89
imp 9879 89
all 9880
imp 9881 89
+ 8998 1037
+ 8963 1040
= 9883 9884
imp 9885 89
all 9886
imp 9887 89
imp 9888 89
all 9889
imp 9890 89
+ 8953 17
+ 9892 1037
= 9893 9865
imp 9894 89
all 9895
imp 9896 89
imp 9897 89
all 9898
imp 9899 89
imp 9900 7893
imp 9891 9901
+ 9019 1037
+ 8974 1040
= 9903 9904
imp 9905 89
all 9906
imp 9907 89
imp 9908 89
all 9909
imp 9910 89
+ 8948 117
+ 9912 1040
= 9893 9913
imp 9914 89
all 9915
imp 9916 89
imp 9917 89
all 9918
imp 9919 89
imp 9920 3019
imp 9911 9921
all 9922
+ 8996 1040
= 3024 9924
imp 9925 89
all 9926
imp 9927 89
imp 9928 89
all 9929
imp 9930 89
= 9893 1041
imp 9932 89
all 9933
imp 9934 89
imp 9935 89
all 9936
imp 9937 89
imp 9938 3051
imp 9931 9939
all 9940
all 9941
spec 3090 8953 3133
spec 9942 8948 9943
spec 9923 221 9944
spec 9902 0 9945
+ 0 9048
+ 444 9947
+ 9948 1037
+ 227 9044
+ 440 9950
+ 9951 1040
= 9949 9952
imp 9953 89
all 9954
imp 9955 89
imp 9956 89
all 9957
imp 9958 89
imp 9882 89
imp 9959 9960
+ 3162 9947
+ 9962 1037
+ 3172 9950
+ 9964 1040
= 9963 9965
imp 9966 89
all 9967
imp 9968 89
imp 9969 89
all 9970
imp 9971 89
+ 3187 8948
+ 9973 1037
+ 3195 8953
+ 9975 1040
= 9974 9976
imp 9977 89
all 9978
imp 9979 89
imp 9980 89
all 9981
imp 9982 89
imp 9983 89
imp 9972 9984
imp 9985 89
+ 3276 9947
+ 9987 1037
+ 3283 9950
+ 9989 1040
= 9988 9990
imp 9991 89
all 9992
imp 9993 89
imp 9994 89
all 9995
imp 9996 89
+ 3307 8953
+ 9998 1040
= 3301 9999
imp 10000 89
all 10001
imp 10002 89
imp 10003 89
all 10004
imp 10005 89
imp 10006 89
imp 9997 10007
imp 10008 89
+ 427 9947
+ 10010 1037
+ 444 9950
+ 10012 1040
= 10011 10013
imp 10014 89
all 10015
imp 10016 89
imp 10017 89
all 10018
imp 10019 89
= 2981 9884
imp 10021 89
all 10022
imp 10023 89
imp 10024 89
all 10025
imp 10026 89
imp 10027 89
imp 10020 10028
imp 10029 89
imp 10009 10030
imp 3272 10031
+ 3355 9947
+ 10033 1037
+ 3362 9950
+ 10035 1040
= 10034 10036
imp 10037 89
all 10038
imp 10039 89
imp 10040 89
all 10041
imp 10042 89
imp 10043 3397
imp 10044 89
+ 435 9947
+ 10046 1037
+ 427 9950
+ 10048 1040
= 10047 10049
imp 10050 89
all 10051
imp 10052 89
imp 10053 89
all 10054
imp 10055 89
imp 10056 3411
imp 10057 89
imp 10045 10058
imp 3351 10059
all 10060
+ 3436 9950
+ 10062 1040
= 3432 10063
imp 10064 89
all 10065
imp 10066 89
imp 10067 89
all 10068
imp 10069 89
imp 10070 3469
imp 10071 89
+ 435 9950
+ 10073 1040
= 3092 10074
imp 10075 89
all 10076
imp 10077 89
imp 10078 89
all 10079
imp 10080 89
imp 10081 3481
imp 10082 89
imp 10072 10083
imp 3425 10084
all 10085
all 10086
spec 3560 9950 4024
spec 10087 9947 10088
spec 10061 8953 10089
spec 10032 8948 10090
mp 3244 10091 2510
+ 3161 9048
+ 10093 1037
+ 3171 9044
+ 10095 1040
= 10094 10096
imp 10097 89
all 10098
imp 10099 89
imp 10100 89
all 10101
imp 10102 89
+ 3186 8947
+ 10104 1037
+ 3194 8952
+ 10106 1040
= 10105 10107
imp 10108 89
all 10109
imp 10110 89
imp 10111 89
all 10112
imp 10113 89
imp 10114 89
imp 10103 10115
imp 10116 89
+ 3275 9048
+ 10118 1037
+ 3282 9044
+ 10120 1040
= 10119 10121
imp 10122 89
all 10123
imp 10124 89
imp 10125 89
all 10126
imp 10127 89
+ 3306 8952
+ 10129 1040
= 4112 10130
imp 10131 89
all 10132
imp 10133 89
imp 10134 89
all 10135
imp 10136 89
imp 10137 89
imp 10128 10138
imp 10139 89
= 4127 9999
imp 10141 89
all 10142
imp 10143 89
imp 10144 89
all 10145
imp 10146 89
imp 10147 89
imp 9997 10148
imp 10149 89
imp 10140 10150
imp 4099 10151
+ 3354 9048
+ 10153 1037
+ 3361 9044
+ 10155 1040
= 10154 10156
imp 10157 89
all 10158
imp 10159 89
imp 10160 89
all 10161
imp 10162 89
imp 10163 4184
imp 10164 89
imp 10043 4199
imp 10166 89
imp 10165 10167
imp 4161 10168
all 10169
+ 3435 9044
+ 10171 1040
= 4228 10172
imp 10173 89
all 10174
imp 10175 89
imp 10176 89
all 10177
imp 10178 89
imp 10179 4249
imp 10180 89
= 4254 10063
imp 10182 89
all 10183
imp 10184 89
imp 10185 89
all 10186
imp 10187 89
imp 10188 4273
imp 10189 89
imp 10181 10190
imp 4226 10191
all 10192
all 10193
spec 4357 9044 5114
spec 10194 9048 10195
spec 10170 8952 10196
spec 10152 8947 10197
mp 4075 10198 5402
imp 9305 8211
imp 10200 89
imp 9314 8232
imp 10202 89
+ 3275 9320
+ 10204 1037
+ 3282 9317
+ 10206 1040
= 10205 10207
imp 10208 89
all 10209
imp 10210 89
imp 10211 89
all 10212
imp 10213 89
+ 3298 9336
+ 10215 1037
+ 3306 9332
+ 10217 1040
= 10216 10218
imp 10219 89
all 10220
imp 10221 89
imp 10222 89
all 10223
imp 10224 89
imp 10225 89
imp 10214 10226
imp 10227 89
imp 5494 10228
imp 10203 10229
imp 5421 8270
imp 10231 89
+ 3354 9356
+ 10233 1037
+ 3361 9353
+ 10235 1040
= 10234 10236
imp 10237 89
all 10238
imp 10239 89
imp 10240 89
all 10241
imp 10242 89
+ 3377 9371
+ 10244 1037
+ 3386 9367
+ 10246 1040
= 10245 10247
imp 10248 89
all 10249
imp 10250 89
imp 10251 89
all 10252
imp 10253 89
imp 10254 89
imp 10243 10255
imp 10256 89
imp 5564 10257
imp 10232 10258
all 10259
imp 9393 8310
imp 10261 89
+ 3429 9400
+ 10263 1037
+ 3435 9397
+ 10265 1040
= 10264 10266
imp 10267 89
all 10268
imp 10269 89
imp 10270 89
all 10271
imp 10272 89
+ 3450 9415
+ 10274 1037
+ 3458 9411
+ 10276 1040
= 10275 10277
imp 10278 89
all 10279
imp 10280 89
imp 10281 89
all 10282
imp 10283 89
imp 10284 89
imp 10273 10285
imp 10286 89
imp 5634 10287
imp 10262 10288
all 10289
all 10290
imp 9438 8350
imp 10292 89
+ 3500 9445
+ 10294 1037
+ 3507 9442
+ 10296 1040
= 10295 10297
imp 10298 89
all 10299
imp 10300 89
imp 10301 89
all 10302
imp 10303 89
+ 3521 9460
+ 10305 1037
+ 3528 9456
+ 10307 1040
= 10306 10308
imp 10309 89
all 10310
imp 10311 89
imp 10312 89
all 10313
imp 10314 89
imp 10315 89
imp 10304 10316
imp 10317 89
imp 5712 10318
imp 10293 10319
all 10320
all 10321
all 10322
imp 9484 8391
imp 10324 89
+ 5789 9445
+ 10326 1037
+ 5794 9442
+ 10328 1040
= 10327 10329
imp 10330 89
all 10331
imp 10332 89
imp 10333 89
all 10334
imp 10335 89
+ 5807 9460
+ 10337 1037
+ 5813 9456
+ 10339 1040
= 10338 10340
imp 10341 89
all 10342
imp 10343 89
imp 10344 89
all 10345
imp 10346 89
imp 10347 89
imp 10336 10348
imp 10349 89
imp 5786 10350
imp 10325 10351
all 10352
all 10353
all 10354
all 10355
imp 4072 8433
imp 10357 89
+ 5859 9445
+ 10359 1037
+ 5864 9442
+ 10361 1040
= 10360 10362
imp 10363 89
all 10364
imp 10365 89
imp 10366 89
all 10367
imp 10368 89
+ 5877 9460
+ 10370 1037
+ 5884 9456
+ 10372 1040
= 10371 10373
imp 10374 89
all 10375
imp 10376 89
imp 10377 89
all 10378
imp 10379 89
imp 10380 89
imp 10369 10381
imp 10382 89
imp 5856 10383
imp 10358 10384
all 10385
all 10386
all 10387
all 10388
all 10389
imp 4096 8476
imp 10391 89
+ 5927 9445
+ 10393 1037
+ 5933 9442
+ 10395 1040
= 10394 10396
imp 10397 89
all 10398
imp 10399 89
imp 10400 89
all 10401
imp 10402 89
+ 5948 9460
+ 10404 1037
+ 5956 9456
+ 10406 1040
= 10405 10407
imp 10408 89
all 10409
imp 10410 89
imp 10411 89
all 10412
imp 10413 89
imp 10414 89
imp 10403 10415
imp 10416 89
imp 5923 10417
imp 10392 10418
all 10419
all 10420
all 10421
all 10422
all 10423
all 10424
imp 4158 8520
imp 10426 89
+ 5991 9445
+ 10428 1037
+ 5997 9442
+ 10430 1040
= 10429 10431
imp 10432 89
all 10433
imp 10434 89
imp 10435 89
all 10436
imp 10437 89
+ 6012 9460
+ 10439 1037
+ 6020 9456
+ 10441 1040
= 10440 10442
imp 10443 89
all 10444
imp 10445 89
imp 10446 89
all 10447
imp 10448 89
imp 10449 89
imp 10438 10450
imp 10451 89
imp 1697 10452
imp 10427 10453
all 10454
all 10455
all 10456
all 10457
all 10458
all 10459
all 10460
imp 4223 8572
imp 10462 89
+ 9441 8575
+ 6065 10464
+ 10465 1037
+ 9441 8579
+ 6072 10467
+ 10468 1040
= 10466 10469
imp 10470 89
all 10471
imp 10472 89
imp 10473 89
all 10474
imp 10475 89
+ 1551 8590
+ 10477 8575
+ 6088 10478
+ 10479 1037
+ 1551 8595
+ 10481 8579
+ 6098 10482
+ 10483 1040
= 10480 10484
imp 10485 89
all 10486
imp 10487 89
imp 10488 89
all 10489
imp 10490 89
imp 10491 89
imp 10476 10492
imp 10493 89
imp 1697 10494
imp 10463 10495
all 10496
all 10497
all 10498
all 10499
all 10500
all 10501
all 10502
all 10503
spec 9709 51 9710
spec 10504 0 10505
spec 10461 1772 10506
spec 10425 1441 10507
spec 10390 1439 10508
spec 10356 1444 10509
spec 10323 227 10510
spec 10291 0 10511
spec 10260 0 10512
spec 10230 0 10513
mp 8210 9723 8765
intro 10515
intro 10516
mp 2685 2510 8771
intro 10518
dne 10519
mp 2572 10517 10520
intro 10521
mp 2685 2510 9734
intro 10523
dne 10524
mp 2683 10522 10525
intro 10526
mp 2686 10527 2510
mp 10201 10514 10528
mp 5424 10529 6904
mp 10117 10199 10530
mp 9986 10092 10531
mp 9882 2510 2510
intro 10533
intro 10534
mp 9961 10532 10535
intro 10536
dne 10537
mp 9882 9946 10538
+ 9862 6922
= 10540 9865
imp 10541 89
all 10542
imp 10543 89
spec 9870 0 2510
+ 9864 8803
= 10540 10546
spec 10542 221 2510
= 10540 1
= 1 10546
= 10546 1
= 10546 8867
= 9864 1
= 9864 8877
refl 9864
law 10555
subst 10554 8948 0 9826 10556
subst 10553 8872 8870 8876 10557
subst 10553 8870 6927 8871 10558
refl 10546
law 10560
subst 10552 9864 6927 10559 10561
subst 10551 8810 7439 8866 10562
subst 10551 7439 6933 7442 10563
subst 10550 10546 6933 10564 10561
= 10540 7005
= 9862 1
= 9862 719
refl 9862
law 10569
subst 10568 8953 6933 9793 10570
subst 10567 7092 6933 7094 10571
refl 10540
law 10573
subst 10566 9862 6933 10572 10574
subst 10549 8890 7092 8894 10575
subst 10549 7092 6933 7094 10576
subst 10549 6933 10546 10565 10577
mp 10547 10548 10578
intro 10579
mp 10544 10545 10580
intro 10581
mp 9872 10539 10582
mp 7836 7847 10583
mp 7816 7829 10584
mp 2773 10585 7726
mp 7794 7807 10586
mp 7786 10587 8928
mp 2724 10588 7754
subst 7775 221 0 10589 7777
mp 7767 7781 10590
intro 10591
dne 10592
mp 2605 2510 10593
intro 10594
mp 2687 9861 10595
intro 10596
dne 10597
intro 10598
mp 2682 2510 2510
mp 2699 10599 10600
mp 2605 2510 10601
intro 10602
intro 2510
mp 2605 2510 10604
intro 10605
mp 2682 10603 10606
intro 10607
dne 10608
intro 10609
mp 2600 2510 2510
mp 2700 10610 10611
mp 2605 2510 10612
intro 10613
mp 2599 2510 2510
intro 10615
dne 10616
intro 10617
mp 2605 2510 10618
intro 10619
mp 2600 10614 10620
intro 10621
dne 10622
intro 10623
* 1772 117
* 1441 17
+ 10625 10626
* 1444 5
* 1439 1
+ 10628 10629
+ 10627 10630
+ 10631 0
* 1441 117
* 1772 17
+ 10633 10634
* 1439 5
* 1444 1
+ 10636 10637
+ 10635 10638
+ 10639 51
= 10632 10640
* 1772 5
+ 10642 1446
* 1439 117
* 1444 17
+ 10644 10645
+ 10643 10646
+ 10647 10630
+ 10648 0
* 1772 1
+ 1442 10650
* 1444 117
* 1439 17
+ 10652 10653
+ 10651 10654
+ 10655 10638
+ 10656 0
= 10649 10657
imp 10658 89
imp 10641 10659
imp 10660 89
imp 10661 89
all 10662
imp 10663 89
imp 10664 89
all 10665
imp 10666 89
imp 10667 89
all 10668
imp 10669 89
imp 10670 89
all 10671
imp 10672 89
* 1750 117
+ 10674 10634
+ 728 1446
+ 10675 10676
+ 10677 0
* 1750 17
+ 10625 10679
+ 1442 737
+ 10680 10681
+ 10682 51
= 10678 10683
* 1750 5
+ 10685 10650
+ 10633 151
+ 10686 10687
+ 10688 10676
+ 10689 0
* 1750 1
+ 10642 10691
+ 753 10626
+ 10692 10693
+ 10694 10681
+ 10695 0
= 10690 10696
imp 10697 89
imp 10684 10698
imp 10699 89
imp 10700 89
all 10701
imp 10702 89
imp 10703 89
all 10704
imp 10705 89
imp 10706 89
all 10707
imp 10708 89
imp 10709 89
all 10710
imp 10711 89
= 5427 2601
= 2582 719
imp 10714 89
imp 10713 10715
imp 10716 89
imp 10717 89
= 5459 2594
imp 10719 10715
imp 10720 89
imp 10721 89
= 5427 2594
= 2582 804
imp 10724 89
imp 10723 10725
imp 10726 89
imp 10727 89
= 2589 719
imp 10729 89
imp 10723 10730
imp 10731 89
imp 10732 89
imp 10713 10725
imp 10734 89
imp 10735 89
imp 10719 10730
imp 10737 89
imp 10736 10738
imp 10733 10739
imp 10728 10740
imp 10722 10741
imp 10718 10742
imp 10712 10743
* 1752 117
+ 10745 10679
+ 10746 730
+ 10747 0
* 1752 17
+ 10674 10749
+ 10750 738
+ 10751 51
= 10748 10752
* 1752 5
+ 10754 10691
+ 10755 746
+ 10756 730
+ 10757 0
* 1752 1
+ 10685 10759
+ 10760 755
+ 10761 738
+ 10762 0
= 10758 10763
imp 10764 89
imp 10753 10765
imp 10766 89
imp 10767 89
all 10768
imp 10769 89
imp 10770 89
all 10771
imp 10772 89
imp 10773 89
all 10774
imp 10775 89
imp 10776 89
all 10777
imp 10778 89
= 5450 5459
imp 10780 721
imp 10781 89
imp 10782 89
= 5425 5427
imp 10784 721
imp 10785 89
imp 10786 89
= 5450 5427
imp 10788 806
imp 10789 89
imp 10790 89
imp 10788 812
imp 10792 89
imp 10793 89
imp 10780 806
imp 10795 89
imp 10796 89
imp 10784 812
imp 10798 89
imp 10797 10799
imp 10794 10800
imp 10791 10801
imp 10787 10802
imp 10783 10803
imp 10779 10804
all 10805
* 1745 117
+ 10807 726
+ 10808 730
+ 10809 0
* 1745 17
+ 733 10811
+ 10812 738
+ 10813 51
= 10810 10814
* 1745 5
+ 10816 743
+ 10817 746
+ 10818 730
+ 10819 0
* 1745 1
+ 750 10821
+ 10822 755
+ 10823 738
+ 10824 0
= 10820 10825
imp 10826 89
imp 10815 10827
imp 10828 89
imp 10829 89
all 10830
imp 10831 89
imp 10832 89
all 10833
imp 10834 89
imp 10835 89
all 10836
imp 10837 89
imp 10838 89
all 10839
imp 10840 89
= 2657 332
imp 10842 721
imp 10843 89
imp 10844 89
= 5448 322
imp 10846 721
imp 10847 89
imp 10848 89
= 2657 322
imp 10850 806
imp 10851 89
imp 10852 89
imp 10850 812
imp 10854 89
imp 10855 89
imp 10842 806
imp 10857 89
imp 10858 89
imp 10846 812
imp 10860 89
imp 10859 10861
imp 10856 10862
imp 10853 10863
imp 10849 10864
imp 10845 10865
imp 10841 10866
all 10867
all 10868
mp 839 2510 2510
spec 829 435 10870
spec 10869 427 10871
spec 10806 444 10872
spec 10744 440 10873
mp 10673 10874 2510
mp 2701 10624 10875
intro 10876
mp 2669 2510 2510
mp 2680 10877 10878
mp 2605 2510 10879
intro 10880
* 0 51
+ 10882 2926
+ 2927 10883
+ 10884 2931
+ 0 10885
+ 10886 0
+ 10887 1037
+ 7136 2925
+ 2931 10889
+ 10890 2927
+ 0 10891
+ 10892 221
+ 10893 1040
= 10888 10894
imp 10895 89
all 10896
imp 10897 89
imp 10898 89
all 10899
imp 10900 89
+ 463 10892
+ 10902 1037
+ 465 10886
+ 10904 1040
= 10903 10905
imp 10906 89
all 10907
imp 10908 89
imp 10909 89
all 10910
imp 10911 89
+ 440 10892
+ 10913 1037
+ 463 10886
+ 10915 1040
= 10914 10916
imp 10917 89
all 10918
imp 10919 89
imp 10920 89
all 10921
imp 10922 89
+ 10886 17
+ 10924 1037
= 10925 10894
imp 10926 89
all 10927
imp 10928 89
imp 10929 89
all 10930
imp 10931 89
imp 10932 7893
imp 10923 10933
+ 444 10892
+ 10935 1037
+ 440 10886
+ 10937 1040
= 10936 10938
imp 10939 89
all 10940
imp 10941 89
imp 10942 89
all 10943
imp 10944 89
+ 10892 117
+ 10946 1040
= 10925 10947
imp 10948 89
all 10949
imp 10950 89
imp 10951 89
all 10952
imp 10953 89
imp 10954 3019
imp 10945 10955
all 10956
+ 444 10886
+ 10958 1040
= 3024 10959
imp 10960 89
all 10961
imp 10962 89
imp 10963 89
all 10964
imp 10965 89
= 10925 1041
imp 10967 89
all 10968
imp 10969 89
imp 10970 89
all 10971
imp 10972 89
imp 10973 3051
imp 10966 10974
all 10975
all 10976
spec 3090 10886 3133
spec 10977 10892 10978
spec 10957 221 10979
spec 10934 0 10980
+ 10889 2927
+ 0 10982
+ 444 10983
+ 10984 1037
+ 10883 2931
+ 227 10986
+ 440 10987
+ 10988 1040
= 10985 10989
imp 10990 89
all 10991
imp 10992 89
imp 10993 89
all 10994
imp 10995 89
imp 10912 89
imp 10996 10997
+ 3162 10983
+ 10999 1037
+ 3172 10987
+ 11001 1040
= 11000 11002
imp 11003 89
all 11004
imp 11005 89
imp 11006 89
all 11007
imp 11008 89
+ 3187 10892
+ 11010 1037
+ 3195 10886
+ 11012 1040
= 11011 11013
imp 11014 89
all 11015
imp 11016 89
imp 11017 89
all 11018
imp 11019 89
imp 11020 89
imp 11009 11021
imp 11022 89
+ 3276 10983
+ 11024 1037
+ 3283 10987
+ 11026 1040
= 11025 11027
imp 11028 89
all 11029
imp 11030 89
imp 11031 89
all 11032
imp 11033 89
+ 3307 10886
+ 11035 1040
= 3301 11036
imp 11037 89
all 11038
imp 11039 89
imp 11040 89
all 11041
imp 11042 89
imp 11043 89
imp 11034 11044
imp 11045 89
+ 427 10983
+ 11047 1037
+ 444 10987
+ 11049 1040
= 11048 11050
imp 11051 89
all 11052
imp 11053 89
imp 11054 89
all 11055
imp 11056 89
= 2981 10916
imp 11058 89
all 11059
imp 11060 89
imp 11061 89
all 11062
imp 11063 89
imp 11064 89
imp 11057 11065
imp 11066 89
imp 11046 11067
imp 3272 11068
+ 3355 10983
+ 11070 1037
+ 3362 10987
+ 11072 1040
= 11071 11073
imp 11074 89
all 11075
imp 11076 89
imp 11077 89
all 11078
imp 11079 89
imp 11080 3397
imp 11081 89
+ 435 10983
+ 11083 1037
+ 427 10987
+ 11085 1040
= 11084 11086
imp 11087 89
all 11088
imp 11089 89
imp 11090 89
all 11091
imp 11092 89
imp 11093 3411
imp 11094 89
imp 11082 11095
imp 3351 11096
all 11097
+ 3436 10987
+ 11099 1040
= 3432 11100
imp 11101 89
all 11102
imp 11103 89
imp 11104 89
all 11105
imp 11106 89
imp 11107 3469
imp 11108 89
+ 435 10987
+ 11110 1040
= 3092 11111
imp 11112 89
all 11113
imp 11114 89
imp 11115 89
all 11116
imp 11117 89
imp 11118 3481
imp 11119 89
imp 11109 11120
imp 3425 11121
all 11122
all 11123
spec 3560 10987 4024
spec 11124 10983 11125
spec 11098 10886 11126
spec 11069 10892 11127
mp 3244 11128 2510
+ 3161 10982
+ 11130 1037
+ 3171 10986
+ 11132 1040
= 11131 11133
imp 11134 89
all 11135
imp 11136 89
imp 11137 89
all 11138
imp 11139 89
+ 3186 10891
+ 11141 1037
+ 3194 10885
+ 11143 1040
= 11142 11144
imp 11145 89
all 11146
imp 11147 89
imp 11148 89
all 11149
imp 11150 89
imp 11151 89
imp 11140 11152
imp 11153 89
+ 3275 10982
+ 11155 1037
+ 3282 10986
+ 11157 1040
= 11156 11158
imp 11159 89
all 11160
imp 11161 89
imp 11162 89
all 11163
imp 11164 89
+ 3306 10885
+ 11166 1040
= 4112 11167
imp 11168 89
all 11169
imp 11170 89
imp 11171 89
all 11172
imp 11173 89
imp 11174 89
imp 11165 11175
imp 11176 89
= 4127 11036
imp 11178 89
all 11179
imp 11180 89
imp 11181 89
all 11182
imp 11183 89
imp 11184 89
imp 11034 11185
imp 11186 89
imp 11177 11187
imp 4099 11188
+ 3354 10982
+ 11190 1037
+ 3361 10986
+ 11192 1040
= 11191 11193
imp 11194 89
all 11195
imp 11196 89
imp 11197 89
all 11198
imp 11199 89
imp 11200 4184
imp 11201 89
imp 11080 4199
imp 11203 89
imp 11202 11204
imp 4161 11205
all 11206
+ 3435 10986
+ 11208 1040
= 4228 11209
imp 11210 89
all 11211
imp 11212 89
imp 11213 89
all 11214
imp 11215 89
imp 11216 4249
imp 11217 89
= 4254 11100
imp 11219 89
all 11220
imp 11221 89
imp 11222 89
all 11223
imp 11224 89
imp 11225 4273
imp 11226 89
imp 11218 11227
imp 4226 11228
all 11229
all 11230
spec 4357 10986 5114
spec 11231 10982 11232
spec 11207 10885 11233
spec 11189 10891 11234
mp 4075 11235 5402
imp 8349 5422
imp 11237 89
imp 8390 5492
imp 11239 89
+ 10889 5495
+ 3275 11241
+ 11242 1037
+ 10883 5499
+ 3282 11244
+ 11245 1040
= 11243 11246
imp 11247 89
all 11248
imp 11249 89
imp 11250 89
all 11251
imp 11252 89
+ 5499 10889
+ 11254 5495
+ 3298 11255
+ 11256 1037
+ 5495 10883
+ 11258 5499
+ 3306 11259
+ 11260 1040
= 11257 11261
imp 11262 89
all 11263
imp 11264 89
imp 11265 89
all 11266
imp 11267 89
imp 11268 89
imp 11253 11269
imp 11270 89
imp 11240 11271
imp 5471 11272
imp 8432 5562
imp 11274 89
+ 10889 423
+ 3354 11276
+ 11277 1037
+ 10883 431
+ 3361 11279
+ 11280 1040
= 11278 11281
imp 11282 89
all 11283
imp 11284 89
imp 11285 89
all 11286
imp 11287 89
+ 431 10889
+ 11289 423
+ 3377 11290
+ 11291 1037
+ 423 10883
+ 11293 431
+ 3386 11294
+ 11295 1040
= 11292 11296
imp 11297 89
all 11298
imp 11299 89
imp 11300 89
all 11301
imp 11302 89
imp 11303 89
imp 11288 11304
imp 11305 89
imp 11275 11306
imp 5541 11307
all 11308
= 5611 8468
imp 11310 89
all 11311
imp 11312 89
imp 11313 89
all 11314
imp 11315 89
imp 11316 5632
imp 11317 89
+ 7136 5635
+ 11319 423
+ 3429 11320
+ 11321 1037
+ 10882 5640
+ 11323 431
+ 3435 11324
+ 11325 1040
= 11322 11326
imp 11327 89
all 11328
imp 11329 89
imp 11330 89
all 11331
imp 11332 89
+ 431 11319
+ 11334 423
+ 3450 11335
+ 11336 1037
+ 423 11323
+ 11338 431
+ 3458 11339
+ 11340 1040
= 11337 11341
imp 11342 89
all 11343
imp 11344 89
imp 11345 89
all 11346
imp 11347 89
imp 11348 89
imp 11333 11349
imp 11350 89
imp 11318 11351
imp 5609 11352
all 11353
all 11354
spec 5752 51 6627
spec 11355 0 11356
spec 11309 0 11357
spec 11273 0 11358
mp 5447 11359 6744
+ 5674 231
= 6746 11361
imp 11362 89
all 11363
imp 11364 89
imp 11365 89
all 11366
imp 11367 89
imp 11368 6764
imp 11369 89
imp 11370 11240
+ 5753 231
= 2618 11372
imp 11373 89
all 11374
imp 11375 89
imp 11376 89
all 11377
imp 11378 89
imp 11379 6785
imp 11380 89
imp 11381 11275
all 11382
+ 5832 231
= 6790 11384
imp 11385 89
all 11386
imp 11387 89
imp 11388 89
all 11389
imp 11390 89
imp 11391 6808
imp 11392 89
imp 11393 11318
all 11394
all 11395
spec 6838 51 6899
spec 11396 0 11397
spec 11383 0 11398
spec 11371 0 11399
mp 2668 11400 2510
mp 11238 11360 11401
mp 11154 11236 11402
mp 11023 11129 11403
mp 10912 2510 2510
intro 11405
intro 11406
mp 10998 11404 11407
intro 11408
dne 11409
mp 10912 10981 11410
* 222 51
+ 10887 11412
= 11413 10894
imp 11414 89
all 11415
imp 11416 89
spec 10899 51 2510
+ 10893 6922
= 11413 11419
spec 11415 0 2510
= 11413 1
= 1 11419
= 11419 1
+ 6928 6922
= 11425 7035
refl 11425
law 11427
subst 11426 6922 0 7001 11428
= 11419 7005
= 10893 1
= 10893 8877
= 10892 1
+ 0 51
spec 3 51 2510
= 10892 2
= 10891 1
+ 51 2927
= 11438 841
refl 11438
law 11440
subst 11439 2927 0 7116 11441
= 10891 7120
= 10890 1
+ 0 10889
= 11445 2
= 10889 1
+ 51 2925
= 11448 841
refl 11448
law 11450
subst 11449 2925 0 7111 11451
= 10889 7131
refl 10889
law 11454
subst 11453 7136 51 7177 11455
subst 11447 11448 2712 11452 11456
subst 11447 2712 51 2716 11457
refl 11445
law 11459
subst 11446 10889 51 11458 11460
+ 1 10889
= 10890 11462
refl 10890
law 11464
subst 11463 2931 0 7405 11465
subst 11444 11445 11434 11461 11466
subst 11444 11434 51 11435 11467
refl 10891
law 11469
subst 11443 10890 51 11468 11470
subst 11437 11438 2712 11442 11471
subst 11437 2712 51 2716 11472
refl 10892
law 11474
subst 11436 10891 51 11473 11475
subst 11433 11434 51 11435 11476
refl 10893
law 11478
subst 11432 10892 51 11477 11479
subst 11431 7744 6928 7751 11480
refl 11419
law 11482
subst 11430 10893 6928 11481 11483
subst 11424 11425 7340 11429 11484
subst 11424 7340 6928 7344 11485
subst 11423 11419 6928 11486 11483
+ 0 6928
spec 3 6928 2510
+ 0 11412
= 11490 2
= 11412 1
* 6928 51
= 11493 1
* 6927 51
+ 7136 11495
= 11496 1
+ 51 11495
= 11498 841
= 11495 1
spec 7479 51 7485
subst 11500 7173 6927 7186 11501
refl 11498
law 11503
subst 11499 11495 6927 11502 11504
+ 1 11495
= 11496 11506
refl 11496
law 11508
subst 11507 7136 51 7177 11509
subst 11497 11498 6928 11505 11510
spec 7500 51 7501
subst 11494 11496 6928 11511 11512
= 11412 52
refl 11412
law 11515
subst 11514 222 6928 6997 11516
subst 11492 11493 6928 11513 11517
refl 11490
law 11519
subst 11491 11412 6928 11518 11520
+ 1 11412
= 11413 11522
= 10887 1
= 10887 719
= 10886 1
= 10886 2
= 10885 1
= 10885 7532
= 10884 1
+ 0 10883
= 11531 2
= 10883 1
= 10883 7108
spec 49 51 2510
refl 10883
law 11536
subst 11534 10882 0 11535 11537
subst 11533 7101 7098 7107 11538
subst 11533 7098 0 7100 11539
refl 11531
law 11541
subst 11532 10883 0 11540 11542
+ 1 10883
= 10884 11544
refl 10884
law 11546
subst 11545 2927 0 7116 11547
subst 11530 11531 7098 11543 11548
subst 11530 7098 0 7100 11549
refl 10885
law 11551
subst 11529 10884 0 11550 11552
subst 11528 7527 7098 7531 11553
subst 11528 7098 0 7100 11554
refl 10886
law 11556
subst 11527 10885 0 11555 11557
subst 11526 7098 0 7100 11558
refl 10887
law 11560
subst 11525 10886 0 11559 11561
subst 11524 7098 0 7100 11562
refl 11413
law 11564
subst 11523 10887 0 11563 11565
subst 11422 11490 11488 11521 11566
subst 11422 11488 6928 11489 11567
subst 11422 6928 11419 11487 11568
mp 11420 11421 11569
intro 11570
mp 11417 11418 11571
intro 11572
mp 10901 11411 11573
mp 7836 7847 11574
mp 7816 7829 11575
mp 2773 11576 7726
mp 7794 7807 11577
mp 7786 11578 8928
mp 2724 11579 7754
subst 7775 221 0 11580 7777
mp 7767 7781 11581
intro 11582
dne 11583
intro 11584
mp 2696 11585 7763
mp 2605 2510 11586
intro 11587
+ 10892 0
+ 11589 1037
+ 10886 51
+ 11591 1040
= 11590 11592
imp 11593 89
all 11594
imp 11595 89
imp 11596 89
all 11597
imp 11598 89
+ 10915 1037
+ 465 10892
+ 11601 1040
= 11600 11602
imp 11603 89
all 11604
imp 11605 89
imp 11606 89
all 11607
imp 11608 89
+ 10937 1037
+ 10902 1040
= 11610 11611
imp 11612 89
all 11613
imp 11614 89
imp 11615 89
all 11616
imp 11617 89
+ 10892 17
+ 11619 1037
= 11620 11592
imp 11621 89
all 11622
imp 11623 89
imp 11624 89
all 11625
imp 11626 89
imp 11627 2988
imp 11618 11628
+ 10958 1037
+ 10913 1040
= 11630 11631
imp 11632 89
all 11633
imp 11634 89
imp 11635 89
all 11636
imp 11637 89
+ 10886 117
+ 11639 1040
= 11620 11640
imp 11641 89
all 11642
imp 11643 89
imp 11644 89
all 11645
imp 11646 89
imp 11647 3019
imp 11638 11648
all 11649
+ 10935 1040
= 3024 11651
imp 11652 89
all 11653
imp 11654 89
imp 11655 89
all 11656
imp 11657 89
= 11620 1041
imp 11659 89
all 11660
imp 11661 89
imp 11662 89
all 11663
imp 11664 89
imp 11665 3051
imp 11658 11666
all 11667
all 11668
spec 3090 10892 3133
spec 11669 10886 11670
spec 11650 51 11671
spec 11629 0 11672
+ 0 10986
+ 444 11674
+ 11675 1037
+ 227 10982
+ 440 11677
+ 11678 1040
= 11676 11679
imp 11680 89
all 11681
imp 11682 89
imp 11683 89
all 11684
imp 11685 89
imp 11609 89
imp 11686 11687
+ 3162 11674
+ 11689 1037
+ 3172 11677
+ 11691 1040
= 11690 11692
imp 11693 89
all 11694
imp 11695 89
imp 11696 89
all 11697
imp 11698 89
+ 3187 10886
+ 11700 1037
+ 3195 10892
+ 11702 1040
= 11701 11703
imp 11704 89
all 11705
imp 11706 89
imp 11707 89
all 11708
imp 11709 89
imp 11710 89
imp 11699 11711
imp 11712 89
+ 3276 11674
+ 11714 1037
+ 3283 11677
+ 11716 1040
= 11715 11717
imp 11718 89
all 11719
imp 11720 89
imp 11721 89
all 11722
imp 11723 89
+ 3307 10892
+ 11725 1040
= 3301 11726
imp 11727 89
all 11728
imp 11729 89
imp 11730 89
all 11731
imp 11732 89
imp 11733 89
imp 11724 11734
imp 11735 89
+ 427 11674
+ 11737 1037
+ 444 11677
+ 11739 1040
= 11738 11740
imp 11741 89
all 11742
imp 11743 89
imp 11744 89
all 11745
imp 11746 89
= 2981 11611
imp 11748 89
all 11749
imp 11750 89
imp 11751 89
all 11752
imp 11753 89
imp 11754 89
imp 11747 11755
imp 11756 89
imp 11736 11757
imp 3272 11758
+ 3355 11674
+ 11760 1037
+ 3362 11677
+ 11762 1040
= 11761 11763
imp 11764 89
all 11765
imp 11766 89
imp 11767 89
all 11768
imp 11769 89
imp 11770 3397
imp 11771 89
+ 435 11674
+ 11773 1037
+ 427 11677
+ 11775 1040
= 11774 11776
imp 11777 89
all 11778
imp 11779 89
imp 11780 89
all 11781
imp 11782 89
imp 11783 3411
imp 11784 89
imp 11772 11785
imp 3351 11786
all 11787
+ 3436 11677
+ 11789 1040
= 3432 11790
imp 11791 89
all 11792
imp 11793 89
imp 11794 89
all 11795
imp 11796 89
imp 11797 3469
imp 11798 89
+ 435 11677
+ 11800 1040
= 3092 11801
imp 11802 89
all 11803
imp 11804 89
imp 11805 89
all 11806
imp 11807 89
imp 11808 3481
imp 11809 89
imp 11799 11810
imp 3425 11811
all 11812
all 11813
spec 3560 11677 4024
spec 11814 11674 11815
spec 11788 10892 11816
spec 11759 10886 11817
mp 3244 11818 2510
+ 3161 10986
+ 11820 1037
+ 3171 10982
+ 11822 1040
= 11821 11823
imp 11824 89
all 11825
imp 11826 89
imp 11827 89
all 11828
imp 11829 89
+ 3186 10885
+ 11831 1037
+ 3194 10891
+ 11833 1040
= 11832 11834
imp 11835 89
all 11836
imp 11837 89
imp 11838 89
all 11839
imp 11840 89
imp 11841 89
imp 11830 11842
imp 11843 89
+ 3275 10986
+ 11845 1037
+ 3282 10982
+ 11847 1040
= 11846 11848
imp 11849 89
all 11850
imp 11851 89
imp 11852 89
all 11853
imp 11854 89
+ 3306 10891
+ 11856 1040
= 4112 11857
imp 11858 89
all 11859
imp 11860 89
imp 11861 89
all 11862
imp 11863 89
imp 11864 89
imp 11855 11865
imp 11866 89
= 4127 11726
imp 11868 89
all 11869
imp 11870 89
imp 11871 89
all 11872
imp 11873 89
imp 11874 89
imp 11724 11875
imp 11876 89
imp 11867 11877
imp 4099 11878
+ 3354 10986
+ 11880 1037
+ 3361 10982
+ 11882 1040
= 11881 11883
imp 11884 89
all 11885
imp 11886 89
imp 11887 89
all 11888
imp 11889 89
imp 11890 4184
imp 11891 89
imp 11770 4199
imp 11893 89
imp 11892 11894
imp 4161 11895
all 11896
+ 3435 10982
+ 11898 1040
= 4228 11899
imp 11900 89
all 11901
imp 11902 89
imp 11903 89
all 11904
imp 11905 89
imp 11906 4249
imp 11907 89
= 4254 11790
imp 11909 89
all 11910
imp 11911 89
imp 11912 89
all 11913
imp 11914 89
imp 11915 4273
imp 11916 89
imp 11908 11917
imp 4226 11918
all 11919
all 11920
spec 4357 10982 5114
spec 11921 10986 11922
spec 11897 10891 11923
spec 11879 10885 11924
mp 4075 11925 5402
+ 3275 11244
+ 11927 1037
+ 3282 11241
+ 11929 1040
= 11928 11930
imp 11931 89
all 11932
imp 11933 89
imp 11934 89
all 11935
imp 11936 89
+ 3298 11259
+ 11938 1037
+ 3306 11255
+ 11940 1040
= 11939 11941
imp 11942 89
all 11943
imp 11944 89
imp 11945 89
all 11946
imp 11947 89
imp 11948 89
imp 11937 11949
imp 11950 89
imp 11240 11951
imp 8234 11952
+ 3354 11279
+ 11954 1037
+ 3361 11276
+ 11956 1040
= 11955 11957
imp 11958 89
all 11959
imp 11960 89
imp 11961 89
all 11962
imp 11963 89
+ 3377 11294
+ 11965 1037
+ 3386 11290
+ 11967 1040
= 11966 11968
imp 11969 89
all 11970
imp 11971 89
imp 11972 89
all 11973
imp 11974 89
imp 11975 89
imp 11964 11976
imp 11977 89
imp 11275 11978
imp 8272 11979
all 11980
+ 3429 11324
+ 11982 1037
+ 3435 11320
+ 11984 1040
= 11983 11985
imp 11986 89
all 11987
imp 11988 89
imp 11989 89
all 11990
imp 11991 89
+ 3450 11339
+ 11993 1037
+ 3458 11335
+ 11995 1040
= 11994 11996
imp 11997 89
all 11998
imp 11999 89
imp 12000 89
all 12001
imp 12002 89
imp 12003 89
imp 11992 12004
imp 12005 89
imp 11318 12006
imp 8312 12007
all 12008
all 12009
spec 8382 51 8736
spec 12010 0 12011
spec 11981 0 12012
spec 11953 0 12013
mp 8213 12014 8785
mp 11238 12015 11401
mp 11844 11926 12016
mp 11713 11819 12017
mp 11609 2510 2510
intro 12019
intro 12020
mp 11688 12018 12021
intro 12022
dne 12023
mp 11609 11673 12024
+ 11589 6922
= 12026 11592
imp 12027 89
all 12028
imp 12029 89
spec 11597 0 2510
+ 11591 6922
= 12026 12032
spec 12028 0 2510
= 12026 1
= 1 12032
= 12032 1
+ 51 6922
= 12038 841
refl 12038
law 12040
subst 12039 6922 0 7001 12041
= 12032 7005
= 11591 1
= 11591 804
refl 11591
law 12046
subst 12045 10886 0 11559 12047
subst 12044 11434 51 11435 12048
refl 12032
law 12050
subst 12043 11591 51 12049 12051
subst 12037 12038 2712 12042 12052
subst 12037 2712 51 2716 12053
subst 12036 12032 51 12054 12051
= 12026 7005
= 11589 1
= 11589 719
refl 11589
law 12059
subst 12058 10892 51 11477 12060
subst 12057 2712 51 2716 12061
refl 12026
law 12063
subst 12056 11589 51 12062 12064
subst 12035 12038 2712 12042 12065
subst 12035 2712 51 2716 12066
subst 12035 51 12032 12055 12067
mp 12033 12034 12068
intro 12069
mp 12030 12031 12070
intro 12071
mp 11599 12025 12072
mp 2853 2924 12073
mp 2781 2845 12074
mp 2773 12075 7726
mp 2738 2764 12076
mp 2729 12077 7742
mp 2724 12078 7754
subst 2720 51 0 12079 7757
mp 2702 2719 12080
intro 12081
dne 12082
mp 2605 2510 12083
intro 12084
mp 2694 11588 12085
intro 12086
dne 12087
intro 12088
mp 2697 12089 8941
mp 2605 2510 12090
intro 12091
+ 8945 10883
+ 12093 2931
+ 0 12094
+ 12095 0
+ 12096 1037
+ 8945 10889
+ 12098 2927
+ 0 12099
+ 12100 221
+ 12101 1040
= 12097 12102
imp 12103 89
all 12104
imp 12105 89
imp 12106 89
all 12107
imp 12108 89
+ 463 12100
+ 12110 1037
+ 465 12095
+ 12112 1040
= 12111 12113
imp 12114 89
all 12115
imp 12116 89
imp 12117 89
all 12118
imp 12119 89
+ 440 12100
+ 12121 1037
+ 463 12095
+ 12123 1040
= 12122 12124
imp 12125 89
all 12126
imp 12127 89
imp 12128 89
all 12129
imp 12130 89
+ 12095 17
+ 12132 1037
= 12133 12102
imp 12134 89
all 12135
imp 12136 89
imp 12137 89
all 12138
imp 12139 89
imp 12140 7893
imp 12131 12141
+ 444 12100
+ 12143 1037
+ 440 12095
+ 12145 1040
= 12144 12146
imp 12147 89
all 12148
imp 12149 89
imp 12150 89
all 12151
imp 12152 89
+ 12100 117
+ 12154 1040
= 12133 12155
imp 12156 89
all 12157
imp 12158 89
imp 12159 89
all 12160
imp 12161 89
imp 12162 3019
imp 12153 12163
all 12164
+ 444 12095
+ 12166 1040
= 3024 12167
imp 12168 89
all 12169
imp 12170 89
imp 12171 89
all 12172
imp 12173 89
= 12133 1041
imp 12175 89
all 12176
imp 12177 89
imp 12178 89
all 12179
imp 12180 89
imp 12181 3051
imp 12174 12182
all 12183
all 12184
spec 3090 12095 3133
spec 12185 12100 12186
spec 12165 221 12187
spec 12142 0 12188
+ 10882 2925
+ 12190 2927
+ 0 12191
+ 444 12192
+ 12193 1037
+ 12190 2931
+ 227 12195
+ 440 12196
+ 12197 1040
= 12194 12198
imp 12199 89
all 12200
imp 12201 89
imp 12202 89
all 12203
imp 12204 89
imp 12120 89
imp 12205 12206
+ 3162 12192
+ 12208 1037
+ 3172 12196
+ 12210 1040
= 12209 12211
imp 12212 89
all 12213
imp 12214 89
imp 12215 89
all 12216
imp 12217 89
+ 3187 12100
+ 12219 1037
+ 3195 12095
+ 12221 1040
= 12220 12222
imp 12223 89
all 12224
imp 12225 89
imp 12226 89
all 12227
imp 12228 89
imp 12229 89
imp 12218 12230
imp 12231 89
+ 3276 12192
+ 12233 1037
+ 3283 12196
+ 12235 1040
= 12234 12236
imp 12237 89
all 12238
imp 12239 89
imp 12240 89
all 12241
imp 12242 89
+ 3307 12095
+ 12244 1040
= 3301 12245
imp 12246 89
all 12247
imp 12248 89
imp 12249 89
all 12250
imp 12251 89
imp 12252 89
imp 12243 12253
imp 12254 89
+ 427 12192
+ 12256 1037
+ 444 12196
+ 12258 1040
= 12257 12259
imp 12260 89
all 12261
imp 12262 89
imp 12263 89
all 12264
imp 12265 89
= 2981 12124
imp 12267 89
all 12268
imp 12269 89
imp 12270 89
all 12271
imp 12272 89
imp 12273 89
imp 12266 12274
imp 12275 89
imp 12255 12276
imp 3272 12277
+ 3355 12192
+ 12279 1037
+ 3362 12196
+ 12281 1040
= 12280 12282
imp 12283 89
all 12284
imp 12285 89
imp 12286 89
all 12287
imp 12288 89
imp 12289 3397
imp 12290 89
+ 435 12192
+ 12292 1037
+ 427 12196
+ 12294 1040
= 12293 12295
imp 12296 89
all 12297
imp 12298 89
imp 12299 89
all 12300
imp 12301 89
imp 12302 3411
imp 12303 89
imp 12291 12304
imp 3351 12305
all 12306
+ 3436 12196
+ 12308 1040
= 3432 12309
imp 12310 89
all 12311
imp 12312 89
imp 12313 89
all 12314
imp 12315 89
imp 12316 3469
imp 12317 89
+ 435 12196
+ 12319 1040
= 3092 12320
imp 12321 89
all 12322
imp 12323 89
imp 12324 89
all 12325
imp 12326 89
imp 12327 3481
imp 12328 89
imp 12318 12329
imp 3425 12330
all 12331
all 12332
spec 3560 12196 4024
spec 12333 12192 12334
spec 12307 12095 12335
spec 12278 12100 12336
mp 3244 12337 2510
+ 3161 12191
+ 12339 1037
+ 3171 12195
+ 12341 1040
= 12340 12342
imp 12343 89
all 12344
imp 12345 89
imp 12346 89
all 12347
imp 12348 89
+ 3186 12099
+ 12350 1037
+ 3194 12094
+ 12352 1040
= 12351 12353
imp 12354 89
all 12355
imp 12356 89
imp 12357 89
all 12358
imp 12359 89
imp 12360 89
imp 12349 12361
imp 12362 89
+ 3275 12191
+ 12364 1037
+ 3282 12195
+ 12366 1040
= 12365 12367
imp 12368 89
all 12369
imp 12370 89
imp 12371 89
all 12372
imp 12373 89
+ 3306 12094
+ 12375 1040
= 4112 12376
imp 12377 89
all 12378
imp 12379 89
imp 12380 89
all 12381
imp 12382 89
imp 12383 89
imp 12374 12384
imp 12385 89
= 4127 12245
imp 12387 89
all 12388
imp 12389 89
imp 12390 89
all 12391
imp 12392 89
imp 12393 89
imp 12243 12394
imp 12395 89
imp 12386 12396
imp 4099 12397
+ 3354 12191
+ 12399 1037
+ 3361 12195
+ 12401 1040
= 12400 12402
imp 12403 89
all 12404
imp 12405 89
imp 12406 89
all 12407
imp 12408 89
imp 12409 4184
imp 12410 89
imp 12289 4199
imp 12412 89
imp 12411 12413
imp 4161 12414
all 12415
+ 3435 12195
+ 12417 1040
= 4228 12418
imp 12419 89
all 12420
imp 12421 89
imp 12422 89
all 12423
imp 12424 89
imp 12425 4249
imp 12426 89
= 4254 12309
imp 12428 89
all 12429
imp 12430 89
imp 12431 89
all 12432
imp 12433 89
imp 12434 4273
imp 12435 89
imp 12427 12436
imp 4226 12437
all 12438
all 12439
spec 4357 12195 5114
spec 12440 12191 12441
spec 12416 12094 12442
spec 12398 12099 12443
mp 4075 12444 5402
+ 12190 5495
+ 3275 12446
+ 12447 1037
+ 12190 5499
+ 3282 12449
+ 12450 1040
= 12448 12451
imp 12452 89
all 12453
imp 12454 89
imp 12455 89
all 12456
imp 12457 89
+ 9330 10889
+ 12459 5495
+ 3298 12460
+ 12461 1037
+ 9330 10883
+ 12463 5499
+ 3306 12464
+ 12465 1040
= 12462 12466
imp 12467 89
all 12468
imp 12469 89
imp 12470 89
all 12471
imp 12472 89
imp 12473 89
imp 12458 12474
imp 12475 89
imp 11240 12476
imp 9316 12477
+ 12190 423
+ 3354 12479
+ 12480 1037
+ 12190 431
+ 3361 12482
+ 12483 1040
= 12481 12484
imp 12485 89
all 12486
imp 12487 89
imp 12488 89
all 12489
imp 12490 89
+ 1551 10889
+ 12492 423
+ 3377 12493
+ 12494 1037
+ 1551 10883
+ 12496 431
+ 3386 12497
+ 12498 1040
= 12495 12499
imp 12500 89
all 12501
imp 12502 89
imp 12503 89
all 12504
imp 12505 89
imp 12506 89
imp 12491 12507
imp 12508 89
imp 11275 12509
imp 9352 12510
all 12511
+ 10882 5635
+ 12513 423
+ 3429 12514
+ 12515 1037
+ 12513 431
+ 3435 12517
+ 12518 1040
= 12516 12519
imp 12520 89
all 12521
imp 12522 89
imp 12523 89
all 12524
imp 12525 89
+ 1551 11319
+ 12527 423
+ 3450 12528
+ 12529 1037
+ 1551 11323
+ 12531 431
+ 3458 12532
+ 12533 1040
= 12530 12534
imp 12535 89
all 12536
imp 12537 89
imp 12538 89
all 12539
imp 12540 89
imp 12541 89
imp 12526 12542
imp 12543 89
imp 11318 12544
imp 9395 12545
all 12546
all 12547
spec 9477 51 9716
spec 12548 0 12549
spec 12512 0 12550
spec 12478 0 12551
mp 9307 12552 9740
mp 11238 12553 11401
mp 12363 12445 12554
mp 12232 12338 12555
mp 12120 2510 2510
intro 12557
intro 12558
mp 12207 12556 12559
intro 12560
dne 12561
mp 12120 12189 12562
+ 12096 11412
= 12564 12102
imp 12565 89
all 12566
imp 12567 89
spec 12107 51 2510
+ 12101 6922
= 12564 12570
spec 12566 0 2510
= 12564 1
= 1 12570
= 12570 1
= 12570 7005
= 12101 1
= 12101 8877
= 12100 1
= 12100 2
= 12099 1
= 12099 7120
= 12098 1
= 12098 11462
refl 12098
law 12585
subst 12584 8945 0 9779 12586
subst 12583 11445 11434 11461 12587
subst 12583 11434 51 11435 12588
refl 12099
law 12590
subst 12582 12098 51 12589 12591
subst 12581 11438 2712 11442 12592
subst 12581 2712 51 2716 12593
refl 12100
law 12595
subst 12580 12099 51 12594 12596
subst 12579 11434 51 11435 12597
refl 12101
law 12599
subst 12578 12100 51 12598 12600
subst 12577 7744 6928 7751 12601
refl 12570
law 12603
subst 12576 12101 6928 12602 12604
subst 12575 11425 7340 11429 12605
subst 12575 7340 6928 7344 12606
subst 12574 12570 6928 12607 12604
= 12564 11522
= 12096 1
= 12096 719
= 12095 1
= 12095 2
= 12094 1
= 12094 7532
= 12093 1
= 12093 11544
refl 12093
law 12618
subst 12617 8945 0 9779 12619
subst 12616 11531 7098 11543 12620
subst 12616 7098 0 7100 12621
refl 12094
law 12623
subst 12615 12093 0 12622 12624
subst 12614 7527 7098 7531 12625
subst 12614 7098 0 7100 12626
refl 12095
law 12628
subst 12613 12094 0 12627 12629
subst 12612 7098 0 7100 12630
refl 12096
law 12632
subst 12611 12095 0 12631 12633
subst 12610 7098 0 7100 12634
refl 12564
law 12636
subst 12609 12096 0 12635 12637
subst 12573 11490 11488 11521 12638
subst 12573 11488 6928 11489 12639
subst 12573 6928 12570 12608 12640
mp 12571 12572 12641
intro 12642
mp 12568 12569 12643
intro 12644
mp 12109 12563 12645
mp 7836 7847 12646
mp 7816 7829 12647
mp 2773 12648 7726
mp 7794 7807 12649
mp 7786 12650 8928
mp 2724 12651 7754
subst 7775 221 0 12652 7777
mp 7767 7781 12653
intro 12654
dne 12655
mp 2605 2510 12656
intro 12657
mp 2691 12092 12658
intro 12659
dne 12660
intro 12661
mp 2698 12662 9858
mp 2605 2510 12663
intro 12664
+ 12100 0
+ 12666 1037
+ 12095 51
+ 12668 1040
= 12667 12669
imp 12670 89
all 12671
imp 12672 89
imp 12673 89
all 12674
imp 12675 89
+ 12123 1037
+ 465 12100
+ 12678 1040
= 12677 12679
imp 12680 89
all 12681
imp 12682 89
imp 12683 89
all 12684
imp 12685 89
+ 12145 1037
+ 12110 1040
= 12687 12688
imp 12689 89
all 12690
imp 12691 89
imp 12692 89
all 12693
imp 12694 89
+ 12100 17
+ 12696 1037
= 12697 12669
imp 12698 89
all 12699
imp 12700 89
imp 12701 89
all 12702
imp 12703 89
imp 12704 2988
imp 12695 12705
+ 12166 1037
+ 12121 1040
= 12707 12708
imp 12709 89
all 12710
imp 12711 89
imp 12712 89
all 12713
imp 12714 89
+ 12095 117
+ 12716 1040
= 12697 12717
imp 12718 89
all 12719
imp 12720 89
imp 12721 89
all 12722
imp 12723 89
imp 12724 3019
imp 12715 12725
all 12726
+ 12143 1040
= 3024 12728
imp 12729 89
all 12730
imp 12731 89
imp 12732 89
all 12733
imp 12734 89
= 12697 1041
imp 12736 89
all 12737
imp 12738 89
imp 12739 89
all 12740
imp 12741 89
imp 12742 3051
imp 12735 12743
all 12744
all 12745
spec 3090 12100 3133
spec 12746 12095 12747
spec 12727 51 12748
spec 12706 0 12749
+ 0 12195
+ 444 12751
+ 12752 1037
+ 227 12191
+ 440 12754
+ 12755 1040
= 12753 12756
imp 12757 89
all 12758
imp 12759 89
imp 12760 89
all 12761
imp 12762 89
imp 12686 89
imp 12763 12764
+ 3162 12751
+ 12766 1037
+ 3172 12754
+ 12768 1040
= 12767 12769
imp 12770 89
all 12771
imp 12772 89
imp 12773 89
all 12774
imp 12775 89
+ 3187 12095
+ 12777 1037
+ 3195 12100
+ 12779 1040
= 12778 12780
imp 12781 89
all 12782
imp 12783 89
imp 12784 89
all 12785
imp 12786 89
imp 12787 89
imp 12776 12788
imp 12789 89
+ 3276 12751
+ 12791 1037
+ 3283 12754
+ 12793 1040
= 12792 12794
imp 12795 89
all 12796
imp 12797 89
imp 12798 89
all 12799
imp 12800 89
+ 3307 12100
+ 12802 1040
= 3301 12803
imp 12804 89
all 12805
imp 12806 89
imp 12807 89
all 12808
imp 12809 89
imp 12810 89
imp 12801 12811
imp 12812 89
+ 427 12751
+ 12814 1037
+ 444 12754
+ 12816 1040
= 12815 12817
imp 12818 89
all 12819
imp 12820 89
imp 12821 89
all 12822
imp 12823 89
= 2981 12688
imp 12825 89
all 12826
imp 12827 89
imp 12828 89
all 12829
imp 12830 89
imp 12831 89
imp 12824 12832
imp 12833 89
imp 12813 12834
imp 3272 12835
+ 3355 12751
+ 12837 1037
+ 3362 12754
+ 12839 1040
= 12838 12840
imp 12841 89
all 12842
imp 12843 89
imp 12844 89
all 12845
imp 12846 89
imp 12847 3397
imp 12848 89
+ 435 12751
+ 12850 1037
+ 427 12754
+ 12852 1040
= 12851 12853
imp 12854 89
all 12855
imp 12856 89
imp 12857 89
all 12858
imp 12859 89
imp 12860 3411
imp 12861 89
imp 12849 12862
imp 3351 12863
all 12864
+ 3436 12754
+ 12866 1040
= 3432 12867
imp 12868 89
all 12869
imp 12870 89
imp 12871 89
all 12872
imp 12873 89
imp 12874 3469
imp 12875 89
+ 435 12754
+ 12877 1040
= 3092 12878
imp 12879 89
all 12880
imp 12881 89
imp 12882 89
all 12883
imp 12884 89
imp 12885 3481
imp 12886 89
imp 12876 12887
imp 3425 12888
all 12889
all 12890
spec 3560 12754 4024
spec 12891 12751 12892
spec 12865 12100 12893
spec 12836 12095 12894
mp 3244 12895 2510
+ 3161 12195
+ 12897 1037
+ 3171 12191
+ 12899 1040
= 12898 12900
imp 12901 89
all 12902
imp 12903 89
imp 12904 89
all 12905
imp 12906 89
+ 3186 12094
+ 12908 1037
+ 3194 12099
+ 12910 1040
= 12909 12911
imp 12912 89
all 12913
imp 12914 89
imp 12915 89
all 12916
imp 12917 89
imp 12918 89
imp 12907 12919
imp 12920 89
+ 3275 12195
+ 12922 1037
+ 3282 12191
+ 12924 1040
= 12923 12925
imp 12926 89
all 12927
imp 12928 89
imp 12929 89
all 12930
imp 12931 89
+ 3306 12099
+ 12933 1040
= 4112 12934
imp 12935 89
all 12936
imp 12937 89
imp 12938 89
all 12939
imp 12940 89
imp 12941 89
imp 12932 12942
imp 12943 89
= 4127 12803
imp 12945 89
all 12946
imp 12947 89
imp 12948 89
all 12949
imp 12950 89
imp 12951 89
imp 12801 12952
imp 12953 89
imp 12944 12954
imp 4099 12955
+ 3354 12195
+ 12957 1037
+ 3361 12191
+ 12959 1040
= 12958 12960
imp 12961 89
all 12962
imp 12963 89
imp 12964 89
all 12965
imp 12966 89
imp 12967 4184
imp 12968 89
imp 12847 4199
imp 12970 89
imp 12969 12971
imp 4161 12972
all 12973
+ 3435 12191
+ 12975 1040
= 4228 12976
imp 12977 89
all 12978
imp 12979 89
imp 12980 89
all 12981
imp 12982 89
imp 12983 4249
imp 12984 89
= 4254 12867
imp 12986 89
all 12987
imp 12988 89
imp 12989 89
all 12990
imp 12991 89
imp 12992 4273
imp 12993 89
imp 12985 12994
imp 4226 12995
all 12996
all 12997
spec 4357 12191 5114
spec 12998 12195 12999
spec 12974 12099 13000
spec 12956 12094 13001
mp 4075 13002 5402
+ 3275 12449
+ 13004 1037
+ 3282 12446
+ 13006 1040
= 13005 13007
imp 13008 89
all 13009
imp 13010 89
imp 13011 89
all 13012
imp 13013 89
+ 3298 12464
+ 13015 1037
+ 3306 12460
+ 13017 1040
= 13016 13018
imp 13019 89
all 13020
imp 13021 89
imp 13022 89
all 13023
imp 13024 89
imp 13025 89
imp 13014 13026
imp 13027 89
imp 11240 13028
imp 10203 13029
+ 3354 12482
+ 13031 1037
+ 3361 12479
+ 13033 1040
= 13032 13034
imp 13035 89
all 13036
imp 13037 89
imp 13038 89
all 13039
imp 13040 89
+ 3377 12497
+ 13042 1037
+ 3386 12493
+ 13044 1040
= 13043 13045
imp 13046 89
all 13047
imp 13048 89
imp 13049 89
all 13050
imp 13051 89
imp 13052 89
imp 13041 13053
imp 13054 89
imp 11275 13055
imp 10232 13056
all 13057
+ 3429 12517
+ 13059 1037
+ 3435 12514
+ 13061 1040
= 13060 13062
imp 13063 89
all 13064
imp 13065 89
imp 13066 89
all 13067
imp 13068 89
+ 3450 12532
+ 13070 1037
+ 3458 12528
+ 13072 1040
= 13071 13073
imp 13074 89
all 13075
imp 13076 89
imp 13077 89
all 13078
imp 13079 89
imp 13080 89
imp 13069 13081
imp 13082 89
imp 11318 13083
imp 10262 13084
all 13085
all 13086
spec 10323 51 10510
spec 13087 0 13088
spec 13058 0 13089
spec 13030 0 13090
mp 10201 13091 10528
mp 11238 13092 11401
mp 12921 13003 13093
mp 12790 12896 13094
mp 12686 2510 2510
intro 13096
intro 13097
mp 12765 13095 13098
intro 13099
dne 13100
mp 12686 12750 13101
+ 12666 6922
= 13103 12669
imp 13104 89
all 13105
imp 13106 89
spec 12674 0 2510
+ 12668 6922
= 13103 13109
spec 13105 0 2510
= 13103 1
= 1 13109
= 13109 1
= 13109 7005
= 12668 1
= 12668 804
refl 12668
law 13118
subst 13117 12095 0 12631 13119
subst 13116 11434 51 11435 13120
refl 13109
law 13122
subst 13115 12668 51 13121 13123
subst 13114 12038 2712 12042 13124
subst 13114 2712 51 2716 13125
subst 13113 13109 51 13126 13123
= 13103 7005
= 12666 1
= 12666 719
refl 12666
law 13131
subst 13130 12100 51 12598 13132
subst 13129 2712 51 2716 13133
refl 13103
law 13135
subst 13128 12666 51 13134 13136
subst 13112 12038 2712 12042 13137
subst 13112 2712 51 2716 13138
subst 13112 51 13109 13127 13139
mp 13110 13111 13140
intro 13141
mp 13107 13108 13142
intro 13143
mp 12676 13102 13144
mp 2853 2924 13145
mp 2781 2845 13146
mp 2773 13147 7726
mp 2738 2764 13148
mp 2729 13149 7742
mp 2724 13150 7754
subst 2720 51 0 13151 7757
mp 2702 2719 13152
intro 13153
dne 13154
mp 2605 2510 13155
intro 13156
mp 2687 12665 13157
intro 13158
dne 13159
intro 13160
mp 2699 13161 10600
mp 2605 2510 13162
intro 13163
mp 2682 13164 10606
intro 13165
dne 13166
intro 13167
mp 2700 13168 10611
mp 2605 2510 13169
intro 13170
mp 2600 13171 10620
intro 13172
dne 13173
intro 13174
mp 2701 13175 10875
mp 2605 2510 13176
intro 13177
mp 2669 10881 13178
intro 13179
dne 13180
intro 13181
mp 2681 13182 2510
intro 13183
mp 2631 2510 2510
mp 2642 13184 13185
mp 2605 2510 13186
intro 13187
+ 51 3142
+ 440 13189
+ 13190 1040
= 3141 13191
imp 13192 89
all 13193
imp 13194 89
imp 13195 89
all 13196
imp 13197 89
imp 13198 3153
+ 3172 13189
+ 13200 1040
= 3164 13201
imp 13202 89
all 13203
imp 13204 89
imp 13205 89
all 13206
imp 13207 89
imp 13208 3205
imp 13209 89
+ 3283 13189
+ 13211 1040
= 3278 13212
imp 13213 89
all 13214
imp 13215 89
imp 13216 89
all 13217
imp 13218 89
imp 13219 3317
imp 13220 89
+ 444 13189
+ 13222 1040
= 3321 13223
imp 13224 89
all 13225
imp 13226 89
imp 13227 89
all 13228
imp 13229 89
imp 13230 3338
imp 13231 89
imp 13221 13232
imp 3272 13233
+ 3362 13189
+ 13235 1040
= 3357 13236
imp 13237 89
all 13238
imp 13239 89
imp 13240 89
all 13241
imp 13242 89
imp 13243 3397
imp 13244 89
+ 427 13189
+ 13246 1040
= 3401 13247
imp 13248 89
all 13249
imp 13250 89
imp 13251 89
all 13252
imp 13253 89
imp 13254 3411
imp 13255 89
imp 13245 13256
imp 3351 13257
all 13258
+ 3436 13189
+ 13260 1040
= 3432 13261
imp 13262 89
all 13263
imp 13264 89
imp 13265 89
all 13266
imp 13267 89
imp 13268 3469
imp 13269 89
+ 435 13189
+ 13271 1040
= 3092 13272
imp 13273 89
all 13274
imp 13275 89
imp 13276 89
all 13277
imp 13278 89
imp 13279 3481
imp 13280 89
imp 13270 13281
imp 3425 13282
all 13283
all 13284
spec 3560 13189 4024
spec 13285 3139 13286
spec 13259 2933 13287
spec 13234 2940 13288
mp 3244 13289 2510
imp 8519 4073
imp 13291 89
imp 8564 4097
imp 13293 89
imp 13219 4135
imp 13295 89
imp 4124 13296
imp 13294 13297
imp 8627 4159
imp 13299 89
imp 13243 4199
imp 13301 89
imp 4186 13302
imp 13300 13303
all 13304
= 4206 8672
imp 13306 89
all 13307
imp 13308 89
imp 13309 89
all 13310
imp 13311 89
imp 13312 4224
imp 13313 89
= 4254 13261
imp 13315 89
all 13316
imp 13317 89
imp 13318 89
all 13319
imp 13320 89
imp 13321 4273
imp 13322 89
imp 4251 13323
imp 13314 13324
all 13325
all 13326
+ 3426 51
+ 13328 1040
= 4281 13329
imp 13330 89
all 13331
imp 13332 89
imp 13333 89
all 13334
imp 13335 89
imp 13336 4299
imp 13337 89
+ 51 503
+ 3508 13339
+ 13340 1040
= 4328 13341
imp 13342 89
all 13343
imp 13344 89
imp 13345 89
all 13346
imp 13347 89
imp 13348 4350
imp 13349 89
imp 4326 13350
imp 13338 13351
all 13352
all 13353
all 13354
+ 3497 51
+ 13356 1040
= 4359 13357
imp 13358 89
all 13359
imp 13360 89
imp 13361 89
all 13362
imp 13363 89
imp 13364 4377
imp 13365 89
+ 3581 13339
+ 13367 1040
= 4404 13368
imp 13369 89
all 13370
imp 13371 89
imp 13372 89
all 13373
imp 13374 89
imp 13375 4426
imp 13376 89
imp 4402 13377
imp 13366 13378
all 13379
all 13380
all 13381
all 13382
+ 3570 51
+ 13384 1040
= 4436 13385
imp 13386 89
all 13387
imp 13388 89
imp 13389 89
all 13390
imp 13391 89
imp 13392 4454
imp 13393 89
+ 3658 13339
+ 13395 1040
= 4471 13396
imp 13397 89
all 13398
imp 13399 89
imp 13400 89
all 13401
imp 13402 89
imp 13403 4494
imp 13404 89
imp 4469 13405
imp 13394 13406
all 13407
all 13408
all 13409
all 13410
all 13411
+ 3647 51
+ 13413 1040
= 4505 13414
imp 13415 89
all 13416
imp 13417 89
imp 13418 89
all 13419
imp 13420 89
imp 13421 4523
imp 13422 89
+ 4539 13339
+ 13424 1040
= 4538 13425
imp 13426 89
all 13427
imp 13428 89
imp 13429 89
all 13430
imp 13431 89
imp 13432 4562
imp 13433 89
imp 4536 13434
imp 13423 13435
all 13436
all 13437
all 13438
all 13439
all 13440
all 13441
+ 3725 51
+ 13443 1040
= 4574 13444
imp 13445 89
all 13446
imp 13447 89
imp 13448 89
all 13449
imp 13450 89
imp 13451 4592
imp 13452 89
+ 4598 13339
+ 13454 1040
= 4597 13455
imp 13456 89
all 13457
imp 13458 89
imp 13459 89
all 13460
imp 13461 89
imp 13462 4621
imp 13463 89
imp 1697 13464
imp 13453 13465
all 13466
all 13467
all 13468
all 13469
all 13470
all 13471
all 13472
+ 3799 51
+ 13474 1040
= 4634 13475
imp 13476 89
all 13477
imp 13478 89
imp 13479 89
all 13480
imp 13481 89
imp 13482 4654
imp 13483 89
+ 4660 13339
+ 13485 1040
= 4659 13486
imp 13487 89
all 13488
imp 13489 89
imp 13490 89
all 13491
imp 13492 89
imp 13493 4683
imp 13494 89
imp 1697 13495
imp 13484 13496
all 13497
all 13498
all 13499
all 13500
all 13501
all 13502
all 13503
all 13504
+ 3861 51
+ 13506 1040
= 4697 13507
imp 13508 89
all 13509
imp 13510 89
imp 13511 89
all 13512
imp 13513 89
imp 13514 4718
imp 13515 89
+ 4724 13339
+ 13517 1040
= 4723 13518
imp 13519 89
all 13520
imp 13521 89
imp 13522 89
all 13523
imp 13524 89
imp 13525 4747
imp 13526 89
imp 1697 13527
imp 13516 13528
all 13529
all 13530
all 13531
all 13532
all 13533
all 13534
all 13535
all 13536
all 13537
+ 3917 51
+ 13539 1040
= 4762 13540
imp 13541 89
all 13542
imp 13543 89
imp 13544 89
all 13545
imp 13546 89
imp 13547 4783
imp 13548 89
+ 4789 13339
+ 13550 1040
= 4788 13551
imp 13552 89
all 13553
imp 13554 89
imp 13555 89
all 13556
imp 13557 89
imp 13558 4812
imp 13559 89
imp 1697 13560
imp 13549 13561
all 13562
all 13563
all 13564
all 13565
all 13566
all 13567
all 13568
all 13569
all 13570
all 13571
spec 4894 51 5106
spec 13572 0 13573
spec 13538 0 13574
spec 13505 0 13575
spec 13473 3211 13576
spec 13442 3217 13577
spec 13412 3228 13578
spec 13383 3238 13579
spec 13355 3142 13580
spec 13327 3138 13581
spec 13305 2932 13582
spec 13298 2939 13583
+ 5977 231
= 5119 13585
imp 13586 89
all 13587
imp 13588 89
imp 13589 89
all 13590
imp 13591 89
imp 13592 5138
imp 13593 89
imp 8564 5149
imp 13595 89
imp 13594 13596
+ 6042 231
= 5153 13598
imp 13599 89
all 13600
imp 13601 89
imp 13602 89
all 13603
imp 13604 89
imp 13605 5173
imp 13606 89
imp 8627 5185
imp 13608 89
imp 13607 13609
all 13610
+ 6124 231
= 5191 13612
imp 13613 89
all 13614
imp 13615 89
imp 13616 89
all 13617
imp 13618 89
imp 13619 5211
imp 13620 89
= 5214 8672
imp 13622 89
all 13623
imp 13624 89
imp 13625 89
all 13626
imp 13627 89
imp 13628 5231
imp 13629 89
imp 13621 13630
all 13631
all 13632
spec 5286 51 5397
spec 13633 0 13634
spec 13611 0 13635
spec 13597 0 13636
mp 2630 13637 2510
mp 13292 13584 13638
mp 4054 13639 6905
mp 13210 13290 13640
mp 13199 13641 6910
intro 13642
dne 13643
mp 2960 3137 13644
mp 2949 13645 7584
mp 2853 2924 13646
mp 2781 2845 13647
mp 2773 13648 7726
mp 2738 2764 13649
mp 2729 13650 7742
mp 2724 13651 7754
subst 2720 51 0 13652 7757
mp 2702 2719 13653
intro 13654
dne 13655
intro 13656
mp 2696 13657 7763
mp 2605 2510 13658
intro 13659
+ 51 3138
+ 440 13661
+ 13662 1040
= 7942 13663
imp 13664 89
all 13665
imp 13666 89
imp 13667 89
all 13668
imp 13669 89
imp 13670 7953
+ 3172 13661
+ 13672 1040
= 7956 13673
imp 13674 89
all 13675
imp 13676 89
imp 13677 89
all 13678
imp 13679 89
imp 13680 7977
imp 13681 89
+ 3283 13661
+ 13683 1040
= 7981 13684
imp 13685 89
all 13686
imp 13687 89
imp 13688 89
all 13689
imp 13690 89
imp 13691 8000
imp 13692 89
+ 444 13661
+ 13694 1040
= 8004 13695
imp 13696 89
all 13697
imp 13698 89
imp 13699 89
all 13700
imp 13701 89
imp 13702 8021
imp 13703 89
imp 13693 13704
imp 3272 13705
+ 3362 13661
+ 13707 1040
= 8027 13708
imp 13709 89
all 13710
imp 13711 89
imp 13712 89
all 13713
imp 13714 89
imp 13715 3397
imp 13716 89
+ 427 13661
+ 13718 1040
= 8040 13719
imp 13720 89
all 13721
imp 13722 89
imp 13723 89
all 13724
imp 13725 89
imp 13726 3411
imp 13727 89
imp 13717 13728
imp 3351 13729
all 13730
+ 3436 13661
+ 13732 1040
= 3432 13733
imp 13734 89
all 13735
imp 13736 89
imp 13737 89
all 13738
imp 13739 89
imp 13740 3469
imp 13741 89
+ 435 13661
+ 13743 1040
= 3092 13744
imp 13745 89
all 13746
imp 13747 89
imp 13748 89
all 13749
imp 13750 89
imp 13751 3481
imp 13752 89
imp 13742 13753
imp 3425 13754
all 13755
all 13756
spec 3560 13661 4024
spec 13757 7940 13758
spec 13731 2940 13759
spec 13706 2933 13760
mp 3244 13761 2510
imp 13691 8141
imp 13763 89
imp 8133 13764
imp 13294 13765
imp 13715 4199
imp 13767 89
imp 8158 13768
imp 13300 13769
all 13770
= 4254 13733
imp 13772 89
all 13773
imp 13774 89
imp 13775 89
all 13776
imp 13777 89
imp 13778 4273
imp 13779 89
imp 8174 13780
imp 13314 13781
all 13782
all 13783
spec 13355 3138 13580
spec 13784 3142 13785
spec 13771 2939 13786
spec 13766 2932 13787
mp 13292 13788 13638
mp 8110 13789 8787
mp 13682 13762 13790
mp 13671 13791 8792
intro 13792
dne 13793
mp 7868 7939 13794
mp 7858 13795 8911
mp 7836 7847 13796
mp 7816 7829 13797
mp 2773 13798 7726
mp 7794 7807 13799
mp 7786 13800 8928
mp 2724 13801 7754
subst 7775 221 0 13802 7777
mp 7767 7781 13803
intro 13804
dne 13805
mp 2605 2510 13806
intro 13807
mp 2694 13660 13808
intro 13809
dne 13810
intro 13811
mp 2697 13812 8941
mp 2605 2510 13813
intro 13814
+ 51 9048
+ 440 13816
+ 13817 1040
= 9047 13818
imp 13819 89
all 13820
imp 13821 89
imp 13822 89
all 13823
imp 13824 89
imp 13825 9059
+ 3172 13816
+ 13827 1040
= 9062 13828
imp 13829 89
all 13830
imp 13831 89
imp 13832 89
all 13833
imp 13834 89
imp 13835 9083
imp 13836 89
+ 3283 13816
+ 13838 1040
= 9087 13839
imp 13840 89
all 13841
imp 13842 89
imp 13843 89
all 13844
imp 13845 89
imp 13846 9106
imp 13847 89
+ 444 13816
+ 13849 1040
= 9110 13850
imp 13851 89
all 13852
imp 13853 89
imp 13854 89
all 13855
imp 13856 89
imp 13857 9127
imp 13858 89
imp 13848 13859
imp 3272 13860
+ 3362 13816
+ 13862 1040
= 9133 13863
imp 13864 89
all 13865
imp 13866 89
imp 13867 89
all 13868
imp 13869 89
imp 13870 3397
imp 13871 89
+ 427 13816
+ 13873 1040
= 9146 13874
imp 13875 89
all 13876
imp 13877 89
imp 13878 89
all 13879
imp 13880 89
imp 13881 3411
imp 13882 89
imp 13872 13883
imp 3351 13884
all 13885
+ 3436 13816
+ 13887 1040
= 3432 13888
imp 13889 89
all 13890
imp 13891 89
imp 13892 89
all 13893
imp 13894 89
imp 13895 3469
imp 13896 89
+ 435 13816
+ 13898 1040
= 3092 13899
imp 13900 89
all 13901
imp 13902 89
imp 13903 89
all 13904
imp 13905 89
imp 13906 3481
imp 13907 89
imp 13897 13908
imp 3425 13909
all 13910
all 13911
spec 3560 13816 4024
spec 13912 9045 13913
spec 13886 8948 13914
spec 13861 8953 13915
mp 3244 13916 2510
imp 13846 9247
imp 13918 89
imp 9239 13919
imp 13294 13920
imp 13870 4199
imp 13922 89
imp 9264 13923
imp 13300 13924
all 13925
= 4254 13888
imp 13927 89
all 13928
imp 13929 89
imp 13930 89
all 13931
imp 13932 89
imp 13933 4273
imp 13934 89
imp 9280 13935
imp 13314 13936
all 13937
all 13938
spec 13355 9048 13580
spec 13939 9044 13940
spec 13926 8947 13941
spec 13921 8952 13942
mp 13292 13943 13638
mp 9216 13944 9742
mp 13837 13917 13945
mp 13826 13946 9747
intro 13947
dne 13948
mp 8973 9042 13949
mp 8962 13950 9840
mp 2853 2924 13951
mp 2781 2845 13952
mp 2773 13953 7726
mp 2738 2764 13954
mp 2729 13955 7742
mp 2724 13956 7754
subst 2720 51 0 13957 7757
mp 2702 2719 13958
intro 13959
dne 13960
mp 2605 2510 13961
intro 13962
mp 2691 13815 13963
intro 13964
dne 13965
intro 13966
mp 2698 13967 9858
mp 2605 2510 13968
intro 13969
+ 51 9044
+ 440 13971
+ 13972 1040
= 9949 13973
imp 13974 89
all 13975
imp 13976 89
imp 13977 89
all 13978
imp 13979 89
imp 13980 9960
+ 3172 13971
+ 13982 1040
= 9963 13983
imp 13984 89
all 13985
imp 13986 89
imp 13987 89
all 13988
imp 13989 89
imp 13990 9984
imp 13991 89
+ 3283 13971
+ 13993 1040
= 9988 13994
imp 13995 89
all 13996
imp 13997 89
imp 13998 89
all 13999
imp 14000 89
imp 14001 10007
imp 14002 89
+ 444 13971
+ 14004 1040
= 10011 14005
imp 14006 89
all 14007
imp 14008 89
imp 14009 89
all 14010
imp 14011 89
imp 14012 10028
imp 14013 89
imp 14003 14014
imp 3272 14015
+ 3362 13971
+ 14017 1040
= 10034 14018
imp 14019 89
all 14020
imp 14021 89
imp 14022 89
all 14023
imp 14024 89
imp 14025 3397
imp 14026 89
+ 427 13971
+ 14028 1040
= 10047 14029
imp 14030 89
all 14031
imp 14032 89
imp 14033 89
all 14034
imp 14035 89
imp 14036 3411
imp 14037 89
imp 14027 14038
imp 3351 14039
all 14040
+ 3436 13971
+ 14042 1040
= 3432 14043
imp 14044 89
all 14045
imp 14046 89
imp 14047 89
all 14048
imp 14049 89
imp 14050 3469
imp 14051 89
+ 435 13971
+ 14053 1040
= 3092 14054
imp 14055 89
all 14056
imp 14057 89
imp 14058 89
all 14059
imp 14060 89
imp 14061 3481
imp 14062 89
imp 14052 14063
imp 3425 14064
all 14065
all 14066
spec 3560 13971 4024
spec 14067 9947 14068
spec 14041 8953 14069
spec 14016 8948 14070
mp 3244 14071 2510
imp 14001 10148
imp 14073 89
imp 10140 14074
imp 13294 14075
imp 14025 4199
imp 14077 89
imp 10165 14078
imp 13300 14079
all 14080
= 4254 14043
imp 14082 89
all 14083
imp 14084 89
imp 14085 89
all 14086
imp 14087 89
imp 14088 4273
imp 14089 89
imp 10181 14090
imp 13314 14091
all 14092
all 14093
spec 13355 9044 13580
spec 14094 9048 14095
spec 14081 8952 14096
spec 14076 8947 14097
mp 13292 14098 13638
mp 10117 14099 10530
mp 13992 14072 14100
mp 13981 14101 10535
intro 14102
dne 14103
mp 9882 9946 14104
mp 9872 14105 10582
mp 7836 7847 14106
mp 7816 7829 14107
mp 2773 14108 7726
mp 7794 7807 14109
mp 7786 14110 8928
mp 2724 14111 7754
subst 7775 221 0 14112 7777
mp 7767 7781 14113
intro 14114
dne 14115
mp 2605 2510 14116
intro 14117
mp 2687 13970 14118
intro 14119
dne 14120
intro 14121
mp 2699 14122 10600
mp 2605 2510 14123
intro 14124
mp 2682 14125 10606
intro 14126
dne 14127
intro 14128
mp 2700 14129 10611
mp 2605 2510 14130
intro 14131
mp 2600 14132 10620
intro 14133
dne 14134
intro 14135
mp 2701 14136 10875
intro 14137
mp 2680 14138 10878
mp 2605 2510 14139
intro 14140
+ 51 10986
+ 440 14142
+ 14143 1040
= 10985 14144
imp 14145 89
all 14146
imp 14147 89
imp 14148 89
all 14149
imp 14150 89
imp 14151 10997
+ 3172 14142
+ 14153 1040
= 11000 14154
imp 14155 89
all 14156
imp 14157 89
imp 14158 89
all 14159
imp 14160 89
imp 14161 11021
imp 14162 89
+ 3283 14142
+ 14164 1040
= 11025 14165
imp 14166 89
all 14167
imp 14168 89
imp 14169 89
all 14170
imp 14171 89
imp 14172 11044
imp 14173 89
+ 444 14142
+ 14175 1040
= 11048 14176
imp 14177 89
all 14178
imp 14179 89
imp 14180 89
all 14181
imp 14182 89
imp 14183 11065
imp 14184 89
imp 14174 14185
imp 3272 14186
+ 3362 14142
+ 14188 1040
= 11071 14189
imp 14190 89
all 14191
imp 14192 89
imp 14193 89
all 14194
imp 14195 89
imp 14196 3397
imp 14197 89
+ 427 14142
+ 14199 1040
= 11084 14200
imp 14201 89
all 14202
imp 14203 89
imp 14204 89
all 14205
imp 14206 89
imp 14207 3411
imp 14208 89
imp 14198 14209
imp 3351 14210
all 14211
+ 3436 14142
+ 14213 1040
= 3432 14214
imp 14215 89
all 14216
imp 14217 89
imp 14218 89
all 14219
imp 14220 89
imp 14221 3469
imp 14222 89
+ 435 14142
+ 14224 1040
= 3092 14225
imp 14226 89
all 14227
imp 14228 89
imp 14229 89
all 14230
imp 14231 89
imp 14232 3481
imp 14233 89
imp 14223 14234
imp 3425 14235
all 14236
all 14237
spec 3560 14142 4024
spec 14238 10983 14239
spec 14212 10886 14240
spec 14187 10892 14241
mp 3244 14242 2510
imp 14172 11185
imp 14244 89
imp 11177 14245
imp 13294 14246
imp 14196 4199
imp 14248 89
imp 11202 14249
imp 13300 14250
all 14251
= 4254 14214
imp 14253 89
all 14254
imp 14255 89
imp 14256 89
all 14257
imp 14258 89
imp 14259 4273
imp 14260 89
imp 11218 14261
imp 13314 14262
all 14263
all 14264
spec 13355 10986 13580
spec 14265 10982 14266
spec 14252 10885 14267
spec 14247 10891 14268
mp 13292 14269 13638
mp 11154 14270 11402
mp 14163 14243 14271
mp 14152 14272 11407
intro 14273
dne 14274
mp 10912 10981 14275
mp 10901 14276 11573
mp 7836 7847 14277
mp 7816 7829 14278
mp 2773 14279 7726
mp 7794 7807 14280
mp 7786 14281 8928
mp 2724 14282 7754
subst 7775 221 0 14283 7777
mp 7767 7781 14284
intro 14285
dne 14286
intro 14287
mp 2696 14288 7763
mp 2605 2510 14289
intro 14290
+ 51 10982
+ 440 14292
+ 14293 1040
= 11676 14294
imp 14295 89
all 14296
imp 14297 89
imp 14298 89
all 14299
imp 14300 89
imp 14301 11687
+ 3172 14292
+ 14303 1040
= 11690 14304
imp 14305 89
all 14306
imp 14307 89
imp 14308 89
all 14309
imp 14310 89
imp 14311 11711
imp 14312 89
+ 3283 14292
+ 14314 1040
= 11715 14315
imp 14316 89
all 14317
imp 14318 89
imp 14319 89
all 14320
imp 14321 89
imp 14322 11734
imp 14323 89
+ 444 14292
+ 14325 1040
= 11738 14326
imp 14327 89
all 14328
imp 14329 89
imp 14330 89
all 14331
imp 14332 89
imp 14333 11755
imp 14334 89
imp 14324 14335
imp 3272 14336
+ 3362 14292
+ 14338 1040
= 11761 14339
imp 14340 89
all 14341
imp 14342 89
imp 14343 89
all 14344
imp 14345 89
imp 14346 3397
imp 14347 89
+ 427 14292
+ 14349 1040
= 11774 14350
imp 14351 89
all 14352
imp 14353 89
imp 14354 89
all 14355
imp 14356 89
imp 14357 3411
imp 14358 89
imp 14348 14359
imp 3351 14360
all 14361
+ 3436 14292
+ 14363 1040
= 3432 14364
imp 14365 89
all 14366
imp 14367 89
imp 14368 89
all 14369
imp 14370 89
imp 14371 3469
imp 14372 89
+ 435 14292
+ 14374 1040
= 3092 14375
imp 14376 89
all 14377
imp 14378 89
imp 14379 89
all 14380
imp 14381 89
imp 14382 3481
imp 14383 89
imp 14373 14384
imp 3425 14385
all 14386
all 14387
spec 3560 14292 4024
spec 14388 11674 14389
spec 14362 10892 14390
spec 14337 10886 14391
mp 3244 14392 2510
imp 14322 11875
imp 14394 89
imp 11867 14395
imp 13294 14396
imp 14346 4199
imp 14398 89
imp 11892 14399
imp 13300 14400
all 14401
= 4254 14364
imp 14403 89
all 14404
imp 14405 89
imp 14406 89
all 14407
imp 14408 89
imp 14409 4273
imp 14410 89
imp 11908 14411
imp 13314 14412
all 14413
all 14414
spec 13355 10982 13580
spec 14415 10986 14416
spec 14402 10891 14417
spec 14397 10885 14418
mp 13292 14419 13638
mp 11844 14420 12016
mp 14313 14393 14421
mp 14302 14422 12021
intro 14423
dne 14424
mp 11609 11673 14425
mp 11599 14426 12072
mp 2853 2924 14427
mp 2781 2845 14428
mp 2773 14429 7726
mp 2738 2764 14430
mp 2729 14431 7742
mp 2724 14432 7754
subst 2720 51 0 14433 7757
mp 2702 2719 14434
intro 14435
dne 14436
mp 2605 2510 14437
intro 14438
mp 2694 14291 14439
intro 14440
dne 14441
intro 14442
mp 2697 14443 8941
mp 2605 2510 14444
intro 14445
+ 51 12195
+ 440 14447
+ 14448 1040
= 12194 14449
imp 14450 89
all 14451
imp 14452 89
imp 14453 89
all 14454
imp 14455 89
imp 14456 12206
+ 3172 14447
+ 14458 1040
= 12209 14459
imp 14460 89
all 14461
imp 14462 89
imp 14463 89
all 14464
imp 14465 89
imp 14466 12230
imp 14467 89
+ 3283 14447
+ 14469 1040
= 12234 14470
imp 14471 89
all 14472
imp 14473 89
imp 14474 89
all 14475
imp 14476 89
imp 14477 12253
imp 14478 89
+ 444 14447
+ 14480 1040
= 12257 14481
imp 14482 89
all 14483
imp 14484 89
imp 14485 89
all 14486
imp 14487 89
imp 14488 12274
imp 14489 89
imp 14479 14490
imp 3272 14491
+ 3362 14447
+ 14493 1040
= 12280 14494
imp 14495 89
all 14496
imp 14497 89
imp 14498 89
all 14499
imp 14500 89
imp 14501 3397
imp 14502 89
+ 427 14447
+ 14504 1040
= 12293 14505
imp 14506 89
all 14507
imp 14508 89
imp 14509 89
all 14510
imp 14511 89
imp 14512 3411
imp 14513 89
imp 14503 14514
imp 3351 14515
all 14516
+ 3436 14447
+ 14518 1040
= 3432 14519
imp 14520 89
all 14521
imp 14522 89
imp 14523 89
all 14524
imp 14525 89
imp 14526 3469
imp 14527 89
+ 435 14447
+ 14529 1040
= 3092 14530
imp 14531 89
all 14532
imp 14533 89
imp 14534 89
all 14535
imp 14536 89
imp 14537 3481
imp 14538 89
imp 14528 14539
imp 3425 14540
all 14541
all 14542
spec 3560 14447 4024
spec 14543 12192 14544
spec 14517 12095 14545
spec 14492 12100 14546
mp 3244 14547 2510
imp 14477 12394
imp 14549 89
imp 12386 14550
imp 13294 14551
imp 14501 4199
imp 14553 89
imp 12411 14554
imp 13300 14555
all 14556
= 4254 14519
imp 14558 89
all 14559
imp 14560 89
imp 14561 89
all 14562
imp 14563 89
imp 14564 4273
imp 14565 89
imp 12427 14566
imp 13314 14567
all 14568
all 14569
spec 13355 12195 13580
spec 14570 12191 14571
spec 14557 12094 14572
spec 14552 12099 14573
mp 13292 14574 13638
mp 12363 14575 12554
mp 14468 14548 14576
mp 14457 14577 12559
intro 14578
dne 14579
mp 12120 12189 14580
mp 12109 14581 12645
mp 7836 7847 14582
mp 7816 7829 14583
mp 2773 14584 7726
mp 7794 7807 14585
mp 7786 14586 8928
mp 2724 14587 7754
subst 7775 221 0 14588 7777
mp 7767 7781 14589
intro 14590
dne 14591
mp 2605 2510 14592
intro 14593
mp 2691 14446 14594
intro 14595
dne 14596
intro 14597
mp 2698 14598 9858
mp 2605 2510 14599
intro 14600
+ 51 12191
+ 440 14602
+ 14603 1040
= 12753 14604
imp 14605 89
all 14606
imp 14607 89
imp 14608 89
all 14609
imp 14610 89
imp 14611 12764
+ 3172 14602
+ 14613 1040
= 12767 14614
imp 14615 89
all 14616
imp 14617 89
imp 14618 89
all 14619
imp 14620 89
imp 14621 12788
imp 14622 89
+ 3283 14602
+ 14624 1040
= 12792 14625
imp 14626 89
all 14627
imp 14628 89
imp 14629 89
all 14630
imp 14631 89
imp 14632 12811
imp 14633 89
+ 444 14602
+ 14635 1040
= 12815 14636
imp 14637 89
all 14638
imp 14639 89
imp 14640 89
all 14641
imp 14642 89
imp 14643 12832
imp 14644 89
imp 14634 14645
imp 3272 14646
+ 3362 14602
+ 14648 1040
= 12838 14649
imp 14650 89
all 14651
imp 14652 89
imp 14653 89
all 14654
imp 14655 89
imp 14656 3397
imp 14657 89
+ 427 14602
+ 14659 1040
= 12851 14660
imp 14661 89
all 14662
imp 14663 89
imp 14664 89
all 14665
imp 14666 89
imp 14667 3411
imp 14668 89
imp 14658 14669
imp 3351 14670
all 14671
+ 3436 14602
+ 14673 1040
= 3432 14674
imp 14675 89
all 14676
imp 14677 89
imp 14678 89
all 14679
imp 14680 89
imp 14681 3469
imp 14682 89
+ 435 14602
+ 14684 1040
= 3092 14685
imp 14686 89
all 14687
imp 14688 89
imp 14689 89
all 14690
imp 14691 89
imp 14692 3481
imp 14693 89
imp 14683 14694
imp 3425 14695
all 14696
all 14697
spec 3560 14602 4024
spec 14698 12751 14699
spec 14672 12100 14700
spec 14647 12095 14701
mp 3244 14702 2510
imp 14632 12952
imp 14704 89
imp 12944 14705
imp 13294 14706
imp 14656 4199
imp 14708 89
imp 12969 14709
imp 13300 14710
all 14711
= 4254 14674
imp 14713 89
all 14714
imp 14715 89
imp 14716 89
all 14717
imp 14718 89
imp 14719 4273
imp 14720 89
imp 12985 14721
imp 13314 14722
all 14723
all 14724
spec 13355 12191 13580
spec 14725 12195 14726
spec 14712 12099 14727
spec 14707 12094 14728
mp 13292 14729 13638
mp 12921 14730 13093
mp 14623 14703 14731
mp 14612 14732 13098
intro 14733
dne 14734
mp 12686 12750 14735
mp 12676 14736 13144
mp 2853 2924 14737
mp 2781 2845 14738
mp 2773 14739 7726
mp 2738 2764 14740
mp 2729 14741 7742
mp 2724 14742 7754
subst 2720 51 0 14743 7757
mp 2702 2719 14744
intro 14745
dne 14746
mp 2605 2510 14747
intro 14748
mp 2687 14601 14749
intro 14750
dne 14751
intro 14752
mp 2699 14753 10600
mp 2605 2510 14754
intro 14755
mp 2682 14756 10606
intro 14757
dne 14758
intro 14759
mp 2700 14760 10611
mp 2605 2510 14761
intro 14762
mp 2600 14763 10620
intro 14764
dne 14765
intro 14766
mp 2701 14767 10875
mp 2605 2510 14768
intro 14769
mp 2669 14141 14770
intro 14771
dne 14772
intro 14773
mp 2681 14774 2510
mp 2605 2510 14775
intro 14776
mp 2631 13188 14777
intro 14778
dne 14779
intro 14780
mp 2643 14781 2510
intro 14782
+ 426 3570
+ 434 3647
= 14784 14785
+ 439 3426
+ 443 3497
= 14787 14788
imp 14789 89
imp 14786 14790
imp 14791 89
imp 14792 89
all 14793
imp 14794 89
imp 14795 89
all 14796
imp 14797 89
imp 14798 89
all 14799
imp 14800 89
imp 14801 89
all 14802
imp 14803 89
imp 14804 89
+ 426 3647
+ 434 3725
= 14806 14807
+ 439 3497
+ 443 3570
= 14809 14810
imp 14811 89
imp 14808 14812
imp 14813 89
imp 14814 89
all 14815
imp 14816 89
imp 14817 89
all 14818
imp 14819 89
imp 14820 89
all 14821
imp 14822 89
imp 14823 89
all 14824
imp 14825 89
imp 14826 89
* 3426 3426
+ 14828 2339
+ 2369 2365
+ 14829 14830
+ 14831 117
* 2315 3426
* 3426 2315
+ 14833 14834
+ 2340 2350
+ 14835 14836
+ 14837 132
= 14832 14838
* 3426 2313
+ 14840 2356
+ 14841 3883
+ 14842 14830
+ 14843 5
* 3426 2320
+ 2348 14845
+ 3807 2347
+ 14846 14847
+ 14848 14836
+ 14849 17
= 14844 14850
imp 14851 89
imp 14839 14852
imp 14853 89
* 132 3426
+ 14855 2378
+ 2408 2404
+ 14856 14857
+ 14858 1772
* 117 3426
* 132 2315
+ 14860 14861
+ 2379 2389
+ 14862 14863
+ 14864 1750
= 14859 14865
* 132 2313
+ 14867 2395
* 17 3426
+ 14869 2398
+ 14868 14870
+ 14871 14857
+ 14872 1
* 132 2320
+ 2387 14874
* 5 3426
+ 14876 2386
+ 14875 14877
+ 14878 14863
+ 14879 1441
= 14873 14880
imp 14881 89
imp 14866 14882
imp 14883 89
+ 5676 229
= 14885 323
imp 14886 89
all 14887
imp 14888 89
imp 14889 89
all 14890
imp 14891 89
imp 14892 89
imp 11368 14893
imp 14894 89
imp 14895 89
imp 6754 14893
imp 14897 89
imp 14896 14898
imp 14884 14899
imp 14854 14900
imp 14827 14901
+ 426 3725
+ 434 3799
= 14903 14904
+ 439 3570
+ 443 3647
= 14906 14907
imp 14908 89
imp 14905 14909
imp 14910 89
imp 14911 89
all 14912
imp 14913 89
imp 14914 89
all 14915
imp 14916 89
imp 14917 89
all 14918
imp 14919 89
imp 14920 89
all 14921
imp 14922 89
imp 14923 89
* 3497 3497
+ 14925 14828
+ 14926 2349
+ 14927 132
* 3426 3497
* 3497 3426
+ 14929 14930
+ 14931 2341
+ 14932 503
= 14928 14933
* 3497 2315
+ 14935 14840
* 2315 3497
+ 14937 3882
+ 14936 14938
+ 14939 2349
+ 14940 17
* 3497 2313
+ 14834 14942
+ 3869 14833
+ 14943 14944
+ 14945 2341
+ 14946 117
= 14941 14947
imp 14948 89
imp 14934 14949
imp 14950 89
* 503 3497
+ 14952 14855
+ 14953 2388
+ 14954 1750
* 132 3497
* 503 3426
+ 14956 14957
+ 14958 2380
+ 14959 1752
= 14955 14960
* 503 2315
+ 14962 14867
* 117 3497
+ 14964 14869
+ 14963 14965
+ 14966 2388
+ 14967 1
* 503 2313
+ 14861 14969
* 17 3497
+ 14971 14860
+ 14970 14972
+ 14973 2380
+ 14974 5
= 14968 14975
imp 14976 89
imp 14961 14977
imp 14978 89
imp 11379 568
imp 14980 89
imp 14981 89
imp 6775 568
imp 14983 89
imp 14982 14984
imp 14979 14985
imp 14951 14986
imp 14924 14987
all 14988
+ 426 3799
+ 434 3861
= 14990 14991
+ 439 3647
+ 443 3725
= 14993 14994
imp 14995 89
imp 14992 14996
imp 14997 89
imp 14998 89
all 14999
imp 15000 89
imp 15001 89
all 15002
imp 15003 89
imp 15004 89
all 15005
imp 15006 89
imp 15007 89
all 15008
imp 15009 89
imp 15010 89
* 3570 3570
+ 15012 14925
+ 15013 14835
+ 15014 503
* 3497 3570
* 3570 3497
+ 15016 15017
+ 15018 14829
+ 15019 474
= 15015 15020
* 3570 3426
+ 15022 14935
* 3426 3570
+ 15024 14937
+ 15023 15025
+ 15026 14835
+ 15027 117
* 3570 2315
+ 14930 15029
+ 3925 14929
+ 15030 15031
+ 15032 14829
+ 15033 132
= 15028 15034
imp 15035 89
imp 15021 15036
imp 15037 89
* 474 3570
+ 15039 14952
+ 15040 14862
+ 15041 17
* 503 3570
* 474 3497
+ 15043 15044
+ 15045 14856
+ 15046 1745
= 15042 15047
* 474 3426
+ 15049 14962
* 132 3570
+ 15051 14964
+ 15050 15052
+ 15053 14862
+ 15054 1
* 474 2315
+ 14957 15056
* 117 3570
+ 15058 14956
+ 15057 15059
+ 15060 14856
+ 15061 5
= 15055 15062
imp 15063 89
imp 15048 15064
imp 15065 89
+ 4087 229
= 15067 551
imp 15068 89
all 15069
imp 15070 89
imp 15071 89
all 15072
imp 15073 89
imp 15074 568
imp 15075 89
imp 15076 89
= 15067 573
imp 15078 89
all 15079
imp 15080 89
imp 15081 89
all 15082
imp 15083 89
imp 15084 568
imp 15085 89
imp 15077 15086
imp 15066 15087
imp 15038 15088
imp 15011 15089
all 15090
all 15091
+ 426 3861
+ 434 3917
= 15093 15094
+ 439 3725
+ 443 3799
= 15096 15097
imp 15098 89
imp 15095 15099
imp 15100 89
imp 15101 89
all 15102
imp 15103 89
imp 15104 89
all 15105
imp 15106 89
imp 15107 89
all 15108
imp 15109 89
imp 15110 89
all 15111
imp 15112 89
imp 15113 89
* 3647 3647
+ 15115 15012
+ 15116 14931
+ 15117 474
* 3570 3647
* 3647 3570
+ 15119 15120
+ 15121 14926
+ 15122 483
= 15118 15123
* 3647 3497
+ 15125 15022
* 3497 3647
+ 15127 15024
+ 15126 15128
+ 15129 14931
+ 15130 132
* 3647 3426
+ 15017 15132
* 3426 3647
+ 15134 15016
+ 15133 15135
+ 15136 14926
+ 15137 503
= 15131 15138
imp 15139 89
imp 15124 15140
imp 15141 89
* 483 3647
+ 15143 15039
+ 15144 14958
+ 15145 17
* 474 3647
* 483 3570
+ 15147 15148
+ 15149 14953
+ 15150 117
= 15146 15151
* 483 3497
+ 15153 15049
* 503 3647
+ 15155 15051
+ 15154 15156
+ 15157 14958
+ 15158 1
* 483 3426
+ 15044 15160
* 132 3647
+ 15162 15043
+ 15161 15163
+ 15164 14953
+ 15165 5
= 15159 15166
imp 15167 89
imp 15152 15168
imp 15169 89
imp 15170 583
imp 15142 15171
imp 15114 15172
all 15173
all 15174
all 15175
+ 426 3917
+ 434 3964
= 15177 15178
+ 439 3799
+ 443 3861
= 15180 15181
imp 15182 89
imp 15179 15183
imp 15184 89
imp 15185 89
all 15186
imp 15187 89
imp 15188 89
all 15189
imp 15190 89
imp 15191 89
all 15192
imp 15193 89
imp 15194 89
all 15195
imp 15196 89
imp 15197 89
* 3725 3725
+ 15199 15115
+ 15200 15018
+ 15201 483
* 3647 3725
* 3725 3647
+ 15203 15204
+ 15205 15013
+ 15206 468
= 15202 15207
* 3725 3570
+ 15209 15125
* 3570 3725
+ 15211 15127
+ 15210 15212
+ 15213 15018
+ 15214 132
* 3725 3497
+ 15120 15216
* 3497 3725
+ 15218 15119
+ 15217 15219
+ 15220 15013
+ 15221 474
= 15215 15222
imp 15223 89
imp 15208 15224
imp 15225 89
* 468 3725
+ 15227 15143
+ 15051 15044
+ 15228 15229
+ 15230 17
* 483 3725
* 468 3647
+ 15232 15233
+ 15039 14956
+ 15234 15235
+ 15236 117
= 15231 15237
* 468 3570
+ 15239 15153
* 474 3725
+ 15241 15162
+ 15240 15242
+ 15243 15229
+ 15244 1
* 468 3497
+ 15148 15246
* 132 3725
+ 15248 15147
+ 15247 15249
+ 15250 15235
+ 15251 5
= 15245 15252
imp 15253 89
imp 15238 15254
imp 15255 89
imp 15256 583
imp 15226 15257
imp 15198 15258
all 15259
all 15260
all 15261
all 15262
+ 426 3964
+ 434 4827
= 15264 15265
+ 439 3861
+ 443 3917
= 15267 15268
imp 15269 89
imp 15266 15270
imp 15271 89
imp 15272 89
all 15273
imp 15274 89
imp 15275 89
all 15276
imp 15277 89
imp 15278 89
all 15279
imp 15280 89
imp 15281 89
all 15282
imp 15283 89
imp 15284 89
* 3799 3799
+ 15286 15199
+ 15287 15121
+ 15288 468
* 3725 3799
* 3799 3725
+ 15290 15291
+ 15292 15116
+ 15293 469
= 15289 15294
* 3799 3647
+ 15296 15209
* 3647 3799
+ 15298 15211
+ 15297 15299
+ 15300 15121
+ 15301 132
* 3799 3570
+ 15204 15303
* 3570 3799
+ 15305 15203
+ 15304 15306
+ 15307 15116
+ 15308 503
= 15302 15309
imp 15310 89
imp 15295 15311
imp 15312 89
* 469 3799
+ 15314 15227
+ 15315 15163
+ 15316 17
* 468 3799
* 469 3725
+ 15318 15319
+ 15320 15156
+ 15321 117
= 15317 15322
* 469 3647
+ 15324 15239
* 503 3799
+ 15326 15248
+ 15325 15327
+ 15328 15163
+ 15329 1
* 469 3570
+ 15233 15331
* 132 3799
* 503 3725
+ 15333 15334
+ 15332 15335
+ 15336 15156
+ 15337 5
= 15330 15338
imp 15339 89
imp 15323 15340
imp 15341 89
imp 15342 583
imp 15313 15343
imp 15285 15344
all 15345
all 15346
all 15347
all 15348
all 15349
+ 426 4827
+ 434 4895
= 15351 15352
+ 439 3917
+ 443 3964
= 15354 15355
imp 15356 89
imp 15353 15357
imp 15358 89
imp 15359 89
all 15360
imp 15361 89
imp 15362 89
all 15363
imp 15364 89
imp 15365 89
all 15366
imp 15367 89
imp 15368 89
all 15369
imp 15370 89
imp 15371 89
* 3861 3861
+ 15373 15286
+ 15374 15205
+ 15375 474
* 3799 3861
* 3861 3799
+ 15377 15378
+ 15379 15200
+ 15380 465
= 15376 15381
* 3861 3725
+ 15383 15296
* 3725 3861
+ 15385 15298
+ 15384 15386
+ 15387 15205
+ 15388 132
* 3861 3647
+ 15291 15390
* 3647 3861
+ 15392 15290
+ 15391 15393
+ 15394 15200
+ 15395 503
= 15389 15396
imp 15397 89
imp 15382 15398
imp 15399 89
* 465 3861
* 474 3799
+ 15401 15402
+ 15248 15155
+ 15403 15404
+ 15405 17
* 474 3861
* 465 3799
+ 15407 15408
+ 15334 15162
+ 15409 15410
+ 15411 117
= 15406 15412
* 465 3725
+ 15414 15147
* 503 3861
+ 15416 15333
+ 15415 15417
+ 15418 15404
+ 15419 1
* 465 3647
+ 15241 15421
* 132 3861
+ 15423 15326
+ 15422 15424
+ 15425 15410
+ 15426 5
= 15420 15427
imp 15428 89
imp 15413 15429
imp 15430 89
imp 15431 583
imp 15400 15432
imp 15372 15433
all 15434
all 15435
all 15436
all 15437
all 15438
all 15439
+ 426 4895
+ 434 4961
= 15441 15442
+ 439 3964
+ 443 4827
= 15444 15445
imp 15446 89
imp 15443 15447
imp 15448 89
imp 15449 89
all 15450
imp 15451 89
imp 15452 89
all 15453
imp 15454 89
imp 15455 89
all 15456
imp 15457 89
imp 15458 89
all 15459
imp 15460 89
imp 15461 89
* 3917 3917
+ 15463 15373
+ 15464 15292
+ 15465 474
* 3861 3917
* 3917 3861
+ 15467 15468
+ 15469 15287
+ 15470 483
= 15466 15471
* 3917 3799
+ 15473 15383
* 3799 3917
+ 15475 15385
+ 15474 15476
+ 15477 15292
+ 15478 132
* 3917 3725
+ 15378 15480
* 3725 3917
+ 15482 15377
+ 15481 15483
+ 15484 15287
+ 15485 503
= 15479 15486
imp 15487 89
imp 15472 15488
imp 15489 89
* 483 3917
+ 15491 15407
+ 15492 15335
+ 15493 17
* 474 3917
* 483 3861
+ 15495 15496
+ 15497 15327
+ 15498 117
= 15494 15499
* 483 3799
+ 15501 15241
* 503 3917
+ 15503 15423
+ 15502 15504
+ 15505 15335
+ 15506 1
+ 15402 15232
* 132 3917
+ 15509 15416
+ 15508 15510
+ 15511 15327
+ 15512 5
= 15507 15513
imp 15514 89
imp 15500 15515
imp 15516 89
imp 15517 583
imp 15490 15518
imp 15462 15519
all 15520
all 15521
all 15522
all 15523
all 15524
all 15525
all 15526
+ 426 4961
+ 434 5023
= 15528 15529
+ 443 4895
= 441 15531
imp 15532 89
imp 15530 15533
imp 15534 89
imp 15535 89
all 15536
imp 15537 89
imp 15538 89
all 15539
imp 15540 89
imp 15541 89
all 15542
imp 15543 89
imp 15544 89
all 15545
imp 15546 89
imp 15547 89
* 3964 3964
+ 15549 15463
* 468 3861
* 3861 468
+ 15551 15552
+ 15550 15553
+ 15554 474
* 3917 3964
* 3964 3917
+ 15556 15557
+ 15373 480
+ 15558 15559
+ 15560 483
= 15555 15561
* 3964 3861
* 3917 468
+ 15563 15564
* 3861 3964
* 468 3917
+ 15566 15567
+ 15565 15568
+ 15569 15553
+ 15570 132
* 3964 468
+ 15468 15572
* 468 3964
+ 15574 15467
+ 15573 15575
+ 15576 15559
+ 15577 503
= 15571 15578
imp 15579 89
imp 15562 15580
imp 15581 89
* 483 3964
+ 15583 15495
+ 15423 513
+ 15584 15585
+ 15586 17
* 474 3964
+ 15588 15491
+ 15416 521
+ 15589 15590
+ 15591 117
= 15587 15592
+ 15496 527
* 503 3964
+ 15595 15509
+ 15594 15596
+ 15597 15585
+ 15598 1
+ 15407 536
* 132 3964
+ 15601 15503
+ 15600 15602
+ 15603 15590
+ 15604 5
= 15599 15605
imp 15606 89
imp 15593 15607
imp 15608 89
imp 15609 583
imp 15582 15610
imp 15548 15611
all 15612
all 15613
all 15614
all 15615
all 15616
all 15617
all 15618
all 15619
+ 426 5023
v n41
+ 434 15622
= 15621 15623
imp 15624 447
imp 15625 89
imp 15626 89
all 15627
imp 15628 89
imp 15629 89
all 15630
imp 15631 89
imp 15632 89
all 15633
imp 15634 89
imp 15635 89
all 15636
imp 15637 89
imp 15638 89
* 4827 4827
+ 15640 15549
+ 15641 472
+ 15642 474
* 3964 4827
* 4827 3964
+ 15644 15645
+ 15646 481
+ 15647 483
= 15643 15648
* 4827 469
+ 15650 15572
* 469 4827
+ 15652 15574
+ 15651 15653
+ 15654 472
+ 15655 132
* 3964 469
* 4827 468
+ 15657 15658
* 468 4827
* 469 3964
+ 15660 15661
+ 15659 15662
+ 15663 481
+ 15664 503
= 15656 15665
imp 15666 89
imp 15649 15667
imp 15668 89
* 483 4827
+ 15670 15588
+ 15671 514
+ 15672 17
* 474 4827
+ 15674 15583
+ 15675 522
+ 15676 117
= 15673 15677
* 503 4827
+ 15679 15601
+ 528 15680
+ 15681 514
+ 15682 1
* 132 4827
+ 15684 15595
+ 537 15685
+ 15686 522
+ 15687 5
= 15683 15688
imp 15689 89
imp 15678 15690
imp 15691 89
imp 15692 583
imp 15669 15693
imp 15639 15694
all 15695
all 15696
all 15697
all 15698
all 15699
all 15700
all 15701
all 15702
all 15703
v n42
+ 434 15705
= 428 15706
imp 15707 447
imp 15708 89
imp 15709 89
all 15710
imp 15711 89
imp 15712 89
all 15713
imp 15714 89
imp 15715 89
all 15716
imp 15717 89
imp 15718 89
all 15719
imp 15720 89
imp 15721 89
* 4895 4895
+ 15723 466
+ 15724 472
+ 15725 474
* 465 4895
* 4895 465
+ 15727 15728
+ 15729 481
+ 15730 483
= 15726 15731
* 4895 469
+ 15733 487
* 469 4895
+ 15735 490
+ 15734 15736
+ 15737 472
+ 15738 132
* 4895 468
+ 495 15740
* 468 4895
+ 15742 499
+ 15741 15743
+ 15744 481
+ 15745 503
= 15739 15746
imp 15747 89
imp 15732 15748
imp 15749 89
* 483 4895
+ 15751 510
+ 15752 514
+ 15753 17
* 474 4895
+ 15755 518
+ 15756 522
+ 15757 117
= 15754 15758
* 503 4895
+ 15760 530
+ 528 15761
+ 15762 514
+ 15763 1
* 132 4895
+ 15765 539
+ 537 15766
+ 15767 522
+ 15768 5
= 15764 15769
imp 15770 89
imp 15759 15771
imp 15772 89
imp 15773 583
imp 15750 15774
imp 15722 15775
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
spec 597 2315 2511
spec 15786 2313 15787
spec 15704 2320 15788
spec 15620 2318 15789
spec 15527 117 15790
spec 15440 17 15791
spec 15350 5 15792
spec 15263 1 15793
spec 15176 1772 15794
spec 15092 1441 15795
spec 14989 1439 15796
spec 14902 1444 15797
mp 14805 15798 2510
mp 2377 15799 2510
mp 2416 15800 2510
mp 2681 14783 15801
intro 15802
+ 15145 1745
+ 15150 1747
= 15804 15805
+ 15158 1750
+ 15165 1752
= 15807 15808
imp 15809 89
imp 15806 15810
imp 15811 89
+ 15214 503
= 15813 15222
imp 15814 89
imp 15208 15815
imp 15816 89
+ 15228 15045
+ 15818 1747
+ 15234 15040
+ 15820 2318
= 15819 15821
+ 15241 15155
+ 15240 15823
+ 15824 15045
+ 15825 1
+ 15334 15147
+ 15247 15827
+ 15828 15040
+ 15829 1745
= 15826 15830
imp 15831 89
imp 15822 15832
imp 15833 89
= 15067 323
imp 15835 89
all 15836
imp 15837 89
imp 15838 89
all 15839
imp 15840 89
imp 15841 89
imp 13592 15842
imp 15843 89
imp 15844 89
imp 5127 15842
imp 15846 89
imp 15845 15847
imp 15834 15848
imp 15817 15849
imp 15198 15850
+ 15301 474
+ 15308 483
= 15852 15853
imp 15854 89
imp 15295 15855
imp 15856 89
+ 15315 15149
+ 15858 2318
+ 15320 15144
+ 15860 2320
= 15859 15861
+ 15325 15502
+ 15863 15149
+ 15864 1
+ 15332 15508
+ 15866 15144
+ 15867 5
= 15865 15868
imp 15869 89
imp 15862 15870
imp 15871 89
imp 13605 568
imp 15873 89
imp 15874 89
imp 5161 568
imp 15876 89
imp 15875 15877
imp 15872 15878
imp 15857 15879
imp 15285 15880
all 15881
+ 15375 469
= 15883 15381
+ 15388 483
+ 15395 468
= 15885 15886
imp 15887 89
imp 15884 15888
imp 15889 89
+ 15401 15314
+ 15891 15234
+ 15892 17
* 469 3861
+ 15894 15408
+ 15895 15228
+ 15896 2313
= 15893 15897
+ 15414 15324
+ 15551 15501
+ 15899 15900
+ 15901 15234
+ 15902 1
+ 15319 15421
+ 15496 15318
+ 15904 15905
+ 15906 15228
+ 15907 5
= 15903 15908
imp 15909 89
imp 15898 15910
imp 15911 89
+ 4205 229
= 15913 551
imp 15914 89
all 15915
imp 15916 89
imp 15917 89
all 15918
imp 15919 89
imp 15920 568
imp 15921 89
imp 15922 89
= 15913 573
imp 15924 89
all 15925
imp 15926 89
imp 15927 89
all 15928
imp 15929 89
imp 15930 568
imp 15931 89
imp 15923 15932
imp 15912 15933
imp 15890 15934
imp 15372 15935
all 15936
all 15937
+ 15465 465
+ 15470 463
= 15939 15940
+ 15478 468
+ 15485 469
= 15942 15943
imp 15944 89
imp 15941 15945
imp 15946 89
* 463 3917
+ 15948 15401
+ 15949 15320
+ 15950 17
* 465 3917
* 463 3861
+ 15952 15953
+ 15954 15315
+ 15955 117
= 15951 15956
* 463 3799
+ 15958 15414
* 469 3917
+ 15960 15551
+ 15959 15961
+ 15962 15320
+ 15963 1
* 463 3725
+ 15408 15965
+ 15567 15894
+ 15966 15967
+ 15968 15315
+ 15969 5
= 15964 15970
imp 15971 89
imp 15957 15972
imp 15973 89
imp 15974 583
imp 15947 15975
imp 15462 15976
all 15977
all 15978
all 15979
+ 439 4827
= 15981 15531
imp 15982 89
imp 15530 15983
imp 15984 89
imp 15985 89
all 15986
imp 15987 89
imp 15988 89
all 15989
imp 15990 89
imp 15991 89
all 15992
imp 15993 89
imp 15994 89
all 15995
imp 15996 89
imp 15997 89
+ 15550 15379
+ 15999 463
+ 15558 15374
+ 16001 440
= 16000 16002
+ 15563 15473
+ 15566 15475
+ 16004 16005
+ 16006 15379
+ 16007 132
* 3964 3799
+ 15468 16009
* 3799 3964
+ 16011 15467
+ 16010 16012
+ 16013 15374
+ 16014 465
= 16008 16015
imp 16016 89
imp 16003 16017
imp 16018 89
* 440 3964
+ 16020 15948
+ 15423 15408
+ 16021 16022
+ 16023 17
* 463 3964
* 440 3917
+ 16025 16026
+ 15401 15333
+ 16027 16028
+ 16029 117
= 16024 16030
* 440 3861
+ 16032 15958
* 465 3964
+ 16034 15509
+ 16033 16035
+ 16036 16022
+ 16037 1
* 440 3799
+ 15953 16039
+ 15601 15952
+ 16040 16041
+ 16042 16028
+ 16043 5
= 16038 16044
imp 16045 89
imp 16031 16046
imp 16047 89
imp 16048 583
imp 16019 16049
imp 15998 16050
all 16051
all 16052
all 16053
all 16054
+ 439 4895
+ 443 4961
= 16056 16057
imp 16058 89
imp 15624 16059
imp 16060 89
imp 16061 89
all 16062
imp 16063 89
imp 16064 89
all 16065
imp 16066 89
imp 16067 89
all 16068
imp 16069 89
imp 16070 89
all 16071
imp 16072 89
imp 16073 89
+ 15641 15469
+ 16075 440
+ 15646 15464
+ 16077 444
= 16076 16078
* 4827 3917
+ 16080 15563
* 3917 4827
+ 16082 15566
+ 16081 16083
+ 16084 15469
+ 16085 132
* 4827 3861
+ 15557 16087
* 3861 4827
+ 16089 15556
+ 16088 16090
+ 16091 15464
+ 16092 503
= 16086 16093
imp 16094 89
imp 16079 16095
imp 16096 89
* 444 4827
+ 16098 16020
+ 16099 15510
+ 16100 17
* 440 4827
* 444 3964
+ 16102 16103
+ 16104 15504
+ 16105 117
= 16101 16106
* 444 3917
+ 16108 16032
+ 16109 15680
+ 16110 15510
+ 16111 1
* 444 3861
+ 16026 16113
+ 16114 15685
+ 16115 15504
+ 16116 5
= 16112 16117
imp 16118 89
imp 16107 16119
imp 16120 89
imp 16121 583
imp 16097 16122
imp 16074 16123
all 16124
all 16125
all 16126
all 16127
all 16128
+ 426 15622
= 16130 15706
+ 439 4961
+ 443 5023
= 16132 16133
imp 16134 89
imp 16131 16135
imp 16136 89
imp 16137 89
all 16138
imp 16139 89
imp 16140 89
all 16141
imp 16142 89
imp 16143 89
all 16144
imp 16145 89
imp 16146 89
all 16147
imp 16148 89
imp 16149 89
+ 15723 15640
+ 16151 15558
+ 16152 474
* 4827 4895
* 4895 4827
+ 16154 16155
+ 16156 15550
+ 16157 427
= 16153 16158
* 4895 3964
+ 16160 16080
* 3964 4895
+ 16162 16082
+ 16161 16163
+ 16164 15558
+ 16165 132
* 4895 3917
+ 15645 16167
* 3917 4895
+ 16169 15644
+ 16168 16170
+ 16171 15550
+ 16172 503
= 16166 16173
imp 16174 89
imp 16159 16175
imp 16176 89
* 427 4895
+ 16178 15674
+ 16179 15602
+ 16180 17
* 427 4827
+ 15755 16182
+ 16183 15596
+ 16184 117
= 16181 16185
* 427 3964
+ 16187 15495
+ 15760 15684
+ 16188 16189
+ 16190 15602
+ 16191 1
* 427 3917
+ 15588 16193
+ 15765 15679
+ 16194 16195
+ 16196 15596
+ 16197 5
= 16192 16198
imp 16199 89
imp 16186 16200
imp 16201 89
imp 16202 583
imp 16177 16203
imp 16150 16204
all 16205
all 16206
all 16207
all 16208
all 16209
all 16210
+ 426 15705
v n43
+ 434 16213
= 16212 16214
+ 439 5023
+ 443 15622
= 16216 16217
imp 16218 89
imp 16215 16219
imp 16220 89
imp 16221 89
all 16222
imp 16223 89
imp 16224 89
all 16225
imp 16226 89
imp 16227 89
all 16228
imp 16229 89
imp 16230 89
all 16231
imp 16232 89
imp 16233 89
* 4961 4961
+ 16235 15723
+ 16236 15646
+ 16237 474
* 4895 4961
* 4961 4895
+ 16239 16240
+ 16241 15641
+ 16242 483
= 16238 16243
* 4961 4827
+ 16245 16160
* 4827 4961
+ 16247 16162
+ 16246 16248
+ 16249 15646
+ 16250 132
* 4961 3964
+ 16155 16252
* 3964 4961
+ 16254 16154
+ 16253 16255
+ 16256 15641
+ 16257 503
= 16251 16258
imp 16259 89
imp 16244 16260
imp 16261 89
* 483 4961
+ 16263 15755
+ 16264 15685
+ 16265 17
* 474 4961
+ 16267 15751
+ 16268 15680
+ 16269 117
= 16266 16270
* 503 4961
+ 16272 15765
+ 15671 16273
+ 16274 15685
+ 16275 1
* 132 4961
+ 16277 15760
+ 15675 16278
+ 16279 15680
+ 16280 5
= 16276 16281
imp 16282 89
imp 16271 16283
imp 16284 89
imp 16285 583
imp 16262 16286
imp 16234 16287
all 16288
all 16289
all 16290
all 16291
all 16292
all 16293
all 16294
+ 426 16213
v n44
+ 434 16297
= 16296 16298
+ 443 15705
= 441 16300
imp 16301 89
imp 16299 16302
imp 16303 89
imp 16304 89
all 16305
imp 16306 89
imp 16307 89
all 16308
imp 16309 89
imp 16310 89
all 16311
imp 16312 89
imp 16313 89
all 16314
imp 16315 89
imp 16316 89
* 5023 5023
+ 16318 16235
+ 15742 15740
+ 16319 16320
+ 16321 474
* 4961 5023
* 5023 4961
+ 16323 16324
+ 15723 480
+ 16325 16326
+ 16327 483
= 16322 16328
* 5023 4895
* 4961 468
+ 16330 16331
* 4895 5023
* 468 4961
+ 16333 16334
+ 16332 16335
+ 16336 16320
+ 16337 132
* 5023 468
+ 16240 16339
* 468 5023
+ 16341 16239
+ 16340 16342
+ 16343 16326
+ 16344 503
= 16338 16345
imp 16346 89
imp 16329 16347
imp 16348 89
* 483 5023
+ 16350 16267
+ 15765 513
+ 16351 16352
+ 16353 17
* 474 5023
+ 16355 16263
+ 15760 521
+ 16356 16357
+ 16358 117
= 16354 16359
+ 15751 527
* 503 5023
+ 16362 16277
+ 16361 16363
+ 16364 16352
+ 16365 1
+ 15755 536
* 132 5023
+ 16368 16272
+ 16367 16369
+ 16370 16357
+ 16371 5
= 16366 16372
imp 16373 89
imp 16360 16374
imp 16375 89
imp 16376 583
imp 16349 16377
imp 16317 16378
all 16379
all 16380
all 16381
all 16382
all 16383
all 16384
all 16385
all 16386
+ 426 16297
v n45
+ 434 16389
= 16388 16390
imp 16391 447
imp 16392 89
imp 16393 89
all 16394
imp 16395 89
imp 16396 89
all 16397
imp 16398 89
imp 16399 89
all 16400
imp 16401 89
imp 16402 89
all 16403
imp 16404 89
imp 16405 89
* 15622 15622
+ 16407 16318
+ 16408 472
+ 16409 474
* 5023 15622
* 15622 5023
+ 16411 16412
+ 16413 481
+ 16414 483
= 16410 16415
* 15622 469
+ 16417 16339
* 469 15622
+ 16419 16341
+ 16418 16420
+ 16421 472
+ 16422 132
* 5023 469
* 15622 468
+ 16424 16425
* 468 15622
* 469 5023
+ 16427 16428
+ 16426 16429
+ 16430 481
+ 16431 503
= 16423 16432
imp 16433 89
imp 16416 16434
imp 16435 89
* 483 15622
+ 16437 16355
+ 16438 514
+ 16439 17
* 474 15622
+ 16441 16350
+ 16442 522
+ 16443 117
= 16440 16444
* 503 15622
+ 16446 16368
+ 528 16447
+ 16448 514
+ 16449 1
* 132 15622
+ 16451 16362
+ 537 16452
+ 16453 522
+ 16454 5
= 16450 16455
imp 16456 89
imp 16445 16457
imp 16458 89
imp 16459 583
imp 16436 16460
imp 16406 16461
all 16462
all 16463
all 16464
all 16465
all 16466
all 16467
all 16468
all 16469
all 16470
v n46
+ 434 16472
= 428 16473
imp 16474 447
imp 16475 89
imp 16476 89
all 16477
imp 16478 89
imp 16479 89
all 16480
imp 16481 89
imp 16482 89
all 16483
imp 16484 89
imp 16485 89
all 16486
imp 16487 89
imp 16488 89
* 15705 15705
+ 16490 466
+ 16491 472
+ 16492 474
* 465 15705
* 15705 465
+ 16494 16495
+ 16496 481
+ 16497 483
= 16493 16498
* 15705 469
+ 16500 487
* 469 15705
+ 16502 490
+ 16501 16503
+ 16504 472
+ 16505 132
* 15705 468
+ 495 16507
* 468 15705
+ 16509 499
+ 16508 16510
+ 16511 481
+ 16512 503
= 16506 16513
imp 16514 89
imp 16499 16515
imp 16516 89
* 483 15705
+ 16518 510
+ 16519 514
+ 16520 17
* 474 15705
+ 16522 518
+ 16523 522
+ 16524 117
= 16521 16525
* 503 15705
+ 16527 530
+ 528 16528
+ 16529 514
+ 16530 1
* 132 15705
+ 16532 539
+ 537 16533
+ 16534 522
+ 16535 5
= 16531 16536
imp 16537 89
imp 16526 16538
imp 16539 89
imp 16540 583
imp 16517 16541
imp 16489 16542
all 16543
all 16544
all 16545
all 16546
all 16547
all 16548
all 16549
all 16550
all 16551
all 16552
spec 597 3647 2511
spec 16553 3570 16554
spec 16471 3497 16555
spec 16387 3426 16556
spec 16295 483 16557
spec 16211 474 16558
spec 16129 503 16559
spec 16055 132 16560
spec 15980 1747 16561
spec 15938 1745 16562
spec 15882 1752 16563
spec 15851 1750 16564
mp 15114 16565 2510
mp 15142 16566 2510
mp 15812 16567 2510
mp 2643 15803 16568
intro 16569
mp 2416 2510 2510
intro 16571
intro 16572
mp 2418 2510 16573
intro 16574
dne 16575
mp 2416 16570 16576
intro 16577
mp 2377 2510 2510
intro 16579
intro 16580
mp 2418 2510 16581
intro 16582
dne 16583
mp 2377 16578 16584
intro 16585
mp 2419 16586 2510
mp 2605 2510 16587
intro 16588
gen 16589
mp 2421 2510 16590
intro 16591
dne 16592
mp 2593 2510 16593
intro 16594
gen 16595
mp 2424 2510 16596
intro 16597
dne 16598
mp 2581 2510 16599
intro 16600
gen 16601
mp 2427 2510 16602
intro 16603
dne 16604
mp 2570 2510 16605
intro 16606
gen 16607
mp 2430 2510 16608
intro 16609
dne 16610
intro 16611
mp 2416 16612 16576
intro 16613
mp 2377 16614 16584
intro 16615
mp 2419 16616 2510
mp 2558 2510 16617
intro 16618
gen 16619
mp 2421 2510 16620
intro 16621
dne 16622
mp 2549 2510 16623
intro 16624
gen 16625
mp 2424 2510 16626
intro 16627
dne 16628
mp 2538 2510 16629
intro 16630
gen 16631
mp 2427 2510 16632
intro 16633
dne 16634
mp 2528 2510 16635
intro 16636
gen 16637
mp 2430 2510 16638
intro 16639
dne 16640
intro 16641
intro 16642
intro 16643
intro 16644
intro 16645
intro 16646
intro 16647
gen 16648
gen 16649
gen 16650
gen 16651
gen 16652
gen 16653
gen 16654
gen 16655
gen 16656
gen 16657
gen 16658
gen 16659
gen 16660
gen 16661
gen 16662
gen 16663
gen 16664
gen 16665
gen 16666
gen 16667
gen 16668
gen 16669
gen 16670
gen 16671
intro 16672
intro 16673
intro 16674
mp 2509 2517 16675
intro 16676
+ 474 1037
+ 548 1040
= 16678 16679
imp 16680 89
all 16681
imp 16682 89
imp 16683 89
all 16684
imp 16685 89
= 2900 1717
imp 16687 89
all 16688
imp 16689 89
imp 16690 89
all 16691
imp 16692 89
imp 16693 89
imp 16686 16694
imp 16695 89
+ 483 1037
+ 709 1040
= 16697 16698
imp 16699 89
all 16700
imp 16701 89
imp 16702 89
all 16703
imp 16704 89
imp 2296 89
imp 16705 16706
imp 16707 89
+ 468 1037
+ 708 1040
= 16709 16710
imp 16711 89
all 16712
imp 16713 89
imp 16714 89
all 16715
imp 16716 89
imp 16686 89
imp 16717 16718
imp 16719 89
+ 469 1037
+ 610 1040
= 16721 16722
imp 16723 89
all 16724
imp 16725 89
imp 16726 89
all 16727
imp 16728 89
imp 16705 89
imp 16729 16730
imp 16731 89
+ 9441 2269
+ 16733 1037
+ 9441 2264
+ 16735 0
+ 16736 1040
= 16734 16737
imp 16738 89
all 16739
imp 16740 89
imp 16741 89
all 16742
imp 16743 89
+ 5635 421
+ 2263 424
+ 16745 16746
+ 16747 483
+ 430 1037
+ 16745 16749
+ 16750 468
= 16748 16751
* 0 474
+ 16753 5718
* 222 132
+ 16755 421
+ 16754 16756
+ 16757 1037
+ 5635 2268
+ 16754 16759
+ 16760 17
+ 16761 1040
= 16758 16762
imp 16763 89
all 16764
imp 16765 89
imp 16766 89
all 16767
imp 16768 89
+ 465 1037
+ 469 17
+ 16771 1040
= 16770 16772
imp 16773 89
all 16774
imp 16775 89
imp 16776 89
all 16777
imp 16778 89
imp 16769 16779
imp 16752 16780
+ 16733 5
+ 16735 469
= 16782 16783
* 0 483
+ 16785 16753
* 222 503
+ 16787 5635
+ 16786 16788
+ 16789 1037
+ 5718 16755
+ 16786 16791
+ 16792 17
+ 16793 1040
= 16790 16794
imp 16795 89
all 16796
imp 16797 89
imp 16798 89
all 16799
imp 16800 89
= 2765 2872
imp 16802 89
all 16803
imp 16804 89
imp 16805 89
all 16806
imp 16807 89
imp 16801 16808
imp 16784 16809
all 16810
+ 16757 5
= 16812 16761
* 0 468
+ 16814 16785
* 222 474
+ 16816 5718
+ 16815 16817
+ 16818 1037
+ 16753 16787
+ 16815 16820
+ 16821 17
+ 16822 1040
= 16819 16823
imp 16824 89
all 16825
imp 16826 89
imp 16827 89
all 16828
imp 16829 89
imp 16830 2907
imp 16813 16831
all 16832
all 16833
+ 16789 5
= 16835 957
* 0 469
+ 16837 16814
* 222 483
+ 16839 16753
+ 16838 16840
+ 16841 1037
= 16842 1708
imp 16843 89
all 16844
imp 16845 89
imp 16846 89
all 16847
imp 16848 89
imp 16849 2907
imp 16836 16850
all 16851
all 16852
all 16853
= 16678 1708
imp 16855 89
all 16856
imp 16857 89
imp 16858 89
all 16859
imp 16860 89
imp 16861 2907
imp 2214 16862
all 16863
all 16864
all 16865
all 16866
spec 2239 222 2510
spec 16867 2257 16868
spec 16854 2260 16869
spec 16834 483 16870
spec 16811 474 16871
spec 16781 0 16872
mp 2262 16873 2510
+ 2269 1037
+ 2264 0
+ 16876 1040
= 16875 16877
imp 16878 89
all 16879
imp 16880 89
imp 16881 89
all 16882
imp 16883 89
+ 2256 2260
+ 2259 2257
= 16885 16886
+ 16746 16750
+ 16749 16747
= 16888 16889
+ 16756 1037
+ 16759 17
+ 16892 1040
= 16891 16893
imp 16894 89
all 16895
imp 16896 89
imp 16897 89
all 16898
imp 16899 89
imp 16900 16769
imp 16890 16901
+ 2269 5
+ 2264 16733
= 16903 16904
+ 16788 1037
+ 16791 17
+ 16907 1040
= 16906 16908
imp 16909 89
all 16910
imp 16911 89
imp 16912 89
all 16913
imp 16914 89
= 16790 2872
imp 16916 89
all 16917
imp 16918 89
imp 16919 89
all 16920
imp 16921 89
imp 16915 16922
imp 16905 16923
all 16924
+ 16756 5
= 16926 16892
+ 16817 1037
+ 16820 17
+ 16929 1040
= 16928 16930
imp 16931 89
all 16932
imp 16933 89
imp 16934 89
all 16935
imp 16936 89
imp 16937 2907
imp 16927 16938
all 16939
all 16940
+ 16788 5
= 16942 957
+ 16840 1037
= 16944 1708
imp 16945 89
all 16946
imp 16947 89
imp 16948 89
all 16949
imp 16950 89
imp 16951 2907
imp 16943 16952
all 16953
all 16954
all 16955
spec 16867 2256 16868
spec 16956 2259 16957
spec 16941 2257 16958
spec 16925 2260 16959
spec 16902 0 16960
= 16888 1
+ 5 5
+ 5 16963
+ 1 16964
+ 1 16965
+ 1 16966
= 1 16889
= 16889 1
+ 1 1
+ 1 16970
+ 16971 16964
+ 17 17
+ 17 16973
+ 16964 16974
= 16975 1
+ 16970 16964
+ 1 16977
+ 16963 16974
+ 5 16979
= 16980 8
+ 16963 1
+ 5 8
= 16982 16983
spec 23 1 2510
spec 22 1 16985
spec 16984 16964 16986
refl 16978
law 16988
subst 16981 16977 16966 16987 16989
+ 16964 1
+ 5 16982
= 16991 16992
spec 22 16970 16985
spec 16993 16964 16994
subst 16976 16978 16967 16990 16995
+ 16971 2257
+ 16964 16747
= 16998 16991
= 16747 1
+ 0 16964
spec 3 16964 2510
+ 0 2256
+ 0 16746
= 17004 2
= 16746 1
+ 16964 0
add0 16964
law 17008
+ 16964 48
+ 16974 424
+ 16974 1
= 17011 17012
spec 49 1 2510
refl 17010
law 17015
subst 17013 48 0 17014 17016
+ 1 424
= 16746 17018
= 2263 1
* 6928 5
* 6928 17
= 17022 1
* 6927 5
+ 432 17024
* 6927 17
+ 422 17026
= 17027 1
+ 5 17024
+ 17 17026
= 17030 25
= 17026 1
+ 432 432
+ 422 422
= 17034 1
+ 5 432
+ 17 422
= 17037 25
spec 56 5 2510
refl 17036
law 17040
subst 17038 432 5 17039 17041
+ 1 422
= 17034 17043
refl 17033
law 17045
subst 17044 432 5 17039 17046
subst 17035 17036 16963 17042 17047
spec 7479 5 7485
subst 17032 17033 16963 17048 17049
refl 17029
law 17051
subst 17031 17024 16963 17050 17052
+ 1 17026
= 17027 17054
refl 17025
law 17056
subst 17055 432 5 17039 17057
subst 17028 17029 16964 17053 17058
spec 7500 5 7501
subst 17023 17025 16964 17059 17060
* 1 17
= 2263 17062
refl 1037
law 17064
subst 17063 222 6928 6997 17065
subst 17020 17021 16964 17061 17066
refl 2256
law 17068
subst 17019 1037 16964 17067 17069
subst 17006 17010 17007 17017 17070
subst 17006 17007 16964 17009 17071
refl 17003
law 17073
subst 17005 2256 16964 17072 17074
+ 1 16746
= 16747 17076
= 16745 1
+ 0 430
+ 0 421
= 17080 2
spec 49 17 2510
refl 17079
law 17083
subst 17081 430 0 17082 17084
+ 1 421
= 16745 17086
spec 49 117 2510
refl 1551
law 17089
subst 17087 421 0 17088 17090
subst 17078 17079 7098 17085 17091
subst 17078 7098 0 7100 17092
refl 2257
law 17094
subst 17077 1551 0 17093 17095
subst 17000 17003 17001 17075 17096
subst 17000 17001 16964 17002 17097
refl 16997
law 17099
subst 16999 2257 16964 17098 17100
+ 1 16747
= 16889 17102
= 16749 1
+ 0 16971
spec 3 16971 2510
+ 0 1037
= 17107 2
= 1037 1
= 17021 1
= 17025 1
+ 1 7477
= 17029 8
= 17024 1
= 17033 1
+ 1 55
= 17036 8
spec 56 1 2510
refl 17116
law 17119
subst 17117 55 1 17118 17120
+ 1 432
= 17033 17122
refl 7478
law 17124
subst 17123 55 1 17118 17125
subst 17115 17116 16970 17121 17126
spec 7479 1 7485
subst 17114 7478 16970 17127 17128
refl 17112
law 17130
subst 17113 7477 16970 17129 17131
+ 1 17024
= 17025 17133
refl 7499
law 17135
subst 17134 55 1 17118 17136
subst 17111 17112 16971 17132 17137
spec 7500 1 7501
subst 17110 7499 16971 17138 17139
= 1037 64
refl 1040
law 17142
subst 17141 222 6928 6997 17143
subst 17109 7498 16971 17140 17144
refl 2731
law 17146
subst 17108 1040 16971 17145 17147
+ 1 1037
= 16749 17149
spec 49 5 2510
refl 2259
law 17152
subst 17150 424 0 17151 17153
subst 17104 2731 17105 17148 17154
subst 17104 17105 16971 17106 17155
refl 16886
law 17157
subst 17103 2259 16971 17156 17158
subst 16969 16997 16972 17101 17159
subst 16969 16972 16967 16996 17160
subst 16968 16886 16967 17161 17158
+ 16964 16971
+ 16974 16964
= 17164 1
+ 1 16963
+ 1 17166
+ 1 17167
+ 5 17168
+ 5 16973
+ 5 17170
+ 5 17171
+ 17 17172
= 17173 1
+ 5 17167
+ 1 17175
+ 17 17171
+ 5 17177
= 17178 8
= 17177 1
+ 5 17166
+ 1 17181
+ 17 17170
+ 5 17183
= 17184 8
+ 117 8
+ 5 118
= 17186 17187
all 17188
spec 34 5 2510
spec 17189 1 17190
spec 32 16963 17191
refl 17182
law 17193
subst 17185 17181 16965 17192 17194
spec 32 17166 17191
subst 17180 17182 16966 17195 17196
refl 17176
law 17198
subst 17179 17175 16966 17197 17199
spec 32 17167 17191
subst 17174 17176 16967 17200 17201
+ 16963 16971
+ 5 17203
+ 16973 16964
+ 17 17205
= 17206 25
= 17205 1
+ 1 13
+ 1 17209
+ 5 17210
+ 5 17
+ 5 17212
+ 5 17213
+ 17 17214
= 17215 1
+ 5 17209
+ 1 17217
+ 17 17213
+ 5 17219
= 17220 8
= 17219 1
+ 5 13
+ 1 17223
+ 17 17212
+ 5 17225
= 17226 8
spec 32 5 17191
refl 17224
law 17229
subst 17227 17223 17166 17228 17230
spec 32 13 17191
subst 17222 17224 17167 17231 17232
refl 17218
law 17234
subst 17221 17217 17167 17233 17235
spec 32 17209 17191
subst 17216 17218 17168 17236 17237
+ 5 16971
+ 5 17239
+ 17 16964
+ 17 17241
= 17242 25
= 17241 1
+ 5 16970
+ 1 17245
+ 17 16963
+ 5 17247
= 17248 8
= 17247 1
+ 1 8
+ 5 18
= 17252 8
= 25 42
spec 15 5 2510
spec 17254 1 17255
refl 17251
law 17257
subst 17253 8 13 17256 17258
spec 32 1 17191
subst 17250 17251 17209 17259 17260
refl 17246
law 17262
subst 17249 17245 17209 17261 17263
spec 32 16970 17191
subst 17244 17246 17210 17264 17265
refl 17240
law 17267
subst 17243 17239 17210 17266 17268
+ 16973 1
+ 17 25
= 17270 17271
= 164 17186
all 17273
spec 23 5 2510
spec 17274 5 17275
spec 17272 16971 17276
subst 17208 17240 17211 17269 17277
subst 17208 17211 17168 17238 17278
refl 17204
law 17280
subst 17207 17203 17168 17279 17281
+ 17 17270
= 17012 17283
spec 17274 16963 17275
spec 17284 16971 17285
subst 17165 17204 17169 17282 17286
subst 17165 17169 16967 17202 17287
+ 16964 2260
+ 16974 16750
= 17290 17012
= 16750 1
+ 0 2259
+ 0 16749
= 17294 2
refl 17293
law 17296
subst 17295 2259 16971 17156 17297
+ 1 16749
= 16750 17299
refl 2260
law 17301
subst 17300 1551 0 17093 17302
subst 17292 17293 17105 17298 17303
subst 17292 17105 16971 17106 17304
refl 17289
law 17306
subst 17291 2260 16971 17305 17307
+ 1 16750
= 16888 17309
refl 16885
law 17311
subst 17310 2256 16964 17072 17312
subst 16962 17289 17163 17308 17313
subst 16962 17163 16967 17288 17314
subst 16962 16967 16886 17162 17315
mp 16887 16961 17316
+ 16755 430
+ 17318 1037
+ 5635 2263
+ 17320 0
+ 17321 1040
= 17319 17322
imp 17323 89
all 17324
imp 17325 89
imp 17326 89
all 17327
imp 17328 89
all 16884
spec 2254 222 2510
spec 17330 5 17331
spec 17329 1 17332
mp 16884 17317 17333
mp 16744 16874 17334
mp 16729 2510 17335
+ 1551 16791
+ 17337 2269
+ 17338 1037
+ 1551 16788
+ 17340 2264
+ 17341 0
+ 17342 1040
= 17339 17343
imp 17344 89
all 17345
imp 17346 89
imp 17347 89
all 17348
imp 17349 89
+ 430 424
+ 17351 16759
+ 17352 16746
+ 17353 503
+ 17351 16756
+ 17355 16749
+ 17356 474
= 17354 17357
+ 16745 16820
+ 17359 16756
+ 17360 1037
+ 16745 16817
+ 17362 16759
+ 17363 17
+ 17364 1040
= 17361 17365
imp 17366 89
all 17367
imp 17368 89
imp 17369 89
all 17370
imp 17371 89
+ 685 1040
= 16709 17373
imp 17374 89
all 17375
imp 17376 89
imp 17377 89
all 17378
imp 17379 89
imp 17372 17380
imp 17358 17381
+ 17338 5
+ 17341 483
= 17383 17384
+ 16785 16816
+ 9441 17386
+ 17387 16788
+ 17388 1037
+ 9441 16840
+ 17390 16791
+ 17391 17
+ 17392 1040
= 17389 17393
imp 17394 89
all 17395
imp 17396 89
imp 17397 89
all 17398
imp 17399 89
= 16721 2872
imp 17401 89
all 17402
imp 17403 89
imp 17404 89
all 17405
imp 17406 89
imp 17400 17407
imp 17385 17408
all 17409
+ 17360 5
= 17411 17364
+ 16814 16839
+ 16754 17413
+ 17414 16817
+ 17415 1037
* 222 468
+ 17417 16785
+ 16754 17418
+ 17419 16820
+ 17420 17
+ 17421 1040
= 17416 17422
imp 17423 89
all 17424
imp 17425 89
imp 17426 89
all 17427
imp 17428 89
imp 17429 2907
imp 17412 17430
all 17431
all 17432
+ 17388 5
= 17434 957
+ 16837 17417
+ 16786 17436
+ 17437 16840
+ 17438 1037
= 17439 1708
imp 17440 89
all 17441
imp 17442 89
imp 17443 89
all 17444
imp 17445 89
imp 17446 2907
imp 17435 17447
all 17448
all 17449
all 17450
spec 16867 2266 16868
spec 17451 2271 17452
spec 17433 503 17453
spec 17410 132 17454
spec 17382 0 17455
mp 2273 17456 2510
* 222 1248
* 0 1250
+ 17458 17459
+ 17460 1037
* 0 1248
* 222 1250
+ 17462 17463
+ 17464 0
+ 17465 1040
= 17461 17466
imp 17467 89
all 17468
imp 17469 89
imp 17470 89
all 17471
imp 17472 89
* 222 17212
+ 1 117
* 0 17475
+ 17474 17476
+ 17477 2271
* 0 17212
* 222 17475
+ 17479 17480
+ 17481 2266
= 17478 17482
* 222 904
+ 5 132
* 0 17485
+ 17484 17486
+ 17487 17356
* 0 904
* 222 17485
+ 17489 17490
+ 17491 17353
= 17488 17492
+ 132 503
* 222 17494
* 0 1297
+ 17495 17496
+ 17497 1037
* 0 17494
* 222 1297
+ 17499 17500
+ 17501 17
+ 17502 1040
= 17498 17503
imp 17504 89
all 17505
imp 17506 89
imp 17507 89
all 17508
imp 17509 89
imp 17510 17372
imp 17493 17511
+ 17460 5
+ 17464 17338
= 17513 17514
+ 503 474
* 222 17516
+ 132 483
* 0 17518
+ 17517 17519
+ 17520 1037
* 0 17516
* 222 17518
+ 17522 17523
+ 17524 17
+ 17525 1040
= 17521 17526
imp 17527 89
all 17528
imp 17529 89
imp 17530 89
all 17531
imp 17532 89
= 17389 2872
imp 17534 89
all 17535
imp 17536 89
imp 17537 89
all 17538
imp 17539 89
imp 17533 17540
imp 17515 17541
all 17542
+ 17497 5
= 17544 17502
+ 474 483
* 222 17546
* 0 1286
+ 17547 17548
+ 17549 1037
* 0 17546
* 222 1286
+ 17551 17552
+ 17553 17
+ 17554 1040
= 17550 17555
imp 17556 89
all 17557
imp 17558 89
imp 17559 89
all 17560
imp 17561 89
imp 17562 2907
imp 17545 17563
all 17564
all 17565
+ 17520 5
= 17567 957
+ 483 468
* 222 17569
+ 474 469
* 0 17571
+ 17570 17572
+ 17573 1037
= 17574 1708
imp 17575 89
all 17576
imp 17577 89
imp 17578 89
all 17579
imp 17580 89
imp 17581 2907
imp 17568 17582
all 17583
all 17584
all 17585
spec 16867 17477 16868
spec 17586 17481 17587
spec 17566 2266 17588
spec 17543 2271 17589
spec 17512 0 17590
= 17488 1
+ 117 117
+ 117 17593
+ 17 17594
+ 17 17595
+ 17 17596
+ 5 17597
+ 5 17598
+ 5 17599
+ 1 17600
+ 1 17601
+ 1 17602
= 1 17492
= 17492 1
+ 1 17594
+ 1 17606
+ 1 17607
+ 5 16974
+ 5 17609
+ 5 17610
+ 17608 17611
+ 132 132
+ 132 17613
+ 5 17614
+ 5 17615
+ 5 17616
+ 17617 17597
= 17618 1
+ 17607 17611
+ 1 17620
+ 17616 17597
+ 5 17622
= 17623 8
= 17622 1
+ 17606 17611
+ 1 17626
+ 17615 17597
+ 5 17628
= 17629 8
= 17628 1
+ 17594 17611
+ 1 17632
+ 17614 17597
+ 5 17634
= 17635 8
= 17634 1
+ 17 17593
+ 17 17638
+ 17 17639
+ 5 17640
+ 5 17641
+ 5 17642
+ 117 17643
+ 117 17613
+ 117 17645
+ 117 17646
+ 17 17647
+ 17 17648
+ 17 17649
+ 132 17650
= 17651 1
+ 117 17642
+ 5 17653
+ 132 17649
+ 17 17655
= 17656 25
= 17655 1
+ 117 17641
+ 5 17659
+ 132 17648
+ 17 17661
= 17662 25
= 17661 1
+ 117 17640
+ 5 17665
+ 132 17647
+ 17 17667
= 17668 25
= 17667 1
+ 117 17639
+ 17 17671
+ 132 17646
+ 117 17673
= 17674 118
= 17673 1
+ 117 17638
+ 17 17677
+ 132 17645
+ 117 17679
= 17680 118
+ 132 118
+ 117 133
= 17682 17683
+ 503 8
+ 5 688
= 17685 17686
all 17687
spec 34 117 2510
spec 17688 17 17689
spec 17684 17593 17690
refl 17678
law 17692
subst 17681 17677 17595 17691 17693
spec 17684 17638 17690
subst 17676 17678 17596 17694 17695
refl 17672
law 17697
subst 17675 17671 17596 17696 17698
spec 17684 17639 17690
subst 17670 17672 17597 17699 17700
refl 17666
law 17702
subst 17669 17665 17597 17701 17703
+ 132 25
+ 17 133
= 17705 17706
spec 17688 5 17689
spec 17707 17640 17708
subst 17664 17666 17598 17704 17709
refl 17660
law 17711
subst 17663 17659 17598 17710 17712
spec 17707 17641 17708
subst 17658 17660 17599 17713 17714
refl 17654
law 17716
subst 17657 17653 17599 17715 17717
spec 17707 17642 17708
subst 17652 17654 17600 17718 17719
+ 17593 17611
+ 117 17721
+ 17613 17597
+ 132 17723
= 17724 133
= 17723 1
+ 17 904
+ 17 17727
+ 5 17728
+ 5 17729
+ 5 17730
+ 117 17731
+ 117 1248
+ 117 17733
+ 17 17734
+ 17 17735
+ 17 17736
+ 132 17737
= 17738 1
+ 117 17730
+ 5 17740
+ 132 17736
+ 17 17742
= 17743 25
= 17742 1
+ 117 17729
+ 5 17746
+ 132 17735
+ 17 17748
= 17749 25
= 17748 1
+ 117 17728
+ 5 17752
+ 132 17734
+ 17 17754
= 17755 25
= 17754 1
+ 117 17727
+ 17 17758
+ 132 17733
+ 117 17760
= 17761 118
= 17760 1
+ 117 904
+ 17 17764
+ 132 1248
+ 117 17766
= 17767 118
spec 17684 117 17690
refl 17765
law 17770
subst 17768 17764 17638 17769 17771
spec 17684 904 17690
subst 17763 17765 17639 17772 17773
refl 17759
law 17775
subst 17762 17758 17639 17774 17776
spec 17684 17727 17690
subst 17757 17759 17640 17777 17778
refl 17753
law 17780
subst 17756 17752 17640 17779 17781
spec 17707 17728 17708
subst 17751 17753 17641 17782 17783
refl 17747
law 17785
subst 17750 17746 17641 17784 17786
spec 17707 17729 17708
subst 17745 17747 17642 17787 17788
refl 17741
law 17790
subst 17744 17740 17642 17789 17791
spec 17707 17730 17708
subst 17739 17741 17643 17792 17793
+ 117 17611
+ 117 17795
+ 132 17597
+ 132 17797
= 17798 133
= 17797 1
+ 117 17610
+ 5 17801
+ 132 17596
+ 17 17803
= 17804 25
= 17803 1
+ 117 17609
+ 5 17807
+ 132 17595
+ 17 17809
= 17810 25
= 17809 1
+ 117 16974
+ 5 17813
+ 132 17594
+ 17 17815
= 17816 25
= 17815 1
+ 117 16973
+ 17 17819
+ 132 17593
+ 117 17821
= 17822 118
= 17821 1
+ 17 957
+ 117 1039
= 17826 118
+ 1 132
= 133 17828
spec 15 117 2510
spec 17829 17 17830
refl 17825
law 17832
subst 17827 957 904 17831 17833
spec 17684 17 17690
subst 17824 17825 17727 17834 17835
refl 17820
law 17837
subst 17823 17819 17727 17836 17838
spec 17684 16973 17690
subst 17818 17820 17728 17839 17840
refl 17814
law 17842
subst 17817 17813 17728 17841 17843
spec 17707 16974 17708
subst 17812 17814 17729 17844 17845
refl 17808
law 17847
subst 17811 17807 17729 17846 17848
spec 17707 17609 17708
subst 17806 17808 17730 17849 17850
refl 17802
law 17852
subst 17805 17801 17730 17851 17853
spec 17707 17610 17708
subst 17800 17802 17731 17854 17855
refl 17796
law 17857
subst 17799 17795 17731 17856 17858
+ 17613 1
+ 132 133
= 17860 17861
+ 503 5
+ 17863 1
= 17864 17685
all 17865
spec 23 117 2510
spec 17866 117 17867
spec 17862 17611 17868
subst 17726 17796 17732 17859 17869
subst 17726 17732 17643 17794 17870
refl 17722
law 17872
subst 17725 17721 17643 17871 17873
+ 17614 1
+ 132 17860
= 17875 17876
spec 17866 17593 17867
spec 17877 17611 17878
subst 17637 17722 17644 17874 17879
subst 17637 17644 17600 17720 17880
refl 17633
law 17882
subst 17636 17632 17600 17881 17883
+ 17615 1
+ 5 17875
= 17885 17886
spec 22 17594 16985
spec 17887 17611 17888
subst 17631 17633 17601 17884 17889
refl 17627
law 17891
subst 17630 17626 17601 17890 17892
+ 17616 1
+ 5 17885
= 17894 17895
spec 22 17606 16985
spec 17896 17611 17897
subst 17625 17627 17602 17893 17898
refl 17621
law 17900
subst 17624 17620 17602 17899 17901
+ 17617 1
+ 5 17894
= 17903 17904
spec 22 17607 16985
spec 17905 17611 17906
subst 17619 17621 17603 17902 17907
+ 17608 2266
+ 17617 17353
= 17910 17903
= 17353 1
+ 17594 16974
= 17913 1
= 17665 1
= 17672 25
= 17671 1
= 17678 25
+ 117 25
+ 17 118
= 17919 17920
+ 132 8
+ 5 133
= 17922 17923
all 17924
spec 34 17 2510
spec 17925 5 17926
spec 17921 16973 17927
refl 17184
law 17929
subst 17918 17183 17609 17928 17930
spec 17921 17170 17927
subst 17917 17184 17610 17931 17932
refl 17178
law 17934
subst 17916 17177 17610 17933 17935
spec 17921 17171 17927
subst 17915 17178 17611 17936 17937
+ 17593 16974
+ 117 17939
= 17940 118
= 17939 1
= 17752 1
= 17759 25
= 17758 1
= 17765 25
spec 17921 17 17927
refl 17226
law 17948
subst 17946 17225 17170 17947 17949
spec 17921 17212 17927
subst 17945 17226 17171 17950 17951
refl 17220
law 17953
subst 17944 17219 17171 17952 17954
spec 17921 17213 17927
subst 17943 17220 17172 17955 17956
+ 117 17813
= 17958 118
= 17813 1
= 17820 25
= 17819 1
= 17825 25
= 118 17475
spec 15 17 2510
spec 17964 5 17965
refl 17252
law 17967
subst 17963 18 17212 17966 17968
spec 17921 5 17927
subst 17962 17252 17213 17969 17970
refl 17248
law 17972
subst 17961 17247 17213 17971 17973
spec 17921 16963 17927
subst 17960 17248 17214 17974 17975
refl 17242
law 17977
subst 17959 17241 17214 17976 17978
+ 17593 1
+ 117 118
= 17980 17981
+ 689 1
= 17983 17922
all 17984
spec 23 17 2510
spec 17985 17 17986
spec 17982 16964 17987
subst 17942 17242 17215 17979 17988
subst 17942 17215 17172 17957 17989
refl 17206
law 17991
subst 17941 17205 17172 17990 17992
+ 17594 1
+ 117 17980
= 17994 17995
spec 17985 16973 17986
spec 17996 16964 17997
subst 17914 17206 17173 17993 17998
subst 17914 17173 17611 17938 17999
+ 16974 2256
+ 17594 16746
= 18002 17994
refl 18001
law 18004
subst 18003 2256 16964 17072 18005
= 17353 17076
= 17352 1
+ 0 16974
spec 3 16974 2510
+ 0 2264
+ 0 16759
= 18012 2
= 16759 1
+ 0 2263
+ 0 2268
= 18016 2
= 2268 1
* 6928 117
= 18019 1
* 6927 117
+ 429 18021
= 18022 1
+ 117 18021
= 18024 118
= 18021 1
+ 429 429
= 18027 1
+ 117 429
= 18029 118
spec 56 17 2510
refl 17037
law 18032
subst 18030 422 17 18031 18033
+ 1 429
= 18027 18035
refl 17034
law 18037
subst 18036 422 17 18031 18038
subst 18028 17037 16973 18034 18039
spec 7479 17 7485
subst 18026 17034 16973 18040 18041
refl 17030
law 18043
subst 18025 17026 16973 18042 18044
+ 1 18021
= 18022 18046
refl 17027
law 18048
subst 18047 422 17 18031 18049
subst 18023 17030 16974 18045 18050
spec 7500 17 7501
subst 18020 17027 16974 18051 18052
* 1 117
= 2268 18054
refl 2263
law 18056
subst 18055 222 6928 6997 18057
subst 18018 17022 16974 18053 18058
refl 18015
law 18060
subst 18017 2263 16974 18059 18061
+ 1 2268
= 16759 18063
refl 2264
law 18065
subst 18064 421 0 17088 18066
subst 18014 18015 18009 18062 18067
subst 18014 18009 16974 18010 18068
refl 18011
law 18070
subst 18013 2264 16974 18069 18071
+ 1 16759
= 17352 18073
= 17351 1
+ 0 48
+ 0 424
= 18077 2
refl 18076
law 18079
subst 18078 48 0 17014 18080
= 17351 17018
refl 1543
law 18083
subst 18082 424 0 17151 18084
subst 18075 18076 7098 18081 18085
subst 18075 7098 0 7100 18086
refl 2265
law 18088
subst 18074 1543 0 18087 18089
subst 18008 18011 18009 18072 18090
subst 18008 18009 16974 18010 18091
refl 2266
law 18093
subst 18007 2265 16974 18092 18094
subst 17912 18001 17164 18006 18095
subst 17912 17164 17611 18000 18096
refl 17909
law 18098
subst 17911 2266 17611 18097 18099
+ 1 17353
= 17492 18101
= 17491 1
+ 0 17608
spec 3 17608 2510
+ 0 17480
+ 0 17490
= 18107 2
= 17490 1
* 6928 17475
* 6928 17485
= 18111 1
+ 1 17593
+ 1 18113
+ 17475 18114
+ 5 17613
+ 5 18116
+ 17485 18117
= 18118 1
+ 117 18114
+ 1 18120
+ 132 18117
+ 5 18122
= 18123 8
= 18122 1
+ 117 18113
+ 1 18126
+ 132 18116
+ 5 18128
= 18129 8
spec 17688 1 17689
spec 17924 17593 18131
refl 18127
law 18133
subst 18130 18126 17606 18132 18134
spec 17924 18113 18131
subst 18125 18127 17607 18135 18136
refl 18121
law 18138
subst 18124 18120 17607 18137 18139
+ 17485 1
= 18141 17923
spec 22 117 16985
spec 18142 18114 18143
subst 18119 18121 17608 18140 18144
* 51 17475
* 6927 17475
+ 18146 18147
* 51 17485
* 6927 17485
+ 18149 18150
= 18151 1
+ 17475 18147
+ 17485 18150
= 18154 18141
= 18150 1
+ 17475 17475
+ 17485 17485
= 18158 1
+ 117 17475
+ 1 18160
+ 132 17485
+ 5 18162
= 18163 8
spec 17924 117 18131
refl 18161
law 18166
subst 18164 18160 18113 18165 18167
spec 18142 17475 18143
subst 18159 18161 18114 18168 18169
+ 18146 18146
+ 18149 18149
= 18172 1
+ 17475 18146
+ 17485 18149
= 18175 18141
= 18149 1
+ 55 429
+ 432 5640
= 18179 1
+ 5 5640
= 18181 8
spec 56 117 2510
refl 18035
law 18184
subst 18182 429 117 18183 18185
+ 1 5640
= 18179 18187
refl 18178
law 18189
subst 18188 55 1 17118 18190
subst 18180 18035 17475 18186 18191
spec 7193 1 7194
spec 7192 117 18193
subst 18177 18178 17475 18192 18194
refl 18174
law 18196
subst 18176 18146 17475 18195 18197
+ 1 18149
= 18172 18199
refl 18171
law 18201
subst 18200 18146 17475 18195 18202
subst 18173 18174 18157 18198 18203
spec 7479 17475 7485
subst 18156 18171 18157 18204 18205
subst 18156 18157 18114 18170 18206
refl 18153
law 18208
subst 18155 18147 18114 18207 18209
+ 1 18150
= 18151 18211
refl 18148
law 18213
subst 18212 18146 17475 18195 18214
subst 18152 18153 18115 18210 18215
spec 7500 17475 7501
subst 18112 18148 18115 18216 18217
subst 18112 18115 17608 18145 18218
* 1 17485
= 17490 18220
refl 17480
law 18222
subst 18221 222 6928 6997 18223
subst 18109 18110 17608 18219 18224
refl 18106
law 18226
subst 18108 17480 17608 18225 18227
+ 1 17490
= 17491 18229
spec 49 17212 2510
refl 17481
law 18232
subst 18230 17479 0 18231 18233
subst 18103 18106 18104 18228 18234
subst 18103 18104 17608 18105 18235
refl 17482
law 18237
subst 18102 17481 17608 18236 18238
subst 17605 17909 17612 18100 18239
subst 17605 17612 17603 17908 18240
subst 17604 17482 17603 18241 18238
+ 17611 17608
+ 17597 17617
= 18244 1
+ 1 17599
+ 1 18246
+ 1 18247
+ 5 18248
+ 117 17614
+ 117 18250
+ 117 18251
+ 17 18252
+ 17 18253
+ 5 18254
+ 5 18255
+ 5 18256
+ 17 18257
= 18258 1
+ 5 18247
+ 1 18260
+ 17 18256
+ 5 18262
= 18263 8
= 18262 1
+ 5 18246
+ 1 18266
+ 17 18255
+ 5 18268
= 18269 8
spec 32 17599 17191
refl 18267
law 18272
subst 18270 18266 17601 18271 18273
spec 32 18246 17191
subst 18265 18267 17602 18274 18275
refl 18261
law 18277
subst 18264 18260 17602 18276 18278
spec 32 18247 17191
subst 18259 18261 17603 18279 18280
+ 17610 17608
+ 5 18282
+ 17596 17617
+ 17 18284
= 18285 25
= 18284 1
+ 1 17598
+ 1 18288
+ 1 18289
+ 5 18290
+ 5 18253
+ 5 18292
+ 5 18293
+ 17 18294
= 18295 1
+ 5 18289
+ 1 18297
+ 17 18293
+ 5 18299
= 18300 8
= 18299 1
+ 5 18288
+ 1 18303
+ 17 18292
+ 5 18305
= 18306 8
spec 32 17598 17191
refl 18304
law 18309
subst 18307 18303 18246 18308 18310
spec 32 18288 17191
subst 18302 18304 18247 18311 18312
refl 18298
law 18314
subst 18301 18297 18247 18313 18315
spec 32 18289 17191
subst 18296 18298 18248 18316 18317
+ 17609 17608
+ 5 18319
+ 17595 17617
+ 17 18321
= 18322 25
= 18321 1
+ 1 17597
+ 1 18325
+ 1 18326
+ 5 18327
+ 5 18252
+ 5 18329
+ 5 18330
+ 17 18331
= 18332 1
+ 5 18326
+ 1 18334
+ 17 18330
+ 5 18336
= 18337 8
= 18336 1
+ 5 18325
+ 1 18340
+ 17 18329
+ 5 18342
= 18343 8
spec 32 17597 17191
refl 18341
law 18346
subst 18344 18340 18288 18345 18347
spec 32 18325 17191
subst 18339 18341 18289 18348 18349
refl 18335
law 18351
subst 18338 18334 18289 18350 18352
spec 32 18326 17191
subst 18333 18335 18290 18353 18354
+ 16974 17608
+ 5 18356
+ 17594 17617
+ 17 18358
= 18359 25
= 18358 1
+ 1 17596
+ 1 18362
+ 1 18363
+ 17 18364
+ 5 18251
+ 5 18366
+ 5 18367
+ 117 18368
= 18369 1
+ 17 18363
+ 1 18371
+ 117 18367
+ 5 18373
= 18374 8
= 18373 1
+ 17 18362
+ 1 18377
+ 117 18366
+ 5 18379
= 18380 8
spec 17925 1 17926
spec 17188 17596 18382
refl 18378
law 18384
subst 18381 18377 18325 18383 18385
spec 17188 18362 18382
subst 18376 18378 18326 18386 18387
refl 18372
law 18389
subst 18375 18371 18326 18388 18390
spec 17188 18363 18382
subst 18370 18372 18327 18391 18392
+ 16973 17608
+ 17 18394
+ 17593 17617
+ 117 18396
= 18397 118
= 18396 1
+ 1 17595
+ 1 18400
+ 1 18401
+ 17 18402
+ 5 18250
+ 5 18404
+ 5 18405
+ 117 18406
= 18407 1
+ 17 18401
+ 1 18409
+ 117 18405
+ 5 18411
= 18412 8
= 18411 1
+ 17 18400
+ 1 18415
+ 117 18404
+ 5 18417
= 18418 8
spec 17188 17595 18382
refl 18416
law 18421
subst 18419 18415 18362 18420 18422
spec 17188 18400 18382
subst 18414 18416 18363 18423 18424
refl 18410
law 18426
subst 18413 18409 18363 18425 18427
spec 17188 18401 18382
subst 18408 18410 18364 18428 18429
+ 17 17608
+ 17 18431
+ 117 17617
+ 117 18433
= 18434 118
= 18433 1
+ 17 17607
+ 1 18437
+ 117 17616
+ 5 18439
= 18440 8
= 18439 1
+ 17 17606
+ 1 18443
+ 117 17615
+ 5 18445
= 18446 8
spec 17188 17594 18382
refl 18444
law 18449
subst 18447 18443 18400 18448 18450
spec 17188 17606 18382
subst 18442 18444 18401 18451 18452
refl 18438
law 18454
subst 18441 18437 18401 18453 18455
spec 17188 17607 18382
subst 18436 18438 18402 18456 18457
refl 18432
law 18459
subst 18435 18431 18402 18458 18460
spec 17982 17608 17987
subst 18399 18432 18403 18461 18462
subst 18399 18403 18364 18430 18463
refl 18395
law 18465
subst 18398 18394 18364 18464 18466
spec 17996 17608 17997
subst 18361 18395 18365 18467 18468
subst 18361 18365 18327 18393 18469
refl 18357
law 18471
subst 18360 18356 18327 18470 18472
+ 17595 1
+ 17 17994
= 18474 18475
spec 17274 16974 17275
spec 18476 17608 18477
subst 18324 18357 18328 18473 18478
subst 18324 18328 18290 18355 18479
refl 18320
law 18481
subst 18323 18319 18290 18480 18482
+ 17596 1
+ 17 18474
= 18484 18485
spec 17274 17609 17275
spec 18486 17608 18487
subst 18287 18320 18291 18483 18488
subst 18287 18291 18248 18318 18489
refl 18283
law 18491
subst 18286 18282 18248 18490 18492
+ 17597 1
+ 17 18484
= 18494 18495
spec 17274 17610 17275
spec 18496 17608 18497
subst 18245 18283 18249 18493 18498
subst 18245 18249 17603 18281 18499
+ 17611 2271
+ 17597 17356
= 18502 18494
= 17356 1
+ 17594 16971
+ 17614 16964
= 18506 1
+ 1 18114
+ 117 18508
+ 5 18117
+ 132 18510
= 18511 1
spec 17924 18114 18131
subst 18512 18121 17608 18140 18513
+ 17593 16971
+ 117 18515
+ 17613 16964
+ 132 18517
= 18518 133
= 18517 1
+ 1 17475
+ 1 18521
+ 117 18522
+ 5 17485
+ 5 18524
+ 132 18525
= 18526 1
+ 117 18521
+ 1 18528
+ 132 18524
+ 5 18530
= 18531 8
= 18530 1
spec 17924 17475 18131
subst 18533 18161 18114 18168 18534
refl 18529
law 18536
subst 18532 18528 18114 18535 18537
spec 17924 18521 18131
subst 18527 18529 18508 18538 18539
+ 117 16971
+ 117 18541
+ 132 16964
+ 132 18543
= 18544 133
= 18543 1
+ 117 16970
+ 1 18547
+ 132 16963
+ 5 18549
= 18550 8
= 18549 1
+ 1 118
+ 5 689
= 18554 8
spec 17829 1 17830
refl 18553
law 18557
subst 18555 118 17475 18556 18558
spec 17924 1 18131
subst 18552 18553 18521 18559 18560
refl 18548
law 18562
subst 18551 18547 18521 18561 18563
spec 17924 16970 18131
subst 18546 18548 18522 18564 18565
refl 18542
law 18567
subst 18545 18541 18522 18566 18568
spec 17862 16971 17868
subst 18520 18542 18523 18569 18570
subst 18520 18523 18508 18540 18571
refl 18516
law 18573
subst 18519 18515 18508 18572 18574
spec 17877 16971 17878
subst 18507 18516 18509 18575 18576
subst 18507 18509 17608 18514 18577
+ 17594 2259
+ 17614 16749
= 18580 17875
refl 18579
law 18582
subst 18581 2259 16971 17156 18583
= 17356 17299
= 17355 1
+ 0 17594
spec 3 17594 2510
+ 0 2269
+ 0 16756
= 18590 2
= 16756 1
+ 17594 0
add0 17594
law 18594
+ 17594 430
+ 17614 421
= 18597 17875
refl 18596
law 18599
subst 18598 430 0 17082 18600
= 16756 17086
= 16755 1
* 6928 132
= 18604 1
* 6927 132
+ 5640 18606
= 18607 1
+ 132 18606
= 18609 133
= 18606 1
+ 5640 5640
= 18612 1
+ 132 5640
= 18614 133
refl 18029
law 18616
subst 18615 429 117 18183 18617
= 18612 18187
refl 18027
law 18620
subst 18619 429 117 18183 18621
subst 18613 18029 17593 18618 18622
spec 7479 117 7485
subst 18611 18027 17593 18623 18624
refl 18024
law 18626
subst 18610 18021 17593 18625 18627
+ 1 18606
= 18607 18629
refl 18022
law 18631
subst 18630 429 117 18183 18632
subst 18608 18024 17594 18628 18633
spec 7500 117 7501
subst 18605 18022 17594 18634 18635
* 1 132
= 16755 18637
refl 2268
law 18639
subst 18638 222 6928 6997 18640
subst 18603 18019 17594 18636 18641
refl 2269
law 18643
subst 18602 2268 17594 18642 18644
subst 18592 18596 18593 18601 18645
subst 18592 18593 17594 18595 18646
refl 18589
law 18648
subst 18591 2269 17594 18647 18649
+ 1 16756
= 17355 18651
refl 2270
law 18653
subst 18652 1543 0 18087 18654
subst 18586 18589 18587 18650 18655
subst 18586 18587 17594 18588 18656
refl 2271
law 18658
subst 18585 2270 17594 18657 18659
subst 18504 18579 18505 18584 18660
subst 18504 18505 17608 18578 18661
refl 18501
law 18663
subst 18503 2271 17608 18662 18664
+ 1 17356
= 17488 18666
= 17487 1
+ 17611 0
add0 17611
law 18670
+ 17611 17476
+ 17597 17486
= 18673 18494
spec 49 17475 2510
refl 18672
law 18676
subst 18674 17476 0 18675 18677
+ 1 17486
= 17487 18679
= 17484 1
* 6928 17212
* 6928 904
= 18683 1
+ 17212 17171
+ 904 17639
= 18686 1
= 974 17920
spec 17274 17 17275
spec 18688 17171 18689
subst 18687 17178 17611 17936 18690
* 51 17212
* 6927 17212
+ 18692 18693
* 51 904
* 6927 904
+ 18695 18696
= 18697 1
+ 17212 18693
+ 904 18696
= 18700 974
= 18696 1
+ 17212 17212
+ 904 904
= 18704 1
spec 18688 17212 18689
subst 18705 17226 17171 17950 18706
+ 18692 18692
+ 18695 18695
= 18709 1
+ 17212 18692
+ 904 18695
= 18712 974
= 18695 1
+ 432 422
+ 422 429
= 18716 1
+ 5 422
+ 17 429
= 18719 25
refl 18718
law 18721
subst 18720 422 17 18031 18722
= 18716 18035
refl 18715
law 18725
subst 18724 432 5 17039 18726
subst 18717 18718 17212 18723 18727
* 51 25
+ 422 55
= 18729 18730
spec 7193 5 7194
spec 18731 17 18732
subst 18714 18715 17212 18728 18733
refl 18711
law 18735
subst 18713 18692 17212 18734 18736
+ 1 18695
= 18709 18738
refl 18708
law 18740
subst 18739 18692 17212 18734 18741
subst 18710 18711 18703 18737 18742
spec 7479 17212 7485
subst 18702 18708 18703 18743 18744
subst 18702 18703 17171 18707 18745
refl 18699
law 18747
subst 18701 18693 17171 18746 18748
+ 1 18696
= 18697 18750
refl 18694
law 18752
subst 18751 18692 17212 18734 18753
subst 18698 18699 18685 18749 18754
spec 7500 17212 7501
subst 18684 18694 18685 18755 18756
subst 18684 18685 17611 18691 18757
* 1 904
= 17484 18759
refl 17474
law 18761
subst 18760 222 6928 6997 18762
subst 18681 18682 17611 18758 18763
refl 17477
law 18765
subst 18680 17474 17611 18764 18766
subst 18668 18672 18669 18678 18767
subst 18668 18669 17611 18671 18768
refl 17478
law 18770
subst 18667 17477 17611 18769 18771
subst 17592 18501 18243 18665 18772
subst 17592 18243 17603 18500 18773
subst 17592 17603 17482 18242 18774
mp 17483 17591 18775
+ 17495 430
+ 18777 1037
+ 17499 2263
+ 18779 0
+ 18780 1040
= 18778 18781
imp 18782 89
all 18783
imp 18784 89
imp 18785 89
all 18786
imp 18787 89
spec 17330 17212 17331
spec 18788 17475 18789
mp 17473 18776 18790
mp 17350 17457 18791
mp 16705 17336 18792
intro 18793
intro 18794
mp 2273 2510 2510
intro 18796
intro 18797
mp 2275 2510 18798
intro 18799
dne 18800
mp 2273 18795 18801
intro 18802
mp 2262 2510 2510
intro 18804
intro 18805
mp 2275 2510 18806
intro 18807
dne 18808
mp 2262 18803 18809
intro 18810
mp 2276 18811 2510
mp 16732 2510 18812
intro 18813
gen 18814
mp 2278 2510 18815
intro 18816
dne 18817
mp 16720 2510 18818
intro 18819
gen 18820
mp 2281 2510 18821
intro 18822
dne 18823
mp 16708 2510 18824
intro 18825
gen 18826
mp 2284 2510 18827
intro 18828
dne 18829
mp 16696 2510 18830
intro 18831
gen 18832
mp 2287 2510 18833
intro 18834
dne 18835
intro 18836
gen 18837
gen 18838
gen 18839
gen 18840
mp 2312 16677 18841
intro 18842
+ 2052 424
+ 18844 153
+ 430 153
+ 18846 0
+ 18847 867
= 18845 18848
imp 18849 89
all 18850
imp 18851 89
spec 2250 1 2510
+ 69 48
+ 18854 70
+ 424 70
+ 18856 0
+ 18857 69
= 18855 18858
spec 18850 5 2510
= 18845 1
* 5 17
+ 17062 18862
+ 18847 2052
= 1 18864
= 18864 1
+ 17062 69
* 5 117
+ 18868 2052
+ 18868 1
= 18869 18870
= 867 18054
spec 66 17 2510
spec 18872 5 18873
refl 18867
law 18875
subst 18871 69 18862 18874 18876
+ 1 2052
= 18864 18878
= 18847 1
+ 17062 0
add0 17062
law 18882
= 18847 719
= 18846 1
+ 0 17062
spec 3 17062 2510
+ 0 70
+ 0 153
= 18889 2
spec 18872 1 18873
refl 18888
law 18892
subst 18890 70 17062 18891 18893
+ 1 153
= 18846 18895
refl 18856
law 18897
subst 18896 424 0 17151 18898
subst 18885 18888 18886 18894 18899
subst 18885 18886 17062 18887 18900
refl 18857
law 18902
subst 18884 18856 17062 18901 18903
subst 18880 18881 17062 18883 18904
refl 18858
law 18906
subst 18879 18857 17062 18905 18907
subst 18866 18867 18863 18877 18908
subst 18865 18858 18863 18909 18907
+ 18862 17062
* 17 117
+ 18912 1
+ 1 18912
= 18913 18914
spec 15 18862 2510
spec 18915 17062 18916
+ 18862 70
+ 18912 153
= 18919 18913
refl 18918
law 18921
subst 18920 70 17062 18891 18922
= 18845 18895
= 18844 1
+ 18862 0
add0 18862
law 18927
+ 18862 48
+ 18912 424
= 18930 18913
refl 18929
law 18932
subst 18931 48 0 17014 18933
= 18844 17018
refl 18854
law 18936
subst 18935 69 18862 18874 18937
subst 18925 18929 18926 18934 18938
subst 18925 18926 18862 18928 18939
refl 18855
law 18941
subst 18924 18854 18862 18940 18942
subst 18861 18918 18911 18923 18943
subst 18861 18911 18863 18917 18944
subst 18861 18863 18858 18910 18945
mp 18859 18860 18946
intro 18947
mp 18852 18853 18948
intro 18949
gen 18950
gen 18951
gen 18952
mp 2255 18843 18953
intro 18954
+ 503 132
+ 18956 742
+ 503 957
+ 18958 751
= 18957 18959
imp 18960 89
all 18961
imp 18962 89
imp 18963 89
all 18964
imp 18965 89
+ 1250 641
+ 17 1039
+ 18968 627
= 18967 18969
imp 18970 89
all 18971
imp 18972 89
imp 18973 89
all 18974
imp 18975 89
+ 503 641
= 18977 1123
imp 18978 89
all 18979
imp 18980 89
imp 18981 89
all 18982
imp 18983 89
imp 18976 18984
+ 17 474
+ 18986 626
+ 904 642
= 18987 18988
imp 18989 89
all 18990
imp 18991 89
imp 18992 89
all 18993
imp 18994 89
+ 474 626
+ 117 642
= 18996 18997
imp 18998 89
all 18999
imp 19000 89
imp 19001 89
all 19002
imp 19003 89
imp 18995 19004
all 19005
+ 902 655
+ 904 673
= 19007 19008
imp 19009 89
all 19010
imp 19011 89
imp 19012 89
all 19013
imp 19014 89
+ 132 655
+ 117 673
= 19016 19017
imp 19018 89
all 19019
imp 19020 89
imp 19021 89
all 19022
imp 19023 89
imp 19015 19024
all 19025
all 19026
spec 925 503 2510
spec 19027 17 19028
spec 19006 8 19029
spec 18985 117 19030
+ 1112 641
+ 17 627
= 19032 19033
imp 19034 89
all 19035
imp 19036 89
imp 19037 89
all 19038
imp 19039 89
+ 118 5
+ 689 17
= 19042 1
+ 1 991
+ 132 18
= 1 19045
= 19045 1
+ 117 13
+ 132 17212
= 19049 1
+ 1 140
+ 5 138
= 19052 8
spec 17829 5 17830
refl 19051
law 19055
subst 19053 140 991 19054 19056
spec 17924 5 18131
subst 19050 19051 19044 19057 19058
= 19045 133
refl 17186
law 19061
subst 19060 8 13 17256 19062
subst 19047 19048 19044 19059 19063
subst 19046 17186 19044 19064 19062
+ 17475 5
+ 17485 17
= 19067 1
spec 18142 5 18143
subst 19068 19051 19044 19057 19069
= 19042 42
refl 19041
law 19072
subst 19071 118 17475 18556 19073
subst 19043 19066 19044 19070 19074
subst 19043 19044 17186 19065 19075
+ 17 641
+ 686 132
+ 19078 627
= 19077 19079
imp 19080 89
all 19081
imp 19082 89
imp 19083 89
all 19084
imp 19085 89
+ 483 641
= 19087 1132
imp 19088 89
all 19089
imp 19090 89
imp 19091 89
all 19092
imp 19093 89
+ 686 17
+ 19095 627
= 1131 19096
imp 19097 89
all 19098
imp 19099 89
imp 19100 89
all 19101
imp 19102 89
imp 19094 19103
+ 468 626
= 19105 18997
imp 19106 89
all 19107
imp 19108 89
imp 19109 89
all 19110
imp 19111 89
+ 468 17
+ 19113 626
+ 957 642
= 19114 19115
imp 19116 89
all 19117
imp 19118 89
imp 19119 89
all 19120
imp 19121 89
imp 19112 19122
all 19123
+ 138 655
+ 957 673
= 19125 19126
imp 19127 89
all 19128
imp 19129 89
imp 19130 89
all 19131
imp 19132 89
imp 19024 19133
all 19134
all 19135
spec 1108 503 2510
spec 19136 132 19137
spec 19124 118 19138
spec 19104 5 19139
mp 2223 19140 2510
subst 19086 689 957 2510 19141
subst 19040 19041 17186 19076 19142
mp 18966 19031 19143
intro 19144
intro 19145
gen 19146
gen 19147
gen 19148
gen 19149
gen 19150
gen 19151
mp 2240 18955 19152
intro 19153
+ 2127 640
+ 19155 1442
+ 2140 625
+ 19157 1446
= 19156 19158
imp 19159 89
all 19160
imp 19161 89
imp 19162 89
all 19163
imp 19164 89
+ 2124 2131
+ 19166 1442
+ 2137 2144
+ 19168 1446
= 19167 19169
imp 19170 89
all 19171
imp 19172 89
imp 19173 89
all 19174
imp 19175 89
* 1441 465
+ 19177 2122
* 444 474
* 427 503
+ 19179 19180
+ 19178 19181
+ 19182 10642
* 1439 465
* 1441 469
+ 19184 19185
+ 2139 2142
+ 19186 19187
+ 19188 10650
= 19183 19189
imp 19190 89
all 19191
imp 19192 89
imp 19193 89
all 19194
imp 19195 89
+ 2174 2170
+ 19197 17
+ 19198 10642
+ 2123 2138
+ 665 2163
+ 19200 19201
+ 19202 10650
= 19199 19203
imp 19204 89
all 19205
imp 19206 89
imp 19207 89
all 19208
imp 19209 89
+ 19178 19197
+ 19181 17
+ 19211 19212
+ 19213 10642
+ 19186 19200
+ 19187 19201
+ 19215 19216
+ 19217 10650
= 19214 19218
imp 19219 89
all 19220
imp 19221 89
imp 19222 89
all 19223
imp 19224 89
imp 19210 19225
imp 19196 19226
* 1772 463
+ 19228 19177
+ 19229 2127
+ 19230 10685
* 1441 463
* 1772 465
+ 19232 19233
+ 19234 2140
+ 19235 10691
= 19231 19236
imp 19237 89
all 19238
imp 19239 89
imp 19240 89
all 19241
imp 19242 89
+ 2137 17
+ 19244 10685
+ 2124 117
+ 19246 10691
= 19245 19247
imp 19248 89
all 19249
imp 19250 89
imp 19251 89
all 19252
imp 19253 89
+ 19229 2137
+ 2127 17
+ 19255 19256
+ 19257 10685
+ 19234 2124
+ 2140 117
+ 19259 19260
+ 19261 10691
= 19258 19262
imp 19263 89
all 19264
imp 19265 89
imp 19266 89
all 19267
imp 19268 89
imp 19254 19269
imp 19243 19270
all 19271
* 1750 440
+ 19273 19228
+ 19274 19197
+ 19275 10754
* 1772 440
* 1750 463
+ 19277 19278
+ 19279 19200
+ 19280 10759
= 19276 19281
imp 19282 89
all 19283
imp 19284 89
imp 19285 89
all 19286
imp 19287 89
+ 19186 17
+ 19289 10754
+ 1039 10759
= 19290 19291
imp 19292 89
all 19293
imp 19294 89
imp 19295 89
all 19296
imp 19297 89
+ 19274 19186
+ 19299 19198
+ 19300 10754
+ 19279 132
+ 19200 117
+ 19302 19303
+ 19304 10759
= 19301 19305
imp 19306 89
all 19307
imp 19308 89
imp 19309 89
all 19310
imp 19311 89
imp 19298 19312
imp 19288 19313
all 19314
all 19315
* 1752 444
+ 19317 19273
+ 19318 2137
+ 19319 10816
* 1750 444
* 1752 440
+ 19321 19322
+ 19323 2124
+ 19324 10821
= 19320 19325
imp 19326 89
all 19327
imp 19328 89
imp 19329 89
all 19330
imp 19331 89
+ 1121 10816
+ 1039 10821
= 19333 19334
imp 19335 89
all 19336
imp 19337 89
imp 19338 89
all 19339
imp 19340 89
+ 19318 503
+ 19342 19244
+ 19343 10816
+ 19323 132
+ 19345 19246
+ 19346 10821
= 19344 19347
imp 19348 89
all 19349
imp 19350 89
imp 19351 89
all 19352
imp 19353 89
imp 19341 19354
imp 19332 19355
all 19356
all 19357
all 19358
* 1745 427
+ 19360 19317
+ 19361 474
* 1747 5
+ 19362 19363
* 1752 427
* 1745 444
+ 19365 19366
+ 19367 19178
* 1747 1
+ 19368 19369
= 19364 19370
imp 19371 89
all 19372
imp 19373 89
imp 19374 89
all 19375
imp 19376 89
+ 1121 19363
+ 1039 19369
= 19378 19379
imp 19380 89
all 19381
imp 19382 89
imp 19383 89
all 19384
imp 19385 89
+ 19361 503
+ 19387 1414
+ 19388 19363
+ 19367 132
+ 19178 117
+ 19390 19391
+ 19392 19369
= 19389 19393
imp 19394 89
all 19395
imp 19396 89
imp 19397 89
all 19398
imp 19399 89
imp 19386 19400
imp 19377 19401
all 19402
all 19403
all 19404
all 19405
* 1747 435
+ 19407 19360
+ 19408 474
* 2318 5
+ 19409 19410
* 1745 435
* 1747 427
+ 19412 19413
+ 19414 483
* 2318 1
+ 19415 19416
= 19411 19417
imp 19418 89
all 19419
imp 19420 89
imp 19421 89
all 19422
imp 19423 89
+ 1121 19410
+ 1039 19416
= 19425 19426
imp 19427 89
all 19428
imp 19429 89
imp 19430 89
all 19431
imp 19432 89
+ 19408 503
+ 19434 1414
+ 19435 19410
+ 19414 132
+ 19437 1418
+ 19438 19416
= 19436 19439
imp 19440 89
all 19441
imp 19442 89
imp 19443 89
all 19444
imp 19445 89
imp 19433 19446
imp 19424 19447
all 19448
all 19449
all 19450
all 19451
all 19452
* 2318 1444
+ 19454 19407
+ 19455 474
* 2320 5
+ 19456 19457
* 2320 1
+ 1395 19459
= 19458 19460
imp 19461 89
all 19462
imp 19463 89
imp 19464 89
all 19465
imp 19466 89
+ 1121 19457
+ 1039 19459
= 19468 19469
imp 19470 89
all 19471
imp 19472 89
imp 19473 89
all 19474
imp 19475 89
+ 19455 503
+ 19477 1414
+ 19478 19457
+ 1419 19459
= 19479 19480
imp 19481 89
all 19482
imp 19483 89
imp 19484 89
all 19485
imp 19486 89
imp 19476 19487
imp 19467 19488
all 19489
all 19490
all 19491
all 19492
all 19493
all 19494
* 2313 5
+ 1393 19496
* 2313 1
+ 1395 19498
= 19497 19499
imp 19500 89
all 19501
imp 19502 89
imp 19503 89
all 19504
imp 19505 89
+ 1121 19496
+ 1039 19498
= 19507 19508
imp 19509 89
all 19510
imp 19511 89
imp 19512 89
all 19513
imp 19514 89
+ 1415 19496
+ 1419 19498
= 19516 19517
imp 19518 89
all 19519
imp 19520 89
imp 19521 89
all 19522
imp 19523 89
imp 19515 19524
imp 19506 19525
all 19526
all 19527
all 19528
all 19529
all 19530
all 19531
all 19532
spec 1437 1444 2510
spec 19533 2140 19534
spec 19495 2127 19535
spec 19453 640 19536
spec 19406 625 19537
spec 19359 2131 19538
spec 19316 2144 19539
spec 19272 643 19540
spec 19227 628 19541
+ 1441 444
+ 19543 10642
+ 1439 427
+ 19545 10650
= 19544 19546
imp 19547 89
all 19548
imp 19549 89
imp 19550 89
all 19551
imp 19552 89
+ 1506 10642
+ 1393 10650
= 19554 19555
imp 19556 89
all 19557
imp 19558 89
imp 19559 89
all 19560
imp 19561 89
* 427 17
+ 19179 19563
+ 19178 19564
+ 19565 10642
+ 2139 2164
+ 19186 19567
+ 19568 10650
= 19566 19569
imp 19570 89
all 19571
imp 19572 89
imp 19573 89
all 19574
imp 19575 89
imp 19562 19576
imp 19553 19577
+ 1772 427
+ 19579 10685
+ 1441 435
+ 19581 10691
= 19580 19582
imp 19583 89
all 19584
imp 19585 89
imp 19586 89
all 19587
imp 19588 89
+ 1210 10685
+ 1212 10691
= 19590 19591
imp 19592 89
all 19593
imp 19594 89
imp 19595 89
all 19596
imp 19597 89
* 427 117
* 435 17
+ 19599 19600
+ 19229 19601
+ 19602 10685
* 435 117
+ 19604 19563
+ 19234 19605
+ 19606 10691
= 19603 19607
imp 19608 89
all 19609
imp 19610 89
imp 19611 89
all 19612
imp 19613 89
imp 19598 19614
imp 19589 19615
all 19616
+ 1750 435
+ 19618 10754
+ 1772 1444
+ 19620 10759
= 19619 19621
imp 19622 89
all 19623
imp 19624 89
imp 19625 89
all 19626
imp 19627 89
+ 2811 10754
= 19629 19291
imp 19630 89
all 19631
imp 19632 89
imp 19633 89
all 19634
imp 19635 89
* 1772 132
+ 19273 19637
+ 19604 10645
+ 19638 19639
+ 19640 10754
* 1750 132
+ 19277 19642
+ 10652 19600
+ 19643 19644
+ 19645 10759
= 19641 19646
imp 19647 89
all 19648
imp 19649 89
imp 19650 89
all 19651
imp 19652 89
imp 19636 19653
imp 19628 19654
all 19655
all 19656
+ 1752 1444
+ 19658 10816
+ 1750 1439
+ 19660 10821
= 19659 19661
imp 19662 89
all 19663
imp 19664 89
imp 19665 89
all 19666
imp 19667 89
* 1752 503
+ 19669 19642
+ 19670 10654
+ 19671 10816
* 1750 503
* 1752 132
+ 19673 19674
+ 19675 10646
+ 19676 10821
= 19672 19677
imp 19678 89
all 19679
imp 19680 89
imp 19681 89
all 19682
imp 19683 89
imp 19341 19684
imp 19668 19685
all 19686
all 19687
all 19688
+ 1745 474
+ 19690 19363
+ 1752 1441
+ 19692 19369
= 19691 19693
imp 19694 89
all 19695
imp 19696 89
imp 19697 89
all 19698
imp 19699 89
* 1745 503
+ 19701 19674
+ 733 10626
+ 19702 19703
+ 19704 19363
* 1745 132
+ 19669 19706
+ 10633 726
+ 19707 19708
+ 19709 19369
= 19705 19710
imp 19711 89
all 19712
imp 19713 89
imp 19714 89
all 19715
imp 19716 89
imp 19386 19717
imp 19700 19718
all 19719
all 19720
all 19721
all 19722
+ 1747 474
+ 19724 19410
+ 1745 483
+ 19726 19416
= 19725 19727
imp 19728 89
all 19729
imp 19730 89
imp 19731 89
all 19732
imp 19733 89
* 1747 503
+ 19735 19706
+ 19736 735
+ 19737 19410
* 1747 132
+ 19701 19739
+ 19740 727
+ 19741 19416
= 19738 19742
imp 19743 89
all 19744
imp 19745 89
imp 19746 89
all 19747
imp 19748 89
imp 19433 19749
imp 19734 19750
all 19751
all 19752
all 19753
all 19754
all 19755
+ 2318 474
+ 19757 19457
= 19758 19460
imp 19759 89
all 19760
imp 19761 89
imp 19762 89
all 19763
imp 19764 89
* 2318 503
+ 19766 635
+ 19767 735
+ 19768 19457
* 2318 132
+ 619 19770
+ 19771 727
+ 19772 19459
= 19769 19773
imp 19774 89
all 19775
imp 19776 89
imp 19777 89
all 19778
imp 19779 89
imp 19476 19780
imp 19765 19781
all 19782
all 19783
all 19784
all 19785
all 19786
all 19787
+ 2085 19496
+ 2087 19498
= 19789 19790
imp 19791 89
all 19792
imp 19793 89
imp 19794 89
all 19795
imp 19796 89
imp 19515 19797
imp 19506 19798
all 19799
all 19800
all 19801
all 19802
all 19803
all 19804
all 19805
spec 2105 1444 2510
spec 19806 435 19807
spec 19788 427 19808
spec 19756 463 19809
spec 19723 465 19810
spec 19689 483 19811
spec 19657 474 19812
spec 19617 117 19813
spec 19578 17 19814
mp 1454 19815 2510
mp 1477 19816 2510
mp 19176 19542 19817
+ 19157 1442
+ 19155 1446
= 19819 19820
imp 19821 89
all 19822
imp 19823 89
imp 19824 89
all 19825
imp 19826 89
+ 19200 17
+ 19828 10642
+ 2143 638
+ 19197 19830
+ 19831 10650
= 19829 19832
imp 19833 89
all 19834
imp 19835 89
imp 19836 89
all 19837
imp 19838 89
+ 19831 10642
+ 19828 10650
= 19840 19841
imp 19842 89
all 19843
imp 19844 89
imp 19845 89
all 19846
imp 19847 89
imp 19839 19848
+ 2124 17
+ 19850 10685
+ 2137 117
+ 19852 10691
= 19851 19853
imp 19854 89
all 19855
imp 19856 89
imp 19857 89
all 19858
imp 19859 89
+ 19852 10685
+ 19850 10691
= 19861 19862
imp 19863 89
all 19864
imp 19865 89
imp 19866 89
all 19867
imp 19868 89
imp 19860 19869
all 19870
+ 19178 17
+ 19872 10754
= 19873 19291
imp 19874 89
all 19875
imp 19876 89
imp 19877 89
all 19878
imp 19879 89
+ 1039 10754
+ 19872 10759
= 19881 19882
imp 19883 89
all 19884
imp 19885 89
imp 19886 89
all 19887
imp 19888 89
imp 19880 19889
all 19890
all 19891
+ 1039 10816
+ 1121 10821
= 19893 19894
imp 19895 89
all 19896
imp 19897 89
imp 19898 89
all 19899
imp 19900 89
imp 19341 19901
all 19902
all 19903
all 19904
spec 2120 1444 2510
spec 19905 2144 19906
spec 19892 2131 19907
spec 19871 628 19908
spec 19849 643 19909
+ 1444 463
+ 19911 10642
+ 435 440
+ 19913 10650
= 19912 19914
imp 19915 89
all 19916
imp 19917 89
imp 19918 89
all 19919
imp 19920 89
+ 19113 10642
+ 1110 10650
= 19922 19923
imp 19924 89
all 19925
imp 19926 89
imp 19927 89
all 19928
imp 19929 89
+ 665 2179
+ 19200 19931
+ 19932 10642
+ 2143 624
+ 19197 19934
+ 19935 10650
= 19933 19936
imp 19937 89
all 19938
imp 19939 89
imp 19940 89
all 19941
imp 19942 89
imp 19930 19943
imp 19921 19944
+ 1440 10685
+ 1445 10691
= 19946 19947
imp 19948 89
all 19949
imp 19950 89
imp 19951 89
all 19952
imp 19953 89
+ 16771 10685
+ 468 117
+ 19956 10691
= 19955 19957
imp 19958 89
all 19959
imp 19960 89
imp 19961 89
all 19962
imp 19963 89
+ 2124 2165
+ 19965 10685
+ 2137 2180
+ 19967 10691
= 19966 19968
imp 19969 89
all 19970
imp 19971 89
imp 19972 89
all 19973
imp 19974 89
imp 19964 19975
imp 19954 19976
all 19977
+ 19543 10754
+ 19545 10759
= 19979 19980
imp 19981 89
all 19982
imp 19983 89
imp 19984 89
all 19985
imp 19986 89
+ 1506 10754
= 19988 19291
imp 19989 89
all 19990
imp 19991 89
imp 19992 89
all 19993
imp 19994 89
* 1439 132
+ 19177 19996
+ 2178 19563
+ 19997 19998
+ 19999 10754
* 1441 132
+ 19184 20001
+ 19599 2164
+ 20002 20003
+ 20004 10759
= 20000 20005
imp 20006 89
all 20007
imp 20008 89
imp 20009 89
all 20010
imp 20011 89
imp 19995 20012
imp 19987 20013
all 20014
all 20015
+ 19579 10816
+ 19581 10821
= 20017 20018
imp 20019 89
all 20020
imp 20021 89
imp 20022 89
all 20023
imp 20024 89
* 1772 503
+ 20026 20001
+ 20027 19601
+ 20028 10816
* 1441 503
+ 20030 19637
+ 20031 19605
+ 20032 10821
= 20029 20033
imp 20034 89
all 20035
imp 20036 89
imp 20037 89
all 20038
imp 20039 89
imp 19341 20040
imp 20025 20041
all 20042
all 20043
all 20044
+ 1750 474
+ 20046 19363
+ 19620 19369
= 20047 20048
imp 20049 89
all 20050
imp 20051 89
imp 20052 89
all 20053
imp 20054 89
+ 19673 19637
+ 733 10645
+ 20056 20057
+ 20058 19363
+ 20026 19642
+ 10652 726
+ 20060 20061
+ 20062 19369
= 20059 20063
imp 20064 89
all 20065
imp 20066 89
imp 20067 89
all 20068
imp 20069 89
imp 19386 20070
imp 20055 20071
all 20072
all 20073
all 20074
all 20075
+ 1752 474
+ 20077 19410
+ 1750 483
+ 20079 19416
= 20078 20080
imp 20081 89
all 20082
imp 20083 89
imp 20084 89
all 20085
imp 20086 89
+ 19670 735
+ 20088 19410
+ 19675 727
+ 20090 19416
= 20089 20091
imp 20092 89
all 20093
imp 20094 89
imp 20095 89
all 20096
imp 20097 89
imp 19433 20098
imp 20087 20099
all 20100
all 20101
all 20102
all 20103
all 20104
+ 19690 19457
= 20106 19460
imp 20107 89
all 20108
imp 20109 89
imp 20110 89
all 20111
imp 20112 89
+ 19701 635
+ 20114 735
+ 20115 19457
+ 619 19706
+ 20117 727
+ 20118 19459
= 20116 20119
imp 20120 89
all 20121
imp 20122 89
imp 20123 89
all 20124
imp 20125 89
imp 19476 20126
imp 20113 20127
all 20128
all 20129
all 20130
all 20131
all 20132
all 20133
spec 19806 444 19807
spec 20134 440 20135
spec 20105 469 20136
spec 20076 468 20137
spec 20045 503 20138
spec 20016 132 20139
spec 19978 5 20140
spec 19945 1 20141
mp 1465 20142 2510
mp 1486 20143 2510
mp 19827 19910 20144
mp 19165 19818 20145
mp 2154 2510 20146
+ 2161 2166
+ 20148 1442
+ 2176 2181
+ 20150 1446
= 20149 20151
imp 20152 89
all 20153
imp 20154 89
imp 20155 89
all 20156
imp 20157 89
* 1441 468
+ 20159 2155
* 1444 465
+ 20161 2158
+ 20160 20162
+ 2130 19599
+ 632 2129
+ 20164 20165
+ 20163 20166
+ 20167 10642
* 1441 483
+ 2136 20169
* 435 465
+ 20171 2135
+ 20170 20172
* 427 132
+ 20174 2178
* 440 474
+ 20176 647
+ 20175 20177
+ 20173 20178
+ 20179 10650
= 20168 20180
imp 20181 89
all 20182
imp 20183 89
imp 20184 89
all 20185
imp 20186 89
+ 20163 19197
+ 20166 17
+ 20188 20189
+ 20190 10642
+ 20173 19200
+ 20178 19201
+ 20192 20193
+ 20194 10650
= 20191 20195
imp 20196 89
all 20197
imp 20198 89
imp 20199 89
all 20200
imp 20201 89
imp 19210 20202
imp 20187 20203
* 1772 469
+ 20205 20159
* 1439 463
+ 20207 20161
+ 20206 20208
* 435 132
+ 19180 20210
* 440 483
+ 20212 19179
+ 20211 20213
+ 20209 20214
+ 20215 10685
* 1772 468
+ 19185 20217
* 1444 463
+ 20219 19184
+ 20218 20220
* 435 503
+ 20222 20174
* 444 483
+ 20224 20176
+ 20223 20225
+ 20221 20226
+ 20227 10691
= 20216 20228
imp 20229 89
all 20230
imp 20231 89
imp 20232 89
all 20233
imp 20234 89
+ 20209 2137
+ 20214 17
+ 20236 20237
+ 20238 10685
+ 20221 2124
+ 20226 117
+ 20240 20241
+ 20242 10691
= 20239 20243
imp 20244 89
all 20245
imp 20246 89
imp 20247 89
all 20248
imp 20249 89
imp 19254 20250
imp 20235 20251
all 20252
* 1750 465
+ 20254 20205
* 1441 440
+ 20256 20207
+ 20255 20257
* 1444 503
+ 2126 20259
* 444 468
+ 20261 2125
+ 20260 20262
+ 20258 20263
+ 20264 10754
* 1750 469
+ 19233 20266
* 1439 440
+ 20268 19232
+ 20267 20269
+ 2156 20222
+ 2159 20224
+ 20271 20272
+ 20270 20273
+ 20274 10759
= 20265 20275
imp 20276 89
all 20277
imp 20278 89
imp 20279 89
all 20280
imp 20281 89
+ 20258 19186
+ 20263 17
+ 20283 20284
+ 20285 10754
+ 20270 132
+ 20273 117
+ 20287 20288
+ 20289 10759
= 20286 20290
imp 20291 89
all 20292
imp 20293 89
imp 20294 89
all 20295
imp 20296 89
imp 19298 20297
imp 20282 20298
all 20299
all 20300
* 1752 463
+ 20302 20254
* 1772 444
+ 20304 20256
+ 20303 20305
+ 20306 2176
+ 20307 10816
* 1752 465
+ 19278 20309
* 1441 444
+ 20311 19277
+ 20310 20312
+ 20313 2161
+ 20314 10821
= 20308 20315
imp 20316 89
all 20317
imp 20318 89
imp 20319 89
all 20320
imp 20321 89
+ 20306 503
+ 2176 17
+ 20323 20324
+ 20325 10816
+ 20313 132
+ 2161 117
+ 20327 20328
+ 20329 10821
= 20326 20330
imp 20331 89
all 20332
imp 20333 89
imp 20334 89
all 20335
imp 20336 89
imp 19341 20337
imp 20322 20338
all 20339
all 20340
all 20341
* 1745 440
+ 20343 20302
* 1750 427
+ 20345 20304
+ 20344 20346
+ 20347 474
+ 20348 19363
* 1745 463
+ 19322 20350
* 1772 427
+ 20352 19321
+ 20351 20353
+ 20354 20163
+ 20355 19369
= 20349 20356
imp 20357 89
all 20358
imp 20359 89
imp 20360 89
all 20361
imp 20362 89
+ 20347 503
+ 20364 1414
+ 20365 19363
+ 20354 132
+ 20163 117
+ 20367 20368
+ 20369 19369
= 20366 20370
imp 20371 89
all 20372
imp 20373 89
imp 20374 89
all 20375
imp 20376 89
imp 19386 20377
imp 20363 20378
all 20379
all 20380
all 20381
all 20382
* 1747 444
+ 20384 20343
* 1752 435
+ 20386 20345
+ 20385 20387
+ 20388 474
+ 20389 19410
* 1747 440
+ 19366 20391
* 1750 435
+ 20393 19365
+ 20392 20394
+ 20395 483
+ 20396 19416
= 20390 20397
imp 20398 89
all 20399
imp 20400 89
imp 20401 89
all 20402
imp 20403 89
+ 20388 503
+ 20405 1414
+ 20406 19410
+ 20395 132
+ 20408 1418
+ 20409 19416
= 20407 20410
imp 20411 89
all 20412
imp 20413 89
imp 20414 89
all 20415
imp 20416 89
imp 19433 20417
imp 20404 20418
all 20419
all 20420
all 20421
all 20422
all 20423
* 2318 427
+ 20425 20384
* 1745 1444
+ 20427 20386
+ 20426 20428
+ 20429 474
+ 20430 19457
= 20431 19460
imp 20432 89
all 20433
imp 20434 89
imp 20435 89
all 20436
imp 20437 89
+ 20429 503
+ 20439 1414
+ 20440 19457
= 20441 19480
imp 20442 89
all 20443
imp 20444 89
imp 20445 89
all 20446
imp 20447 89
imp 19476 20448
imp 20438 20449
all 20450
all 20451
all 20452
all 20453
all 20454
all 20455
spec 19533 20226 19534
spec 20456 20214 20457
spec 20424 678 20458
spec 20383 661 20459
spec 20342 2131 20460
spec 20301 2144 20461
spec 20253 643 20462
spec 20204 628 20463
+ 2160 666
+ 20465 1442
+ 2175 649
+ 20467 1446
= 20466 20468
imp 20469 89
all 20470
imp 20471 89
imp 20472 89
all 20473
imp 20474 89
+ 2157 2165
+ 20476 1442
+ 2172 2180
+ 20478 1446
= 20477 20479
imp 20480 89
all 20481
imp 20482 89
imp 20483 89
all 20484
imp 20485 89
+ 20160 20164
+ 20487 10642
+ 20170 20175
+ 20489 10650
= 20488 20490
imp 20491 89
all 20492
imp 20493 89
imp 20494 89
all 20495
imp 20496 89
+ 20162 17
+ 20498 10642
+ 20172 20177
+ 20500 10650
= 20499 20501
imp 20502 89
all 20503
imp 20504 89
imp 20505 89
all 20506
imp 20507 89
+ 20164 17
+ 20163 20509
+ 20510 10642
= 20511 20180
imp 20512 89
all 20513
imp 20514 89
imp 20515 89
all 20516
imp 20517 89
imp 20508 20518
imp 20497 20519
+ 20206 20211
+ 20521 10685
+ 20218 20223
+ 20523 10691
= 20522 20524
imp 20525 89
all 20526
imp 20527 89
imp 20528 89
all 20529
imp 20530 89
+ 20208 17
+ 20532 10685
+ 20220 117
+ 20534 10691
= 20533 20535
imp 20536 89
all 20537
imp 20538 89
imp 20539 89
all 20540
imp 20541 89
+ 20211 17
+ 20209 20543
+ 20544 10685
+ 20223 117
+ 20221 20546
+ 20547 10691
= 20545 20548
imp 20549 89
all 20550
imp 20551 89
imp 20552 89
all 20553
imp 20554 89
imp 20542 20555
imp 20531 20556
all 20557
+ 20255 20260
+ 20559 10754
+ 20267 20271
+ 20561 10759
= 20560 20562
imp 20563 89
all 20564
imp 20565 89
imp 20566 89
all 20567
imp 20568 89
+ 20257 17
+ 20570 10754
= 20571 19291
imp 20572 89
all 20573
imp 20574 89
imp 20575 89
all 20576
imp 20577 89
+ 20260 17
+ 20258 20579
+ 20580 10754
+ 20267 132
+ 20271 117
+ 20582 20583
+ 20584 10759
= 20581 20585
imp 20586 89
all 20587
imp 20588 89
imp 20589 89
all 20590
imp 20591 89
imp 20578 20592
imp 20569 20593
all 20594
all 20595
+ 20303 2172
+ 20597 10816
+ 20310 2157
+ 20599 10821
= 20598 20600
imp 20601 89
all 20602
imp 20603 89
imp 20604 89
all 20605
imp 20606 89
+ 20303 503
+ 2172 17
+ 20608 20609
+ 20610 10816
+ 20310 132
+ 2157 117
+ 20612 20613
+ 20614 10821
= 20611 20615
imp 20616 89
all 20617
imp 20618 89
imp 20619 89
all 20620
imp 20621 89
imp 19341 20622
imp 20607 20623
all 20624
all 20625
all 20626
+ 20344 474
+ 20628 19363
+ 20351 20160
+ 20630 19369
= 20629 20631
imp 20632 89
all 20633
imp 20634 89
imp 20635 89
all 20636
imp 20637 89
+ 20344 503
+ 20639 1414
+ 20640 19363
+ 20351 132
+ 20160 117
+ 20642 20643
+ 20644 19369
= 20641 20645
imp 20646 89
all 20647
imp 20648 89
imp 20649 89
all 20650
imp 20651 89
imp 19386 20652
imp 20638 20653
all 20654
all 20655
all 20656
all 20657
+ 20385 474
+ 20659 19410
+ 20392 483
+ 20661 19416
= 20660 20662
imp 20663 89
all 20664
imp 20665 89
imp 20666 89
all 20667
imp 20668 89
+ 20385 503
+ 20670 1414
+ 20671 19410
+ 20392 132
+ 20673 1418
+ 20674 19416
= 20672 20675
imp 20676 89
all 20677
imp 20678 89
imp 20679 89
all 20680
imp 20681 89
imp 19433 20682
imp 20669 20683
all 20684
all 20685
all 20686
all 20687
all 20688
+ 20426 474
+ 20690 19457
= 20691 19460
imp 20692 89
all 20693
imp 20694 89
imp 20695 89
all 20696
imp 20697 89
+ 20426 503
+ 20699 1414
+ 20700 19457
= 20701 19480
imp 20702 89
all 20703
imp 20704 89
imp 20705 89
all 20706
imp 20707 89
imp 19476 20708
imp 20698 20709
all 20710
all 20711
all 20712
all 20713
all 20714
all 20715
spec 19533 20223 19534
spec 20716 20211 20717
spec 20689 674 20718
spec 20658 657 20719
spec 20627 20225 20720
spec 20596 20213 20721
spec 20558 677 20722
spec 20520 660 20723
+ 2130 19563
+ 20160 20725
+ 20726 10642
+ 20174 2164
+ 20170 20728
+ 20729 10650
= 20727 20730
imp 20731 89
all 20732
imp 20733 89
imp 20734 89
all 20735
imp 20736 89
imp 19930 20737
imp 19553 20738
+ 20206 19601
+ 20740 10685
+ 20218 19605
+ 20742 10691
= 20741 20743
imp 20744 89
all 20745
imp 20746 89
imp 20747 89
all 20748
imp 20749 89
imp 19964 20750
imp 19589 20751
all 20752
+ 20254 19637
+ 20754 19639
+ 20755 10754
+ 19233 19642
+ 20757 19644
+ 20758 10759
= 20756 20759
imp 20760 89
all 20761
imp 20762 89
imp 20763 89
all 20764
imp 20765 89
imp 19995 20766
imp 19628 20767
all 20768
all 20769
spec 19689 503 19811
spec 20770 132 20771
spec 20753 5 20772
spec 20739 1 20773
mp 1454 20774 2510
mp 1486 20775 2510
mp 20486 20724 20776
+ 632 2179
+ 20162 20778
+ 20779 10642
+ 20176 624
+ 20172 20781
+ 20782 10650
= 20780 20783
imp 20784 89
all 20785
imp 20786 89
imp 20787 89
all 20788
imp 20789 89
imp 19562 20790
imp 19921 20791
+ 20208 2165
+ 20793 10685
+ 20220 2180
+ 20795 10691
= 20794 20796
imp 20797 89
all 20798
imp 20799 89
imp 20800 89
all 20801
imp 20802 89
imp 19598 20803
imp 19954 20804
all 20805
+ 20256 19996
+ 20807 19998
+ 20808 10754
+ 20268 20001
+ 20810 20003
+ 20811 10759
= 20809 20812
imp 20813 89
all 20814
imp 20815 89
imp 20816 89
all 20817
imp 20818 89
imp 19636 20819
imp 19987 20820
all 20821
all 20822
spec 20045 483 20138
spec 20823 474 20824
spec 20806 117 20825
spec 20792 17 20826
mp 1465 20827 2510
mp 1477 20828 2510
mp 20475 20777 20829
mp 20158 20464 20830
mp 19165 20831 20145
mp 2191 20147 20832
intro 20833
intro 20834
mp 1486 2510 2510
intro 20836
intro 20837
mp 1488 2510 20838
intro 20839
dne 20840
mp 1486 20835 20841
intro 20842
mp 1477 2510 2510
intro 20844
intro 20845
mp 1488 2510 20846
intro 20847
dne 20848
mp 1477 20843 20849
intro 20850
mp 1489 20851 2510
intro 20852
mp 1465 2510 2510
intro 20854
intro 20855
mp 1467 2510 20856
intro 20857
dne 20858
mp 1465 20853 20859
intro 20860
mp 1454 2510 2510
intro 20862
intro 20863
mp 1467 2510 20864
intro 20865
dne 20866
mp 1454 20861 20867
intro 20868
mp 1468 20869 2510
intro 20870
intro 20871
gen 20872
gen 20873
gen 20874
gen 20875
gen 20876
gen 20877
gen 20878
gen 20879
gen 20880
gen 20881
gen 20882
gen 20883
gen 20884
gen 20885
gen 20886
gen 20887
gen 20888
mp 2213 19154 20889
intro 20890
+ 686 742
+ 17 751
= 20892 20893
imp 20894 89
all 20895
imp 20896 89
imp 20897 89
all 20898
imp 20899 89
+ 17 742
+ 686 751
= 20901 20902
imp 20903 89
all 20904
imp 20905 89
imp 20906 89
all 20907
imp 20908 89
imp 20900 20909
+ 117 641
= 20911 19033
imp 20912 89
all 20913
imp 20914 89
imp 20915 89
all 20916
imp 20917 89
+ 117 627
= 19077 20919
imp 20920 89
all 20921
imp 20922 89
imp 20923 89
all 20924
imp 20925 89
imp 20918 20926
all 20927
spec 947 132 2510
spec 20928 118 20929
spec 20910 18 20930
mp 1247 20931 2510
intro 20932
gen 20933
gen 20934
gen 20935
gen 20936
gen 20937
mp 2121 20891 20938
intro 20939
* 483 503
* 474 132
+ 20941 20942
+ 20943 735
+ 20944 655
* 474 503
* 483 132
+ 20946 20947
+ 20948 727
+ 20949 673
= 20945 20950
imp 20951 89
all 20952
imp 20953 89
imp 20954 89
all 20955
imp 20956 89
+ 636 20948
+ 20958 655
+ 621 20943
+ 20960 673
= 20959 20961
imp 20962 89
all 20963
imp 20964 89
imp 20965 89
all 20966
imp 20967 89
+ 617 634
* 483 474
+ 20970 619
+ 20969 20971
+ 20972 672
+ 668 664
+ 651 20941
+ 20974 20975
+ 20976 656
= 20973 20977
imp 20978 89
all 20979
imp 20980 89
imp 20981 89
all 20982
imp 20983 89
+ 20975 17
+ 20985 672
+ 635 725
+ 20971 20987
+ 20988 656
= 20986 20989
imp 20990 89
all 20991
imp 20992 89
imp 20993 89
all 20994
imp 20995 89
+ 20969 17
+ 20997 672
+ 20974 20987
+ 20999 656
= 20998 21000
imp 21001 89
all 21002
imp 21003 89
imp 21004 89
all 21005
imp 21006 89
imp 20996 21007
imp 20984 21008
+ 618 669
* 440 5
+ 21010 21011
+ 633 652
* 440 1
+ 21013 21014
= 21012 21015
imp 21016 89
all 21017
imp 21018 89
imp 21019 89
all 21020
imp 21021 89
+ 652 17
+ 21023 21011
+ 669 117
+ 21025 21014
= 21024 21026
imp 21027 89
all 21028
imp 21029 89
imp 21030 89
all 21031
imp 21032 89
+ 618 17
+ 21034 21011
+ 633 117
+ 21036 21014
= 21035 21037
imp 21038 89
all 21039
imp 21040 89
imp 21041 89
all 21042
imp 21043 89
imp 21033 21044
imp 21022 21045
all 21046
* 440 468
+ 21048 616
+ 21049 132
* 444 5
+ 21050 21051
+ 496 20212
+ 487 650
+ 21053 21054
* 444 1
+ 21055 21056
= 21052 21057
imp 21058 89
all 21059
imp 21060 89
imp 21061 89
all 21062
imp 21063 89
+ 21054 17
+ 21065 21051
+ 1039 21056
= 21066 21067
imp 21068 89
all 21069
imp 21070 89
imp 21071 89
all 21072
imp 21073 89
+ 21049 17
+ 21075 21051
+ 21053 117
+ 21077 21056
= 21076 21078
imp 21079 89
all 21080
imp 21081 89
imp 21082 89
all 21083
imp 21084 89
imp 21074 21085
imp 21064 21086
all 21087
all 21088
* 444 469
+ 21090 21048
+ 21091 132
+ 21092 1150
* 440 469
+ 21094 20261
+ 21095 503
+ 21096 1153
= 21093 21097
imp 21098 89
all 21099
imp 21100 89
imp 21101 89
all 21102
imp 21103 89
+ 1121 1150
+ 1039 1153
= 21105 21106
imp 21107 89
all 21108
imp 21109 89
imp 21110 89
all 21111
imp 21112 89
+ 21091 17
+ 21114 1150
+ 21095 117
+ 21116 1153
= 21115 21117
imp 21118 89
all 21119
imp 21120 89
imp 21121 89
all 21122
imp 21123 89
imp 21113 21124
imp 21104 21125
all 21126
all 21127
all 21128
* 427 465
+ 21130 21090
+ 21131 132
* 435 5
+ 21132 21133
* 435 1
+ 1112 21135
= 21134 21136
imp 21137 89
all 21138
imp 21139 89
imp 21140 89
all 21141
imp 21142 89
+ 1121 21133
+ 1039 21135
= 21144 21145
imp 21146 89
all 21147
imp 21148 89
imp 21149 89
all 21150
imp 21151 89
+ 21131 17
+ 21153 21133
+ 686 21135
= 21154 21155
imp 21156 89
all 21157
imp 21158 89
imp 21159 89
all 21160
imp 21161 89
imp 21152 21162
imp 21143 21163
all 21164
all 21165
all 21166
all 21167
+ 1110 10628
+ 1112 10637
= 21169 21170
imp 21171 89
all 21172
imp 21173 89
imp 21174 89
all 21175
imp 21176 89
+ 1121 10628
+ 1039 10637
= 21178 21179
imp 21180 89
all 21181
imp 21182 89
imp 21183 89
all 21184
imp 21185 89
+ 685 10628
+ 686 10637
= 21187 21188
imp 21189 89
all 21190
imp 21191 89
imp 21192 89
all 21193
imp 21194 89
imp 21186 21195
imp 21177 21196
all 21197
all 21198
all 21199
all 21200
all 21201
spec 1147 468 2510
spec 21202 727 21203
spec 21168 735 21204
spec 21129 746 21205
spec 21089 755 21206
spec 21047 738 21207
spec 21009 730 21208
+ 1164 672
+ 469 468
+ 21211 656
= 21210 21212
imp 21213 89
all 21214
imp 21215 89
imp 21216 89
all 21217
imp 21218 89
+ 617 659
+ 20970 676
+ 21220 21221
+ 21222 672
+ 668 639
+ 651 734
+ 21224 21225
+ 21226 656
= 21223 21227
imp 21228 89
all 21229
imp 21230 89
imp 21231 89
all 21232
imp 21233 89
imp 21219 21234
+ 463 468
+ 21236 21011
+ 465 469
+ 21238 21014
= 21237 21239
imp 21240 89
all 21241
imp 21242 89
imp 21243 89
all 21244
imp 21245 89
+ 640 660
+ 21247 21011
+ 625 677
+ 21249 21014
= 21248 21250
imp 21251 89
all 21252
imp 21253 89
imp 21254 89
all 21255
imp 21256 89
imp 21246 21257
all 21258
+ 1491 21051
+ 463 465
+ 21261 21056
= 21260 21262
imp 21263 89
all 21264
imp 21265 89
imp 21266 89
all 21267
imp 21268 89
+ 2163 624
+ 753 639
+ 21270 21271
+ 21272 21051
+ 638 2179
+ 623 151
+ 21274 21275
+ 21276 21056
= 21273 21277
imp 21278 89
all 21279
imp 21280 89
imp 21281 89
all 21282
imp 21283 89
imp 21269 21284
all 21285
all 21286
+ 2180 755
+ 21288 1150
+ 2165 746
+ 21290 1153
= 21289 21291
imp 21292 89
all 21293
imp 21294 89
imp 21295 89
all 21296
imp 21297 89
imp 1209 21298
all 21299
all 21300
all 21301
+ 3023 21133
= 21303 21136
imp 21304 89
all 21305
imp 21306 89
imp 21307 89
all 21308
imp 21309 89
+ 19599 726
+ 21311 755
+ 21312 21133
+ 733 19563
+ 21314 746
+ 21315 21135
= 21313 21316
imp 21317 89
all 21318
imp 21319 89
imp 21320 89
all 21321
imp 21322 89
imp 21310 21323
all 21324
all 21325
all 21326
all 21327
+ 2066 10628
+ 2068 10637
= 21329 21330
imp 21331 89
all 21332
imp 21333 89
imp 21334 89
all 21335
imp 21336 89
imp 21177 21337
all 21338
all 21339
all 21340
all 21341
all 21342
spec 2083 468 2510
spec 21343 483 21344
spec 21328 474 21345
spec 21302 503 21346
spec 21287 132 21347
spec 21259 117 21348
spec 21235 17 21349
mp 1403 21350 2510
mp 20968 21209 21351
* 503 483
* 132 474
+ 21353 21354
+ 21355 735
+ 21356 655
* 132 483
* 503 474
+ 21358 21359
+ 21360 727
+ 21361 673
= 21357 21362
imp 21363 89
all 21364
imp 21365 89
imp 21366 89
all 21367
imp 21368 89
+ 20943 21360
+ 21370 655
+ 20948 21355
+ 21372 673
= 21371 21373
imp 21374 89
all 21375
imp 21376 89
imp 21377 89
all 21378
imp 21379 89
* 474 483
+ 513 21381
+ 20975 21382
+ 21383 672
+ 527 21353
+ 20971 21385
+ 21386 656
= 21384 21387
imp 21388 89
all 21389
imp 21390 89
imp 21391 89
all 21392
imp 21393 89
+ 21385 17
+ 21395 672
+ 21382 20987
+ 21397 656
= 21396 21398
imp 21399 89
all 21400
imp 21401 89
imp 21402 89
all 21403
imp 21404 89
imp 21405 20996
imp 21394 21406
+ 652 537
+ 21408 21011
+ 669 528
+ 21410 21014
= 21409 21411
imp 21412 89
all 21413
imp 21414 89
imp 21415 89
all 21416
imp 21417 89
+ 528 17
+ 21419 21011
+ 537 117
+ 21421 21014
= 21420 21422
imp 21423 89
all 21424
imp 21425 89
imp 21426 89
all 21427
imp 21428 89
imp 21429 21033
imp 21418 21430
all 21431
+ 21054 132
+ 21433 21051
+ 471 631
+ 490 526
+ 21435 21436
+ 21437 21056
= 21434 21438
imp 21439 89
all 21440
imp 21441 89
imp 21442 89
all 21443
imp 21444 89
+ 21436 17
+ 21446 21051
= 21447 21067
imp 21448 89
all 21449
imp 21450 89
imp 21451 89
all 21452
imp 21453 89
+ 21435 117
+ 21455 21056
= 21066 21456
imp 21457 89
all 21458
imp 21459 89
imp 21460 89
all 21461
imp 21462 89
imp 21454 21463
imp 21445 21464
all 21465
all 21466
* 17 503
* 117 132
+ 21468 21469
+ 488 132
+ 21471 1150
+ 497 503
+ 21473 1153
= 21472 21474
imp 21475 89
all 21476
imp 21477 89
imp 21478 89
all 21479
imp 21480 89
+ 488 17
+ 21482 1150
+ 497 117
+ 21484 1153
= 21483 21485
imp 21486 89
all 21487
imp 21488 89
imp 21489 89
all 21490
imp 21491 89
imp 21113 21492
imp 21481 21493
all 21494
all 21495
all 21496
* 117 503
* 17 132
+ 21498 21499
* 440 465
+ 21501 486
+ 21502 132
+ 21503 21133
= 21504 21136
imp 21505 89
all 21506
imp 21507 89
imp 21508 89
all 21509
imp 21510 89
+ 21502 17
+ 21512 21133
= 21513 21155
imp 21514 89
all 21515
imp 21516 89
imp 21517 89
all 21518
imp 21519 89
imp 21152 21520
imp 21511 21521
all 21522
all 21523
all 21524
all 21525
spec 21202 746 21203
spec 21526 755 21527
spec 21497 21500 21528
spec 21467 21470 21529
spec 21432 738 21530
spec 21407 730 21531
+ 746 21470
+ 755 21500
= 21533 21534
+ 20942 745
+ 21536 1
* 503 132
+ 21538 733
+ 21354 21498
+ 21539 21540
= 21537 21541
= 20986 21387
imp 21543 89
all 21544
imp 21545 89
imp 21546 89
all 21547
imp 21548 89
imp 21542 21549
+ 20943 1
+ 20948 5
= 21551 21552
imp 21553 21033
all 21554
+ 20975 1
= 21556 18
imp 21557 21074
all 21558
all 21559
imp 1331 21113
all 21561
all 21562
all 21563
spec 1336 468 2510
spec 21564 746 21565
spec 21560 755 21566
spec 21555 21500 21567
spec 21550 21470 21568
* 117 474
* 132 503
+ 21570 21571
+ 21536 21572
= 21573 1
+ 21469 21498
+ 21468 21575
+ 21499 21576
= 1 21541
= 21541 1
+ 21499 21498
+ 21470 21580
+ 21498 21354
+ 21572 21582
= 21583 1
+ 21499 21575
+ 21468 21585
+ 21498 1
+ 21570 21587
+ 21570 1
+ 21498 21589
= 21588 21590
+ 21358 8
+ 21358 1
+ 5 21593
= 21592 21594
all 21595
spec 34 21468 2510
spec 21596 21499 21597
spec 21591 21575 21598
+ 21469 21580
+ 21468 21600
+ 21571 21582
+ 21570 21602
= 21603 21589
+ 21571 21587
+ 21571 1
+ 21498 21606
= 21605 21607
+ 21359 8
+ 21359 1
+ 5 21610
= 21609 21611
all 21612
spec 34 21469 2510
spec 21613 21499 21614
spec 21608 21498 21615
refl 21601
law 21617
subst 21604 21600 21585 21616 21618
+ 21572 1
+ 21570 21606
= 21620 21621
+ 21358 5
+ 21623 1
= 21624 21592
all 21625
spec 23 21468 2510
spec 21626 21469 21627
spec 21622 21580 21628
subst 21584 21601 21586 21619 21629
subst 21584 21586 21577 21599 21630
+ 21470 21500
+ 21572 21540
= 21633 21620
+ 21354 1
+ 1 21354
= 21635 21636
spec 15 21498 2510
spec 21637 21499 21638
refl 21632
law 21640
subst 21634 21500 21580 21639 21641
+ 1 21540
= 21541 21643
= 21539 1
+ 21469 21468
+ 1 21571
= 21606 21647
spec 15 21469 2510
spec 21648 21468 21649
+ 21469 754
+ 21571 733
= 21652 21606
* 1 474
= 743 21654
spec 66 503 2510
spec 21655 17 21656
refl 21651
law 21658
subst 21653 754 21468 21657 21659
+ 1 733
= 21539 21661
* 1 503
= 729 21663
spec 66 132 2510
spec 21664 117 21665
refl 755
law 21667
subst 21662 753 21469 21666 21668
subst 21645 21651 21646 21660 21669
subst 21645 21646 21470 21650 21670
refl 21534
law 21672
subst 21644 755 21470 21671 21673
subst 21579 21632 21581 21642 21674
subst 21579 21581 21577 21631 21675
subst 21578 21534 21577 21676 21673
+ 21580 21470
+ 21582 21572
= 21679 1
+ 21498 21470
+ 21499 21681
+ 21354 21572
+ 21498 21683
= 21684 21587
= 21683 1
+ 21498 21469
+ 21468 21687
+ 21354 21571
+ 21570 21689
= 21690 21589
spec 21637 21469 21638
refl 21688
law 21693
subst 21691 21687 21575 21692 21694
+ 21354 21589
+ 21570 21635
= 21696 21697
+ 21353 8
+ 21353 1
+ 5 21700
= 21699 21701
all 21702
spec 34 21498 2510
spec 21703 21468 21704
spec 21698 21469 21705
subst 21686 21688 21576 21695 21706
refl 21682
law 21708
subst 21685 21681 21576 21707 21709
+ 21582 1
+ 21498 21635
= 21711 21712
+ 21354 5
+ 21714 1
+ 21354 8
= 21715 21716
all 21717
spec 23 21499 2510
spec 21718 21498 21719
spec 21713 21470 21720
subst 21680 21682 21577 21710 21721
+ 1 21572
= 21573 21723
= 21536 1
+ 21498 151
+ 21354 745
= 21727 21635
spec 21664 17 21665
refl 21726
law 21730
subst 21728 151 21499 21729 21731
+ 1 745
= 21536 21733
spec 21655 117 21656
refl 746
law 21736
subst 21734 745 21498 21735 21737
subst 21725 21726 21500 21732 21738
subst 21725 21500 21580 21639 21739
refl 21533
law 21741
subst 21724 746 21580 21740 21742
subst 21574 21678 21577 21722 21743
subst 21574 21577 21534 21677 21744
mp 21535 21569 21745
mp 21380 21532 21746
* 117 483
* 17 474
+ 21748 21749
+ 21750 735
+ 21751 655
* 17 483
+ 21753 21570
+ 21754 727
+ 21755 673
= 21752 21756
imp 21757 89
all 21758
imp 21759 89
imp 21760 89
all 21761
imp 21762 89
+ 21355 21754
+ 21764 655
+ 21360 21750
+ 21766 673
= 21765 21767
imp 21768 89
all 21769
imp 21770 89
imp 21771 89
all 21772
imp 21773 89
* 117 468
+ 21775 21358
+ 21385 21776
+ 21777 672
+ 521 21748
+ 21382 21779
+ 21780 656
= 21778 21781
imp 21782 89
all 21783
imp 21784 89
imp 21785 89
all 21786
imp 21787 89
+ 21779 17
+ 21789 672
+ 21776 20987
+ 21791 656
= 21790 21792
imp 21793 89
all 21794
imp 21795 89
imp 21796 89
all 21797
imp 21798 89
imp 21799 21405
imp 21788 21800
+ 528 514
+ 21802 21011
+ 537 522
+ 21804 21014
= 21803 21805
imp 21806 89
all 21807
imp 21808 89
imp 21809 89
all 21810
imp 21811 89
+ 522 17
+ 21813 21011
+ 514 117
+ 21815 21014
= 21814 21816
imp 21817 89
all 21818
imp 21819 89
imp 21820 89
all 21821
imp 21822 89
imp 21823 21429
imp 21812 21824
all 21825
+ 21436 132
+ 21827 21051
+ 518 470
+ 510 520
+ 21829 21830
+ 21831 21056
= 21828 21832
imp 21833 89
all 21834
imp 21835 89
imp 21836 89
all 21837
imp 21838 89
+ 21830 17
+ 21840 21051
= 21841 21067
imp 21842 89
all 21843
imp 21844 89
imp 21845 89
all 21846
imp 21847 89
+ 21829 117
+ 21849 21056
= 21447 21850
imp 21851 89
all 21852
imp 21853 89
imp 21854 89
all 21855
imp 21856 89
imp 21848 21857
imp 21839 21858
all 21859
all 21860
* 5 132
+ 21663 21862
+ 491 132
+ 21864 1150
+ 500 503
+ 21866 1153
= 21865 21867
imp 21868 89
all 21869
imp 21870 89
imp 21871 89
all 21872
imp 21873 89
+ 491 17
+ 21875 1150
+ 500 117
+ 21877 1153
= 21876 21878
imp 21879 89
all 21880
imp 21881 89
imp 21882 89
all 21883
imp 21884 89
imp 21113 21885
imp 21874 21886
all 21887
all 21888
all 21889
* 5 503
+ 21891 18637
* 465 440
+ 21893 489
+ 21894 132
+ 21895 21133
= 21896 21136
imp 21897 89
all 21898
imp 21899 89
imp 21900 89
all 21901
imp 21902 89
+ 21894 17
+ 21904 21133
= 21905 21155
imp 21906 89
all 21907
imp 21908 89
imp 21909 89
all 21910
imp 21911 89
imp 21152 21912
imp 21903 21913
all 21914
all 21915
all 21916
all 21917
spec 21202 21500 21203
spec 21918 21470 21919
spec 21890 21892 21920
spec 21861 21863 21921
spec 21826 738 21922
spec 21801 730 21923
+ 686 672
+ 18956 656
= 21925 21926
imp 21927 89
all 21928
imp 21929 89
imp 21930 89
all 21931
imp 21932 89
+ 527 754
+ 21775 151
+ 21934 21935
+ 21936 672
+ 513 726
+ 521 2052
+ 21938 21939
+ 21940 656
= 21937 21941
imp 21942 89
all 21943
imp 21944 89
imp 21945 89
all 21946
imp 21947 89
imp 21933 21948
+ 1110 21011
+ 1112 21014
= 21950 21951
imp 21952 89
all 21953
imp 21954 89
imp 21955 89
all 21956
imp 21957 89
+ 2066 21011
+ 2068 21014
= 21959 21960
imp 21961 89
all 21962
imp 21963 89
imp 21964 89
all 21965
imp 21966 89
imp 21958 21967
all 21968
+ 1417 21051
+ 483 474
+ 21971 21056
= 21970 21972
imp 21973 89
all 21974
imp 21975 89
imp 21976 89
all 21977
imp 21978 89
+ 658 734
+ 753 726
+ 21980 21981
+ 21982 21051
+ 725 676
+ 733 151
+ 21984 21985
+ 21986 21056
= 21983 21987
imp 21988 89
all 21989
imp 21990 89
imp 21991 89
all 21992
imp 21993 89
imp 21979 21994
all 21995
all 21996
+ 677 755
+ 21998 1150
+ 660 746
+ 22000 1153
= 21999 22001
imp 22002 89
all 22003
imp 22004 89
imp 22005 89
all 22006
imp 22007 89
imp 1186 22008
all 22009
all 22010
all 22011
+ 465 132
+ 22013 21133
= 22014 21136
imp 22015 89
all 22016
imp 22017 89
imp 22018 89
all 22019
imp 22020 89
+ 623 726
+ 22022 755
+ 22023 21133
+ 733 639
+ 22025 746
+ 22026 21135
= 22024 22027
imp 22028 89
all 22029
imp 22030 89
imp 22031 89
all 22032
imp 22033 89
imp 22021 22034
all 22035
all 22036
all 22037
all 22038
spec 21343 117 21344
spec 22039 17 22040
spec 22012 5 22041
spec 21997 1 22042
spec 21969 503 22043
spec 21949 132 22044
mp 1412 22045 2510
mp 21774 21924 22046
+ 21892 730
+ 21863 738
= 22048 22049
+ 21749 21891
+ 22051 1
* 5 474
+ 22053 21468
+ 726 736
+ 22054 22055
= 22052 22056
imp 22057 21799
+ 21750 1
+ 21754 5
= 22059 22060
imp 22061 21823
all 22062
+ 21779 1
= 22064 18
imp 22065 21848
all 22066
all 22067
spec 21564 21892 21565
spec 22068 21863 22069
spec 22063 738 22070
spec 22058 730 22071
+ 754 750
+ 22051 22073
= 22074 1
+ 21862 21891
+ 21663 22076
+ 18637 22077
= 1 22056
= 22056 1
+ 18637 21891
+ 21863 22081
+ 21891 21749
+ 22054 22083
= 22084 1
+ 18637 22076
+ 21663 22086
+ 21891 1
+ 22053 22088
+ 22053 1
+ 21891 22090
= 22089 22091
+ 21753 8
+ 21753 1
+ 5 22094
= 22093 22095
all 22096
spec 34 21663 2510
spec 22097 18637 22098
spec 22092 22076 22099
+ 21862 22081
+ 21663 22101
+ 21468 22083
+ 22053 22103
= 22104 22090
+ 21468 22088
+ 21468 1
+ 21891 22107
= 22106 22108
+ 21570 8
+ 5 21589
= 22110 22111
all 22112
spec 34 21862 2510
spec 22113 18637 22114
spec 22109 21891 22115
refl 22102
law 22117
subst 22105 22101 22086 22116 22118
+ 22054 1
+ 22053 22107
= 22120 22121
+ 21753 5
+ 22123 1
= 22124 22093
all 22125
spec 23 21663 2510
spec 22126 21862 22127
spec 22122 22081 22128
subst 22085 22102 22087 22119 22129
subst 22085 22087 22078 22100 22130
= 22056 22120
= 22055 1
+ 21749 1
+ 1 21749
= 22134 22135
spec 15 21891 2510
spec 22136 18637 22137
+ 21891 737
+ 21749 736
= 22140 22134
spec 21664 1 21665
refl 22139
law 22143
subst 22141 737 18637 22142 22144
+ 1 736
= 22055 22146
spec 21655 5 21656
refl 738
law 22149
subst 22147 736 21891 22148 22150
subst 22133 22139 21892 22145 22151
subst 22133 21892 22081 22138 22152
refl 22049
law 22154
subst 22132 738 22081 22153 22155
subst 22080 22082 22078 22131 22156
subst 22079 22049 22078 22157 22155
+ 22081 21863
+ 22083 22054
= 22160 1
+ 21891 21863
+ 18637 22162
+ 21749 22054
+ 21891 22164
= 22165 22088
= 22164 1
+ 21891 21862
+ 21663 22168
+ 21749 21468
+ 22053 22170
= 22171 22090
spec 22136 21862 22137
refl 22169
law 22174
subst 22172 22168 22076 22173 22175
+ 21749 22090
+ 22053 22134
= 22177 22178
+ 21748 8
+ 21748 1
+ 5 22181
= 22180 22182
all 22183
spec 34 21891 2510
spec 22184 21663 22185
spec 22179 21862 22186
subst 22167 22169 22077 22176 22187
refl 22163
law 22189
subst 22166 22162 22077 22188 22190
+ 22083 1
+ 21891 22134
= 22192 22193
+ 21749 5
+ 22195 1
+ 21749 8
= 22196 22197
all 22198
spec 23 18637 2510
spec 22199 21891 22200
spec 22194 21863 22201
subst 22161 22163 22078 22191 22202
+ 22081 730
+ 22083 22073
= 22205 22192
= 22073 1
+ 21862 21663
+ 1 21468
= 22107 22209
spec 15 21862 2510
spec 22210 21663 22211
+ 21862 729
+ 21468 750
= 22214 22107
spec 21655 1 21656
refl 22213
law 22217
subst 22215 729 21663 22216 22218
+ 1 750
= 22073 22220
spec 21664 5 21665
refl 730
law 22223
subst 22221 728 21862 22222 22224
subst 22207 22213 22208 22219 22225
subst 22207 22208 21863 22212 22226
refl 22204
law 22228
subst 22206 730 21863 22227 22229
+ 1 22073
= 22074 22231
refl 22048
law 22233
subst 22232 21892 22081 22138 22234
subst 22075 22204 22159 22230 22235
subst 22075 22159 22078 22203 22236
subst 22075 22078 22049 22158 22237
mp 22050 22072 22238
mp 21763 22047 22239
mp 21369 21747 22240
mp 20957 21352 22241
intro 22242
intro 22243
gen 22244
gen 22245
gen 22246
gen 22247
gen 22248
gen 22249
gen 22250
gen 22251
gen 22252
mp 2106 20940 22253
intro 22254
+ 20987 21539
+ 22256 626
+ 17 642
= 22257 22258
imp 22259 89
all 22260
imp 22261 89
imp 22262 89
all 22263
imp 22264 89
* 1039 5
* 1121 1
+ 22266 22267
+ 153 70
+ 730 22269
* 18956 17
* 686 5
+ 22271 22272
= 22273 1
+ 18868 21862
+ 21663 22275
+ 17062 22276
+ 151 153
+ 22073 22278
= 1 22279
= 22279 1
+ 17062 18868
+ 21863 22282
+ 18868 21499
+ 22054 22284
= 22285 1
+ 17062 22275
+ 21663 22287
+ 22053 18870
+ 18868 22090
= 22289 22290
spec 22097 17062 22098
spec 22291 22275 22292
+ 21862 22282
+ 21663 22294
+ 21468 22284
+ 22053 22296
= 22297 22090
= 22296 1
+ 21862 18868
+ 17062 22300
+ 21468 21499
+ 18868 22302
= 22303 18870
spec 22210 18868 22211
refl 22301
law 22306
subst 22304 22300 22275 22305 22307
+ 21468 18870
+ 18868 22107
= 22309 22310
spec 22113 17062 22114
spec 22311 18868 22312
subst 22299 22301 22287 22308 22313
refl 22295
law 22315
subst 22298 22294 22287 22314 22316
spec 22122 22282 22128
subst 22286 22295 22288 22317 22318
subst 22286 22288 22277 22293 22319
+ 21863 22269
+ 22054 22278
= 22322 22120
= 22278 1
+ 18868 17062
+ 21499 1
+ 1 21499
= 22326 22327
spec 15 18868 2510
spec 22328 17062 22329
+ 18868 70
+ 21499 153
= 22332 22326
refl 22331
law 22334
subst 22333 70 17062 18891 22335
= 22278 18895
= 737 18637
spec 66 117 2510
spec 22338 5 22339
refl 22269
law 22341
subst 22337 153 18868 22340 22342
subst 22324 22331 22325 22336 22343
subst 22324 22325 22282 22330 22344
refl 22321
law 22346
subst 22323 22269 22282 22345 22347
+ 1 22278
= 22279 22349
refl 22270
law 22351
subst 22350 730 21863 22227 22352
subst 22281 22321 22283 22348 22353
subst 22281 22283 22277 22320 22354
subst 22280 22270 22277 22355 22352
+ 17062 21663
+ 22275 22357
+ 21499 21468
+ 18868 22053
+ 22359 22360
= 22361 1
+ 17062 21863
+ 18868 22363
+ 18868 22054
+ 21499 22365
= 22366 1
+ 18868 21863
+ 17062 22368
+ 21499 22054
+ 18868 22370
= 22371 18870
+ 21499 22090
+ 22053 22326
= 22373 22374
+ 21498 8
+ 5 21587
= 22376 22377
all 22378
spec 34 18868 2510
spec 22379 21663 22380
spec 22375 21862 22381
refl 22369
law 22383
subst 22372 22368 22276 22382 22384
+ 21499 18870
+ 18868 22326
= 22386 22387
spec 22379 17062 22380
spec 22388 21863 22389
subst 22367 22369 22277 22385 22390
+ 21862 22357
+ 18868 22392
+ 21468 22360
+ 21499 22394
= 22395 22326
= 22394 1
+ 17062 22208
+ 21468 22053
+ 18868 22399
= 22400 18870
refl 22398
law 22402
subst 22401 22208 21863 22212 22403
spec 22311 21663 22312
subst 22397 22398 22363 22404 22405
refl 22393
law 22407
subst 22396 22392 22363 22406 22408
+ 22359 1
+ 21499 22107
= 22410 22411
+ 21498 5
+ 22413 1
= 22414 22376
all 22415
spec 23 18868 2510
spec 22416 21862 22417
spec 22412 22357 22418
subst 22362 22393 22364 22409 22419
subst 22362 22364 22277 22391 22420
+ 22275 22267
+ 22359 22272
= 22423 22410
= 22272 1
* 1250 1
* 1297 5
= 22427 1
+ 70 729
+ 153 750
= 22430 1
+ 17062 729
+ 18868 750
= 22433 18870
refl 22432
law 22435
subst 22434 729 21663 22216 22436
= 22430 22220
refl 22429
law 22439
subst 22438 70 17062 18891 22440
subst 22431 22432 22357 22437 22441
* 1297 1
+ 867 743
= 22443 22444
* 689 1
+ 737 59
= 22446 22447
all 22448
spec 80 17 2510
spec 22449 503 22450
spec 22445 1 22451
subst 22428 22429 22357 22442 22452
= 22272 64
+ 474 1
+ 1 474
= 22455 22456
spec 15 503 2510
spec 22457 17 22458
refl 22267
law 22460
subst 22454 1121 1250 22459 22461
subst 22425 22426 22357 22453 22462
refl 22422
law 22464
subst 22424 22267 22357 22463 22465
+ 1 22272
= 22273 22467
= 22271 1
* 1248 5
* 17494 17
= 22471 1
+ 153 728
+ 151 754
= 22474 1
+ 18868 728
+ 21499 754
= 22477 22326
refl 22476
law 22479
subst 22478 728 21862 22222 22480
+ 1 754
= 22474 22482
refl 22473
law 22484
subst 22483 153 18868 22340 22485
subst 22475 22476 22275 22481 22486
* 17494 1
+ 737 729
= 22488 22489
* 17863 1
+ 729 59
= 22491 22492
all 22493
spec 80 117 2510
spec 22494 132 22495
spec 22490 5 22496
subst 22472 22473 22275 22487 22497
= 22271 17062
+ 1 503
= 688 22500
spec 15 132 2510
spec 22501 117 22502
refl 22266
law 22504
subst 22499 1039 1248 22503 22505
subst 22469 22470 22275 22498 22506
refl 22268
law 22508
subst 22468 22266 22275 22507 22509
subst 22274 22422 22358 22466 22510
subst 22274 22358 22277 22421 22511
subst 22274 22277 22270 22356 22512
+ 17 626
* 21971 132
* 1178 117
+ 22515 22516
+ 22517 642
= 22514 22518
imp 22519 89
all 22520
imp 22521 89
imp 22522 89
all 22523
imp 22524 89
* 1121 5
* 1039 1
+ 22526 22527
+ 69 867
+ 738 22529
* 686 17
* 18956 5
+ 22531 22532
= 22533 1
+ 18862 21891
+ 18637 22535
+ 18054 22536
+ 2052 728
+ 22055 22538
= 1 22539
= 22539 1
+ 18054 18862
+ 22081 22542
+ 21862 18912
+ 22083 22544
= 22545 1
+ 18054 22535
+ 18637 22547
+ 21862 1
+ 21891 22549
+ 21862 22088
= 22550 22551
+ 5 22134
= 22197 22553
all 22554
spec 34 18637 2510
spec 22555 18054 22556
spec 22552 22535 22557
+ 21891 22542
+ 18637 22559
+ 21749 22544
+ 21891 22561
= 22562 22088
= 22561 1
+ 21891 18862
+ 18054 22565
+ 21749 18912
+ 21862 22567
= 22568 22549
spec 22136 18862 22137
refl 22566
law 22571
subst 22569 22565 22535 22570 22572
+ 21749 22549
+ 21862 22134
= 22574 22575
spec 22184 18054 22185
spec 22576 18862 22577
subst 22564 22566 22547 22573 22578
refl 22560
law 22580
subst 22563 22559 22547 22579 22581
spec 22194 22542 22201
subst 22546 22560 22548 22582 22583
subst 22546 22548 22537 22558 22584
+ 22081 22529
+ 22083 22538
= 22587 22192
= 22538 1
+ 18862 18054
spec 18915 18054 18916
+ 18862 867
+ 18912 728
= 22593 18913
spec 22338 1 22339
refl 22592
law 22596
subst 22594 867 18054 22595 22597
+ 1 728
= 22538 22599
refl 22529
law 22601
subst 22600 69 18862 18874 22602
subst 22589 22592 22590 22598 22603
subst 22589 22590 22542 22591 22604
refl 22586
law 22606
subst 22588 22529 22542 22605 22607
+ 1 22538
= 22539 22609
refl 22530
law 22611
subst 22610 738 22081 22153 22612
subst 22541 22586 22543 22608 22613
subst 22541 22543 22537 22585 22614
subst 22540 22530 22537 22615 22612
+ 18054 18637
+ 22535 22617
+ 18912 21749
+ 22619 22076
= 22620 1
+ 18054 22081
+ 18862 22622
+ 21862 22083
+ 18912 22624
= 22625 1
+ 18862 22081
+ 18054 22627
+ 18912 22083
+ 21862 22629
= 22630 22549
+ 18912 22088
+ 21891 18913
= 22632 22633
+ 21469 8
+ 21469 1
+ 5 22636
= 22635 22637
all 22638
spec 34 18862 2510
spec 22639 18637 22640
spec 22634 21891 22641
refl 22628
law 22643
subst 22631 22627 22536 22642 22644
+ 18912 22549
+ 21862 18913
= 22646 22647
spec 22639 18054 22640
spec 22648 22081 22649
subst 22626 22628 22537 22645 22650
+ 21891 22617
+ 18862 22652
+ 21749 22076
+ 18912 22654
= 22655 18913
= 22654 1
+ 18054 21892
+ 21862 22051
= 22659 22549
refl 22658
law 22661
subst 22660 21892 22081 22138 22662
spec 22576 18637 22577
subst 22657 22658 22622 22663 22664
refl 22653
law 22666
subst 22656 22652 22622 22665 22667
+ 22619 1
+ 18912 22134
= 22669 22670
+ 21469 5
+ 22672 1
= 22673 22635
all 22674
spec 23 18862 2510
spec 22675 21891 22676
spec 22671 22617 22677
subst 22621 22653 22623 22668 22678
subst 22621 22623 22537 22651 22679
+ 22535 22527
+ 22619 22532
= 22682 22669
= 22532 1
* 1248 1
* 17494 5
= 22686 1
+ 867 737
+ 728 736
= 22689 1
+ 18054 737
+ 21862 736
= 22692 22549
refl 22691
law 22694
subst 22693 737 18637 22142 22695
= 22689 22146
refl 22688
law 22698
subst 22697 867 18054 22595 22699
subst 22690 22691 22617 22696 22700
spec 22490 1 22496
subst 22687 22688 22617 22701 22702
= 22532 64
refl 22527
law 22705
subst 22704 1039 1248 22503 22706
subst 22684 22685 22617 22703 22707
refl 22681
law 22709
subst 22683 22527 22617 22708 22710
+ 1 22532
= 22533 22712
= 22531 1
* 1250 5
* 1297 17
= 22716 1
+ 69 736
+ 2052 726
= 22719 1
+ 18862 736
+ 18912 726
= 22722 18913
refl 22721
law 22724
subst 22723 736 21891 22148 22725
+ 1 726
= 22719 22727
refl 22718
law 22729
subst 22728 69 18862 18874 22730
subst 22720 22721 22535 22726 22731
spec 22445 5 22451
subst 22717 22718 22535 22732 22733
= 22531 17062
refl 22526
law 22736
subst 22735 1121 1250 22459 22737
subst 22714 22715 22535 22734 22738
refl 22528
law 22740
subst 22713 22526 22535 22739 22741
subst 22534 22681 22618 22711 22742
subst 22534 22618 22537 22680 22743
subst 22534 22537 22530 22616 22744
* 1112 17
+ 22746 641
* 1110 17
+ 22748 627
= 22747 22749
imp 22750 89
all 22751
imp 22752 89
imp 22753 89
all 22754
imp 22755 89
* 1110 117
+ 22757 641
* 1112 117
+ 22759 627
= 22758 22760
imp 22761 89
all 22762
imp 22763 89
imp 22764 89
all 22765
imp 22766 89
* 1178 132
+ 22768 626
+ 22515 642
= 22769 22770
imp 22771 89
all 22772
imp 22773 89
imp 22774 89
all 22775
imp 22776 89
* 21971 117
+ 22778 626
= 22779 22258
imp 22780 89
all 22781
imp 22782 89
imp 22783 89
all 22784
imp 22785 89
+ 22768 22778
+ 22787 626
+ 22515 17
+ 22789 642
= 22788 22790
imp 22791 89
all 22792
imp 22793 89
imp 22794 89
all 22795
imp 22796 89
imp 22786 22797
imp 22777 22798
* 1393 503
+ 22800 655
* 1395 503
+ 22802 673
= 22801 22803
imp 22804 89
all 22805
imp 22806 89
imp 22807 89
all 22808
imp 22809 89
+ 117 655
+ 17 673
= 22811 22812
imp 22813 89
all 22814
imp 22815 89
imp 22816 89
all 22817
imp 22818 89
+ 22800 117
+ 22820 655
+ 22802 17
+ 22822 673
= 22821 22823
imp 22824 89
all 22825
imp 22826 89
imp 22827 89
all 22828
imp 22829 89
imp 22819 22830
imp 22810 22831
all 22832
* 1164 474
+ 22834 672
+ 132 656
= 22835 22836
imp 22837 89
all 22838
imp 22839 89
imp 22840 89
all 22841
imp 22842 89
+ 117 672
+ 17 656
= 22844 22845
imp 22846 89
all 22847
imp 22848 89
imp 22849 89
all 22850
imp 22851 89
+ 22834 117
+ 22853 672
+ 138 656
= 22854 22855
imp 22856 89
all 22857
imp 22858 89
imp 22859 89
all 22860
imp 22861 89
imp 22852 22862
imp 22843 22863
all 22864
all 22865
+ 503 21011
+ 132 21014
= 22867 22868
imp 22869 89
all 22870
imp 22871 89
imp 22872 89
all 22873
imp 22874 89
+ 117 21011
+ 17 21014
= 22876 22877
imp 22878 89
all 22879
imp 22880 89
imp 22881 89
all 22882
imp 22883 89
+ 1376 21011
+ 138 21014
= 22885 22886
imp 22887 89
all 22888
imp 22889 89
imp 22890 89
all 22891
imp 22892 89
imp 22884 22893
imp 22875 22894
all 22895
all 22896
all 22897
spec 1391 474 2510
spec 22898 22526 22899
spec 22866 22266 22900
spec 22833 22527 22901
spec 22799 22267 22902
+ 1178 626
+ 21971 642
= 22904 22905
imp 22906 89
all 22907
imp 22908 89
imp 22909 89
all 22910
imp 22911 89
* 1178 17
+ 22913 626
* 21971 17
+ 22915 642
= 22914 22916
imp 22917 89
all 22918
imp 22919 89
imp 22920 89
all 22921
imp 22922 89
imp 22912 22923
= 1394 19017
imp 22925 89
all 22926
imp 22927 89
imp 22928 89
all 22929
imp 22930 89
* 1393 17
+ 22932 655
+ 2052 673
= 22933 22934
imp 22935 89
all 22936
imp 22937 89
imp 22938 89
all 22939
imp 22940 89
imp 22931 22941
all 22942
+ 132 672
+ 117 656
= 22944 22945
imp 22946 89
all 22947
imp 22948 89
imp 22949 89
all 22950
imp 22951 89
+ 151 672
+ 2052 656
= 22953 22954
imp 22955 89
all 22956
imp 22957 89
imp 22958 89
all 22959
imp 22960 89
imp 22952 22961
all 22962
all 22963
spec 2064 474 2510
spec 22964 1121 22965
spec 22943 1039 22966
spec 22924 5 22967
mp 1120 22968 2510
mp 22767 22903 22969
+ 1110 627
= 19032 22971
imp 22972 89
all 22973
imp 22974 89
imp 22975 89
all 22976
imp 22977 89
+ 21971 626
+ 1178 642
= 22979 22980
imp 22981 89
all 22982
imp 22983 89
imp 22984 89
all 22985
imp 22986 89
+ 22915 626
+ 22913 642
= 22988 22989
imp 22990 89
all 22991
imp 22992 89
imp 22993 89
all 22994
imp 22995 89
imp 22987 22996
+ 1395 655
= 22998 19017
imp 22999 89
all 23000
imp 23001 89
imp 23002 89
all 23003
imp 23004 89
* 1395 17
+ 23006 655
= 23007 22934
imp 23008 89
all 23009
imp 23010 89
imp 23011 89
all 23012
imp 23013 89
imp 23005 23014
all 23015
spec 22964 1039 22965
spec 23016 1121 23017
spec 22997 1 23018
= 22904 22258
imp 23020 89
all 23021
imp 23022 89
imp 23023 89
all 23024
imp 23025 89
= 22514 22980
imp 23027 89
all 23028
imp 23029 89
imp 23030 89
all 23031
imp 23032 89
imp 23026 23033
+ 17 655
= 23035 19017
imp 23036 89
all 23037
imp 23038 89
imp 23039 89
all 23040
imp 23041 89
imp 22819 23042
all 23043
spec 947 474 2510
spec 23044 1121 23045
spec 23034 1039 23046
mp 1120 23047 2510
mp 22978 23019 23048
mp 22756 22970 23049
subst 22525 22528 22530 22745 23050
subst 22265 22268 22270 22513 23051
intro 23052
gen 23053
gen 23054
gen 23055
gen 23056
gen 23057
gen 23058
gen 23059
mp 2084 22255 23060
intro 23061
+ 745 750
+ 753 743
= 23063 23064
imp 23065 89
all 23066
imp 23067 89
imp 23068 89
all 23069
imp 23070 89
+ 20942 742
+ 21538 751
= 23072 23073
imp 23074 89
all 23075
imp 23076 89
imp 23077 89
all 23078
imp 23079 89
* 474 2052
+ 745 23081
= 23082 23064
imp 23083 89
all 23084
imp 23085 89
spec 23078 69 2510
* 503 69
+ 151 23088
* 503 70
+ 2052 23090
= 23089 23091
spec 23084 70 2510
= 23082 1
* 913 17
+ 503 726
* 23096 117
= 23097 1
* 914 17
+ 132 750
* 23100 117
= 23101 1
* 1 21468
+ 23103 18912
* 474 153
+ 753 23105
= 1 23106
= 23106 1
+ 18912 23103
+ 1 21469
= 22636 23110
spec 15 18912 2510
spec 23111 23103 23112
+ 18912 23090
+ 21469 23105
= 23115 22636
= 23105 1
* 503 17062
* 474 18868
= 23119 1
* 1 754
* 5 733
= 23122 59
refl 23121
law 23124
subst 23123 754 21468 21657 23125
* 21663 17
* 22053 1
* 5 743
= 23128 23129
spec 86 1 2510
spec 85 503 23131
spec 23130 17 23132
* 729 17
* 750 117
= 23135 18054
refl 23134
law 23137
subst 23136 729 21663 22216 23138
= 1 23135
* 750 1
* 474 59
= 23141 23142
* 742 1
* 483 59
= 23144 23145
all 23146
spec 86 503 2510
spec 23147 1 23148
spec 23143 17 23149
subst 23140 23134 23118 23150 23138
subst 23120 23134 23127 23139 23151
subst 23120 23127 23121 23133 23152
subst 23120 23121 23103 23126 23153
= 23105 743
refl 23090
law 23156
subst 23155 70 17062 18891 23157
subst 23117 23118 23103 23154 23158
refl 23114
law 23160
subst 23116 23090 23103 23159 23161
+ 1 23105
= 23106 23163
spec 22338 17 22339
refl 23091
law 23166
subst 23164 2052 18912 23165 23167
subst 23108 23114 23109 23162 23168
subst 23108 23109 23104 23113 23169
subst 23107 23091 23104 23170 23167
+ 21663 117
* 23172 17
+ 22053 132
* 23174 117
= 23175 1
+ 23127 2052
* 22053 117
+ 23178 753
= 23179 1
+ 23103 2052
* 5 21570
+ 23182 753
+ 23182 1
= 23183 23184
refl 23181
law 23186
subst 23185 2052 18912 23165 23187
+ 1 753
= 23179 23189
= 23178 1
subst 23191 23121 23103 23126 23133
refl 23177
law 23193
subst 23190 23127 23103 23192 23194
subst 23180 23181 23104 23188 23195
* 23174 1
+ 23128 737
= 23197 23198
* 22123 1
* 21753 1
+ 23201 59
= 23200 23202
all 23203
spec 80 21663 2510
spec 23204 117 23205
spec 23199 17 23206
subst 23176 23177 23104 23196 23207
= 23101 18054
= 23100 1
+ 117 21663
spec 17829 21663 17830
= 23100 133
refl 914
law 23214
subst 23213 729 21663 22216 23215
subst 23210 23211 23172 23212 23216
refl 23099
law 23218
subst 23209 914 23172 23217 23219
subst 23102 23173 23104 23208 23220
subst 23102 23104 23091 23171 23221
= 23097 18054
refl 23095
law 23224
subst 23223 913 914 2510 23225
subst 23098 23099 23091 23222 23226
* 5 21468
+ 23228 21499
= 1 23097
+ 21891 132
* 23231 17
+ 21749 503
* 23233 117
= 23234 1
* 21891 17
+ 23236 151
* 21749 117
+ 23238 745
= 23239 1
+ 23228 151
* 17 21570
+ 23242 745
+ 23242 1
= 23243 23244
refl 23241
law 23246
subst 23245 151 21499 21729 23247
= 23239 21733
= 23238 1
* 5 754
* 17 733
= 23252 70
refl 23251
law 23254
subst 23253 754 21468 21657 23255
* 21749 1
* 17 743
= 23257 23258
* 153 1
* 117 59
= 23260 23261
all 23262
spec 86 5 2510
spec 23263 503 23264
spec 23259 17 23265
subst 23250 23251 23228 23256 23266
refl 23237
law 23268
subst 23249 23236 23228 23267 23269
subst 23240 23241 23229 23248 23270
* 23233 1
+ 23257 729
= 23272 23273
+ 21748 5
* 23275 1
* 21748 1
+ 23277 59
= 23276 23278
all 23279
spec 80 21891 2510
spec 23280 132 23281
spec 23274 17 23282
subst 23235 23237 23229 23271 23283
= 23096 1
+ 132 21891
spec 22501 21891 22502
= 23096 688
refl 913
law 23289
subst 23288 736 21891 22148 23290
subst 23285 23286 23231 23287 23291
subst 23223 913 23231 23292 23225
subst 23098 23232 23229 23284 23293
subst 23230 23095 23229 23294 23225
+ 21499 23228
+ 1 21498
= 21587 23297
spec 15 21499 2510
spec 23298 23228 23299
+ 21499 23088
+ 21498 23081
= 23302 21587
= 23081 1
* 503 18862
* 474 18912
= 23306 1
* 736 17
* 726 117
= 23309 18054
refl 23308
law 23311
subst 23310 736 21891 22148 23312
= 1 23309
* 726 1
* 474 70
= 23315 23316
spec 23147 5 23148
spec 23317 17 23318
subst 23314 23308 23305 23319 23312
subst 23307 23308 23236 23313 23320
subst 23307 23236 23251 23266 23321
subst 23307 23251 23228 23256 23322
= 23081 743
refl 23088
law 23325
subst 23324 69 18862 18874 23326
subst 23304 23305 23228 23323 23327
refl 23301
law 23329
subst 23303 23088 23228 23328 23330
+ 1 23081
= 23082 23332
refl 23089
law 23334
subst 23333 151 21499 21729 23335
subst 23094 23301 23296 23331 23336
subst 23094 23296 23229 23300 23337
subst 23094 23229 23095 23295 23338
subst 23094 23095 23091 23227 23339
mp 23092 23093 23340
intro 23341
mp 23086 23087 23342
intro 23343
mp 23080 2510 23344
intro 23345
gen 23346
mp 917 2510 23347
intro 23348
dne 23349
mp 23071 2510 23350
intro 23351
gen 23352
mp 920 2510 23353
intro 23354
dne 23355
intro 23356
gen 23357
gen 23358
gen 23359
gen 23360
mp 2065 23062 23361
intro 23362
mp 2046 2510 2510
intro 23364
intro 23365
mp 2048 2510 23366
intro 23367
dne 23368
mp 2043 2510 2510
intro 23370
intro 23371
mp 2045 23369 23372
intro 23373
dne 23374
mp 1706 2510 2510
intro 23376
intro 23377
mp 2042 23375 23378
intro 23379
dne 23380
intro 23381
mp 2050 23363 23382
intro 23383
+ 1441 465
+ 23385 3011
+ 23386 10642
+ 1490 1509
+ 23388 10650
= 23387 23389
imp 23390 89
all 23391
imp 23392 89
imp 23393 89
all 23394
imp 23395 89
imp 19562 23396
imp 19553 23397
+ 1772 463
+ 23399 3041
+ 23400 10685
+ 435 117
+ 23385 23402
+ 23403 10691
= 23401 23404
imp 23405 89
all 23406
imp 23407 89
imp 23408 89
all 23409
imp 23410 89
imp 19598 23411
imp 19589 23412
all 23413
+ 1750 440
+ 23415 3075
+ 23416 10754
+ 3696 6698
+ 23418 10759
= 23417 23419
imp 23420 89
all 23421
imp 23422 89
imp 23423 89
all 23424
imp 23425 89
imp 19636 23426
imp 19628 23427
all 23428
all 23429
+ 1752 503
+ 23431 3101
+ 23432 10816
+ 1439 117
+ 3771 23434
+ 23435 10821
= 23433 23436
imp 23437 89
all 23438
imp 23439 89
imp 23440 89
all 23441
imp 23442 89
imp 19341 23443
imp 19668 23444
all 23445
all 23446
all 23447
+ 1745 503
+ 23449 1414
+ 23450 19363
+ 1752 132
+ 23452 6649
+ 23453 19369
= 23451 23454
imp 23455 89
all 23456
imp 23457 89
imp 23458 89
all 23459
imp 23460 89
imp 19386 23461
imp 19700 23462
all 23463
all 23464
all 23465
all 23466
+ 1747 503
+ 23468 1414
+ 23469 19410
+ 1745 132
+ 23471 1418
+ 23472 19416
= 23470 23473
imp 23474 89
all 23475
imp 23476 89
imp 23477 89
all 23478
imp 23479 89
imp 19433 23480
imp 19734 23481
all 23482
all 23483
all 23484
all 23485
all 23486
+ 5690 1414
+ 23488 19457
= 23489 19480
imp 23490 89
all 23491
imp 23492 89
imp 23493 89
all 23494
imp 23495 89
imp 19476 23496
imp 19765 23497
all 23498
all 23499
all 23500
all 23501
all 23502
all 23503
spec 19533 435 19534
spec 23504 427 23505
spec 23487 463 23506
spec 23467 465 23507
spec 23448 483 23508
spec 23430 474 23509
spec 23414 117 23510
spec 23398 17 23511
mp 1454 23512 2510
mp 1477 23513 2510
mp 1504 2510 23514
+ 1494 1210
+ 23516 10642
+ 1505 1491
+ 23518 10650
= 23517 23519
imp 23520 89
all 23521
imp 23522 89
imp 23523 89
all 23524
imp 23525 89
imp 19930 23526
imp 19921 23527
+ 1490 2811
+ 23529 10685
+ 1494 3043
+ 23531 10691
= 23530 23532
imp 23533 89
all 23534
imp 23535 89
imp 23536 89
all 23537
imp 23538 89
imp 19964 23539
imp 19954 23540
all 23541
+ 23386 10754
+ 3542 3077
+ 23544 10759
= 23543 23545
imp 23546 89
all 23547
imp 23548 89
imp 23549 89
all 23550
imp 23551 89
imp 19995 23552
imp 19987 23553
all 23554
all 23555
+ 1772 503
+ 23557 3041
+ 23558 10816
+ 3618 23402
+ 23560 10821
= 23559 23561
imp 23562 89
all 23563
imp 23564 89
imp 23565 89
all 23566
imp 23567 89
imp 19341 23568
imp 20025 23569
all 23570
all 23571
all 23572
+ 1750 503
+ 23574 1414
+ 23575 19363
+ 23418 19369
= 23576 23577
imp 23578 89
all 23579
imp 23580 89
imp 23581 89
all 23582
imp 23583 89
imp 19386 23584
imp 20055 23585
all 23586
all 23587
all 23588
all 23589
+ 23431 1414
+ 23591 19410
+ 3771 1418
+ 23593 19416
= 23592 23594
imp 23595 89
all 23596
imp 23597 89
imp 23598 89
all 23599
imp 23600 89
imp 19433 23601
imp 20087 23602
all 23603
all 23604
all 23605
all 23606
all 23607
+ 23450 19457
= 23609 19480
imp 23610 89
all 23611
imp 23612 89
imp 23613 89
all 23614
imp 23615 89
imp 19476 23616
imp 20113 23617
all 23618
all 23619
all 23620
all 23621
all 23622
all 23623
spec 19533 444 19534
spec 23624 440 23625
spec 23608 469 23626
spec 23590 468 23627
spec 23573 503 23628
spec 23556 132 23629
spec 23542 5 23630
spec 23528 1 23631
mp 1465 23632 2510
mp 1486 23633 2510
mp 1519 23515 23634
intro 23635
intro 23636
mp 1486 23637 20841
intro 23638
mp 1477 23639 20849
intro 23640
mp 1489 23641 2510
intro 23642
mp 1465 23643 20859
intro 23644
mp 1454 23645 20867
intro 23646
mp 1468 23647 2510
intro 23648
intro 23649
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
gen 23665
gen 23666
mp 1541 23384 23667
intro 23668
+ 1982 1418
+ 23670 672
= 23671 22845
imp 23672 89
all 23673
imp 23674 89
imp 23675 89
all 23676
imp 23677 89
+ 1112 18
+ 1414 17863
+ 21971 957
= 23681 1
+ 17 17516
+ 5 23683
+ 1418 1414
= 1 23685
= 23685 1
+ 5 503
+ 18986 23688
+ 117 483
+ 23690 18986
= 23691 1
+ 5 17516
+ 17 23693
spec 17921 17516 17927
+ 474 23688
+ 17 23696
+ 483 18986
+ 117 23698
= 23699 118
= 23698 1
+ 5 1112
+ 17 21971
= 23703 25
+ 483 1
+ 1 483
= 23705 23706
spec 15 474 2510
spec 23707 503 23708
refl 23702
law 23710
subst 23704 1112 17516 23709 23711
+ 483 25
+ 17 23705
= 23713 23714
+ 468 8
+ 468 1
+ 5 23717
= 23716 23718
all 23719
spec 34 474 2510
spec 23720 5 23721
spec 23715 503 23722
subst 23701 23702 23693 23712 23723
refl 23697
law 23725
subst 23700 23696 23693 23724 23726
+ 23690 1
+ 117 23705
= 23728 23729
spec 17985 474 17986
spec 23730 23688 23731
subst 23692 23697 23694 23727 23732
subst 23692 23694 23684 23695 23733
+ 18986 17863
+ 23690 1414
= 23736 23728
spec 22457 5 22458
refl 23735
law 23739
subst 23737 17863 23688 23738 23740
+ 1 1414
= 23685 23742
spec 23707 17 23708
refl 23680
law 23745
subst 23743 1414 18986 23744 23746
subst 23687 23735 23689 23741 23747
subst 23687 23689 23684 23734 23748
subst 23686 23680 23684 23749 23746
+ 17516 17212
+ 17546 904
= 23752 1
+ 5 18986
+ 503 23754
+ 17 23690
+ 474 23756
= 23757 1
+ 503 18986
+ 5 23759
+ 474 23690
+ 17 23761
= 23762 25
+ 474 118
+ 117 22455
= 23764 23765
+ 483 8
+ 5 23705
= 23767 23768
all 23769
spec 34 503 2510
spec 23770 17 23771
spec 23766 474 23772
refl 23760
law 23774
subst 23763 23759 23683 23773 23775
+ 474 25
+ 17 22455
= 23777 23778
spec 23770 5 23771
spec 23779 18986 23780
subst 23758 23760 23684 23776 23781
+ 474 17212
+ 503 23783
+ 483 904
+ 474 23785
= 23786 22455
= 23785 1
+ 5 1414
+ 17 1418
= 23790 25
refl 23789
law 23792
subst 23791 1414 18986 23744 23793
spec 23715 17 23722
subst 23788 23789 23754 23794 23795
refl 23784
law 23797
subst 23787 23783 23754 23796 23798
+ 17546 1
+ 474 23705
= 23800 23801
+ 483 5
+ 23803 1
= 23804 23767
all 23805
spec 23 503 2510
spec 23806 474 23807
spec 23802 17212 23808
subst 23753 23784 23755 23799 23809
subst 23753 23755 23684 23782 23810
+ 17516 18
+ 17546 957
= 23813 23800
refl 23812
law 23815
subst 23814 18 17212 17966 23816
+ 1 957
= 23681 23818
refl 23679
law 23820
subst 23819 1112 17516 23709 23821
subst 23682 23812 23751 23817 23822
subst 23682 23751 23684 23811 23823
subst 23682 23684 23680 23750 23824
+ 17 672
+ 21211 18956
+ 23827 656
= 23826 23828
imp 23829 89
all 23830
imp 23831 89
imp 23832 89
all 23833
imp 23834 89
+ 1110 118
+ 1418 133
+ 1178 689
= 23838 1
+ 117 17518
+ 1 23840
+ 1417 17863
= 1 23842
= 23842 1
+ 23690 17828
+ 132 468
+ 23846 23688
= 23847 1
+ 1 17518
+ 117 23849
spec 17924 17518 18131
+ 483 17828
+ 117 23852
+ 468 23688
+ 132 23854
= 23855 133
= 23854 1
+ 1 1110
+ 5 1178
= 23859 8
+ 1 468
= 23717 23861
spec 15 483 2510
spec 23862 132 23863
refl 23858
law 23865
subst 23860 1110 17518 23864 23866
+ 469 8
+ 469 1
+ 5 23869
= 23868 23870
all 23871
spec 34 483 2510
spec 23872 1 23873
spec 23719 132 23874
subst 23857 23858 23849 23867 23875
refl 23853
law 23877
subst 23856 23852 23849 23876 23878
+ 23846 1
+ 132 23717
= 23880 23881
spec 17866 483 17867
spec 23882 17828 23883
subst 23848 23853 23850 23879 23884
subst 23848 23850 23841 23851 23885
+ 23690 133
+ 23846 17863
= 23888 23880
spec 22501 1 22502
refl 23887
law 23891
subst 23889 133 17828 23890 23892
+ 1 17863
= 23842 23894
spec 23862 117 23863
refl 23837
law 23897
subst 23895 1418 23690 23896 23898
subst 23844 23887 23845 23893 23899
subst 23844 23845 23841 23886 23900
subst 23843 23837 23841 23901 23898
+ 17518 17475
+ 1286 17485
= 23904 1
+ 1 23690
+ 132 23906
+ 5 23846
+ 503 23908
= 23909 1
+ 132 23690
+ 1 23911
+ 503 23846
+ 5 23913
= 23914 8
+ 503 133
+ 132 688
= 23916 23917
+ 474 8
+ 5 22455
= 23919 23920
all 23921
spec 34 132 2510
spec 23922 117 23923
spec 23918 483 23924
refl 23912
law 23926
subst 23915 23911 23840 23925 23927
spec 23922 1 23923
spec 17687 23690 23929
subst 23910 23912 23841 23928 23930
+ 483 17475
+ 132 23932
+ 468 17485
+ 503 23934
= 23935 688
= 23934 1
+ 1 1418
+ 5 1417
= 23939 8
refl 23938
law 23941
subst 23940 1418 23690 23896 23942
spec 23719 117 23874
subst 23937 23938 23906 23943 23944
refl 23933
law 23946
subst 23936 23932 23906 23945 23947
+ 1286 1
+ 503 23717
= 23949 23950
+ 474 5
+ 23952 1
= 23953 23919
all 23954
spec 23 132 2510
spec 23955 483 23956
spec 23951 17475 23957
subst 23905 23933 23907 23948 23958
subst 23905 23907 23841 23931 23959
+ 17518 118
+ 1286 689
= 23962 23949
refl 23961
law 23964
subst 23963 118 17475 18556 23965
+ 1 689
= 23838 23967
refl 23836
law 23969
subst 23968 1110 17518 23864 23970
subst 23839 23961 23903 23966 23971
subst 23839 23903 23841 23960 23972
subst 23839 23841 23837 23902 23973
= 21925 22845
imp 23975 89
all 23976
imp 23977 89
imp 23978 89
all 23979
imp 23980 89
+ 1164 686
+ 23982 672
+ 21211 17
+ 23984 656
= 23983 23985
imp 23986 89
all 23987
imp 23988 89
imp 23989 89
all 23990
imp 23991 89
imp 23981 23992
imp 21219 23993
+ 21236 117
+ 23995 21011
+ 21238 17
+ 23997 21014
= 23996 23998
imp 23999 89
all 24000
imp 24001 89
imp 24002 89
all 24003
imp 24004 89
imp 22884 24005
imp 21246 24006
all 24007
+ 1152 21051
+ 132 21056
= 24009 24010
imp 24011 89
all 24012
imp 24013 89
imp 24014 89
all 24015
imp 24016 89
+ 117 21051
+ 17 21056
= 24018 24019
imp 24020 89
all 24021
imp 24022 89
imp 24023 89
all 24024
imp 24025 89
+ 1152 117
+ 24027 21051
+ 138 21056
= 24028 24029
imp 24030 89
all 24031
imp 24032 89
imp 24033 89
all 24034
imp 24035 89
imp 24026 24036
imp 24017 24037
all 24038
all 24039
+ 503 1150
+ 132 1153
= 24041 24042
imp 24043 89
all 24044
imp 24045 89
imp 24046 89
all 24047
imp 24048 89
+ 117 1150
+ 17 1153
= 24050 24051
imp 24052 89
all 24053
imp 24054 89
imp 24055 89
all 24056
imp 24057 89
+ 1376 1150
+ 138 1153
= 24059 24060
imp 24061 89
all 24062
imp 24063 89
imp 24064 89
all 24065
imp 24066 89
imp 24058 24067
imp 24049 24068
all 24069
all 24070
all 24071
spec 1391 468 2510
spec 24072 1110 24073
spec 24040 1112 24074
spec 24008 118 24075
spec 23994 18 24076
mp 1403 24077 2510
mp 1412 24078 2510
subst 23835 23836 23837 23974 24079
subst 23678 23679 23680 23825 24080
intro 24081
intro 24082
gen 24083
gen 24084
gen 24085
gen 24086
gen 24087
gen 24088
gen 24089
gen 24090
gen 24091
mp 1438 23669 24092
intro 24093
= 2107 1378
imp 24095 89
all 24096
imp 24097 89
imp 24098 89
all 24099
imp 24100 89
= 1377 1240
imp 24102 89
all 24103
imp 24104 89
imp 24105 89
all 24106
imp 24107 89
+ 1728 742
+ 18956 751
= 24109 24110
imp 24111 89
all 24112
imp 24113 89
imp 24114 89
all 24115
imp 24116 89
= 18957 20893
imp 24118 89
all 24119
imp 24120 89
imp 24121 89
all 24122
imp 24123 89
= 24109 20893
imp 24125 89
all 24126
imp 24127 89
imp 24128 89
all 24129
imp 24130 89
imp 24124 24131
imp 24117 24132
+ 483 503
+ 24134 641
= 24135 20919
imp 24136 89
all 24137
imp 24138 89
imp 24139 89
all 24140
imp 24141 89
= 24135 19033
imp 24143 89
all 24144
imp 24145 89
imp 24146 89
all 24147
imp 24148 89
imp 20918 24149
imp 24142 24150
all 24151
+ 132 626
= 24153 18997
imp 24154 89
all 24155
imp 24156 89
imp 24157 89
all 24158
imp 24159 89
+ 117 626
= 24161 22258
imp 24162 89
all 24163
imp 24164 89
imp 24165 89
all 24166
imp 24167 89
= 24153 22258
imp 24169 89
all 24170
imp 24171 89
imp 24172 89
all 24173
imp 24174 89
imp 24168 24175
imp 24160 24176
all 24177
all 24178
spec 1035 132 2510
spec 24179 140 24180
spec 24152 18 24181
spec 24133 25 24182
+ 503 751
= 2215 24184
imp 24185 89
all 24186
imp 24187 89
imp 24188 89
all 24189
imp 24190 89
+ 1414 742
= 24192 2216
imp 24193 89
all 24194
imp 24195 89
imp 24196 89
all 24197
imp 24198 89
imp 24191 24199
= 19087 20919
imp 24201 89
all 24202
imp 24203 89
imp 24204 89
all 24205
imp 24206 89
+ 957 627
= 1131 24208
imp 24209 89
all 24210
imp 24211 89
imp 24212 89
all 24213
imp 24214 89
imp 24207 24215
all 24216
+ 138 626
= 24218 19115
imp 24219 89
all 24220
imp 24221 89
imp 24222 89
all 24223
imp 24224 89
imp 24160 24225
all 24226
all 24227
spec 1108 132 2510
spec 24228 117 24229
spec 24217 17 24230
spec 24200 5 24231
mp 1366 24232 2510
mp 24108 24183 24233
+ 117 751
= 2224 24235
imp 24236 89
all 24237
imp 24238 89
imp 24239 89
all 24240
imp 24241 89
+ 902 742
+ 904 751
= 24243 24244
imp 24245 89
all 24246
imp 24247 89
imp 24248 89
all 24249
imp 24250 89
imp 24242 24251
= 18977 20919
imp 24253 89
all 24254
imp 24255 89
imp 24256 89
all 24257
imp 24258 89
+ 904 627
= 18967 24260
imp 24261 89
all 24262
imp 24263 89
imp 24264 89
all 24265
imp 24266 89
imp 24259 24267
all 24268
+ 902 626
= 24270 18988
imp 24271 89
all 24272
imp 24273 89
imp 24274 89
all 24275
imp 24276 89
imp 24160 24277
all 24278
all 24279
spec 952 132 2510
spec 24280 5 24281
spec 24269 1 24282
spec 24252 17 24283
mp 1375 24284 2510
mp 24101 24234 24285
intro 24286
intro 24287
gen 24288
gen 24289
gen 24290
gen 24291
gen 24292
mp 1392 24094 24293
intro 24294
+ 469 440
+ 24296 1150
+ 468 444
+ 24298 1153
= 24297 24299
imp 24300 89
all 24301
imp 24302 89
imp 24303 89
all 24304
imp 24305 89
+ 483 465
+ 24307 1150
+ 474 463
+ 24309 1153
= 24308 24310
imp 24311 89
all 24312
imp 24313 89
imp 24314 89
all 24315
imp 24316 89
imp 24317 89
imp 24306 24318
imp 24319 89
+ 465 444
+ 24321 21133
+ 469 427
+ 24323 21135
= 24322 24324
imp 24325 89
all 24326
imp 24327 89
imp 24328 89
all 24329
imp 24330 89
+ 468 463
+ 24332 21133
+ 483 440
+ 24334 21135
= 24333 24335
imp 24336 89
all 24337
imp 24338 89
imp 24339 89
all 24340
imp 24341 89
imp 24342 89
imp 24331 24343
imp 24344 89
+ 3058 21133
+ 444 474
+ 24347 21135
= 24346 24348
imp 24349 89
all 24350
imp 24351 89
imp 24352 89
all 24353
imp 24354 89
+ 2811 21133
+ 463 132
+ 24357 21135
= 24356 24358
imp 24359 89
all 24360
imp 24361 89
imp 24362 89
all 24363
imp 24364 89
imp 24365 89
imp 24355 24366
imp 24367 89
+ 465 503
+ 24369 21133
+ 1393 21135
= 24370 24371
imp 24372 89
all 24373
imp 24374 89
imp 24375 89
all 24376
imp 24377 89
+ 19113 21133
+ 1110 21135
= 24379 24380
imp 24381 89
all 24382
imp 24383 89
imp 24384 89
all 24385
imp 24386 89
imp 24387 89
imp 24378 24388
imp 24389 89
imp 24368 24390
imp 24345 24391
+ 463 427
+ 24393 10628
+ 465 435
+ 24395 10637
= 24394 24396
imp 24397 89
all 24398
imp 24399 89
imp 24400 89
all 24401
imp 24402 89
+ 24296 10628
+ 24298 10637
= 24404 24405
imp 24406 89
all 24407
imp 24408 89
imp 24409 89
all 24410
imp 24411 89
imp 24412 89
imp 24403 24413
imp 24414 89
+ 435 474
+ 24416 10628
+ 427 483
+ 24418 10637
= 24417 24419
imp 24420 89
all 24421
imp 24422 89
imp 24423 89
all 24424
imp 24425 89
+ 3011 10628
+ 2802 10637
= 24427 24428
imp 24429 89
all 24430
imp 24431 89
imp 24432 89
all 24433
imp 24434 89
imp 24435 89
imp 24426 24436
imp 24437 89
+ 1162 10628
+ 1164 10637
= 24439 24440
imp 24441 89
all 24442
imp 24443 89
imp 24444 89
all 24445
imp 24446 89
+ 16771 10628
+ 19956 10637
= 24448 24449
imp 24450 89
all 24451
imp 24452 89
imp 24453 89
all 24454
imp 24455 89
imp 24456 89
imp 24447 24457
imp 24458 89
imp 24438 24459
imp 24415 24460
all 24461
+ 440 435
+ 24463 10636
+ 463 1444
+ 24465 10629
= 24464 24466
imp 24467 89
all 24468
imp 24469 89
imp 24470 89
all 24471
imp 24472 89
+ 24321 10636
+ 24323 10629
= 24474 24475
imp 24476 89
all 24477
imp 24478 89
imp 24479 89
all 24480
imp 24481 89
imp 24482 89
imp 24473 24483
imp 24484 89
+ 3091 10636
+ 435 468
+ 24487 10629
= 24486 24488
imp 24489 89
all 24490
imp 24491 89
imp 24492 89
all 24493
imp 24494 89
+ 3041 10636
+ 3043 10629
= 24496 24497
imp 24498 89
all 24499
imp 24500 89
imp 24501 89
all 24502
imp 24503 89
imp 24504 89
imp 24495 24505
imp 24506 89
+ 1491 10636
+ 21236 10629
= 24508 24509
imp 24510 89
all 24511
imp 24512 89
imp 24513 89
all 24514
imp 24515 89
+ 1506 10636
+ 469 117
+ 24518 10629
= 24517 24519
imp 24520 89
all 24521
imp 24522 89
imp 24523 89
all 24524
imp 24525 89
imp 24526 89
imp 24516 24527
imp 24528 89
imp 24507 24529
imp 24485 24530
all 24531
all 24532
+ 444 1444
+ 24534 1442
+ 440 1439
+ 24536 1446
= 24535 24537
imp 24538 89
all 24539
imp 24540 89
imp 24541 89
all 24542
imp 24543 89
+ 24393 1442
+ 24395 1446
= 24545 24546
imp 24547 89
all 24548
imp 24549 89
imp 24550 89
all 24551
imp 24552 89
imp 24553 89
imp 24544 24554
imp 24555 89
+ 3542 1442
+ 3544 1446
= 24557 24558
imp 24559 89
all 24560
imp 24561 89
imp 24562 89
all 24563
imp 24564 89
+ 3075 1442
+ 3077 1446
= 24566 24567
imp 24568 89
all 24569
imp 24570 89
imp 24571 89
all 24572
imp 24573 89
imp 24574 89
imp 24565 24575
imp 24576 89
+ 1199 1442
+ 1201 1446
= 24578 24579
imp 24580 89
all 24581
imp 24582 89
imp 24583 89
all 24584
imp 24585 89
+ 1210 1442
+ 1212 1446
= 24587 24588
imp 24589 89
all 24590
imp 24591 89
imp 24592 89
all 24593
imp 24594 89
imp 24595 89
imp 24586 24596
imp 24597 89
imp 24577 24598
imp 24556 24599
all 24600
all 24601
all 24602
+ 427 1439
+ 24604 10642
+ 444 1441
+ 24606 10650
= 24605 24607
imp 24608 89
all 24609
imp 24610 89
imp 24611 89
all 24612
imp 24613 89
+ 440 474
+ 24615 10642
+ 24465 10650
= 24616 24617
imp 24618 89
all 24619
imp 24620 89
imp 24621 89
all 24622
imp 24623 89
imp 24624 89
imp 24614 24625
imp 24626 89
+ 3618 10642
+ 3620 10650
= 24628 24629
imp 24630 89
all 24631
imp 24632 89
imp 24633 89
all 24634
imp 24635 89
+ 3101 10642
+ 686 10650
= 24637 24638
imp 24639 89
all 24640
imp 24641 89
imp 24642 89
all 24643
imp 24644 89
imp 24645 89
imp 24636 24646
imp 24647 89
+ 3023 10642
+ 1495 10650
= 24649 24650
imp 24651 89
all 24652
imp 24653 89
imp 24654 89
all 24655
imp 24656 89
+ 2811 10642
+ 1510 10650
= 24658 24659
imp 24660 89
all 24661
imp 24662 89
imp 24663 89
all 24664
imp 24665 89
imp 24666 89
imp 24657 24667
imp 24668 89
imp 24648 24669
imp 24627 24670
all 24671
all 24672
all 24673
all 24674
+ 435 1441
+ 24676 10685
+ 427 1772
+ 24678 10691
= 24677 24679
imp 24680 89
all 24681
imp 24682 89
imp 24683 89
all 24684
imp 24685 89
+ 24347 10685
+ 440 483
+ 24688 10691
= 24687 24689
imp 24690 89
all 24691
imp 24692 89
imp 24693 89
all 24694
imp 24695 89
imp 24696 89
imp 24686 24697
imp 24698 89
+ 3696 10685
+ 3698 10691
= 24700 24701
imp 24702 89
all 24703
imp 24704 89
imp 24705 89
all 24706
imp 24707 89
+ 685 10685
+ 686 10691
= 24709 24710
imp 24711 89
all 24712
imp 24713 89
imp 24714 89
all 24715
imp 24716 89
imp 24717 89
imp 24708 24718
imp 24719 89
+ 3056 10685
+ 3058 10691
= 24721 24722
imp 24723 89
all 24724
imp 24725 89
imp 24726 89
all 24727
imp 24728 89
+ 3011 10685
+ 2802 10691
= 24730 24731
imp 24732 89
all 24733
imp 24734 89
imp 24735 89
all 24736
imp 24737 89
imp 24738 89
imp 24729 24739
imp 24740 89
imp 24720 24741
imp 24699 24742
all 24743
all 24744
all 24745
all 24746
all 24747
+ 1494 10754
+ 435 1750
+ 24750 10759
= 24749 24751
imp 24752 89
all 24753
imp 24754 89
imp 24755 89
all 24756
imp 24757 89
+ 1509 10754
+ 444 483
+ 24760 10759
= 24759 24761
imp 24762 89
all 24763
imp 24764 89
imp 24765 89
all 24766
imp 24767 89
imp 24768 89
imp 24758 24769
imp 24770 89
+ 3771 10754
+ 1178 10759
= 24772 24773
imp 24774 89
all 24775
imp 24776 89
imp 24777 89
all 24778
imp 24779 89
+ 685 10754
+ 686 10759
= 24781 24782
imp 24783 89
all 24784
imp 24785 89
imp 24786 89
all 24787
imp 24788 89
imp 24789 89
imp 24780 24790
imp 24791 89
+ 3091 10754
+ 435 503
+ 24794 10759
= 24793 24795
imp 24796 89
all 24797
imp 24798 89
imp 24799 89
all 24800
imp 24801 89
+ 3041 10754
+ 3043 10759
= 24803 24804
imp 24805 89
all 24806
imp 24807 89
imp 24808 89
all 24809
imp 24810 89
imp 24811 89
imp 24802 24812
imp 24813 89
imp 24792 24814
imp 24771 24815
all 24816
all 24817
all 24818
all 24819
all 24820
all 24821
+ 1439 468
+ 24823 10816
+ 1444 469
+ 24825 10821
= 24824 24826
imp 24827 89
all 24828
imp 24829 89
imp 24830 89
all 24831
imp 24832 89
+ 24416 10816
+ 24418 10821
= 24834 24835
imp 24836 89
all 24837
imp 24838 89
imp 24839 89
all 24840
imp 24841 89
imp 24842 89
imp 24833 24843
imp 24844 89
+ 1176 10816
+ 1178 10821
= 24846 24847
imp 24848 89
all 24849
imp 24850 89
imp 24851 89
all 24852
imp 24853 89
+ 685 10816
+ 686 10821
= 24855 24856
imp 24857 89
all 24858
imp 24859 89
imp 24860 89
all 24861
imp 24862 89
imp 24863 89
imp 24854 24864
imp 24865 89
+ 3542 10816
+ 3544 10821
= 24867 24868
imp 24869 89
all 24870
imp 24871 89
imp 24872 89
all 24873
imp 24874 89
+ 3075 10816
+ 3077 10821
= 24876 24877
imp 24878 89
all 24879
imp 24880 89
imp 24881 89
all 24882
imp 24883 89
imp 24884 89
imp 24875 24885
imp 24886 89
imp 24866 24887
imp 24845 24888
all 24889
all 24890
all 24891
all 24892
all 24893
all 24894
all 24895
+ 1441 468
+ 24897 19363
+ 1490 19369
= 24898 24899
imp 24900 89
all 24901
imp 24902 89
imp 24903 89
all 24904
imp 24905 89
+ 1444 474
+ 24907 19363
+ 1164 19369
= 24908 24909
imp 24910 89
all 24911
imp 24912 89
imp 24913 89
all 24914
imp 24915 89
imp 24916 89
imp 24906 24917
imp 24918 89
+ 1176 19363
+ 1178 19369
= 24920 24921
imp 24922 89
all 24923
imp 24924 89
imp 24925 89
all 24926
imp 24927 89
+ 685 19363
+ 686 19369
= 24929 24930
imp 24931 89
all 24932
imp 24933 89
imp 24934 89
all 24935
imp 24936 89
imp 24937 89
imp 24928 24938
imp 24939 89
+ 3618 19363
+ 3620 19369
= 24941 24942
imp 24943 89
all 24944
imp 24945 89
imp 24946 89
all 24947
imp 24948 89
+ 3101 19363
+ 1212 19369
= 24950 24951
imp 24952 89
all 24953
imp 24954 89
imp 24955 89
all 24956
imp 24957 89
imp 24958 89
imp 24949 24959
imp 24960 89
imp 24940 24961
imp 24919 24962
all 24963
all 24964
all 24965
all 24966
all 24967
all 24968
all 24969
all 24970
+ 1772 468
+ 24972 19410
+ 1441 469
+ 24974 19416
= 24973 24975
imp 24976 89
all 24977
imp 24978 89
imp 24979 89
all 24980
imp 24981 89
+ 1162 19410
+ 1164 19416
= 24983 24984
imp 24985 89
all 24986
imp 24987 89
imp 24988 89
all 24989
imp 24990 89
imp 24991 89
imp 24982 24992
imp 24993 89
+ 1176 19410
+ 1178 19416
= 24995 24996
imp 24997 89
all 24998
imp 24999 89
imp 25000 89
all 25001
imp 25002 89
+ 685 19410
+ 686 19416
= 25004 25005
imp 25006 89
all 25007
imp 25008 89
imp 25009 89
all 25010
imp 25011 89
imp 25012 89
imp 25003 25013
imp 25014 89
+ 3696 19410
+ 3698 19416
= 25016 25017
imp 25018 89
all 25019
imp 25020 89
imp 25021 89
all 25022
imp 25023 89
+ 1210 19410
+ 1212 19416
= 25025 25026
imp 25027 89
all 25028
imp 25029 89
imp 25030 89
all 25031
imp 25032 89
imp 25033 89
imp 25024 25034
imp 25035 89
imp 25015 25036
imp 24994 25037
all 25038
all 25039
all 25040
all 25041
all 25042
all 25043
all 25044
all 25045
all 25046
+ 1750 468
+ 25048 19457
+ 1152 19459
= 25049 25050
imp 25051 89
all 25052
imp 25053 89
imp 25054 89
all 25055
imp 25056 89
+ 1162 19457
+ 1164 19459
= 25058 25059
imp 25060 89
all 25061
imp 25062 89
imp 25063 89
all 25064
imp 25065 89
imp 25066 89
imp 25057 25067
imp 25068 89
+ 1176 19457
+ 1178 19459
= 25070 25071
imp 25072 89
all 25073
imp 25074 89
imp 25075 89
all 25076
imp 25077 89
+ 685 19457
+ 686 19459
= 25079 25080
imp 25081 89
all 25082
imp 25083 89
imp 25084 89
all 25085
imp 25086 89
imp 25087 89
imp 25078 25088
imp 25089 89
+ 3771 19457
+ 1201 19459
= 25091 25092
imp 25093 89
all 25094
imp 25095 89
imp 25096 89
all 25097
imp 25098 89
+ 1210 19457
+ 1212 19459
= 25100 25101
imp 25102 89
all 25103
imp 25104 89
imp 25105 89
all 25106
imp 25107 89
imp 25108 89
imp 25099 25109
imp 25110 89
imp 25090 25111
imp 25069 25112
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
+ 1149 19496
+ 1152 19498
= 25124 25125
imp 25126 89
all 25127
imp 25128 89
imp 25129 89
all 25130
imp 25131 89
+ 1162 19496
+ 1164 19498
= 25133 25134
imp 25135 89
all 25136
imp 25137 89
imp 25138 89
all 25139
imp 25140 89
imp 25141 89
imp 25132 25142
imp 25143 89
+ 1176 19496
+ 1178 19498
= 25145 25146
imp 25147 89
all 25148
imp 25149 89
imp 25150 89
all 25151
imp 25152 89
+ 685 19496
+ 686 19498
= 25154 25155
imp 25156 89
all 25157
imp 25158 89
imp 25159 89
all 25160
imp 25161 89
imp 25162 89
imp 25153 25163
imp 25164 89
+ 1199 19496
+ 1201 19498
= 25166 25167
imp 25168 89
all 25169
imp 25170 89
imp 25171 89
all 25172
imp 25173 89
+ 1210 19496
+ 1212 19498
= 25175 25176
imp 25177 89
all 25178
imp 25179 89
imp 25180 89
all 25181
imp 25182 89
imp 25183 89
imp 25174 25184
imp 25185 89
imp 25165 25186
imp 25144 25187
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
spec 1237 440 2510
spec 25199 483 25200
spec 25123 474 25201
spec 25047 503 25202
spec 24971 132 25203
spec 24896 463 25204
spec 24822 465 25205
spec 24748 469 25206
spec 24675 468 25207
spec 24603 117 25208
spec 24533 17 25209
spec 24462 5 25210
spec 24392 1 25211
+ 427 469
+ 25213 21133
+ 444 465
+ 25215 21135
= 25214 25216
imp 25217 89
all 25218
imp 25219 89
imp 25220 89
all 25221
imp 25222 89
+ 21236 21135
= 24356 25224
imp 25225 89
all 25226
imp 25227 89
imp 25228 89
all 25229
imp 25230 89
imp 25231 89
imp 25223 25232
imp 25233 89
+ 17 440
+ 25235 21135
= 24333 25236
imp 25237 89
all 25238
imp 25239 89
imp 25240 89
all 25241
imp 25242 89
imp 25243 89
imp 24331 25244
imp 25245 89
imp 25234 25246
+ 1455 10628
+ 1457 10637
= 25248 25249
imp 25250 89
all 25251
imp 25252 89
imp 25253 89
all 25254
imp 25255 89
imp 25256 24436
imp 25257 89
+ 117 440
+ 25259 10628
+ 17 444
+ 25261 10637
= 25260 25262
imp 25263 89
all 25264
imp 25265 89
imp 25266 89
all 25267
imp 25268 89
imp 25269 89
imp 24403 25270
imp 25271 89
imp 25258 25272
all 25273
+ 19913 10629
= 24486 25275
imp 25276 89
all 25277
imp 25278 89
imp 25279 89
all 25280
imp 25281 89
imp 25282 24505
imp 25283 89
+ 132 1444
+ 25285 10629
= 24464 25286
imp 25287 89
all 25288
imp 25289 89
imp 25290 89
all 25291
imp 25292 89
+ 117 444
+ 25294 10636
+ 17 427
+ 25296 10629
= 25295 25297
imp 25298 89
all 25299
imp 25300 89
imp 25301 89
all 25302
imp 25303 89
imp 25304 89
imp 25293 25305
imp 25306 89
imp 25284 25307
all 25308
all 25309
+ 503 1444
+ 25311 1442
+ 132 1439
+ 25313 1446
= 25312 25314
imp 25315 89
all 25316
imp 25317 89
imp 25318 89
all 25319
imp 25320 89
+ 117 427
+ 25322 1442
+ 17 435
+ 25324 1446
= 25323 25325
imp 25326 89
all 25327
imp 25328 89
imp 25329 89
all 25330
imp 25331 89
imp 25332 89
imp 25321 25333
imp 25334 89
imp 24577 25335
all 25336
all 25337
all 25338
+ 503 1439
+ 25340 10642
+ 132 1441
+ 25342 10650
= 25341 25343
imp 25344 89
all 25345
imp 25346 89
imp 25347 89
all 25348
imp 25349 89
+ 1297 10642
+ 17 1444
+ 25352 10650
= 25351 25353
imp 25354 89
all 25355
imp 25356 89
imp 25357 89
all 25358
imp 25359 89
imp 25360 89
imp 25350 25361
imp 25362 89
imp 24648 25363
all 25364
all 25365
all 25366
all 25367
+ 503 1441
+ 25369 10685
+ 132 1772
+ 25371 10691
= 25370 25372
imp 25373 89
all 25374
imp 25375 89
imp 25376 89
all 25377
imp 25378 89
+ 1297 10685
+ 1299 10691
= 25380 25381
imp 25382 89
all 25383
imp 25384 89
imp 25385 89
all 25386
imp 25387 89
imp 25388 89
imp 25379 25389
imp 25390 89
imp 24720 25391
all 25392
all 25393
all 25394
all 25395
all 25396
+ 1286 10754
+ 132 1750
+ 25399 10759
= 25398 25400
imp 25401 89
all 25402
imp 25403 89
imp 25404 89
all 25405
imp 25406 89
+ 1297 10754
+ 1299 10759
= 25408 25409
imp 25410 89
all 25411
imp 25412 89
imp 25413 89
all 25414
imp 25415 89
imp 25416 89
imp 25407 25417
imp 25418 89
imp 24792 25419
all 25420
all 25421
all 25422
all 25423
all 25424
all 25425
+ 1286 10816
+ 1288 10821
= 25427 25428
imp 25429 89
all 25430
imp 25431 89
imp 25432 89
all 25433
imp 25434 89
+ 1297 10816
+ 1299 10821
= 25436 25437
imp 25438 89
all 25439
imp 25440 89
imp 25441 89
all 25442
imp 25443 89
imp 25444 89
imp 25435 25445
imp 25446 89
imp 24866 25447
all 25448
all 25449
all 25450
all 25451
all 25452
all 25453
all 25454
spec 1319 440 2510
spec 25455 463 25456
spec 25426 465 25457
spec 25397 469 25458
spec 25368 468 25459
spec 25339 483 25460
spec 25310 474 25461
spec 25274 503 25462
spec 25247 132 25463
+ 440 1
= 25465 21236
+ 3041 21133
= 25467 25216
imp 25468 89
all 25469
imp 25470 89
imp 25471 89
all 25472
imp 25473 89
imp 25466 25474
+ 444 1
+ 440 5
= 25476 25477
+ 3075 10628
+ 3077 10637
= 25479 25480
imp 25481 89
all 25482
imp 25483 89
imp 25484 89
all 25485
imp 25486 89
imp 25478 25487
all 25488
= 6683 18
+ 3101 10636
+ 1039 10629
= 25491 25492
imp 25493 89
all 25494
imp 25495 89
imp 25496 89
all 25497
imp 25498 89
imp 25490 25499
all 25500
all 25501
+ 1121 1442
+ 1039 1446
= 25503 25504
imp 25505 89
all 25506
imp 25507 89
imp 25508 89
all 25509
imp 25510 89
imp 1331 25511
all 25512
all 25513
all 25514
spec 1336 440 2510
spec 25515 463 25516
spec 25502 465 25517
spec 25489 483 25518
spec 25475 474 25519
mp 1338 25520 2510
mp 1161 2510 25521
+ 465 1
= 25523 1393
imp 25524 25231
+ 463 1
+ 465 5
= 25526 25527
imp 25528 24435
all 25529
= 25465 18
= 24496 25492
imp 25532 89
all 25533
imp 25534 89
imp 25535 89
all 25536
imp 25537 89
imp 25531 25538
all 25539
all 25540
spec 25515 469 25516
spec 25541 468 25542
spec 25530 503 25543
spec 25525 132 25544
mp 1339 25545 2510
mp 1172 25522 25546
intro 25547
intro 25548
mp 1339 2510 2510
intro 25550
intro 25551
mp 1341 2510 25552
intro 25553
dne 25554
mp 1339 25549 25555
intro 25556
mp 1338 2510 2510
intro 25558
intro 25559
mp 1341 2510 25560
intro 25561
dne 25562
mp 1338 25557 25563
intro 25564
mp 1342 25565 2510
mp 1175 25464 25566
mp 24320 25212 25567
mp 1223 25568 2510
intro 25569
intro 25570
gen 25571
gen 25572
gen 25573
gen 25574
gen 25575
gen 25576
gen 25577
gen 25578
gen 25579
gen 25580
gen 25581
gen 25582
gen 25583
mp 1357 24295 25584
intro 25585
refl 118
law 25587
= 20901 20893
imp 25589 89
all 25590
imp 25591 89
imp 25592 89
all 25593
imp 25594 89
spec 1329 132 2510
spec 25595 118 25596
subst 20909 118 118 25588 25597
subst 20900 118 18 2510 25598
intro 25599
gen 25600
gen 25601
gen 25602
gen 25603
gen 25604
mp 1337 25586 25605
intro 25606
* 17 0
+ 5 25608
+ 5 70
= 25609 25610
imp 25611 89
all 25612
imp 25613 89
spec 1326 0 2510
* 5 0
+ 1 25616
= 25617 25617
spec 25612 0 2510
refl 25617
law 25620
mp 25618 25619 25621
intro 25622
mp 25614 25615 25623
intro 25624
gen 25625
gen 25626
mp 1330 25607 25627
intro 25628
+ 1506 672
+ 1393 656
= 25630 25631
imp 25632 89
all 25633
imp 25634 89
imp 25635 89
all 25636
imp 25637 89
+ 17571 672
+ 17 465
+ 25640 656
= 25639 25641
imp 25642 89
all 25643
imp 25644 89
imp 25645 89
all 25646
imp 25647 89
imp 25638 25648
+ 1210 21011
+ 1212 21014
= 25650 25651
imp 25652 89
all 25653
imp 25654 89
imp 25655 89
all 25656
imp 25657 89
+ 117 465
+ 25659 21011
+ 17 463
+ 25661 21014
= 25660 25662
imp 25663 89
all 25664
imp 25665 89
imp 25666 89
all 25667
imp 25668 89
imp 25658 25669
all 25670
+ 2811 21051
= 25672 21067
imp 25673 89
all 25674
imp 25675 89
imp 25676 89
all 25677
imp 25678 89
+ 1248 21051
+ 25235 21056
= 25680 25681
imp 25682 89
all 25683
imp 25684 89
imp 25685 89
all 25686
imp 25687 89
imp 25679 25688
all 25689
all 25690
+ 1248 1150
+ 1250 1153
= 25692 25693
imp 25694 89
all 25695
imp 25696 89
imp 25697 89
all 25698
imp 25699 89
imp 21113 25700
all 25701
all 25702
all 25703
spec 1263 468 2510
spec 25704 483 25705
spec 25691 474 25706
spec 25671 117 25707
spec 25649 17 25708
mp 1273 25709 2510
mp 1296 2510 25710
+ 19113 672
+ 1110 656
= 25712 25713
imp 25714 89
all 25715
imp 25716 89
imp 25717 89
all 25718
imp 25719 89
+ 17518 672
+ 17 468
+ 25722 656
= 25721 25723
imp 25724 89
all 25725
imp 25726 89
imp 25727 89
all 25728
imp 25729 89
imp 25720 25730
+ 16771 21011
+ 19956 21014
= 25732 25733
imp 25734 89
all 25735
imp 25736 89
imp 25737 89
all 25738
imp 25739 89
+ 117 468
+ 25741 21011
+ 17 469
+ 25743 21014
= 25742 25744
imp 25745 89
all 25746
imp 25747 89
imp 25748 89
all 25749
imp 25750 89
imp 25740 25751
all 25752
+ 1506 21051
= 25754 21067
imp 25755 89
all 25756
imp 25757 89
imp 25758 89
all 25759
imp 25760 89
+ 25640 21056
= 25680 25762
imp 25763 89
all 25764
imp 25765 89
imp 25766 89
all 25767
imp 25768 89
imp 25761 25769
all 25770
all 25771
spec 25704 503 25705
spec 25772 132 25773
spec 25753 5 25774
spec 25731 1 25775
mp 1282 25776 2510
mp 1307 25711 25777
intro 25778
intro 25779
mp 1282 2510 2510
intro 25781
intro 25782
mp 1284 2510 25783
intro 25784
dne 25785
mp 1282 25780 25786
intro 25787
mp 1273 2510 2510
intro 25789
intro 25790
mp 1284 2510 25791
intro 25792
dne 25793
mp 1273 25788 25794
intro 25795
mp 1285 25796 2510
intro 25797
gen 25798
gen 25799
gen 25800
gen 25801
gen 25802
gen 25803
gen 25804
gen 25805
gen 25806
mp 1320 25629 25807
intro 25808
+ 17494 742
= 25810 20893
imp 25811 89
all 25812
imp 25813 89
imp 25814 89
all 25815
imp 25816 89
subst 20909 18 17212 17966 20932
subst 25817 118 17475 18556 25818
intro 25819
gen 25820
gen 25821
gen 25822
gen 25823
gen 25824
mp 1264 25809 25825
intro 25826
+ 1506 21133
= 25828 24371
imp 25829 89
all 25830
imp 25831 89
imp 25832 89
all 25833
imp 25834 89
= 25467 24348
imp 25836 89
all 25837
imp 25838 89
imp 25839 89
all 25840
imp 25841 89
imp 25835 25842
imp 25223 25843
+ 1210 10628
+ 1212 10637
= 25845 25846
imp 25847 89
all 25848
imp 25849 89
imp 25850 89
all 25851
imp 25852 89
imp 25853 25487
imp 25256 25854
all 25855
+ 2811 10636
= 25857 25492
imp 25858 89
all 25859
imp 25860 89
imp 25861 89
all 25862
imp 25863 89
+ 23402 10629
= 25491 25865
imp 25866 89
all 25867
imp 25868 89
imp 25869 89
all 25870
imp 25871 89
imp 25864 25872
imp 25282 25873
all 25874
all 25875
+ 6696 1442
+ 6698 1446
= 25877 25878
imp 25879 89
all 25880
imp 25881 89
imp 25882 89
all 25883
imp 25884 89
imp 25511 25885
imp 24565 25886
all 25887
all 25888
all 25889
+ 1112 10650
= 24628 25891
imp 25892 89
all 25893
imp 25894 89
imp 25895 89
all 25896
imp 25897 89
+ 1121 10642
+ 1039 10650
= 25899 25900
imp 25901 89
all 25902
imp 25903 89
imp 25904 89
all 25905
imp 25906 89
+ 6634 10642
= 25908 24638
imp 25909 89
all 25910
imp 25911 89
imp 25912 89
all 25913
imp 25914 89
imp 25907 25915
imp 25898 25916
all 25917
all 25918
all 25919
all 25920
+ 1110 10685
+ 1112 10691
= 25922 25923
imp 25924 89
all 25925
imp 25926 89
imp 25927 89
all 25928
imp 25929 89
+ 1121 10685
+ 1039 10691
= 25931 25932
imp 25933 89
all 25934
imp 25935 89
imp 25936 89
all 25937
imp 25938 89
imp 25939 24717
imp 25930 25940
all 25941
all 25942
all 25943
all 25944
all 25945
spec 1147 440 2510
spec 25946 463 25947
spec 25921 465 25948
spec 25890 483 25949
spec 25876 474 25950
spec 25856 117 25951
spec 25844 17 25952
mp 1161 25953 2510
mp 1186 25954 2510
mp 1209 2510 25955
+ 24688 21133
= 25957 25224
imp 25958 89
all 25959
imp 25960 89
imp 25961 89
all 25962
imp 25963 89
imp 24387 24365
imp 25964 25965
+ 1149 10628
+ 1152 10637
= 25967 25968
imp 25969 89
all 25970
imp 25971 89
imp 25972 89
all 25973
imp 25974 89
imp 24456 24435
imp 25975 25976
all 25977
+ 3023 10636
+ 25215 10629
= 25979 25980
imp 25981 89
all 25982
imp 25983 89
imp 25984 89
all 25985
imp 25986 89
= 24517 25492
imp 25988 89
all 25989
imp 25990 89
imp 25991 89
all 25992
imp 25993 89
imp 25994 24504
imp 25987 25995
all 25996
all 25997
+ 3056 1442
+ 3058 1446
= 25999 26000
imp 26001 89
all 26002
imp 26003 89
imp 26004 89
all 26005
imp 26006 89
imp 25511 24574
imp 26007 26008
all 26009
all 26010
all 26011
+ 3091 10642
= 26013 25891
imp 26014 89
all 26015
imp 26016 89
imp 26017 89
all 26018
imp 26019 89
imp 25907 24645
imp 26020 26021
all 26022
all 26023
all 26024
all 26025
spec 25946 469 25947
spec 26026 468 26027
spec 26012 503 26028
spec 25998 132 26029
spec 25978 5 26030
spec 25966 1 26031
mp 1172 26032 2510
mp 1195 26033 2510
mp 1220 25956 26034
intro 26035
intro 26036
mp 1195 2510 2510
intro 26038
intro 26039
mp 1197 2510 26040
intro 26041
dne 26042
mp 1195 26037 26043
intro 26044
mp 1186 2510 2510
intro 26046
intro 26047
mp 1197 2510 26048
intro 26049
dne 26050
mp 1186 26045 26051
intro 26052
mp 1198 26053 2510
intro 26054
mp 1172 2510 2510
intro 26056
intro 26057
mp 1174 2510 26058
intro 26059
dne 26060
mp 1172 26055 26061
intro 26062
mp 1161 2510 2510
intro 26064
intro 26065
mp 1174 2510 26066
intro 26067
dne 26068
mp 1161 26063 26069
intro 26070
mp 1175 26071 2510
intro 26072
intro 26073
gen 26074
gen 26075
gen 26076
gen 26077
gen 26078
gen 26079
gen 26080
gen 26081
gen 26082
gen 26083
gen 26084
gen 26085
gen 26086
mp 1238 25827 26087
intro 26088
+ 132 685
+ 26090 641
+ 132 686
+ 26092 627
= 26091 26093
imp 26094 89
all 26095
imp 26096 89
imp 26097 89
all 26098
imp 26099 89
+ 17 19956
+ 26101 626
+ 17 1110
+ 26103 642
= 26102 26104
imp 26105 89
all 26106
imp 26107 89
imp 26108 89
all 26109
imp 26110 89
+ 19956 626
+ 1110 642
= 26112 26113
imp 26114 89
all 26115
imp 26116 89
imp 26117 89
all 26118
imp 26119 89
imp 26111 26120
+ 17 1176
+ 26122 655
= 26123 19008
imp 26124 89
all 26125
imp 26126 89
imp 26127 89
all 26128
imp 26129 89
= 1265 19017
imp 26131 89
all 26132
imp 26133 89
imp 26134 89
all 26135
imp 26136 89
imp 26130 26137
all 26138
+ 902 672
+ 904 656
= 26140 26141
imp 26142 89
all 26143
imp 26144 89
imp 26145 89
all 26146
imp 26147 89
imp 26148 22952
all 26149
all 26150
spec 925 474 2510
spec 26151 688 26152
spec 26139 689 26153
spec 26121 17 26154
+ 503 19956
+ 26156 626
= 26157 22258
imp 26158 89
all 26159
imp 26160 89
imp 26161 89
all 26162
imp 26163 89
+ 138 5
+ 17 689
= 1730 1
+ 5 902
+ 117 1121
= 1 26169
= 26169 1
+ 17 17485
spec 17921 132 17927
= 26169 118
spec 22501 5 22502
refl 26166
law 26176
subst 26174 689 17485 26175 26177
subst 26171 26172 26168 26173 26178
subst 26170 26166 26168 26179 26177
+ 902 5
+ 117 503
+ 26182 17
= 26183 1
+ 26182 1
+ 117 688
= 26185 26186
spec 17985 132 17986
spec 26187 5 26188
subst 26184 26166 26172 26178 26189
subst 26184 26172 26168 26173 26190
= 1730 42
spec 22501 17 22502
refl 26165
law 26194
subst 26192 138 902 26193 26195
subst 26167 26181 26168 26191 26196
subst 26167 26168 26166 26180 26197
+ 24134 132
+ 26199 642
= 22514 26200
imp 26201 89
all 26202
imp 26203 89
imp 26204 89
all 26205
imp 26206 89
+ 1121 1
+ 17 688
+ 686 5
= 26210 1
+ 1 1250
+ 117 23952
= 1 26213
= 26213 1
+ 17 22500
spec 17188 503 18382
= 26213 118
spec 22457 1 22458
refl 26209
law 26220
subst 26218 688 22500 26219 26221
subst 26215 26216 26212 26217 26222
subst 26214 26209 26212 26223 26221
+ 1250 1
+ 1297 5
= 26226 1
+ 1297 1
= 26228 23765
spec 17985 503 17986
spec 26229 1 26230
subst 26227 26209 26216 26222 26231
subst 26227 26216 26212 26217 26232
= 26210 13
refl 26208
law 26235
subst 26234 1121 1250 22459 26236
subst 26211 26225 26212 26233 26237
subst 26211 26212 26209 26224 26238
+ 1112 17
+ 26240 641
+ 1728 117
+ 26242 627
= 26241 26243
imp 26244 89
all 26245
imp 26246 89
imp 26247 89
all 26248
imp 26249 89
+ 1110 17
+ 26251 641
+ 26240 627
= 26252 26253
imp 26254 89
all 26255
imp 26256 89
imp 26257 89
all 26258
imp 26259 89
+ 1178 117
+ 26261 626
+ 21971 117
+ 26263 642
= 26262 26264
imp 26265 89
all 26266
imp 26267 89
imp 26268 89
all 26269
imp 26270 89
+ 26263 626
= 26272 22258
imp 26273 89
all 26274
imp 26275 89
imp 26276 89
all 26277
imp 26278 89
= 26262 22258
imp 26280 89
all 26281
imp 26282 89
imp 26283 89
all 26284
imp 26285 89
imp 26279 26286
imp 26271 26287
+ 1393 132
+ 26289 655
= 26290 19017
imp 26291 89
all 26292
imp 26293 89
imp 26294 89
all 26295
imp 26296 89
= 26290 22812
imp 26298 89
all 26299
imp 26300 89
imp 26301 89
all 26302
imp 26303 89
imp 22819 26304
imp 26297 26305
all 26306
+ 1039 1
= 22944 22845
imp 26309 89
all 26310
imp 26311 89
imp 26312 89
all 26313
imp 26314 89
imp 22852 26315
imp 22952 26316
all 26317
all 26318
spec 1035 474 2510
spec 26319 26208 26320
spec 26307 26308 26321
spec 26288 26165 26322
+ 1178 17
+ 26324 626
+ 21971 17
+ 26326 642
= 26325 26327
imp 26328 89
all 26329
imp 26330 89
imp 26331 89
all 26332
imp 26333 89
imp 22912 26334
+ 1393 17
+ 26336 655
= 26337 19126
imp 26338 89
all 26339
imp 26340 89
imp 26341 89
all 26342
imp 26343 89
imp 22931 26344
all 26345
+ 138 672
+ 957 656
= 26347 26348
imp 26349 89
all 26350
imp 26351 89
imp 26352 89
all 26353
imp 26354 89
imp 22952 26355
all 26356
all 26357
spec 1108 474 2510
spec 26358 1121 26359
spec 26346 1039 26360
spec 26335 1 26361
mp 1120 26362 2510
mp 26260 26323 26363
= 18958 1
= 1 1730
subst 26366 26165 26168 26197 26195
+ 503 904
= 26368 1
+ 17 1376
= 26370 25
refl 19052
law 26372
subst 26371 138 902 26193 26373
+ 503 25
= 26375 26209
spec 23922 5 23923
spec 26376 17 26377
subst 26369 19052 26168 26374 26378
= 18958 688
refl 19045
law 26381
subst 26380 18 17212 17966 26382
subst 26365 19049 26168 26379 26383
subst 26365 26168 26165 26367 26384
+ 483 18956
+ 26386 642
= 22514 26387
imp 26388 89
all 26389
imp 26390 89
imp 26391 89
all 26392
imp 26393 89
+ 503 689
= 26395 1
+ 1 1248
+ 18956 5
= 1 26398
= 26398 1
+ 1248 1
+ 17494 5
= 26402 1
+ 117 17828
spec 17924 132 18131
+ 132 17863
= 26406 133
refl 17683
law 26408
subst 26407 133 17828 23890 26409
+ 17494 1
= 26411 23917
spec 17866 132 17867
spec 26412 1 26413
subst 26403 17683 26404 26410 26414
subst 26403 26404 26397 26405 26415
= 26398 13
refl 26308
law 26418
subst 26417 1039 1248 22503 26419
subst 26400 26401 26397 26416 26420
subst 26399 26308 26397 26421 26419
+ 132 17475
+ 503 17485
= 26424 1
+ 1 1039
+ 5 18956
= 26427 8
refl 26426
law 26429
subst 26428 1039 1248 22503 26430
spec 17687 117 23929
subst 26425 26426 26397 26431 26432
= 26395 688
refl 17682
law 26435
subst 26434 118 17475 18556 26436
subst 26396 26423 26397 26433 26437
subst 26396 26397 26308 26422 26438
+ 686 626
+ 18956 642
= 26440 26441
imp 26442 89
all 26443
imp 26444 89
imp 26445 89
all 26446
imp 26447 89
+ 17 686
+ 26449 626
+ 17 18956
+ 26451 642
= 26450 26452
imp 26453 89
all 26454
imp 26455 89
imp 26456 89
all 26457
imp 26458 89
imp 26448 26459
+ 1110 655
= 26461 19017
imp 26462 89
all 26463
imp 26464 89
imp 26465 89
all 26466
imp 26467 89
+ 26103 655
= 26469 19008
imp 26470 89
all 26471
imp 26472 89
imp 26473 89
all 26474
imp 26475 89
imp 26468 26476
all 26477
imp 22952 26148
all 26479
all 26480
spec 952 474 2510
spec 26481 118 26482
spec 26478 18 26483
spec 26460 132 26484
mp 1130 26485 2510
subst 26394 17682 26308 26439 26486
subst 26279 19045 26165 26385 26487
mp 26250 26364 26488
subst 26207 26208 26209 26239 26489
subst 26164 26165 26166 26198 26490
mp 26100 26155 26491
intro 26492
intro 26493
gen 26494
gen 26495
gen 26496
gen 26497
gen 26498
gen 26499
gen 26500
mp 1148 26089 26501
intro 26502
+ 1376 726
= 26504 1240
imp 26505 89
all 26506
imp 26507 89
spec 24115 5 2510
spec 26506 1 2510
= 26504 1
+ 913 17
+ 23096 117
= 26513 1
+ 914 17
+ 23100 117
= 26516 1
+ 21663 904
= 1 2107
= 2107 1
+ 904 21663
+ 1248 22053
= 26522 1
+ 17 23172
+ 117 22090
+ 22053 118
= 26525 26526
spec 17925 21663 17926
spec 26527 117 26528
+ 17 23211
+ 132 22053
+ 117 26531
= 26532 118
refl 26530
law 26534
subst 26533 23211 23172 23212 26535
= 26401 17683
spec 17985 117 17986
spec 26537 21663 26538
subst 26523 26530 26524 26536 26539
subst 26523 26524 26518 26529 26540
= 1249 26401
refl 905
law 26543
subst 26542 729 21663 22216 26544
= 2107 22220
refl 1073
law 26547
subst 26546 957 904 17831 26548
subst 26520 905 26521 26545 26549
subst 26520 26521 26518 26541 26550
subst 26519 1073 26518 26551 26548
+ 23172 17
+ 23174 117
= 26554 1
+ 21663 957
+ 22053 1039
= 26557 22090
refl 26556
law 26559
subst 26558 957 904 17831 26560
+ 23174 1
+ 22053 133
= 26562 26563
spec 22126 117 22127
spec 26564 17 26565
subst 26555 26556 26518 26561 26566
= 26516 17475
refl 26515
law 26569
subst 26568 914 23172 23217 26570
subst 26517 26553 26518 26567 26571
subst 26517 26518 1073 26552 26572
= 26513 17475
refl 26512
law 26575
subst 26574 913 914 2510 26576
subst 26514 26515 1073 26573 26577
+ 21891 902
= 1 26513
+ 23231 17
+ 23233 117
= 26582 1
+ 21891 138
+ 21749 1376
= 26585 22134
refl 26584
law 26587
subst 26586 138 902 26193 26588
+ 23233 1
+ 21749 688
= 26590 26591
+ 23275 1
= 26593 22180
all 26594
spec 23 21891 2510
spec 26595 132 26596
spec 26592 17 26597
subst 26583 26584 26579 26589 26598
subst 26574 913 23231 23292 26576
subst 26514 26581 26579 26599 26600
subst 26580 26512 26579 26601 26576
+ 902 21891
+ 26182 21749
= 26604 1
+ 17 23231
+ 117 22134
+ 21749 118
= 26607 26608
spec 17925 21891 17926
spec 26609 132 26610
+ 17 23286
+ 503 21749
+ 117 26613
= 26614 118
refl 26612
law 26616
subst 26615 23286 23231 23287 26617
spec 26187 21891 26188
subst 26605 26612 26606 26618 26619
subst 26605 26606 26579 26611 26620
+ 26182 726
= 26622 26185
refl 903
law 26624
subst 26623 736 21891 22148 26625
= 26504 22727
refl 1097
law 26628
subst 26627 138 902 26193 26629
subst 26511 903 26603 26626 26630
subst 26511 26603 26579 26621 26631
subst 26511 26579 26512 26602 26632
subst 26511 26512 1073 26578 26633
mp 1098 26510 26634
intro 26635
mp 26508 26509 26636
intro 26637
mp 24117 2510 26638
intro 26639
gen 26640
mp 917 2510 26641
intro 26642
dne 26643
mp 24108 2510 26644
intro 26645
gen 26646
mp 920 2510 26647
intro 26648
dne 26649
intro 26650
gen 26651
gen 26652
gen 26653
gen 26654
mp 1109 26503 26655
intro 26656
= 1358 1368
imp 26658 89
all 26659
imp 26660 89
imp 26661 89
all 26662
imp 26663 89
refl 8
law 26665
+ 17 750
= 26667 1240
imp 26668 89
all 26669
imp 26670 89
imp 26671 89
all 26672
imp 26673 89
add0 17
law 26675
subst 26674 322 17 26676 2510
subst 26664 8 8 26666 26677
intro 26678
mp 1088 2510 26679
+ 548 750
= 26681 1368
imp 26682 89
all 26683
imp 26684 89
imp 26685 89
all 26686
imp 26687 89
= 1 559
refl 322
law 26690
subst 26689 322 17 26676 26691
subst 26674 17 322 26692 2510
subst 26688 8 8 26666 26693
intro 26694
mp 1089 26680 26695
intro 26696
gen 26697
gen 26698
gen 26699
gen 26700
mp 1096 26657 26701
intro 26702
+ 1039 1037
= 26704 1049
imp 26705 89
all 26706
imp 26707 89
imp 26708 89
all 26709
imp 26710 89
+ 902 1037
+ 904 1040
= 26712 26713
imp 26714 89
all 26715
imp 26716 89
imp 26717 89
all 26718
imp 26719 89
+ 117 1040
= 2900 26721
imp 26722 89
all 26723
imp 26724 89
imp 26725 89
all 26726
imp 26727 89
imp 26720 26728
+ 1250 1037
= 26730 26713
imp 26731 89
all 26732
imp 26733 89
imp 26734 89
all 26735
imp 26736 89
= 1038 26721
imp 26738 89
all 26739
imp 26740 89
imp 26741 89
all 26742
imp 26743 89
imp 26737 26744
all 26745
all 26729
all 26747
spec 925 222 2510
spec 26748 5 26749
spec 26746 1 26750
spec 26729 17 26751
+ 503 1040
= 26704 26753
imp 26754 89
all 26755
imp 26756 89
imp 26757 89
all 26758
imp 26759 89
+ 18956 1037
+ 474 1040
= 26761 26762
imp 26763 89
all 26764
imp 26765 89
imp 26766 89
all 26767
imp 26768 89
= 16678 1058
imp 26770 89
all 26771
imp 26772 89
imp 26773 89
all 26774
imp 26775 89
= 26761 1058
imp 26777 89
all 26778
imp 26779 89
imp 26780 89
all 26781
imp 26782 89
imp 26776 26783
imp 26769 26784
+ 1112 1037
= 26786 26721
imp 26787 89
all 26788
imp 26789 89
imp 26790 89
all 26791
imp 26792 89
= 26786 1058
imp 26794 89
all 26795
imp 26796 89
imp 26797 89
all 26798
imp 26799 89
imp 1065 26800
imp 26793 26801
all 26802
= 2900 1058
imp 26804 89
all 26805
imp 26806 89
imp 26807 89
all 26808
imp 26809 89
imp 1065 26810
imp 26728 26811
all 26812
all 26813
spec 1035 222 2510
spec 26814 18 26815
spec 26803 117 26816
spec 26785 25 26817
+ 17 1037
= 26819 26762
imp 26820 89
all 26821
imp 26822 89
imp 26823 89
all 26824
imp 26825 89
imp 26776 26826
= 26819 26721
imp 26828 89
all 26829
imp 26830 89
imp 26831 89
all 26832
imp 26833 89
imp 1065 26834
all 26835
spec 947 222 2510
spec 26836 117 26837
spec 26827 18 26838
mp 1048 26839 2510
mp 26760 26818 26840
mp 1056 26841 2510
mp 26711 26752 26842
intro 26843
intro 26844
gen 26845
gen 26846
gen 26847
gen 26848
mp 1071 26703 26849
intro 26850
+ 117 743
= 1358 26852
imp 26853 89
all 26854
imp 26855 89
imp 26856 89
all 26857
imp 26858 89
+ 132 751
= 2215 26860
imp 26861 89
all 26862
imp 26863 89
imp 26864 89
all 26865
imp 26866 89
+ 503 742
= 26868 26860
imp 26869 89
all 26870
imp 26871 89
imp 26872 89
all 26873
+ 503 627
= 19087 26875
imp 26876 89
all 26877
imp 26878 89
imp 26879 89
all 26880
imp 26881 89
+ 474 642
= 19105 26883
imp 26884 89
all 26885
imp 26886 89
imp 26887 89
all 26888
imp 26889 89
* 468 138
+ 483 26891
= 26892 26875
imp 26893 89
all 26894
imp 26895 89
spec 26888 140 2510
* 483 140
+ 474 26898
* 483 25
+ 132 26900
= 26899 26901
spec 26894 25 2510
= 26892 1
+ 474 725
+ 26905 742
+ 483 635
+ 26907 676
= 26908 1
+ 503 734
+ 26910 742
+ 474 658
+ 26912 676
= 26913 1
+ 26868 734
+ 474 676
+ 26916 658
= 26917 1
+ 26860 734
+ 18977 658
= 26920 1
* 1 483
+ 21753 132
+ 26922 26923
* 468 140
+ 503 26925
= 1 26926
= 26926 1
+ 26922 21753
+ 132 26929
* 5 468
+ 26931 21775
+ 503 26932
= 26933 1
+ 132 21753
+ 26922 26935
+ 503 21775
+ 26931 26937
+ 26931 1
= 26938 26939
spec 22501 21753 22502
refl 26936
law 26942
subst 26940 26935 26923 26941 26943
+ 503 26939
+ 26931 688
= 26945 26946
spec 23922 26922 23923
spec 26947 21753 26948
subst 26934 26936 26924 26944 26949
= 26926 688
= 26925 1
* 483 42
* 468 991
= 26954 1
+ 751 734
+ 641 658
= 26957 1
+ 26922 734
+ 26931 658
= 26960 26939
* 1 468
= 627 26962
spec 66 483 2510
spec 26963 17 26964
refl 26959
law 26966
subst 26961 734 21753 26965 26967
+ 1 658
= 26957 26969
spec 26963 1 26964
refl 26956
law 26972
subst 26970 751 26922 26971 26973
subst 26958 26959 26929 26968 26974
* 468 8
+ 641 627
= 26976 26977
* 469 8
+ 626 642
= 26979 26980
all 26981
spec 74 483 2510
spec 26982 1 26983
spec 26978 17 26984
subst 26955 26956 26929 26975 26985
= 26925 627
spec 17964 1 17965
refl 26900
law 26989
subst 26987 25 42 26988 26990
subst 26952 26953 26929 26986 26991
refl 26901
law 26993
subst 26951 26900 26929 26992 26994
subst 26928 26930 26924 26950 26995
subst 26927 26901 26924 26996 26994
+ 26922 132
+ 26998 21753
+ 26931 503
+ 27000 21775
= 27001 1
+ 27000 1
= 27003 26946
* 17 469
+ 27005 5
+ 27006 1
+ 27005 8
= 27007 27008
all 27009
spec 23 26922 2510
spec 27010 132 27011
spec 27004 21753 27012
subst 27002 26936 26924 26944 27013
+ 26998 734
+ 27000 658
= 27016 27003
refl 27015
law 27018
subst 27017 734 21753 26965 27019
= 26920 26969
= 18977 1
+ 132 26922
spec 22501 26922 22502
= 18977 688
refl 26860
law 27026
subst 27025 751 26922 26971 27027
subst 27022 27023 26998 27024 27028
refl 26919
law 27030
subst 27021 26860 26998 27029 27031
subst 26921 27015 26999 27020 27032
subst 26921 26999 26924 27014 27033
subst 26921 26924 26901 26997 27034
= 26917 26969
refl 26915
law 27037
subst 27036 26868 26860 2510 27038
subst 26918 26919 26901 27035 27039
* 5 483
+ 21753 503
+ 27041 27042
= 1 26917
+ 27041 503
+ 27045 21753
* 17 468
+ 27047 474
+ 27048 21775
= 27049 1
+ 503 21753
+ 27041 27051
+ 474 21775
+ 27047 27053
+ 27047 1
= 27054 27055
spec 22457 21753 22458
refl 27052
law 27058
subst 27056 27051 27042 27057 27059
+ 27048 1
+ 27047 22455
= 27061 27062
* 117 469
+ 27064 5
+ 27065 1
+ 27064 8
= 27066 27067
all 27068
spec 23 27041 2510
spec 27069 503 27070
spec 27063 21753 27071
subst 27050 27052 27043 27060 27072
+ 27045 734
+ 27048 658
= 27075 27061
refl 27074
law 27077
subst 27076 734 21753 26965 27078
= 26916 1
+ 503 27041
spec 22457 27041 22458
= 26916 22455
spec 26963 5 26964
refl 26868
law 27085
subst 27083 742 27041 27084 27086
subst 27080 27081 27045 27082 27087
subst 27036 26868 27045 27088 27038
subst 26918 27074 27046 27079 27089
subst 26918 27046 27043 27073 27090
subst 27044 26915 27043 27091 27038
+ 27042 27041
+ 21775 474
+ 27094 27047
= 27095 1
+ 21753 27045
+ 21775 27055
+ 21775 1
+ 27047 27099
= 27098 27100
+ 512 8
+ 512 1
+ 5 27103
= 27102 27104
all 27105
spec 34 21753 2510
spec 27106 27041 27107
spec 27101 503 27108
+ 21753 27081
+ 474 27047
+ 21775 27111
= 27112 27099
refl 27110
law 27114
subst 27113 27081 27045 27082 27115
+ 27094 1
+ 21775 22455
= 27117 27118
+ 512 5
+ 27120 1
= 27121 27102
all 27122
spec 23 21753 2510
spec 27123 503 27124
spec 27119 27041 27125
subst 27096 27110 27097 27116 27126
subst 27096 27097 27043 27109 27127
+ 27042 742
+ 27094 676
= 27130 27117
refl 27129
law 27132
subst 27131 742 27041 27084 27133
+ 1 676
= 26913 27135
= 26912 1
= 26912 22455
refl 26910
law 27139
subst 27138 734 21753 26965 27140
subst 27137 27051 27042 27057 27141
refl 26911
law 27143
subst 27136 26910 27042 27142 27144
subst 26914 27129 27093 27134 27145
subst 26914 27093 27043 27128 27146
subst 26914 27043 26915 27092 27147
subst 26914 26915 26901 27040 27148
= 26908 27135
refl 26906
law 27151
subst 27150 26905 26910 2510 27152
subst 26909 26911 26901 27149 27153
+ 21748 474
+ 27041 27155
= 1 26908
+ 27155 27041
+ 521 483
+ 27159 27047
= 27160 1
+ 27041 474
+ 21748 27162
+ 521 27055
+ 521 1
+ 27047 27165
= 27164 27166
+ 520 8
+ 520 1
+ 5 27169
= 27168 27170
all 27171
spec 34 21748 2510
spec 27172 27041 27173
spec 27167 474 27174
+ 474 27041
+ 21748 27176
+ 483 27047
+ 521 27178
= 27179 27165
spec 23707 27041 23708
refl 27177
law 27182
subst 27180 27176 27162 27181 27183
+ 27159 1
+ 521 23705
= 27185 27186
+ 520 5
+ 27188 1
= 27189 27168
all 27190
spec 23 21748 2510
spec 27191 474 27192
spec 27187 27041 27193
subst 27161 27177 27163 27184 27194
subst 27161 27163 27156 27175 27195
+ 27155 742
+ 27159 676
= 27198 27185
refl 27197
law 27200
subst 27199 742 27041 27084 27201
= 26907 1
+ 474 21748
spec 23707 21748 23708
= 26907 23705
spec 26963 117 26964
refl 26905
law 27208
subst 27206 725 21748 27207 27209
subst 27203 27204 27155 27205 27210
subst 27150 26905 27155 27211 27152
subst 26909 27197 27158 27202 27212
subst 26909 27158 27156 27196 27213
subst 27157 26906 27156 27214 27152
+ 27041 21748
+ 474 27216
+ 27047 521
+ 483 27218
= 27219 1
+ 27041 27204
+ 483 521
+ 27047 27222
= 27223 27055
refl 27221
law 27225
subst 27224 27204 27155 27205 27226
+ 483 27055
+ 27047 23705
= 27228 27229
spec 23720 27041 23721
spec 27230 21748 27231
subst 27220 27221 27156 27227 27232
= 26892 23705
= 26891 1
* 483 991
* 468 902
= 27237 1
+ 742 725
+ 676 635
= 27240 1
+ 27041 725
+ 27047 635
= 27243 27055
refl 27242
law 27245
subst 27244 725 21748 27207 27246
+ 1 635
= 27240 27248
refl 27239
law 27250
subst 27249 742 27041 27084 27251
subst 27241 27242 27216 27247 27252
* 468 25
+ 676 627
= 27254 27255
spec 26982 5 26983
spec 27256 117 27257
subst 27238 27239 27216 27253 27258
= 26891 627
refl 26898
law 27261
subst 27260 140 991 19054 27262
subst 27235 27236 27216 27259 27263
refl 26899
law 27265
subst 27234 26898 27216 27264 27266
subst 26904 27217 27156 27233 27267
subst 26904 27156 26906 27215 27268
subst 26904 26906 26901 27154 27269
mp 26902 26903 27270
intro 27271
mp 26896 26897 27272
intro 27273
mp 26890 2510 27274
intro 27275
gen 27276
mp 26871 2510 27277
intro 27278
dne 27279
mp 26882 2510 27280
intro 27281
gen 27282
mp 26874 2510 27283
intro 27284
dne 27285
mp 26867 2510 27286
intro 27287
gen 27288
mp 917 2510 27289
intro 27290
dne 27291
mp 26859 2510 27292
intro 27293
gen 27294
mp 920 2510 27295
intro 27296
dne 27297
intro 27298
intro 27299
gen 27300
gen 27301
gen 27302
gen 27303
mp 1036 26851 27304
intro 27305
= 8 117
imp 27307 89
all 27308
imp 27309 89
= 17 1
imp 27310 27311
imp 126 27312
spec 219 5 2510
spec 27313 1 27314
s 117
+ 27316 1
= 27317 17485
imp 27318 89
all 27319
imp 27320 89
imp 27321 126
imp 1030 27322
= 174 23688
imp 27324 89
all 27325
imp 27326 89
imp 27327 113
imp 1375 27328
all 27329
spec 999 17 2510
spec 27330 5 27331
spec 27323 1 27332
mp 935 27333 2510
= 118 991
imp 27335 89
all 27336
imp 27337 89
= 27317 132
imp 27339 89
all 27340
imp 27341 89
= 133 5
imp 27343 89
all 27344
imp 27345 89
= 27317 5
imp 27347 89
all 27348
imp 27349 89
imp 27346 27350
imp 27342 27351
s 132
+ 27353 1
= 27354 17
imp 27355 89
all 27356
imp 27357 89
= 27354 5
imp 27359 89
all 27360
imp 27361 89
imp 113 27362
imp 27358 27363
all 27364
spec 130 6 2510
spec 27365 17 27366
spec 27352 42 27367
mp 1004 27368 2510
spec 27336 1 2510
mp 17254 27370 26988
intro 27371
mp 27338 27369 27372
mp 995 27334 27373
mp 113 27315 27374
= 7 904
imp 27376 89
all 27377
imp 27378 89
= 174 17485
imp 27380 89
all 27381
imp 27382 89
imp 27383 113
imp 1023 27384
spec 27330 1 27331
spec 27385 5 27386
+ 17 736
+ 132 729
= 27388 27389
imp 27390 89
all 27391
imp 27392 89
imp 27393 89
all 27394
imp 27395 89
imp 1030 27396
= 26667 26852
imp 27398 89
all 27399
imp 27400 89
imp 27401 89
all 27402
imp 27403 89
imp 1375 27404
all 27405
spec 947 17 2510
spec 27406 5 27407
spec 27397 1 27408
mp 935 27409 2510
mp 944 27387 27410
= 118 904
imp 27412 89
all 27413
imp 27414 89
= 174 132
imp 27416 89
all 27417
imp 27418 89
imp 27346 191
imp 27419 27420
= 27317 17
imp 27422 89
all 27423
imp 27424 89
imp 113 27350
imp 27425 27426
all 27427
spec 130 198 2510
spec 27428 17 27429
spec 27421 17212 27430
mp 1008 27431 2510
= 18 17212
spec 27413 5 2510
mp 27433 27434 17966
intro 27435
mp 27415 27432 27436
mp 27379 27411 27437
mp 209 27375 27438
intro 27439
intro 27440
intro 27441
gen 27442
gen 27443
gen 27444
mp 1014 27306 27445
intro 27446
= 174 17
imp 27448 89
all 27449
imp 27450 89
spec 186 5 2510
+ 991 1
= 27453 17
imp 27454 89
all 27455
imp 27456 89
= 27317 902
imp 27458 89
all 27459
imp 27460 89
+ 902 1
= 27462 5
imp 27463 89
all 27464
imp 27465 89
imp 27466 27350
imp 27461 27467
spec 27365 42 27366
spec 27468 5 27469
mp 995 27470 2510
imp 191 27466
imp 1023 27472
= 26225 5
imp 27474 89
all 27475
imp 27476 89
imp 191 27477
imp 1375 27478
all 27479
spec 982 17 2510
spec 27480 1 27481
spec 27473 5 27482
mp 944 27483 27410
imp 126 89
imp 27485 1008
spec 989 5 2510
spec 27486 1 27487
mp 205 27488 2510
mp 987 27484 27489
mp 27457 27471 27490
mp 27451 27452 27491
intro 27492
dne 27493
intro 27494
intro 27495
gen 27496
gen 27497
gen 27498
mp 1000 27447 27499
intro 27500
= 1 5
imp 27502 89
spec 215 1 2510
spec 214 5 27504
imp 27485 27310
spec 211 5 2510
spec 27506 1 27507
mp 205 27508 2510
mp 209 27505 27509
imp 27311 126
spec 115 5 2510
spec 27511 1 27512
refl 1
law 27514
subst 27502 1 5 2510 27515
mp 109 27513 27516
mp 113 2510 27517
intro 27518
mp 27503 27510 27519
intro 27520
gen 27521
gen 27522
mp 990 27501 27523
intro 27524
= 25 173
imp 27526 89
all 27527
imp 27528 89
= 118 27316
imp 27530 89
all 27531
imp 27532 89
imp 27350 126
imp 27533 27534
= 133 17
imp 27536 89
all 27537
imp 27538 89
imp 113 27346
imp 27539 27540
all 27541
spec 130 5 2510
spec 27542 6 27543
spec 27535 1 27544
spec 107 5 2510
mp 27529 27545 27546
mp 191 27547 2510
= 26401 17
imp 27549 89
all 27550
imp 27551 89
= 164 17
imp 27553 89
all 27554
imp 27555 89
= 26401 140
imp 27557 89
all 27558
imp 27559 89
= 26411 138
imp 27561 89
all 27562
imp 27563 89
= 139 5
imp 27565 89
all 27566
imp 27567 89
= 26411 5
imp 27569 89
all 27570
imp 27571 89
imp 27568 27572
imp 27564 27573
+ 17516 1
= 27575 17
imp 27576 89
all 27577
imp 27578 89
= 27575 5
imp 27580 89
all 27581
imp 27582 89
imp 113 27583
imp 27579 27584
all 27585
spec 130 904 2510
spec 27586 25 27587
spec 27574 5 27588
= 118 117
imp 27590 89
all 27591
imp 27592 89
= 133 132
imp 27594 89
all 27595
imp 27596 89
= 688 5
imp 27598 89
all 27599
imp 27600 89
= 26411 689
imp 27602 89
all 27603
imp 27604 89
imp 27601 27605
imp 27597 27606
= 688 503
imp 27608 89
all 27609
imp 27610 89
= 26208 17863
imp 27612 89
all 27613
imp 27614 89
imp 113 27615
imp 27611 27616
all 27617
= 22455 117
imp 27619 89
all 27620
imp 27621 89
+ 1414 1
= 27623 140
imp 27624 89
all 27625
imp 27626 89
imp 113 27627
imp 27622 27628
all 27629
all 27630
spec 149 17 2510
spec 27631 17 27632
spec 27618 117 27633
spec 27607 1 27634
spec 97 17 2510
mp 27593 27635 27636
= 737 5
imp 27638 89
all 27639
imp 27640 89
= 729 5
imp 27642 89
all 27643
imp 27644 89
imp 197 27601
imp 27645 27646
spec 859 117 2510
spec 27647 1 27648
+ 138 729
= 913 27650
imp 27651 89
all 27652
imp 27653 89
imp 27654 89
all 27655
imp 27656 89
imp 27657 27641
imp 27641 27657
imp 27659 89
imp 27658 27660
= 1358 2108
imp 27662 89
all 27663
imp 27664 89
imp 27665 89
all 27666
imp 27667 89
imp 27668 27645
imp 27645 27668
imp 27670 89
imp 27669 27671
imp 27672 89
+ 117 742
= 27674 2225
imp 27675 89
all 27676
imp 27677 89
imp 27678 89
all 27679
imp 27680 89
= 743 5
imp 27682 89
all 27683
imp 27684 89
imp 27681 27685
imp 27685 27681
imp 27687 89
imp 27686 27688
imp 27689 89
all 27690
spec 972 117 2510
spec 27691 17 27692
spec 27673 1 27693
mp 27658 2510 2510
intro 27695
intro 27696
mp 27661 27694 27697
intro 27698
dne 27699
= 1 140
refl 25
law 27702
subst 27701 25 5 2510 27703
subst 26664 5 25 27704 2510
mp 27657 27700 27705
mp 27641 27649 27706
mp 197 27707 2510
mp 27346 27637 27708
mp 27560 27589 27709
= 140 1
imp 27711 27568
spec 115 25 2510
spec 27712 5 27713
mp 110 27714 2510
mp 27556 27710 27715
intro 27716
= 117 1
imp 27718 89
imp 27362 27719
spec 194 17 2510
spec 27720 5 27721
mp 27425 27722 2510
= 559 1
= 559 118
subst 27502 1 0 2510 27515
subst 27725 0 1 27726 26691
subst 27724 25 5 2510 27727
subst 27718 322 5 27728 26692
mp 37 27723 27729
intro 27730
mp 197 27717 27731
mp 27552 2510 27732
intro 27733
gen 27734
mp 112 27548 27735
intro 27736
dne 27737
intro 27738
intro 27739
gen 27740
gen 27741
gen 27742
mp 983 27525 27743
intro 27744
+ 0 737
= 936 27746
imp 27747 89
all 27748
imp 27749 89
imp 27750 89
all 27751
imp 27752 89
+ 0 729
= 27388 27754
imp 27755 89
all 27756
imp 27757 89
imp 27758 89
all 27759
imp 27760 89
imp 27761 27641
spec 900 17 2510
spec 27762 1 27763
+ 957 728
+ 559 737
= 27765 27766
imp 27767 89
all 27768
imp 27769 89
imp 27770 89
all 27771
imp 27772 89
+ 904 736
+ 322 729
= 27774 27775
imp 27776 89
all 27777
imp 27778 89
imp 27779 89
all 27780
imp 27781 89
= 1015 27754
imp 27783 89
all 27784
imp 27785 89
imp 27786 89
all 27787
imp 27788 89
imp 27782 27789
+ 902 750
+ 904 743
= 27791 27792
imp 27793 89
all 27794
imp 27795 89
imp 27796 89
all 27797
imp 27798 89
= 23100 26852
imp 27800 89
all 27801
imp 27802 89
imp 27803 89
all 27804
imp 27805 89
imp 27799 27806
all 27807
imp 24251 24242
all 27809
all 27810
spec 925 17 2510
spec 27811 1 27812
spec 27808 0 27813
spec 27790 5 27814
+ 1039 736
= 27816 1016
imp 27817 89
all 27818
imp 27819 89
imp 27820 89
all 27821
imp 27822 89
= 1 322
add0 5
law 27825
refl 718
law 27827
subst 27824 718 5 27826 27828
spec 27397 8 27408
mp 965 27830 2510
subst 27396 8 8 26666 27831
subst 27823 5 718 27829 27832
mp 27773 27815 27833
mp 27753 27764 27834
intro 27835
mp 966 2510 27836
= 27765 937
imp 27838 89
all 27839
imp 27840 89
imp 27841 89
all 27842
imp 27843 89
+ 1039 729
= 27388 27845
imp 27846 89
all 27847
imp 27848 89
imp 27849 89
all 27850
imp 27851 89
imp 27823 27852
spec 27406 8 27407
spec 27853 5 27854
+ 711 729
= 27388 27856
imp 27857 89
all 27858
imp 27859 89
imp 27860 89
all 27861
imp 27862 89
imp 27789 27782
imp 27806 27799
all 27865
all 24252
all 27867
spec 952 17 2510
spec 27868 1 27869
spec 27866 0 27870
spec 27864 5 27871
imp 27641 27761
spec 955 17 2510
spec 27873 1 27874
mp 879 27875 2510
mp 27753 27872 27876
subst 27863 8 8 26666 27877
subst 27823 718 5 27826 27878
mp 27844 27855 27879
intro 27880
mp 967 27837 27881
intro 27882
gen 27883
gen 27884
gen 27885
mp 973 27745 27886
intro 27887
= 927 27746
imp 27889 89
all 27890
imp 27891 89
imp 27892 89
all 27893
imp 27894 89
* 117 0
+ 17 27896
= 27897 891
imp 27898 89
all 27899
imp 27900 89
spec 27893 0 2510
= 25609 18888
spec 27899 1 2510
= 27897 1
= 153 1
= 1 18889
= 18889 1
subst 27908 18886 17062 18887 18894
subst 27907 18888 17062 27909 18893
subst 27906 17062 18888 27910 18891
= 1 153
refl 70
law 27913
subst 27912 70 5 2510 27914
subst 27311 70 18888 27911 27915
= 27897 25
mul0 17
law 27918
refl 25609
law 27920
subst 27917 25608 0 27919 27921
subst 27905 718 5 27826 27922
subst 27905 5 18888 27916 27923
mp 27903 27904 27924
intro 27925
mp 27901 27902 27926
intro 27927
mp 27895 2510 27928
intro 27929
gen 27930
mp 855 2510 27931
intro 27932
dne 27933
intro 27934
gen 27935
gen 27936
mp 956 27888 27937
intro 27938
+ 26182 750
+ 1248 743
= 27940 27941
imp 27942 89
all 27943
imp 27944 89
imp 27945 89
all 27946
imp 27947 89
+ 132 474
+ 27949 742
+ 17494 751
= 27950 27951
imp 27952 89
all 27953
imp 27954 89
imp 27955 89
all 27956
imp 27957 89
= 26622 27941
imp 27959 89
all 27960
imp 27961 89
spec 27956 5 2510
spec 27960 1 2510
= 26622 1
+ 17 913
+ 117 23096
= 27967 1
+ 17 914
+ 117 23100
= 27970 1
= 1 1249
= 1249 1
subst 27973 26521 26518 26541 26545
subst 27972 905 26518 27974 26544
= 27970 118
refl 27969
law 27977
subst 27976 914 23172 23217 27978
subst 27971 26524 26518 26529 27979
subst 27971 26518 905 27975 27980
= 27967 118
refl 27966
law 27983
subst 27982 913 914 2510 27984
subst 27968 27969 905 27981 27985
= 1 27967
subst 27982 913 23231 23292 27984
subst 27968 26606 26579 26611 27988
subst 27987 27966 26579 27989 27984
subst 27965 26603 26579 26621 26626
subst 27965 26579 27966 27990 27991
subst 27965 27966 905 27986 27992
mp 906 27964 27993
intro 27994
mp 27962 27963 27995
intro 27996
mp 27958 2510 27997
intro 27998
gen 27999
mp 917 2510 28000
intro 28001
dne 28002
mp 27948 2510 28003
intro 28004
gen 28005
mp 920 2510 28006
intro 28007
dne 28008
intro 28009
gen 28010
gen 28011
gen 28012
gen 28013
mp 953 27939 28014
intro 28015
= 1015 27389
imp 28017 89
all 28018
imp 28019 89
imp 28020 89
all 28021
imp 28022 89
+ 503 743
= 23100 28024
imp 28025 89
all 28026
imp 28027 89
imp 28028 89
all 28029
imp 28030 89
spec 28029 1 2510
= 928 927
spec 28018 5 2510
+ 132 754
= 1 28035
refl 927
law 28037
subst 28036 927 928 2510 28038
mp 28033 28034 28039
intro 28040
mp 28020 28032 28041
intro 28042
mp 28031 2510 28043
intro 28044
gen 28045
mp 931 2510 28046
intro 28047
dne 28048
mp 28023 2510 28049
intro 28050
gen 28051
mp 934 2510 28052
intro 28053
dne 28054
intro 28055
gen 28056
gen 28057
gen 28058
mp 948 28016 28059
intro 28060
= 23096 1359
imp 28062 89
all 28063
imp 28064 89
spec 24189 5 2510
spec 28063 1 2510
= 27966 27969
+ 1 23096
+ 1 23100
= 28069 28070
= 23096 23100
imp 28071 28072
+ 1 26905
= 28074 13
= 26905 5
imp 28075 28076
all 28077
spec 46 913 2510
spec 28078 914 28079
spec 28073 17 28080
= 1 27970
subst 28082 27969 26518 27980 27978
subst 27973 26518 27969 28083 27974
subst 27965 905 27969 28084 2510
= 1 26622
subst 28086 903 26579 27991 26625
subst 27968 26579 903 28087 27989
subst 27968 903 27969 28085 28088
mp 28068 28081 28089
mp 915 28067 28090
intro 28091
mp 28065 28066 28092
intro 28093
mp 24191 2510 28094
intro 28095
gen 28096
mp 908 2510 28097
intro 28098
dne 28099
mp 1366 2510 28100
intro 28101
gen 28102
mp 911 2510 28103
intro 28104
dne 28105
intro 28106
gen 28107
gen 28108
gen 28109
gen 28110
mp 926 28061 28111
intro 28112
= 737 117
imp 28114 89
all 28115
imp 28116 89
+ 117 151
= 737 28118
imp 28119 89
all 28120
imp 28121 89
= 737 151
imp 28123 89
all 28124
imp 28125 89
= 729 689
imp 28127 89
all 28128
imp 28129 89
= 729 132
imp 28131 89
all 28132
imp 28133 89
imp 28130 28134
imp 27645 28135
= 743 18
imp 28137 89
all 28138
imp 28139 89
= 743 17
imp 28141 89
all 28142
imp 28143 89
imp 28140 28144
imp 27685 28145
all 28146
spec 888 117 2510
spec 28147 17 28148
spec 28136 153 28149
= 153 153
spec 28124 5 2510
refl 153
law 28153
mp 28151 28152 28154
intro 28155
mp 28126 28150 28156
= 867 890
spec 28120 1 2510
= 728 1
= 1 28118
refl 890
law 28162
subst 28161 890 891 2510 28163
+ 0 728
= 1 28165
= 28165 1
+ 0 18054
spec 3 18054 2510
= 28165 2
refl 891
law 28171
subst 28170 867 18054 22595 28172
subst 28167 28168 18054 28169 28173
subst 28166 891 18054 28174 28172
subst 28160 18054 891 28175 22595
subst 28160 891 890 28164 28176
mp 28158 28159 28177
intro 28178
mp 28122 28157 28179
mp 28117 2510 28180
intro 28181
gen 28182
mp 894 2510 28183
intro 28184
dne 28185
mp 871 2510 28186
intro 28187
gen 28188
mp 897 2510 28189
intro 28190
dne 28191
intro 28192
gen 28193
gen 28194
mp 901 28113 28195
intro 28196
= 867 17212
imp 28198 89
all 28199
imp 28200 89
= 737 17
imp 28202 89
all 28203
imp 28204 89
= 737 18
imp 28206 89
all 28207
imp 28208 89
imp 28209 27641
imp 28205 28210
= 729 17
imp 28212 89
all 28213
imp 28214 89
= 729 18
imp 28216 89
all 28217
imp 28218 89
imp 28219 27645
imp 28215 28220
all 28221
spec 883 17 2510
spec 28222 1 28223
spec 28211 5 28224
mp 879 28225 2510
subst 27641 8 13 17256 2510
mp 28201 28226 28227
intro 28228
intro 28229
gen 28230
gen 28231
gen 28232
mp 889 28197 28233
intro 28234
= 737 957
imp 28236 89
all 28237
= 729 117
imp 28239 89
all 28240
imp 28241 89
= 26308 132
imp 28243 89
all 28244
imp 28245 89
= 17 0
= 1 117
refl 17
law 28249
subst 28248 17 0 2510 28250
spec 92 132 2510
subst 27685 0 17 28251 28252
intro 28253
= 118 0
imp 28255 89
all 28256
imp 28257 89
spec 865 17 2510
= 26401 4252
imp 28260 89
all 28261
imp 28262 89
+ 0 5
= 17983 28264
imp 28265 89
all 28266
imp 28267 89
= 133 0
imp 28269 89
all 28270
imp 28271 89
imp 28268 28272
= 17864 18
imp 28274 89
all 28275
imp 28276 89
= 688 17
imp 28278 89
all 28279
imp 28280 89
imp 28277 28281
all 28282
spec 171 17 2510
spec 28283 0 28284
spec 28273 117 28285
= 26308 4252
imp 28287 89
all 28288
imp 28289 89
= 26401 1039
imp 28291 89
all 28292
imp 28293 89
= 26411 18956
imp 28295 89
all 28296
imp 28297 89
+ 18956 1
= 28299 5
imp 28300 89
all 28301
imp 28302 89
imp 28303 27572
imp 28298 28304
spec 27586 957 27587
spec 28305 4189 28306
= 904 957
= 1248 1
imp 28309 27572
spec 115 904 2510
spec 28310 957 28311
= 1 1039
refl 957
law 28314
subst 28313 957 904 17831 28315
mp 28308 28312 28316
mp 28294 28307 28317
= 133 4252
imp 28319 89
all 28320
imp 28321 89
= 28299 503
imp 28323 89
all 28324
imp 28325 89
imp 27601 28303
imp 28326 28327
+ 1112 1
= 28329 17
imp 28330 89
all 28331
imp 28332 89
= 28329 5
imp 28334 89
all 28335
imp 28336 89
imp 113 28337
imp 28333 28338
all 28339
spec 130 957 2510
spec 28340 117 28341
spec 28328 4189 28342
mp 28246 28343 2510
= 117 4189
= 132 1
imp 28346 27601
spec 115 117 2510
spec 28347 4189 28348
= 1 4252
spec 3 117 2510
refl 4189
law 28352
subst 28350 4189 117 28351 28353
mp 28345 28349 28354
mp 28322 28344 28355
mp 28290 28318 28356
mp 28263 28286 28357
mp 28258 28259 28358
mp 28247 28254 28359
intro 28360
+ 736 1
= 28362 132
imp 28363 89
all 28364
imp 28365 89
= 26308 736
imp 28367 89
all 28368
imp 28369 89
= 28299 726
imp 28371 89
all 28372
imp 28373 89
+ 726 1
= 28375 5
imp 28376 89
all 28377
imp 28378 89
imp 28379 28303
imp 28374 28380
spec 28340 737 28341
spec 28381 117 28382
= 957 737
= 1039 1
imp 28385 28303
spec 115 957 2510
spec 28386 737 28387
= 1 736
refl 737
law 28390
subst 28389 737 957 2510 28391
mp 28384 28388 28392
mp 28370 28383 28393
+ 754 1
= 28395 132
imp 28396 89
all 28397
imp 28398 89
= 28362 754
imp 28400 89
all 28401
imp 28402 89
= 28375 733
imp 28404 89
all 28405
imp 28406 89
+ 733 1
= 28408 5
imp 28409 89
all 28410
imp 28411 89
imp 28412 28379
imp 28407 28413
+ 725 1
= 28415 17
imp 28416 89
all 28417
imp 28418 89
= 28415 5
imp 28420 89
all 28421
imp 28422 89
imp 113 28423
imp 28419 28424
all 28425
spec 130 737 2510
spec 28426 728 28427
spec 28414 117 28428
= 22455 474
imp 28430 89
all 28431
imp 28432 89
= 28375 750
imp 28434 89
all 28435
imp 28436 89
imp 113 28437
imp 28433 28438
= 23705 483
imp 28440 89
all 28441
imp 28442 89
+ 734 1
= 28444 742
imp 28445 89
all 28446
imp 28447 89
imp 113 28448
imp 28443 28449
all 28450
= 23717 117
imp 28452 89
all 28453
imp 28454 89
+ 676 1
= 28456 153
imp 28457 89
all 28458
imp 28459 89
imp 113 28460
imp 28455 28461
all 28462
all 28463
spec 162 132 2510
spec 28464 132 28465
spec 28451 1 28466
spec 28439 5 28467
spec 97 132 2510
mp 27611 28468 28469
mp 209 28470 27509
mp 28403 28429 28471
= 728 117
= 754 1
imp 28474 28412
spec 115 728 2510
spec 28475 117 28476
mp 28473 28477 2510
mp 28399 28472 28478
mp 28366 28394 28479
mp 28246 28361 28480
mp 28242 2510 28481
intro 28482
= 743 132
imp 28484 89
all 28485
imp 28486 89
spec 28485 1 2510
= 27389 1039
= 22220 17828
= 750 132
imp 28490 28491
+ 1 734
= 28493 13
= 734 5
imp 28494 28495
all 28496
spec 46 729 2510
spec 28497 117 28498
spec 28492 132 28499
= 1358 1
+ 754 729
+ 733 750
= 28503 1
* 503 25
* 474 140
= 28506 1
= 28506 743
refl 28505
law 28509
subst 28508 25 5 2510 28510
subst 28507 736 1039 2510 28511
= 1 28506
* 474 118
+ 733 743
= 28514 28515
* 483 8
+ 742 751
= 28517 28518
all 28519
spec 74 503 2510
spec 28520 17 28521
spec 28516 1 28522
subst 28513 28505 28502 28523 28510
subst 28504 28505 1039 28512 28524
= 1358 22220
= 1 733
refl 754
law 28528
subst 28527 754 132 2510 28529
refl 27389
law 28531
subst 28526 132 754 28530 28532
subst 28501 28502 1039 28525 28533
mp 28489 28500 28534
mp 28239 28488 28535
intro 28536
mp 28487 2510 28537
intro 28538
gen 28539
mp 112 2510 28540
intro 28541
dne 28542
mp 28242 2510 28543
intro 28544
mp 205 28483 28545
intro 28546
dne 28547
mp 28242 2510 28548
intro 28549
gen 28550
mp 28238 2510 28551
intro 28552
dne 28553
mp 28205 2510 28554
intro 28555
gen 28556
mp 870 2510 28557
intro 28558
dne 28559
intro 28560
intro 28561
gen 28562
gen 28563
gen 28564
mp 884 28235 28565
intro 28566
spec 219 1 2510
spec 218 0 28568
mp 864 28569 2510
spec 102 1 2510
mp 102 28570 28571
intro 28572
gen 28573
mp 866 28567 28574
intro 28575
+ 153 1
= 28577 17
imp 28578 89
all 28579
imp 28580 89
= 118 153
imp 28582 89
all 28583
imp 28584 89
= 133 151
imp 28586 89
all 28587
imp 28588 89
= 152 5
imp 28590 89
all 28591
imp 28592 89
imp 28593 27346
imp 28589 28594
imp 113 27601
imp 28281 28596
all 28597
spec 130 17 2510
spec 28598 70 28599
spec 28595 5 28600
= 133 728
imp 28602 89
all 28603
imp 28604 89
imp 845 28605
spec 851 17 2510
spec 28606 1 28607
imp 2708 845
imp 102 28609
spec 215 0 2510
spec 28610 1 28611
mp 102 28612 28571
refl 0
law 28614
subst 196 0 1 2510 28615
mp 196 2510 28616
intro 28617
mp 2708 28613 28618
mp 845 28608 28619
mp 28585 28601 28620
imp 27906 28593
spec 115 70 2510
spec 28622 5 28623
mp 853 28624 2510
mp 28581 28621 28625
intro 28626
= 5 0
= 153 867
subst 28629 1 0 2510 27914
subst 27906 25608 0 27919 28630
subst 27311 70 0 28631 27915
mp 28628 2510 28632
intro 28633
mp 197 28627 28634
mp 122 2510 28635
intro 28636
gen 28637
mp 855 2510 28638
intro 28639
dne 28640
intro 28641
intro 28642
gen 28643
gen 28644
mp 860 28576 28645
intro 28646
* 17 51
+ 28648 1
= 28649 69
imp 28650 89
all 28651
imp 28652 89
= 25 28648
imp 28654 89
all 28655
imp 28656 89
* 117 51
= 118 28658
imp 28659 89
all 28660
imp 28661 89
+ 28658 1
= 28663 5
imp 28664 89
all 28665
imp 28666 89
imp 28667 126
imp 28662 28668
* 5 51
spec 27542 28670 27543
spec 28669 59 28671
= 5 28670
spec 27511 28670 27512
= 1 28648
spec 53 5 2510
refl 28670
law 28677
subst 28675 28670 5 28676 28678
mp 28673 28674 28679
mp 28657 28672 28680
= 25 17
imp 28682 89
all 28683
imp 28684 89
= 28663 153
imp 28686 89
all 28687
imp 28688 89
imp 845 28689
imp 27593 28690
= 152 728
imp 28692 89
all 28693
imp 28694 89
imp 113 28695
imp 27597 28696
all 28697
= 688 117
imp 28699 89
all 28700
imp 28701 89
= 28395 153
imp 28703 89
all 28704
imp 28705 89
imp 113 28706
imp 28702 28707
all 28708
all 28709
spec 162 5 2510
spec 28710 5 28711
spec 28698 51 28712
spec 28691 1 28713
spec 97 5 2510
mp 28685 28714 28715
mp 845 28716 2510
mp 28653 28681 28717
intro 28718
gen 28719
gen 28720
mp 852 28647 28721
intro 28722
mp 836 2510 2510
intro 28724
intro 28725
mp 838 2510 28726
intro 28727
dne 28728
mp 833 2510 2510
intro 28730
intro 28731
mp 835 28729 28732
intro 28733
dne 28734
mp 830 2510 2510
intro 28736
intro 28737
mp 832 28735 28738
intro 28739
dne 28740
intro 28741
mp 840 28723 28742
intro 28743
mp 601 2510 2510
intro 28745
intro 28746
mp 603 2510 28747
intro 28748
dne 28749
mp 598 2510 2510
intro 28751
intro 28752
mp 600 28750 28753
intro 28754
dne 28755
intro 28756
mp 605 28744 28757
intro 28758
spec 27365 1 27366
spec 27427 5 28760
imp 27311 89
imp 28762 27350
imp 126 28763
spec 215 5 2510
spec 28764 1 28765
mp 113 28766 2510
mp 192 28767 2510
mp 191 28761 28768
mp 209 28769 2510
mp 27451 27452 28770
intro 28771
dne 28772
intro 28773
intro 28774
gen 28775
gen 28776
mp 220 28759 28777
intro 28778
spec 203 1 2510
mp 197 28780 2510
= 27354 117
imp 28782 89
all 28783
imp 28784 89
spec 28783 1 2510
+ 27353 5
= 28787 1
= 1 138
refl 140
law 28790
subst 28789 140 17 2510 28791
subst 28248 17 140 28792 28250
= 28787 133
= 1 17
refl 5
law 28796
subst 28795 5 198 2510 28797
+ 51 17475
+ 117 198
+ 132 6
= 1 28801
= 28801 1
+ 117 841
+ 132 6954
= 28805 1
+ 51 118
+ 51 689
= 28808 841
refl 28807
law 28810
subst 28809 118 17475 18556 28811
+ 132 841
+ 51 133
= 28813 28814
spec 17688 51 17689
spec 28815 1 28816
subst 28806 28807 28799 28812 28817
= 28801 133
= 6 1
spec 15 1 2510
spec 14 51 28821
= 1 810
= 810 1
s 719
s 718
= 28826 198
add0 1
law 28828
refl 28825
law 28830
subst 28827 719 1 28829 28831
addS 1 0
law 28833
subst 28824 28825 198 28832 28834
refl 804
law 28836
subst 28823 804 198 28835 28837
subst 28820 804 841 28822 28838
refl 28800
law 28840
subst 28819 198 841 28839 28841
subst 28803 28804 28799 28818 28842
subst 28802 28800 28799 28843 28841
+ 51 117
+ 28845 1
+ 51 132
+ 28847 5
= 28848 1
+ 28847 1
= 28850 28814
spec 6958 117 6959
spec 28851 1 28852
subst 28849 28807 28799 28812 28853
= 28787 13
= 27353 1
spec 17829 51 17830
= 1 550
= 550 1
s 559
s 711
= 28861 198
add0 117
law 28863
refl 28860
law 28865
subst 28862 559 117 28864 28866
addS 117 0
law 28868
subst 28859 28860 27316 28867 28869
refl 799
law 28871
subst 28858 799 27316 28870 28872
subst 28856 799 28845 28857 28873
refl 27317
law 28875
subst 28855 27316 28845 28874 28876
subst 28788 28846 28799 28854 28877
subst 28788 28799 28800 28844 28878
subst 28794 198 5 28798 28879
subst 28788 140 17 28793 28880
mp 27422 28786 28881
intro 28882
mp 28785 2510 28883
intro 28884
gen 28885
mp 201 28781 28886
intro 28887
dne 28888
mp 27425 2510 28889
intro 28890
= 117 118
subst 28892 0 1 27726 26692
subst 27718 25 5 2510 28893
mp 37 2510 28894
intro 28895
dne 28896
mp 27425 2510 28897
intro 28898
mp 197 28891 28899
intro 28900
dne 28901
mp 27425 2510 28902
intro 28903
gen 28904
mp 112 2510 28905
intro 28906
dne 28907
intro 28908
intro 28909
gen 28910
gen 28911
mp 216 28779 28912
intro 28913
imp 191 89
= 8 173
imp 28916 89
all 28917
imp 28918 89
imp 28915 28919
all 28920
imp 211 28921
all 28922
imp 102 89
imp 28924 864
all 28925
ind 211
mp 102 2510 28571
intro 28928
dne 28929
intro 28930
gen 28931
mp 28926 28927 28932
= 25 27316
imp 28934 89
all 28935
imp 28936 89
= 8 27353
imp 28938 89
all 28939
imp 28940 89
spec 180 1 2510
spec 179 17 28942
imp 27346 89
= 8 132
imp 28945 89
all 28946
imp 28947 89
imp 28944 28948
spec 28949 1 2510
= 27354 6
imp 28951 89
all 28952
imp 28953 89
imp 27346 28954
spec 180 17 2510
spec 28955 1 28956
mp 126 28957 2510
subst 27362 198 5 28798 28958
mp 27425 2510 28959
intro 28960
mp 27485 28950 28961
mp 27310 28943 28962
subst 28941 198 5 28798 28963
mp 28937 2510 28964
intro 28965
gen 28966
mp 201 28781 28967
intro 28968
dne 28969
mp 28919 2510 28970
intro 28971
= 8 27316
imp 28973 89
all 28974
imp 28975 89
spec 102 6 2510
subst 28976 0 1 27726 28977
mp 28919 2510 28978
intro 28979
mp 197 28972 28980
intro 28981
dne 28982
intro 28983
gen 28984
intro 28985
gen 28986
mp 28923 28933 28987
mp 212 28914 28988
intro 28989
= 198 0
imp 28991 89
= 6 198
imp 28993 89
all 28994
imp 28995 89
imp 28992 28996
imp 203 28997
all 28998
= 0 0
imp 29000 89
= 0 198
imp 29002 89
all 29003
imp 29004 89
imp 29001 29005
ind 203
mp 29000 2510 28615
intro 29008
dne 29009
intro 29010
mp 29006 29007 29011
= 198 198
spec 28994 1 2510
refl 198
law 29015
mp 29013 29014 29016
intro 29017
intro 29018
intro 29019
gen 29020
mp 28999 29012 29021
mp 204 28990 29022
intro 29023
mp 191 28761 2510
spec 115 1 2510
spec 114 5 29026
subst 28795 5 1 2510 28797
mp 27502 29027 29028
mp 209 29025 29029
mp 27451 27452 29030
intro 29031
intro 29032
gen 29033
gen 29034
mp 195 29024 29035
intro 29036
nz 1
law 29038
+ 5 198
= 29040 718
+ 1 6
= 29042 719
= 6 0
imp 29043 29044
+ 1 173
= 29046 13
= 173 5
imp 29047 29048
all 29049
spec 46 198 2510
spec 29050 0 29051
spec 29045 5 29052
+ 17 6
= 29054 1
+ 173 5
= 29056 1
subst 29057 5 718 27829 2510
+ 51 13
= 1 29056
+ 51 17
+ 29061 5
= 29062 1
+ 51 18
= 29064 841
refl 6956
law 29066
subst 29065 8 13 17256 29067
+ 29061 1
+ 51 25
= 29069 29070
spec 6958 5 6959
spec 29071 1 29072
subst 29063 6956 29059 29068 29073
= 29056 13
= 173 1
spec 17254 51 17255
= 1 332
= 332 1
s 322
= 29080 198
refl 28826
law 29082
subst 29081 718 5 27826 29083
addS 5 0
law 29085
subst 29079 28826 6 29084 29086
refl 810
law 29088
subst 29078 810 6 29087 29089
subst 29076 810 6954 29077 29090
refl 7
law 29092
subst 29075 6 6954 29091 29093
subst 29057 6955 29059 29074 29094
subst 29060 7 29059 29095 29093
+ 5 841
+ 17 6954
= 29098 1
+ 17 841
= 29100 29070
spec 17189 51 17190
spec 29101 1 29102
subst 29099 6956 29059 29068 29103
= 29054 25
refl 29040
law 29106
subst 29105 198 841 28839 29107
subst 29055 29097 29059 29104 29108
subst 29055 29059 7 29096 29109
subst 29055 7 718 29058 29110
mp 29041 29053 29111
mp 28991 29039 29112
mp 89 2510 29113
intro 29114
gen 29115
mp 184 2510 29116
intro 29117
dne 29118
intro 29119
gen 29120
mp 187 29037 29121
intro 29122
= 27317 173
imp 29124 89
all 29125
imp 29126 89
spec 29125 1 2510
+ 27316 5
= 29129 198
subst 28795 5 25 27704 28797
= 29129 1
+ 51 42
s 25
s 140
= 1 29135
= 29135 1
+ 42 51
+ 991 51
= 29139 1
+ 1 29061
= 29097 6956
spec 34 1 2510
spec 33 51 29143
spec 29142 17 29144
+ 1 332
+ 5 799
= 29147 8
spec 17964 51 17965
refl 29146
law 29150
subst 29148 332 29061 29149 29151
= 27453 17187
spec 22 17 16985
spec 29153 51 29154
subst 29140 29146 29141 29152 29155
subst 29140 29141 29133 29145 29156
s 42
= 1 29139
+ 42 0
s 29160
+ 991 0
s 29162
= 29163 198
add0 42
law 29165
refl 29161
law 29167
subst 29164 29160 42 29166 29168
addS 42 0
law 29170
subst 29140 29161 29158 29169 29171
refl 29138
law 29173
subst 29159 29138 29158 29172 29174
= 29135 198
refl 29134
law 29177
subst 29176 25 42 26988 29178
subst 29137 29158 29138 29175 29179
subst 29137 29138 29133 29157 29180
subst 29136 29134 29133 29181 29178
+ 28845 5
= 29183 1
+ 51 140
= 29185 841
refl 29070
law 29187
subst 29186 25 42 26988 29188
= 28846 28807
spec 6958 17 6959
spec 29190 1 29191
subst 29184 29070 29133 29189 29192
= 29129 13
= 27316 1
= 1 799
= 799 1
= 28860 198
refl 29080
law 29199
subst 29198 322 17 26676 29200
addS 17 0
law 29202
subst 29197 29080 173 29201 29203
refl 332
law 29205
subst 29196 332 173 29204 29206
subst 29195 332 29061 29149 29207
refl 174
law 29209
subst 29194 173 29061 29208 29210
subst 29132 29069 29133 29193 29211
subst 29132 29133 29134 29182 29212
subst 29130 25 5 29131 29213
mp 175 29128 29214
intro 29215
mp 29127 2510 29216
intro 29217
gen 29218
mp 112 2510 29219
intro 29220
dne 29221
intro 29222
gen 29223
gen 29224
mp 181 29123 29225
intro 29226
spec 135 1 2510
= 19041 18
= 17983 118
= 689 117
imp 29230 29231
= 26208 8
= 1121 5
imp 29233 29234
all 29235
spec 40 118 2510
spec 29236 17 29237
spec 29232 5 29238
= 1 26165
= 26165 1
= 26181 1
+ 5 17475
spec 32 117 17191
= 26166 25
refl 17187
law 29246
subst 29245 118 17475 18556 29247
= 27462 17706
spec 17274 117 17275
spec 29249 1 29250
subst 29242 17187 29243 29248 29251
subst 29242 29243 19044 29244 29252
= 26165 13
refl 164
law 29255
subst 29254 140 991 19054 29256
subst 29241 27453 19044 29253 29257
subst 29240 164 19044 29258 29256
subst 19043 19044 164 29259 19075
subst 19043 164 18 2510 29260
mp 29229 29239 29261
mp 119 29228 29262
intro 29263
mp 137 2510 29264
intro 29265
gen 29266
mp 167 2510 29267
intro 29268
dne 29269
intro 29270
gen 29271
gen 29272
gen 29273
mp 172 29227 29274
intro 29275
+ 745 1
= 29277 151
imp 29278 89
all 29279
imp 29280 89
+ 20942 1
= 29282 745
imp 29283 89
all 29284
imp 29285 89
+ 18868 737
+ 745 29287
= 29288 151
spec 29284 29287 2510
+ 21499 64
+ 20942 29291
= 29292 18054
= 1 503
= 1 1414
refl 17863
law 29296
subst 29295 17863 132 2510 29297
refl 132
law 29299
subst 29294 132 17863 29298 29300
* 1414 5
+ 21499 29302
+ 20942 29303
* 1414 1
= 29304 29305
= 1 689
subst 29307 118 17 2510 25588
subst 28248 17 118 29308 28250
= 29304 1
+ 18868 21498
+ 21663 29311
+ 64 29312
* 17863 118
* 1414 689
= 1 29315
= 29315 1
* 23688 17475
* 18986 17485
= 29319 1
+ 64 18868
+ 21663 21498
+ 29321 29322
+ 18862 21499
+ 22053 21354
+ 29324 29325
= 29326 1
+ 18868 29322
+ 64 29328
+ 21499 29325
+ 18862 29330
+ 18862 1
= 29331 29332
spec 22375 21498 22381
refl 29329
law 29335
subst 29333 29328 29312 29334 29336
+ 29324 1
+ 18862 22326
= 29338 29339
+ 18912 5
+ 29341 1
+ 18912 8
= 29342 29343
all 29344
spec 23 64 2510
spec 29345 18868 29346
spec 29340 29322 29347
subst 29327 29329 29313 29337 29348
* 5 17475
* 503 17475
+ 29350 29351
* 17 17485
* 474 17485
+ 29353 29354
= 29355 1
+ 29321 29351
+ 29324 29354
= 29358 29338
= 29354 1
+ 729 745
+ 750 20942
= 29362 1
+ 21663 745
+ 22053 20942
= 29365 22090
refl 29364
law 29367
subst 29366 745 21498 21735 29368
+ 1 20942
= 29362 29370
refl 29361
law 29372
subst 29371 729 21663 22216 29373
subst 29363 29364 29322 29369 29374
* 474 8
+ 750 743
= 29376 29377
spec 28520 1 28521
spec 29378 117 29379
subst 29360 29361 29322 29375 29380
refl 29357
law 29382
subst 29359 29351 29322 29381 29383
+ 1 29354
= 29355 29385
= 29353 1
+ 59 18868
+ 69 21499
= 29389 22327
= 70 17062
spec 66 5 2510
spec 29391 1 29392
refl 29388
law 29394
subst 29390 59 64 29393 29395
* 117 8
+ 153 867
= 29397 29398
all 29399
spec 74 5 2510
spec 29400 1 29401
spec 72 117 29402
subst 29387 29388 29321 29396 29403
refl 29352
law 29405
subst 29386 29350 29321 29404 29406
subst 29356 29357 29323 29384 29407
* 18986 1
+ 70 743
= 29409 29410
* 140 1
+ 867 59
= 29412 29413
all 29414
spec 80 5 2510
spec 29415 503 29416
spec 29411 17475 29417
subst 29320 29352 29323 29408 29418
subst 29320 29323 29313 29349 29419
* 23688 118
* 18986 689
= 29422 29409
refl 29421
law 29424
subst 29423 118 17475 18556 29425
* 1 689
= 29315 29427
refl 29314
law 29429
subst 29428 17863 23688 23738 29430
subst 29317 29421 29318 29426 29431
subst 29317 29318 29313 29420 29432
subst 29316 29314 29313 29433 29430
+ 21663 18868
+ 64 29435
+ 21498 29436
+ 22053 21499
+ 18862 29438
+ 21354 29439
= 29440 1
+ 21498 29435
+ 64 29442
+ 21354 29438
+ 18862 29444
= 29445 29332
= 29444 1
+ 21498 18868
+ 21663 29448
+ 21354 21499
+ 22053 29450
= 29451 22090
spec 21637 18868 21638
refl 29449
law 29454
subst 29452 29448 29311 29453 29455
+ 21354 22090
+ 22053 21635
= 29457 29458
spec 21703 21663 21704
spec 29459 18868 29460
subst 29447 29449 29312 29456 29461
refl 29443
law 29463
subst 29446 29442 29312 29462 29464
+ 21354 29332
+ 18862 21635
= 29466 29467
spec 21703 64 21704
spec 29468 29435 29469
subst 29441 29443 29313 29465 29470
+ 18868 22491
+ 21498 29472
+ 21354 29303
= 29474 21635
= 29303 1
+ 64 21663
+ 18868 29477
+ 18862 22053
+ 21499 29479
= 29480 1
+ 18868 21663
+ 64 29482
+ 21499 22053
+ 18862 29484
= 29485 29332
spec 22328 21663 22329
refl 29483
law 29488
subst 29486 29482 29435 29487 29489
+ 21499 29332
= 29491 29339
spec 22379 64 22380
spec 29492 21663 29493
subst 29481 29483 29436 29490 29494
= 29303 22326
= 29302 1
* 23688 1
* 18986 5
= 29499 1
+ 59 729
+ 69 750
= 29502 1
+ 64 729
+ 18862 750
= 29505 29332
refl 29504
law 29507
subst 29506 729 21663 22216 29508
= 29502 22220
refl 29501
law 29511
subst 29510 59 64 29393 29512
subst 29503 29504 29477 29509 29513
spec 29411 1 29417
subst 29500 29501 29477 29514 29515
= 29302 64
refl 22491
law 29518
subst 29517 17863 23688 23738 29519
subst 29497 29498 29477 29516 29520
refl 29472
law 29522
subst 29496 22491 29477 29521 29523
subst 29476 29478 29436 29495 29524
refl 29473
law 29526
subst 29475 29472 29436 29525 29527
+ 1 29303
= 29304 29529
+ 745 29472
refl 29531
law 29532
subst 29530 745 21498 21735 29533
subst 29310 29473 29437 29528 29534
subst 29310 29437 29313 29471 29535
subst 29310 29313 29314 29434 29536
subst 29306 118 17 29309 29537
subst 29293 17863 132 29301 29538
mp 29289 29290 29539
intro 29540
mp 29286 2510 29541
intro 29542
gen 29543
mp 121 2510 29544
intro 29545
dne 29546
mp 29281 2510 29547
intro 29548
gen 29549
mp 136 2510 29550
intro 29551
dne 29552
intro 29553
intro 29554
gen 29555
gen 29556
gen 29557
gen 29558
mp 163 29276 29559
intro 29560
+ 1376 1
= 29562 138
imp 29563 89
all 29564
imp 29565 89
+ 1728 1
= 29567 1376
imp 29568 89
all 29569
imp 29570 89
+ 1376 8
= 29572 138
spec 29569 8 2510
+ 1728 18
= 29575 17475
= 29575 27623
= 29575 1
+ 5 26182
+ 1 29579
+ 17863 118
+ 1414 689
= 1 29582
= 29582 1
+ 23688 17475
+ 18986 17485
= 29586 1
+ 1 26182
+ 5 29588
spec 32 26182 17191
+ 503 17475
+ 5 29591
+ 474 17485
+ 17 29593
= 29594 25
= 29593 1
+ 1 1376
+ 5 1728
= 29598 8
spec 22457 117 22458
refl 29597
law 29601
subst 29599 1376 26182 29600 29602
spec 23770 1 23771
spec 23921 117 29604
subst 29596 29597 29588 29603 29605
refl 29592
law 29607
subst 29595 29591 29588 29606 29608
+ 18986 1
= 29610 23778
spec 17274 503 17275
spec 29611 17475 29612
subst 29587 29592 29589 29609 29613
subst 29587 29589 29580 29590 29614
+ 23688 118
+ 18986 689
= 29617 29610
refl 29616
law 29619
subst 29618 118 17475 18556 29620
= 29582 23967
refl 29581
law 29623
subst 29622 17863 23688 23738 29624
subst 29584 29616 29585 29621 29625
subst 29584 29585 29580 29615 29626
subst 29583 29581 29580 29627 29624
+ 26182 13
+ 27949 17212
= 29630 1
+ 1 23688
+ 117 29632
+ 132 23754
= 29634 1
+ 117 23688
+ 1 29636
+ 132 18986
+ 5 29638
= 29639 8
spec 17707 503 17708
refl 29637
law 29642
subst 29640 29636 29579 29641 29643
spec 17924 23688 18131
subst 29635 29637 29580 29644 29645
+ 503 13
+ 117 29647
+ 132 23783
= 29649 133
= 23783 1
= 23789 8
refl 23894
law 29653
subst 29652 17863 23688 23738 29654
spec 23921 5 29604
subst 29651 23894 29632 29655 29656
refl 29648
law 29658
subst 29650 29647 29632 29657 29659
+ 27949 1
+ 132 22455
= 29661 29662
spec 17866 503 17867
spec 29663 13 29664
subst 29631 29648 29633 29660 29665
subst 29631 29633 29580 29646 29666
+ 26182 8
+ 27949 18
= 29669 29661
refl 29668
law 29671
subst 29670 8 13 17256 29672
+ 1 18
= 29575 29674
refl 29572
law 29676
subst 29675 1376 26182 29600 29677
subst 29578 29668 29629 29673 29678
subst 29578 29629 29580 29667 29679
subst 29578 29580 29581 29628 29680
subst 29577 118 17 29309 29681
subst 29576 17863 132 29301 29682
mp 29573 29574 29683
intro 29684
mp 29571 2510 29685
intro 29686
gen 29687
mp 121 2510 29688
intro 29689
dne 29690
mp 29566 2510 29691
intro 29692
gen 29693
mp 136 2510 29694
intro 29695
dne 29696
intro 29697
intro 29698
gen 29699
gen 29700
gen 29701
gen 29702
mp 150 29561 29703
intro 29704
= 17922 17
spec 28700 8 2510
+ 503 18
= 29708 1
= 29708 13
= 1 132
= 1 1121
refl 689
law 29713
subst 29712 689 117 2510 29714
refl 117
law 29716
subst 29711 117 689 29715 29717
+ 1 17485
+ 1121 5
= 1 29720
= 29720 1
+ 1250 5
= 29723 1
+ 5 17828
spec 32 132 17191
+ 17 17863
= 29727 25
refl 17923
law 29729
subst 29728 133 17828 23890 29730
= 26225 26209
spec 17274 132 17275
spec 29732 1 29733
subst 29724 17923 29725 29731 29734
subst 29724 29725 29719 29726 29735
= 29720 13
refl 17983
law 29738
subst 29737 689 17485 26175 29739
subst 29722 18141 29719 29736 29740
subst 29721 17983 29719 29741 29739
+ 132 13
+ 503 17212
= 29744 1
+ 5 1121
= 29746 8
refl 23967
law 29748
subst 29747 689 17485 26175 29749
spec 17687 5 23929
subst 29745 23967 29719 29750 29751
= 29708 688
refl 17922
law 29754
subst 29753 8 13 17256 29755
subst 29709 29743 29719 29752 29756
subst 29709 29719 17983 29742 29757
subst 29710 689 117 29718 29758
subst 29709 118 17 29309 29759
mp 29706 29707 29760
intro 29761
mp 28702 2510 29762
intro 29763
gen 29764
mp 121 2510 29765
intro 29766
dne 29767
mp 27539 2510 29768
intro 29769
gen 29770
mp 121 2510 29771
intro 29772
dne 29773
intro 29774
intro 29775
gen 29776
gen 29777
gen 29778
mp 131 29705 29779
intro 29780
= 718 1
spec 111 0 2510
= 322 1
subst 29784 5 1 2510 27826
mp 29782 29783 29785
intro 29786
intro 29787
gen 29788
gen 29789
mp 116 29781 29790
intro 29791
= 804 198
spec 105 51 2510
= 1 6
subst 29795 198 841 28839 29016
subst 28824 841 198 29796 28822
mp 29793 29794 29797
intro 29798
gen 29799
mp 108 29792 29800
intro 29801
spec 100 1 2510
spec 3 1 2510
mp 3 29803 29804
intro 29805
gen 29806
mp 103 29802 29807
intro 29808
= 719 1
spec 95 0 2510
mp 29810 29811 28829
intro 29812
gen 29813
mp 98 29809 29814
intro 29815
= 6947 0
spec 90 0 2510
mul0 1
law 29819
mp 29817 29818 29820
intro 29821
gen 29822
mp 93 29816 29823
intro 29824
* 69 198
* 5 198
* 17 29827
= 29826 29828
imp 84 29829
all 29830
* 59 0
* 5 6947
= 29832 29833
ind 84
* 69 0
= 29836 1
= 25608 70
= 1 25616
refl 6947
law 29840
subst 29839 6947 0 29820 29841
refl 25616
law 29843
subst 29838 0 6947 29842 29844
= 1 25608
mul0 5
law 29847
subst 29846 25616 0 29848 29844
subst 2707 25616 29833 29845 29849
mul0 59
law 29851
subst 29837 0 29833 29850 29852
mp 29834 29835 29853
* 2052 6
= 29855 1
+ 82 69
* 2052 5
+ 29858 2052
= 29859 1
+ 83 69
* 117 69
+ 29862 2052
= 29863 1
+ 59 5
* 17 29865
+ 69 17
* 117 29867
= 29868 867
* 17 6
= 1 29870
mulS 5 1
law 29872
refl 29827
law 29874
subst 29871 29827 29865 29873 29875
refl 29866
law 29877
subst 29869 29865 29827 29876 29878
= 1 29868
+ 69 1
* 117 29881
+ 29862 867
= 29882 29883
* 132 8
+ 728 737
= 29885 29886
all 29887
spec 74 17 2510
spec 29888 59 29889
spec 29884 5 29890
subst 29880 29866 29861 29891 29878
subst 29864 29866 29828 29879 29892
= 29859 18878
refl 29857
law 29895
subst 29894 82 83 2510 29896
subst 29860 29861 29828 29893 29897
mulS 69 1
law 29899
subst 29856 29857 29828 29898 29900
intro 29901
gen 29902
mp 29831 29854 29903
gen 29904
gen 29905
mp 87 29825 29906
intro 29907
* 957 5
= 29909 1
* 1 18
* 5 957
= 29912 1
+ 17062 64
+ 18868 18862
= 29915 1
+ 70 64
+ 153 18862
= 29918 28577
spec 66 1 2510
spec 65 5 29920
refl 29917
law 29922
subst 29919 64 59 29921 29923
+ 1 18862
= 29915 29925
spec 65 17 29920
refl 29914
law 29928
subst 29926 17062 70 29927 29929
subst 29916 29917 77 29924 29930
* 5 118
+ 18868 59
= 29932 29933
spec 74 1 2510
spec 73 17 29935
spec 29934 5 29936
subst 29913 29914 77 29931 29937
* 957 1
* 1 957
= 29939 29940
spec 66 18 2510
spec 29941 1 29942
subst 29910 29911 77 29938 29943
gen 29944
gen 29945
gen 29946
mp 81 29908 29947
intro 29948
* 17 29040
* 17 198
+ 69 29951
= 29950 29952
imp 72 29953
all 29954
* 5 719
+ 59 25616
= 29956 29957
ind 72
* 17 718
= 29960 1
= 69 1
+ 59 0
+ 69 0
= 29964 29881
refl 29963
law 29966
subst 29965 0 25616 29849 29967
= 1 29964
add0 59
law 29970
subst 29969 29963 59 29971 29967
subst 29962 29963 29957 29968 29972
= 29960 70
refl 29956
law 29975
subst 29974 719 1 28829 29976
subst 29961 59 29957 29973 29977
mp 29958 29959 29978
* 117 29054
= 29980 1
* 17 9
s 18
* 117 29983
= 29984 1
+ 68 17
* 117 18
+ 29987 117
= 29988 1
+ 71 17
+ 2052 153
+ 29991 117
= 29992 1
+ 70 17
+ 69 29994
+ 153 117
+ 2052 29996
+ 2052 1
= 29997 29998
* 117 6
= 1 30000
mulS 17 1
law 30002
refl 29951
law 30004
subst 30001 29951 29994 30003 30005
refl 29995
law 30007
subst 29999 29994 29951 30006 30008
+ 29991 1
+ 2052 28577
= 30010 30011
+ 753 5
+ 30013 1
+ 753 8
= 30014 30015
all 30016
spec 23 69 2510
spec 30017 70 30018
spec 30012 17 30019
subst 29993 29995 29952 30009 30020
= 29988 17475
refl 29986
law 30023
subst 30022 68 71 2510 30024
subst 29989 29990 29952 30021 30025
mulS 17 8
law 30027
subst 29985 29986 29952 30026 30028
= 29980 867
addS 5 1
law 30031
refl 29950
law 30033
subst 30030 29040 9 30032 30034
subst 29981 29982 29952 30029 30035
intro 30036
gen 30037
mp 29955 29979 30038
gen 30039
gen 30040
mp 75 29949 30041
intro 30042
* 198 5
= 29827 30044
imp 65 30045
all 30046
= 6947 48
ind 65
= 25616 1
= 1 424
refl 48
law 30052
subst 30051 48 0 17014 30053
subst 30050 0 48 30054 29820
mp 30048 30049 30055
= 29870 1
= 29867 1
+ 64 5
* 6 17
= 1 30060
spec 62 1 2510
spec 61 5 30062
refl 30044
law 30064
subst 30061 30044 30059 30063 30065
= 29867 42
refl 29865
law 30068
subst 30067 59 64 2510 30069
subst 30058 30059 30044 30066 30070
subst 30057 29865 30044 30071 29873
intro 30072
gen 30073
mp 30047 30056 30074
gen 30075
mp 67 30043 30076
intro 30077
* 6 198
+ 29827 198
= 30079 30080
imp 61 30081
all 30082
* 198 0
+ 6947 0
= 30084 30085
ind 61
* 6 0
= 30088 1
+ 25616 0
= 1 30090
add0 6947
law 30092
refl 30085
law 30094
subst 30091 30085 6947 30093 30095
subst 2707 6947 30085 30096 29842
mul0 198
law 30098
subst 30089 0 30085 30097 30099
mp 30086 30087 30100
* 173 6
= 30102 1
+ 58 6
* 173 5
+ 30105 173
= 30106 1
+ 60 6
+ 69 5
+ 30109 173
= 30110 1
+ 60 5
s 30112
+ 30109 17
s 30114
= 30115 1
+ 29865 1
s 30117
+ 29867 5
s 30119
= 30120 1
+ 29865 198
+ 29867 6
= 30123 29042
refl 30122
law 30125
subst 30124 29865 29827 29876 30126
= 1 30123
addS 29865 1
law 30129
subst 30128 30122 30118 30130 30126
subst 30121 30122 30080 30127 30131
= 30115 198
+ 30109 1
+ 29881 5
= 30134 30135
+ 2052 5
+ 30137 1
+ 29998 5
= 30138 30139
all 30140
spec 29 59 2510
spec 30141 1 30142
spec 30136 5 30143
refl 30113
law 30145
subst 30133 30112 30117 30144 30146
subst 30116 30118 30080 30132 30147
addS 60 5
law 30149
subst 30111 30113 30080 30148 30150
= 30106 29046
refl 30104
law 30153
subst 30152 58 60 2510 30154
subst 30107 30108 30080 30151 30155
mulS 6 1
law 30157
subst 30103 30104 30080 30156 30158
intro 30159
gen 30160
mp 30083 30101 30161
gen 30162
mp 63 30078 30163
intro 30164
* 51 198
= 30166 198
imp 56 30167
all 30168
= 2926 0
ind 56
mp 30170 30171 7104
* 51 6
= 30173 1
+ 55 51
+ 432 51
= 30176 1
+ 55 0
s 30178
+ 432 0
s 30180
= 30181 1
s 55
s 432
= 30184 198
refl 30183
law 30186
subst 30185 55 1 2510 30187
= 30181 198
add0 55
law 30190
refl 30179
law 30192
subst 30189 30178 55 30191 30193
subst 30182 30183 198 30188 30194
addS 55 0
law 30196
subst 30177 30179 198 30195 30197
mulS 51 1
law 30199
subst 30174 30175 198 30198 30200
intro 30201
gen 30202
mp 30169 30172 30203
mp 57 30165 30204
intro 30205
= 28670 1
+ 6947 1
+ 25616 5
= 30209 1
= 30209 13
refl 30208
law 30212
subst 30211 6947 0 29820 30213
subst 30210 2 1 29804 30214
mulS 1 0
law 30216
subst 30207 30208 1 30215 30217
gen 30218
mp 54 30206 30219
intro 30220
* 0 198
= 30222 0
imp 49 30223
all 30224
= 2925 0
ind 49
mp 30226 30227 7111
* 0 6
= 30229 1
+ 48 0
+ 424 0
= 30232 1
add0 48
law 30234
subst 30233 48 0 2510 30235
mulS 0 1
law 30237
subst 30230 30231 0 30236 30238
intro 30239
gen 30240
mp 30225 30228 30241
mp 50 30221 30242
intro 30243
= 118 25
= 117 17
imp 30245 30246
= 133 8
= 132 5
imp 30248 30249
all 30250
spec 40 17 2510
spec 30251 5 30252
spec 30247 1 30253
= 991 1
spec 14 5 28821
subst 30255 13 8 30256 2510
subst 27711 42 8 30257 26988
mp 36 30254 30258
intro 30259
gen 30260
gen 30261
gen 30262
mp 47 30244 30263
intro 30264
+ 17 198
= 30266 29040
imp 30267 37
imp 38 30268
all 30269
imp 720 109
ind 38
subst 29784 719 1 28829 2510
subst 27311 718 1 30273 27829
intro 30274
mp 30271 30272 30275
= 29134 9
inj 25 8
law 30278
+ 117 6
= 30280 1
subst 30281 29040 9 30032 2510
= 1 30280
addS 17 1
law 30284
refl 30266
law 30286
subst 30283 30266 29134 30285 30287
subst 29137 30266 9 30282 30288
mp 30277 30279 30289
mp 36 2510 30290
intro 30291
intro 30292
gen 30293
mp 30270 30276 30294
gen 30295
gen 30296
mp 41 30265 30297
intro 30298
+ 117 18
= 30300 1
+ 957 5
= 30302 1
+ 17212 1
spec 18688 1 18689
= 30302 13
refl 19
law 30307
subst 30306 18 17212 17966 30308
subst 30303 30304 31 30305 30309
= 1 30302
+ 957 1
= 30312 17919
spec 17985 5 17986
spec 30313 1 30314
subst 30311 19 20 30315 30308
subst 30301 19 31 30310 30316
gen 30317
gen 30318
gen 30319
mp 35 30299 30320
intro 30321
+ 17 13
+ 140 17
= 1 30324
spec 17985 1 17986
spec 17273 5 30326
refl 26
law 30328
subst 30325 26 30323 30327 30329
= 30300 118
refl 20
law 30332
subst 30331 8 13 17256 30333
subst 30301 30323 26 30330 30334
subst 30303 20 26 30335 30315
gen 30336
gen 30337
gen 30338
mp 30 30322 30339
intro 30340
+ 18 198
+ 17 29040
= 30342 30343
imp 21 30344
all 30345
+ 8 0
+ 5 719
= 30347 30348
ind 21
+ 18 0
= 30351 1
= 18 25
= 1 718
refl 719
law 30355
subst 30354 719 1 28829 30356
subst 30353 1 719 30357 26666
add0 8
law 30359
subst 30352 8 30348 30358 30360
mp 30349 30350 30361
+ 957 6
= 30363 1
s 19
s 30302
= 30366 1
s 20
s 30300
= 30369 1
+ 17 9
+ 117 29983
= 30372 118
= 1 29054
subst 30374 29040 9 30032 29107
refl 30371
law 30376
subst 30373 9 29040 30375 30377
= 1 30372
addS 17 8
law 30380
subst 30379 30371 30368 30381 30377
subst 30370 30371 30343 30378 30382
= 30366 198
refl 30365
law 30385
subst 30384 19 20 2510 30386
subst 30367 30368 30343 30383 30387
addS 18 1
law 30389
subst 30364 30365 30343 30388 30390
intro 30391
gen 30392
mp 30346 30362 30393
gen 30394
gen 30395
mp 24 30341 30396
intro 30397
+ 198 5
= 29040 30399
imp 14 30400
all 30401
= 719 2
ind 14
= 1 28264
refl 2
law 30406
subst 30405 2 1 29804 30407
subst 29782 1 2 30408 28829
mp 30403 30404 30409
= 29983 1
s 13
+ 6 17
= 1 30413
spec 11 1 2510
spec 10 5 30415
refl 30399
law 30417
subst 30414 30399 30412 30416 30418
= 29983 198
refl 9
law 30421
subst 30420 8 13 2510 30422
subst 30411 30412 30399 30419 30423
subst 29055 9 30399 30424 30032
intro 30425
gen 30426
mp 30402 30410 30427
gen 30428
mp 16 30398 30429
intro 30430
+ 6 198
s 29040
= 30432 30433
imp 10 30434
all 30435
+ 198 0
= 30437 28825
ind 10
+ 6 0
= 30440 1
subst 28993 1 719 30357 29016
add0 198
law 30443
subst 30441 198 28825 30442 30444
mp 30438 30439 30445
+ 173 6
= 30447 1
s 7
s 29056
= 30450 1
s 9
s 29983
= 30453 198
refl 30452
law 30455
subst 30454 9 29040 30375 30456
= 30450 198
refl 30449
law 30459
subst 30458 7 9 2510 30460
subst 30451 30452 30433 30457 30461
addS 6 1
law 30463
subst 30448 30449 30433 30462 30464
intro 30465
gen 30466
mp 30436 30446 30467
gen 30468
mp 12 30431 30469
intro 30470
+ 0 198
= 30472 198
imp 3 30473
all 30474
= 7098 0
ind 3
mp 30476 30477 7100
+ 0 6
= 30479 1
s 2
s 28264
= 30482 198
refl 30481
law 30484
subst 30483 2 1 2510 30485
addS 0 1
law 30487
subst 30480 30481 198 30486 30488
intro 30489
gen 30490
mp 30475 30478 30491
mp 4 30471 30492"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((((∀ n0 : Nat, ((((∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n1)) = (0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n2))) → False)) → False) → False)) → False) → False) → ((((∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n1)) = ((Nat.succ 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n2))) → False)) → False) → False)) → False) → False) → ((((∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n1)) = ((Nat.succ (Nat.succ 0)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n2))) → False)) → False) → False)) → False) → False) → ((((∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n1)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n2))) → False)) → False) → False)) → False) → False) → ((((∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n1)) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n2))) → False)) → False) → False)) → False) → False) → ((((∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n1)) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n2))) → False)) → False) → False)) → False) → False) → ((((∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n1)) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n2))) → False)) → False) → False)) → False) → False) → ((((∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n1)) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n2))) → False)) → False) → False)) → False) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n1)) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n2))) → False)) → False) → False)) → False)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((((∀ n2 : Nat, (((∀ n3 : Nat, (((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n2)) = ((n1 + 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n3))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((∀ n3 : Nat, (((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n2)) = ((n1 + (Nat.succ 0)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n3))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((∀ n3 : Nat, (((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n2)) = ((n1 + (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n3))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((∀ n3 : Nat, (((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n2)) = ((n1 + (Nat.succ (Nat.succ (Nat.succ 0)))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n3))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((∀ n3 : Nat, (((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n2)) = ((n1 + (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n3))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((∀ n3 : Nat, (((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n2)) = ((n1 + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n3))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((∀ n3 : Nat, (((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n2)) = ((n1 + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n3))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((∀ n3 : Nat, (((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n2)) = ((n1 + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n3))) → False)) → False) → False)) → False) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n2)) = ((n1 + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n3))) → False)) → False) → False)) → False))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, ((((((((0 * n12) + ((Nat.succ 0) * n13)) + ((0 * n14) + ((Nat.succ 0) * n15))) + n1) = (((((Nat.succ 0) * n12) + (0 * n13)) + (((Nat.succ 0) * n14) + (0 * n15))) + n0)) → (((((((0 * n14) + ((Nat.succ 0) * n15)) + (((Nat.succ 0) * n12) + (0 * n13))) + ((0 * n14) + ((Nat.succ 0) * n15))) + n3) = ((((((Nat.succ 0) * n14) + (0 * n15)) + ((0 * n12) + ((Nat.succ 0) * n13))) + (((Nat.succ 0) * n14) + (0 * n15))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False) → ((((((((n0 * n0) + (n1 * n1)) + ((n3 * n2) + (n2 * n3))) + n5) = ((((n1 * n0) + (n0 * n1)) + ((n2 * n2) + (n3 * n3))) + n4)) → (((((((n0 * n2) + (n1 * n3)) + ((n2 * n0) + (n3 * n1))) + ((n3 * n2) + (n2 * n3))) + n7) = (((((n1 * n2) + (n0 * n3)) + ((n3 * n0) + (n2 * n1))) + ((n2 * n2) + (n3 * n3))) + n6)) → False)) → False) → ((((((((n4 * n0) + (n5 * n1)) + ((n7 * n2) + (n6 * n3))) + n9) = ((((n5 * n0) + (n4 * n1)) + ((n6 * n2) + (n7 * n3))) + n8)) → (((((((n4 * n2) + (n5 * n3)) + ((n6 * n0) + (n7 * n1))) + ((n7 * n2) + (n6 * n3))) + n11) = (((((n5 * n2) + (n4 * n3)) + ((n7 * n0) + (n6 * n1))) + ((n6 * n2) + (n7 * n3))) + n10)) → False)) → False) → ((((((∀ n12 : Nat, (((∀ n13 : Nat, ((((n8 + 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n12)) = ((n9 + (Nat.succ 0)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n13))) → False)) → False) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, ((((n10 + 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n12)) = ((n11 + 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n13))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((∀ n12 : Nat, (((∀ n13 : Nat, ((((n8 + 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n12)) = ((n9 + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n13))) → False)) → False) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, ((((n10 + 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n12)) = ((n11 + 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n13))) → False)) → False) → False)) → False) → False)) → False))))))))))))))))) → False)) → False) → False)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((((((n0 + 0) = (n1 + 0)) → (((n2 + 0) = (n3 + 0)) → False)) → False) → False) → ((((((((n0 * n4) + (n1 * n5)) + ((n3 * n6) + (n2 * n7))) + (((n1 * n8) + (n0 * n9)) + ((n2 * n10) + (n3 * n11)))) = ((((n1 * n4) + (n0 * n5)) + ((n2 * n6) + (n3 * n7))) + (((n0 * n8) + (n1 * n9)) + ((n3 * n10) + (n2 * n11))))) → (((((((n0 * n6) + (n1 * n7)) + ((n2 * n4) + (n3 * n5))) + ((n3 * n6) + (n2 * n7))) + ((((n1 * n10) + (n0 * n11)) + ((n3 * n8) + (n2 * n9))) + ((n2 * n10) + (n3 * n11)))) = (((((n1 * n6) + (n0 * n7)) + ((n3 * n4) + (n2 * n5))) + ((n2 * n6) + (n3 * n7))) + ((((n0 * n10) + (n1 * n11)) + ((n2 * n8) + (n3 * n9))) + ((n3 * n10) + (n2 * n11))))) → False)) → False) → ((((n4 + n9) = (n5 + n8)) → (((n6 + n11) = (n7 + n10)) → False)) → False))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((((((n0 + 0) = (n1 + 0)) → (((n2 + 0) = (n3 + 0)) → False)) → False) → False) → ((((((n4 + 0) = (n5 + 0)) → (((n6 + 0) = (n7 + 0)) → False)) → False) → False) → ((((((((n0 * n4) + (n1 * n5)) + ((n3 * n6) + (n2 * n7))) + 0) = ((((n1 * n4) + (n0 * n5)) + ((n2 * n6) + (n3 * n7))) + 0)) → (((((((n0 * n6) + (n1 * n7)) + ((n2 * n4) + (n3 * n5))) + ((n3 * n6) + (n2 * n7))) + 0) = (((((n1 * n6) + (n0 * n7)) + ((n3 * n4) + (n2 * n5))) + ((n2 * n6) + (n3 * n7))) + 0)) → False)) → False) → False))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, ((((((((n0 * n4) + (n1 * n5)) + ((n3 * n6) + (n2 * n7))) + 0) = ((((n1 * n4) + (n0 * n5)) + ((n2 * n6) + (n3 * n7))) + (Nat.succ 0))) → (((((((n0 * n6) + (n1 * n7)) + ((n2 * n4) + (n3 * n5))) + ((n3 * n6) + (n2 * n7))) + 0) = (((((n1 * n6) + (n0 * n7)) + ((n3 * n4) + (n2 * n5))) + ((n2 * n6) + (n3 * n7))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n0 + 0) = (n1 + 0)) → (((n2 + 0) = (n3 + 0)) → False)) → False) → False)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, ((((((((n0 * n4) + (n1 * n5)) + ((n3 * n6) + (n2 * n7))) + 0) = ((((n1 * n4) + (n0 * n5)) + ((n2 * n6) + (n3 * n7))) + (Nat.succ 0))) → (((((((n0 * n6) + (n1 * n7)) + ((n2 * n4) + (n3 * n5))) + ((n3 * n6) + (n2 * n7))) + 0) = (((((n1 * n6) + (n0 * n7)) + ((n3 * n4) + (n2 * n5))) + ((n2 * n6) + (n3 * n7))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((n0 + 0) = (n1 + (Nat.succ 0))) → (((n2 + 0) = (n3 + 0)) → False)) → False) → False) → ((((((n0 + (Nat.succ 0)) = (n1 + 0)) → (((n2 + 0) = (n3 + 0)) → False)) → False) → False) → ((((((n0 + 0) = (n1 + 0)) → (((n2 + 0) = (n3 + (Nat.succ 0))) → False)) → False) → False) → ((((((n0 + 0) = (n1 + 0)) → (((n2 + (Nat.succ 0)) = (n3 + 0)) → False)) → False) → False) → ((((((n0 + 0) = (n1 + (Nat.succ 0))) → (((n2 + 0) = (n3 + (Nat.succ 0))) → False)) → False) → False) → ((((n0 + (Nat.succ 0)) = (n1 + 0)) → (((n2 + (Nat.succ 0)) = (n3 + 0)) → False)) → False))))))))))) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, ((((((((n0 * n5) + (0 * n6)) + ((0 * n7) + (0 * n8))) + n2) = ((((0 * n5) + (n0 * n6)) + ((0 * n7) + (0 * n8))) + n1)) → (((((((n0 * n7) + (0 * n8)) + ((0 * n5) + (0 * n6))) + ((0 * n7) + (0 * n8))) + n4) = (((((0 * n7) + (n0 * n8)) + ((0 * n5) + (0 * n6))) + ((0 * n7) + (0 * n8))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((n1 + (n0 * n5)) = ((n2 + 0) + (n0 * n6))) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((n3 + (n0 * n5)) = ((n4 + 0) + (n0 * n6))) → False)) → False) → False)) → False) → False)) → False)) → ((((((∀ n5 : Nat, (((∀ n6 : Nat, (((n1 + (n0 * n5)) = ((n2 + 0) + (n0 * n6))) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((n3 + (n0 * n5)) = ((n4 + 0) + (n0 * n6))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, ((((((((n0 * n5) + (0 * n6)) + ((0 * n7) + (0 * n8))) + n2) = ((((0 * n5) + (n0 * n6)) + ((0 * n7) + (0 * n8))) + n1)) → (((((((n0 * n7) + (0 * n8)) + ((0 * n5) + (0 * n6))) + ((0 * n7) + (0 * n8))) + n4) = (((((0 * n7) + (n0 * n8)) + ((0 * n5) + (0 * n6))) + ((0 * n7) + (0 * n8))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, ((((((((0 * n4) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n5)) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n6) + (0 * n7))) + n1) = (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n4) + (0 * n5)) + ((0 * n6) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n7))) + n0)) → (((((((0 * n6) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n7)) + ((0 * n4) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n5))) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n6) + (0 * n7))) + n3) = ((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n6) + (0 * n7)) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n4) + (0 * n5))) + ((0 * n6) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n7))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (((∀ n5 : Nat, ((((n0 + 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n4)) = ((n1 + 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n5))) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, ((((n2 + 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n4)) = ((n3 + 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n5))) → False)) → False) → False)) → False) → False)) → False)) → ((((((∀ n4 : Nat, (((∀ n5 : Nat, ((((n0 + 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n4)) = ((n1 + 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n5))) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, ((((n2 + 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n4)) = ((n3 + 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n5))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, ((((((((0 * n4) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n5)) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n6) + (0 * n7))) + n1) = (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n4) + (0 * n5)) + ((0 * n6) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n7))) + n0)) → (((((((0 * n6) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n7)) + ((0 * n4) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n5))) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n6) + (0 * n7))) + n3) = ((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n6) + (0 * n7)) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n4) + (0 * n5))) + ((0 * n6) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n7))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, ((((n0 + n5) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n8)) = ((n1 + n4) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n9))) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, ((((n2 + n7) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n8)) = ((n3 + n6) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n9))) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, ((((n0 + n5) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n8)) = ((n1 + n4) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n9))) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, ((((n2 + n7) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n8)) = ((n3 + n6) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n9))) → False)) → False) → False)) → False) → False)) → False)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, ((((n0 + 0) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n5)) = ((n1 + n4) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n6))) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n2 + 0) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n5)) = ((n3 + 0) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n6))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, ((((n0 + n2) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n5)) = (((n1 + n3) + n4) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n6))) → False)) → False) → False)) → False))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((((((0 * n20) + ((Nat.succ 0) * n21)) + ((0 * n22) + ((Nat.succ 0) * n23))) + n1) = (((((Nat.succ 0) * n20) + (0 * n21)) + (((Nat.succ 0) * n22) + (0 * n23))) + n0)) → (((((((0 * n22) + ((Nat.succ 0) * n23)) + (((Nat.succ 0) * n20) + (0 * n21))) + ((0 * n22) + ((Nat.succ 0) * n23))) + n3) = ((((((Nat.succ 0) * n22) + (0 * n23)) + ((0 * n20) + ((Nat.succ 0) * n21))) + (((Nat.succ 0) * n22) + (0 * n23))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False) → ((((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((((((0 * n20) + ((Nat.succ 0) * n21)) + ((0 * n22) + ((Nat.succ 0) * n23))) + n5) = (((((Nat.succ 0) * n20) + (0 * n21)) + (((Nat.succ 0) * n22) + (0 * n23))) + n4)) → (((((((0 * n22) + ((Nat.succ 0) * n23)) + (((Nat.succ 0) * n20) + (0 * n21))) + ((0 * n22) + ((Nat.succ 0) * n23))) + n7) = ((((((Nat.succ 0) * n22) + (0 * n23)) + ((0 * n20) + ((Nat.succ 0) * n21))) + (((Nat.succ 0) * n22) + (0 * n23))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False) → (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((((((((n0 * n0) + (n1 * n1)) + ((n3 * n2) + (n2 * n3))) + n21) = ((((n1 * n0) + (n0 * n1)) + ((n2 * n2) + (n3 * n3))) + n20)) → (((((((n0 * n2) + (n1 * n3)) + ((n2 * n0) + (n3 * n1))) + ((n3 * n2) + (n2 * n3))) + n23) = (((((n1 * n2) + (n0 * n3)) + ((n3 * n0) + (n2 * n1))) + ((n2 * n2) + (n3 * n3))) + n22)) → False)) → False) → ((((((((n20 * n0) + (n21 * n1)) + ((n23 * n2) + (n22 * n3))) + n9) = ((((n21 * n0) + (n20 * n1)) + ((n22 * n2) + (n23 * n3))) + n8)) → (((((((n20 * n2) + (n21 * n3)) + ((n22 * n0) + (n23 * n1))) + ((n23 * n2) + (n22 * n3))) + n11) = (((((n21 * n2) + (n20 * n3)) + ((n23 * n0) + (n22 * n1))) + ((n22 * n2) + (n23 * n3))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((((((((n4 * n4) + (n5 * n5)) + ((n7 * n6) + (n6 * n7))) + n21) = ((((n5 * n4) + (n4 * n5)) + ((n6 * n6) + (n7 * n7))) + n20)) → (((((((n4 * n6) + (n5 * n7)) + ((n6 * n4) + (n7 * n5))) + ((n7 * n6) + (n6 * n7))) + n23) = (((((n5 * n6) + (n4 * n7)) + ((n7 * n4) + (n6 * n5))) + ((n6 * n6) + (n7 * n7))) + n22)) → False)) → False) → ((((((((n20 * n4) + (n21 * n5)) + ((n23 * n6) + (n22 * n7))) + n13) = ((((n21 * n4) + (n20 * n5)) + ((n22 * n6) + (n23 * n7))) + n12)) → (((((((n20 * n6) + (n21 * n7)) + ((n22 * n4) + (n23 * n5))) + ((n23 * n6) + (n22 * n7))) + n15) = (((((n21 * n6) + (n20 * n7)) + ((n23 * n4) + (n22 * n5))) + ((n22 * n6) + (n23 * n7))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((n8 + n12) + n17) = ((n9 + n13) + n16)) → ((((n10 + n14) + n19) = ((n11 + n15) + n18)) → False)) → False) → (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((((((0 * n20) + ((Nat.succ 0) * n21)) + ((0 * n22) + ((Nat.succ 0) * n23))) + n17) = (((((Nat.succ 0) * n20) + (0 * n21)) + (((Nat.succ 0) * n22) + (0 * n23))) + n16)) → (((((((0 * n22) + ((Nat.succ 0) * n23)) + (((Nat.succ 0) * n20) + (0 * n21))) + ((0 * n22) + ((Nat.succ 0) * n23))) + n19) = ((((((Nat.succ 0) * n22) + (0 * n23)) + ((0 * n20) + ((Nat.succ 0) * n21))) + (((Nat.succ 0) * n22) + (0 * n23))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((((((0 * n20) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n21)) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n22) + (0 * n23))) + n17) = (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n20) + (0 * n21)) + ((0 * n22) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n23))) + n16)) → (((((((0 * n22) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n23)) + ((0 * n20) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n21))) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n22) + (0 * n23))) + n19) = ((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n22) + (0 * n23)) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n20) + (0 * n21))) + ((0 * n22) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n23))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))))))))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (∀ n23 : Nat, ((((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((((((0 * n24) + ((Nat.succ 0) * n25)) + ((0 * n26) + ((Nat.succ 0) * n27))) + n1) = (((((Nat.succ 0) * n24) + (0 * n25)) + (((Nat.succ 0) * n26) + (0 * n27))) + n0)) → (((((((0 * n26) + ((Nat.succ 0) * n27)) + (((Nat.succ 0) * n24) + (0 * n25))) + ((0 * n26) + ((Nat.succ 0) * n27))) + n3) = ((((((Nat.succ 0) * n26) + (0 * n27)) + ((0 * n24) + ((Nat.succ 0) * n25))) + (((Nat.succ 0) * n26) + (0 * n27))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False) → ((((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((((((0 * n24) + ((Nat.succ 0) * n25)) + ((0 * n26) + ((Nat.succ 0) * n27))) + n5) = (((((Nat.succ 0) * n24) + (0 * n25)) + (((Nat.succ 0) * n26) + (0 * n27))) + n4)) → (((((((0 * n26) + ((Nat.succ 0) * n27)) + (((Nat.succ 0) * n24) + (0 * n25))) + ((0 * n26) + ((Nat.succ 0) * n27))) + n7) = ((((((Nat.succ 0) * n26) + (0 * n27)) + ((0 * n24) + ((Nat.succ 0) * n25))) + (((Nat.succ 0) * n26) + (0 * n27))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False) → (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((((((((n0 * n0) + (n1 * n1)) + ((n3 * n2) + (n2 * n3))) + n25) = ((((n1 * n0) + (n0 * n1)) + ((n2 * n2) + (n3 * n3))) + n24)) → (((((((n0 * n2) + (n1 * n3)) + ((n2 * n0) + (n3 * n1))) + ((n3 * n2) + (n2 * n3))) + n27) = (((((n1 * n2) + (n0 * n3)) + ((n3 * n0) + (n2 * n1))) + ((n2 * n2) + (n3 * n3))) + n26)) → False)) → False) → ((((((((n24 * n0) + (n25 * n1)) + ((n27 * n2) + (n26 * n3))) + n9) = ((((n25 * n0) + (n24 * n1)) + ((n26 * n2) + (n27 * n3))) + n8)) → (((((((n24 * n2) + (n25 * n3)) + ((n26 * n0) + (n27 * n1))) + ((n27 * n2) + (n26 * n3))) + n11) = (((((n25 * n2) + (n24 * n3)) + ((n27 * n0) + (n26 * n1))) + ((n26 * n2) + (n27 * n3))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((((((((n4 * n4) + (n5 * n5)) + ((n7 * n6) + (n6 * n7))) + n25) = ((((n5 * n4) + (n4 * n5)) + ((n6 * n6) + (n7 * n7))) + n24)) → (((((((n4 * n6) + (n5 * n7)) + ((n6 * n4) + (n7 * n5))) + ((n7 * n6) + (n6 * n7))) + n27) = (((((n5 * n6) + (n4 * n7)) + ((n7 * n4) + (n6 * n5))) + ((n6 * n6) + (n7 * n7))) + n26)) → False)) → False) → ((((((((n24 * n4) + (n25 * n5)) + ((n27 * n6) + (n26 * n7))) + n13) = ((((n25 * n4) + (n24 * n5)) + ((n26 * n6) + (n27 * n7))) + n12)) → (((((((n24 * n6) + (n25 * n7)) + ((n26 * n4) + (n27 * n5))) + ((n27 * n6) + (n26 * n7))) + n15) = (((((n25 * n6) + (n24 * n7)) + ((n27 * n4) + (n26 * n5))) + ((n26 * n6) + (n27 * n7))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((((((n16 * n24) + (n17 * n25)) + ((n19 * n26) + (n18 * n27))) + 0) = ((((n17 * n24) + (n16 * n25)) + ((n18 * n26) + (n19 * n27))) + (Nat.succ 0))) → (((((((n16 * n26) + (n17 * n27)) + ((n18 * n24) + (n19 * n25))) + ((n19 * n26) + (n18 * n27))) + 0) = (((((n17 * n26) + (n16 * n27)) + ((n19 * n24) + (n18 * n25))) + ((n18 * n26) + (n19 * n27))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((n8 + (((n16 * n12) + (n17 * n13)) + ((n19 * n14) + (n18 * n15)))) + n21) = ((n9 + (((n17 * n12) + (n16 * n13)) + ((n18 * n14) + (n19 * n15)))) + n20)) → ((((n10 + ((((n16 * n14) + (n17 * n15)) + ((n18 * n12) + (n19 * n13))) + ((n19 * n14) + (n18 * n15)))) + n23) = ((n11 + ((((n17 * n14) + (n16 * n15)) + ((n19 * n12) + (n18 * n13))) + ((n18 * n14) + (n19 * n15)))) + n22)) → False)) → False) → (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((((((0 * n24) + (0 * n25)) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n26) + (0 * n27))) + n21) = ((((0 * n24) + (0 * n25)) + ((0 * n26) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n27))) + n20)) → (((((((0 * n26) + (0 * n27)) + ((0 * n24) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n25))) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n26) + (0 * n27))) + n23) = (((((0 * n26) + (0 * n27)) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n24) + (0 * n25))) + ((0 * n26) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n27))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((n16 + 0) = (n17 + (Nat.succ 0))) → (((n18 + 0) = (n19 + 0)) → False)) → False) → False) → ((((n16 + (Nat.succ 0)) = (n17 + 0)) → (((n18 + 0) = (n19 + 0)) → False)) → False)))))))))))))))))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (((∃ n1 : Nat, (∃ n2 : Nat, ((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n1)) = (0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n2))))) → False) → (((∃ n1 : Nat, (∃ n2 : Nat, ((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n1)) = ((Nat.succ 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n2))))) → False) → (((∃ n1 : Nat, (∃ n2 : Nat, ((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n1)) = ((Nat.succ (Nat.succ 0)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n2))))) → False) → (((∃ n1 : Nat, (∃ n2 : Nat, ((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n1)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n2))))) → False) → (((∃ n1 : Nat, (∃ n2 : Nat, ((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n1)) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n2))))) → False) → (((∃ n1 : Nat, (∃ n2 : Nat, ((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n1)) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n2))))) → False) → (((∃ n1 : Nat, (∃ n2 : Nat, ((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n1)) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n2))))) → False) → (((∃ n1 : Nat, (∃ n2 : Nat, ((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n1)) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n2))))) → False) → (∃ n1 : Nat, (∃ n2 : Nat, ((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n1)) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n2)))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (∃ n3 : Nat, ((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n2)) = ((n1 + 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n3))))) → False) → (((∃ n2 : Nat, (∃ n3 : Nat, ((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n2)) = ((n1 + (Nat.succ 0)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n3))))) → False) → (((∃ n2 : Nat, (∃ n3 : Nat, ((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n2)) = ((n1 + (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n3))))) → False) → (((∃ n2 : Nat, (∃ n3 : Nat, ((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n2)) = ((n1 + (Nat.succ (Nat.succ (Nat.succ 0)))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n3))))) → False) → (((∃ n2 : Nat, (∃ n3 : Nat, ((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n2)) = ((n1 + (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n3))))) → False) → (((∃ n2 : Nat, (∃ n3 : Nat, ((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n2)) = ((n1 + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n3))))) → False) → (((∃ n2 : Nat, (∃ n3 : Nat, ((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n2)) = ((n1 + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n3))))) → False) → (((∃ n2 : Nat, (∃ n3 : Nat, ((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n2)) = ((n1 + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n3))))) → False) → (∃ n2 : Nat, (∃ n3 : Nat, ((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n2)) = ((n1 + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n3))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, ((((((0 * n12) + ((Nat.succ 0) * n13)) + ((0 * n14) + ((Nat.succ 0) * n15))) + n1) = (((((Nat.succ 0) * n12) + (0 * n13)) + (((Nat.succ 0) * n14) + (0 * n15))) + n0)) ∧ ((((((0 * n14) + ((Nat.succ 0) * n15)) + (((Nat.succ 0) * n12) + (0 * n13))) + ((0 * n14) + ((Nat.succ 0) * n15))) + n3) = ((((((Nat.succ 0) * n14) + (0 * n15)) + ((0 * n12) + ((Nat.succ 0) * n13))) + (((Nat.succ 0) * n14) + (0 * n15))) + n2))))))) → False) → (((((((n0 * n0) + (n1 * n1)) + ((n3 * n2) + (n2 * n3))) + n5) = ((((n1 * n0) + (n0 * n1)) + ((n2 * n2) + (n3 * n3))) + n4)) ∧ ((((((n0 * n2) + (n1 * n3)) + ((n2 * n0) + (n3 * n1))) + ((n3 * n2) + (n2 * n3))) + n7) = (((((n1 * n2) + (n0 * n3)) + ((n3 * n0) + (n2 * n1))) + ((n2 * n2) + (n3 * n3))) + n6))) → (((((((n4 * n0) + (n5 * n1)) + ((n7 * n2) + (n6 * n3))) + n9) = ((((n5 * n0) + (n4 * n1)) + ((n6 * n2) + (n7 * n3))) + n8)) ∧ ((((((n4 * n2) + (n5 * n3)) + ((n6 * n0) + (n7 * n1))) + ((n7 * n2) + (n6 * n3))) + n11) = (((((n5 * n2) + (n4 * n3)) + ((n7 * n0) + (n6 * n1))) + ((n6 * n2) + (n7 * n3))) + n10))) → ((((∃ n12 : Nat, (∃ n13 : Nat, (((n8 + 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n12)) = ((n9 + (Nat.succ 0)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n13))))) ∧ (∃ n12 : Nat, (∃ n13 : Nat, (((n10 + 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n12)) = ((n11 + 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n13)))))) → False) → ((∃ n12 : Nat, (∃ n13 : Nat, (((n8 + 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n12)) = ((n9 + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n13))))) ∧ (∃ n12 : Nat, (∃ n13 : Nat, (((n10 + 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n12)) = ((n11 + 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n13)))))))))))))))))))))))) → (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((((n0 + 0) = (n1 + 0)) ∧ ((n2 + 0) = (n3 + 0))) → False) → (((((((n0 * n4) + (n1 * n5)) + ((n3 * n6) + (n2 * n7))) + (((n1 * n8) + (n0 * n9)) + ((n2 * n10) + (n3 * n11)))) = ((((n1 * n4) + (n0 * n5)) + ((n2 * n6) + (n3 * n7))) + (((n0 * n8) + (n1 * n9)) + ((n3 * n10) + (n2 * n11))))) ∧ ((((((n0 * n6) + (n1 * n7)) + ((n2 * n4) + (n3 * n5))) + ((n3 * n6) + (n2 * n7))) + ((((n1 * n10) + (n0 * n11)) + ((n3 * n8) + (n2 * n9))) + ((n2 * n10) + (n3 * n11)))) = (((((n1 * n6) + (n0 * n7)) + ((n3 * n4) + (n2 * n5))) + ((n2 * n6) + (n3 * n7))) + ((((n0 * n10) + (n1 * n11)) + ((n2 * n8) + (n3 * n9))) + ((n3 * n10) + (n2 * n11)))))) → (((n4 + n9) = (n5 + n8)) ∧ ((n6 + n11) = (n7 + n10))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((n0 + 0) = (n1 + 0)) ∧ ((n2 + 0) = (n3 + 0))) → False) → (((((n4 + 0) = (n5 + 0)) ∧ ((n6 + 0) = (n7 + 0))) → False) → (((((((n0 * n4) + (n1 * n5)) + ((n3 * n6) + (n2 * n7))) + 0) = ((((n1 * n4) + (n0 * n5)) + ((n2 * n6) + (n3 * n7))) + 0)) ∧ ((((((n0 * n6) + (n1 * n7)) + ((n2 * n4) + (n3 * n5))) + ((n3 * n6) + (n2 * n7))) + 0) = (((((n1 * n6) + (n0 * n7)) + ((n3 * n4) + (n2 * n5))) + ((n2 * n6) + (n3 * n7))) + 0))) → False))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, ((((((n0 * n4) + (n1 * n5)) + ((n3 * n6) + (n2 * n7))) + 0) = ((((n1 * n4) + (n0 * n5)) + ((n2 * n6) + (n3 * n7))) + (Nat.succ 0))) ∧ ((((((n0 * n6) + (n1 * n7)) + ((n2 * n4) + (n3 * n5))) + ((n3 * n6) + (n2 * n7))) + 0) = (((((n1 * n6) + (n0 * n7)) + ((n3 * n4) + (n2 * n5))) + ((n2 * n6) + (n3 * n7))) + 0))))))) → ((((n0 + 0) = (n1 + 0)) ∧ ((n2 + 0) = (n3 + 0))) → False)))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, ((((((n0 * n4) + (n1 * n5)) + ((n3 * n6) + (n2 * n7))) + 0) = ((((n1 * n4) + (n0 * n5)) + ((n2 * n6) + (n3 * n7))) + (Nat.succ 0))) ∧ ((((((n0 * n6) + (n1 * n7)) + ((n2 * n4) + (n3 * n5))) + ((n3 * n6) + (n2 * n7))) + 0) = (((((n1 * n6) + (n0 * n7)) + ((n3 * n4) + (n2 * n5))) + ((n2 * n6) + (n3 * n7))) + 0))))))) → (((((n0 + 0) = (n1 + (Nat.succ 0))) ∧ ((n2 + 0) = (n3 + 0))) → False) → (((((n0 + (Nat.succ 0)) = (n1 + 0)) ∧ ((n2 + 0) = (n3 + 0))) → False) → (((((n0 + 0) = (n1 + 0)) ∧ ((n2 + 0) = (n3 + (Nat.succ 0)))) → False) → (((((n0 + 0) = (n1 + 0)) ∧ ((n2 + (Nat.succ 0)) = (n3 + 0))) → False) → (((((n0 + 0) = (n1 + (Nat.succ 0))) ∧ ((n2 + 0) = (n3 + (Nat.succ 0)))) → False) → (((n0 + (Nat.succ 0)) = (n1 + 0)) ∧ ((n2 + (Nat.succ 0)) = (n3 + 0)))))))))))))))) → (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, ((((((n0 * n5) + (0 * n6)) + ((0 * n7) + (0 * n8))) + n2) = ((((0 * n5) + (n0 * n6)) + ((0 * n7) + (0 * n8))) + n1)) ∧ ((((((n0 * n7) + (0 * n8)) + ((0 * n5) + (0 * n6))) + ((0 * n7) + (0 * n8))) + n4) = (((((0 * n7) + (n0 * n8)) + ((0 * n5) + (0 * n6))) + ((0 * n7) + (0 * n8))) + n3))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, ((n1 + (n0 * n5)) = ((n2 + 0) + (n0 * n6))))) ∧ (∃ n5 : Nat, (∃ n6 : Nat, ((n3 + (n0 * n5)) = ((n4 + 0) + (n0 * n6))))))) ∧ (((∃ n5 : Nat, (∃ n6 : Nat, ((n1 + (n0 * n5)) = ((n2 + 0) + (n0 * n6))))) ∧ (∃ n5 : Nat, (∃ n6 : Nat, ((n3 + (n0 * n5)) = ((n4 + 0) + (n0 * n6)))))) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, ((((((n0 * n5) + (0 * n6)) + ((0 * n7) + (0 * n8))) + n2) = ((((0 * n5) + (n0 * n6)) + ((0 * n7) + (0 * n8))) + n1)) ∧ ((((((n0 * n7) + (0 * n8)) + ((0 * n5) + (0 * n6))) + ((0 * n7) + (0 * n8))) + n4) = (((((0 * n7) + (n0 * n8)) + ((0 * n5) + (0 * n6))) + ((0 * n7) + (0 * n8))) + n3)))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, ((((((0 * n4) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n5)) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n6) + (0 * n7))) + n1) = (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n4) + (0 * n5)) + ((0 * n6) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n7))) + n0)) ∧ ((((((0 * n6) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n7)) + ((0 * n4) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n5))) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n6) + (0 * n7))) + n3) = ((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n6) + (0 * n7)) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n4) + (0 * n5))) + ((0 * n6) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n7))) + n2))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((n0 + 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n4)) = ((n1 + 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n5))))) ∧ (∃ n4 : Nat, (∃ n5 : Nat, (((n2 + 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n4)) = ((n3 + 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n5))))))) ∧ (((∃ n4 : Nat, (∃ n5 : Nat, (((n0 + 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n4)) = ((n1 + 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n5))))) ∧ (∃ n4 : Nat, (∃ n5 : Nat, (((n2 + 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n4)) = ((n3 + 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n5)))))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, ((((((0 * n4) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n5)) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n6) + (0 * n7))) + n1) = (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n4) + (0 * n5)) + ((0 * n6) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n7))) + n0)) ∧ ((((((0 * n6) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n7)) + ((0 * n4) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n5))) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n6) + (0 * n7))) + n3) = ((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n6) + (0 * n7)) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n4) + (0 * n5))) + ((0 * n6) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n7))) + n2))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∃ n8 : Nat, (∃ n9 : Nat, (((n0 + n5) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n8)) = ((n1 + n4) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n9))))) ∧ (∃ n8 : Nat, (∃ n9 : Nat, (((n2 + n7) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n8)) = ((n3 + n6) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n9)))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((n0 + n5) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n8)) = ((n1 + n4) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n9))))) ∧ (∃ n8 : Nat, (∃ n9 : Nat, (((n2 + n7) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n8)) = ((n3 + n6) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n9))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (∃ n6 : Nat, (((n0 + 0) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n5)) = ((n1 + n4) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n6))))) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((n2 + 0) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n5)) = ((n3 + 0) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n6)))))) → (∃ n5 : Nat, (∃ n6 : Nat, (((n0 + n2) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n5)) = (((n1 + n3) + n4) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n6))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((((((0 * n20) + ((Nat.succ 0) * n21)) + ((0 * n22) + ((Nat.succ 0) * n23))) + n1) = (((((Nat.succ 0) * n20) + (0 * n21)) + (((Nat.succ 0) * n22) + (0 * n23))) + n0)) ∧ ((((((0 * n22) + ((Nat.succ 0) * n23)) + (((Nat.succ 0) * n20) + (0 * n21))) + ((0 * n22) + ((Nat.succ 0) * n23))) + n3) = ((((((Nat.succ 0) * n22) + (0 * n23)) + ((0 * n20) + ((Nat.succ 0) * n21))) + (((Nat.succ 0) * n22) + (0 * n23))) + n2))))))) → False) → (((∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((((((0 * n20) + ((Nat.succ 0) * n21)) + ((0 * n22) + ((Nat.succ 0) * n23))) + n5) = (((((Nat.succ 0) * n20) + (0 * n21)) + (((Nat.succ 0) * n22) + (0 * n23))) + n4)) ∧ ((((((0 * n22) + ((Nat.succ 0) * n23)) + (((Nat.succ 0) * n20) + (0 * n21))) + ((0 * n22) + ((Nat.succ 0) * n23))) + n7) = ((((((Nat.succ 0) * n22) + (0 * n23)) + ((0 * n20) + ((Nat.succ 0) * n21))) + (((Nat.succ 0) * n22) + (0 * n23))) + n6))))))) → False) → ((∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (((((((n0 * n0) + (n1 * n1)) + ((n3 * n2) + (n2 * n3))) + n21) = ((((n1 * n0) + (n0 * n1)) + ((n2 * n2) + (n3 * n3))) + n20)) ∧ ((((((n0 * n2) + (n1 * n3)) + ((n2 * n0) + (n3 * n1))) + ((n3 * n2) + (n2 * n3))) + n23) = (((((n1 * n2) + (n0 * n3)) + ((n3 * n0) + (n2 * n1))) + ((n2 * n2) + (n3 * n3))) + n22))) ∧ ((((((n20 * n0) + (n21 * n1)) + ((n23 * n2) + (n22 * n3))) + n9) = ((((n21 * n0) + (n20 * n1)) + ((n22 * n2) + (n23 * n3))) + n8)) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n22 * n0) + (n23 * n1))) + ((n23 * n2) + (n22 * n3))) + n11) = (((((n21 * n2) + (n20 * n3)) + ((n23 * n0) + (n22 * n1))) + ((n22 * n2) + (n23 * n3))) + n10)))))))) → ((∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (((((((n4 * n4) + (n5 * n5)) + ((n7 * n6) + (n6 * n7))) + n21) = ((((n5 * n4) + (n4 * n5)) + ((n6 * n6) + (n7 * n7))) + n20)) ∧ ((((((n4 * n6) + (n5 * n7)) + ((n6 * n4) + (n7 * n5))) + ((n7 * n6) + (n6 * n7))) + n23) = (((((n5 * n6) + (n4 * n7)) + ((n7 * n4) + (n6 * n5))) + ((n6 * n6) + (n7 * n7))) + n22))) ∧ ((((((n20 * n4) + (n21 * n5)) + ((n23 * n6) + (n22 * n7))) + n13) = ((((n21 * n4) + (n20 * n5)) + ((n22 * n6) + (n23 * n7))) + n12)) ∧ ((((((n20 * n6) + (n21 * n7)) + ((n22 * n4) + (n23 * n5))) + ((n23 * n6) + (n22 * n7))) + n15) = (((((n21 * n6) + (n20 * n7)) + ((n23 * n4) + (n22 * n5))) + ((n22 * n6) + (n23 * n7))) + n14)))))))) → (((((n8 + n12) + n17) = ((n9 + n13) + n16)) ∧ (((n10 + n14) + n19) = ((n11 + n15) + n18))) → ((∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((((((0 * n20) + ((Nat.succ 0) * n21)) + ((0 * n22) + ((Nat.succ 0) * n23))) + n17) = (((((Nat.succ 0) * n20) + (0 * n21)) + (((Nat.succ 0) * n22) + (0 * n23))) + n16)) ∧ ((((((0 * n22) + ((Nat.succ 0) * n23)) + (((Nat.succ 0) * n20) + (0 * n21))) + ((0 * n22) + ((Nat.succ 0) * n23))) + n19) = ((((((Nat.succ 0) * n22) + (0 * n23)) + ((0 * n20) + ((Nat.succ 0) * n21))) + (((Nat.succ 0) * n22) + (0 * n23))) + n18))))))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((((((0 * n20) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n21)) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n22) + (0 * n23))) + n17) = (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n20) + (0 * n21)) + ((0 * n22) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n23))) + n16)) ∧ ((((((0 * n22) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n23)) + ((0 * n20) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n21))) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n22) + (0 * n23))) + n19) = ((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n22) + (0 * n23)) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n20) + (0 * n21))) + ((0 * n22) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n23))) + n18))))))))))))))))))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (∀ n23 : Nat, (((∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((((((0 * n24) + ((Nat.succ 0) * n25)) + ((0 * n26) + ((Nat.succ 0) * n27))) + n1) = (((((Nat.succ 0) * n24) + (0 * n25)) + (((Nat.succ 0) * n26) + (0 * n27))) + n0)) ∧ ((((((0 * n26) + ((Nat.succ 0) * n27)) + (((Nat.succ 0) * n24) + (0 * n25))) + ((0 * n26) + ((Nat.succ 0) * n27))) + n3) = ((((((Nat.succ 0) * n26) + (0 * n27)) + ((0 * n24) + ((Nat.succ 0) * n25))) + (((Nat.succ 0) * n26) + (0 * n27))) + n2))))))) → False) → (((∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((((((0 * n24) + ((Nat.succ 0) * n25)) + ((0 * n26) + ((Nat.succ 0) * n27))) + n5) = (((((Nat.succ 0) * n24) + (0 * n25)) + (((Nat.succ 0) * n26) + (0 * n27))) + n4)) ∧ ((((((0 * n26) + ((Nat.succ 0) * n27)) + (((Nat.succ 0) * n24) + (0 * n25))) + ((0 * n26) + ((Nat.succ 0) * n27))) + n7) = ((((((Nat.succ 0) * n26) + (0 * n27)) + ((0 * n24) + ((Nat.succ 0) * n25))) + (((Nat.succ 0) * n26) + (0 * n27))) + n6))))))) → False) → ((∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (((((((n0 * n0) + (n1 * n1)) + ((n3 * n2) + (n2 * n3))) + n25) = ((((n1 * n0) + (n0 * n1)) + ((n2 * n2) + (n3 * n3))) + n24)) ∧ ((((((n0 * n2) + (n1 * n3)) + ((n2 * n0) + (n3 * n1))) + ((n3 * n2) + (n2 * n3))) + n27) = (((((n1 * n2) + (n0 * n3)) + ((n3 * n0) + (n2 * n1))) + ((n2 * n2) + (n3 * n3))) + n26))) ∧ ((((((n24 * n0) + (n25 * n1)) + ((n27 * n2) + (n26 * n3))) + n9) = ((((n25 * n0) + (n24 * n1)) + ((n26 * n2) + (n27 * n3))) + n8)) ∧ ((((((n24 * n2) + (n25 * n3)) + ((n26 * n0) + (n27 * n1))) + ((n27 * n2) + (n26 * n3))) + n11) = (((((n25 * n2) + (n24 * n3)) + ((n27 * n0) + (n26 * n1))) + ((n26 * n2) + (n27 * n3))) + n10)))))))) → ((∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (((((((n4 * n4) + (n5 * n5)) + ((n7 * n6) + (n6 * n7))) + n25) = ((((n5 * n4) + (n4 * n5)) + ((n6 * n6) + (n7 * n7))) + n24)) ∧ ((((((n4 * n6) + (n5 * n7)) + ((n6 * n4) + (n7 * n5))) + ((n7 * n6) + (n6 * n7))) + n27) = (((((n5 * n6) + (n4 * n7)) + ((n7 * n4) + (n6 * n5))) + ((n6 * n6) + (n7 * n7))) + n26))) ∧ ((((((n24 * n4) + (n25 * n5)) + ((n27 * n6) + (n26 * n7))) + n13) = ((((n25 * n4) + (n24 * n5)) + ((n26 * n6) + (n27 * n7))) + n12)) ∧ ((((((n24 * n6) + (n25 * n7)) + ((n26 * n4) + (n27 * n5))) + ((n27 * n6) + (n26 * n7))) + n15) = (((((n25 * n6) + (n24 * n7)) + ((n27 * n4) + (n26 * n5))) + ((n26 * n6) + (n27 * n7))) + n14)))))))) → ((∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((((((n16 * n24) + (n17 * n25)) + ((n19 * n26) + (n18 * n27))) + 0) = ((((n17 * n24) + (n16 * n25)) + ((n18 * n26) + (n19 * n27))) + (Nat.succ 0))) ∧ ((((((n16 * n26) + (n17 * n27)) + ((n18 * n24) + (n19 * n25))) + ((n19 * n26) + (n18 * n27))) + 0) = (((((n17 * n26) + (n16 * n27)) + ((n19 * n24) + (n18 * n25))) + ((n18 * n26) + (n19 * n27))) + 0))))))) → (((((n8 + (((n16 * n12) + (n17 * n13)) + ((n19 * n14) + (n18 * n15)))) + n21) = ((n9 + (((n17 * n12) + (n16 * n13)) + ((n18 * n14) + (n19 * n15)))) + n20)) ∧ (((n10 + ((((n16 * n14) + (n17 * n15)) + ((n18 * n12) + (n19 * n13))) + ((n19 * n14) + (n18 * n15)))) + n23) = ((n11 + ((((n17 * n14) + (n16 * n15)) + ((n19 * n12) + (n18 * n13))) + ((n18 * n14) + (n19 * n15)))) + n22))) → ((∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((((((0 * n24) + (0 * n25)) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n26) + (0 * n27))) + n21) = ((((0 * n24) + (0 * n25)) + ((0 * n26) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n27))) + n20)) ∧ ((((((0 * n26) + (0 * n27)) + ((0 * n24) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n25))) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n26) + (0 * n27))) + n23) = (((((0 * n26) + (0 * n27)) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n24) + (0 * n25))) + ((0 * n26) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n27))) + n22))))))) → (((((n16 + 0) = (n17 + (Nat.succ 0))) ∧ ((n18 + 0) = (n19 + 0))) → False) → (((n16 + (Nat.succ 0)) = (n17 + 0)) ∧ ((n18 + 0) = (n19 + 0)))))))))))))))))))))))))))))))))))))) :=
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
