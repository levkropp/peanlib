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
  peanis_table% "v n27
v n3
* 0 1
v n26
v n2
* 3 4
+ 2 5
v n24
v n1
* 7 8
v n25
v n0
* 10 11
+ 9 12
+ 6 13
z
+ 14 15
* 3 1
* 0 4
+ 17 18
* 10 8
* 7 11
+ 20 21
+ 19 22
s 15
+ 23 24
= 16 25
* 0 8
* 3 11
+ 27 28
* 10 1
* 7 4
+ 30 31
+ 29 32
+ 33 13
+ 34 15
* 3 8
* 0 11
+ 36 37
* 7 1
* 10 4
+ 39 40
+ 38 41
+ 42 22
+ 43 15
= 35 44
bot
imp 45 46
imp 26 47
imp 48 46
imp 49 46
all 50
imp 51 46
imp 52 46
all 53
imp 54 46
imp 55 46
all 56
imp 57 46
imp 58 46
all 59
imp 60 46
v n19
* 15 62
s 24
s 64
s 65
s 66
s 67
s 68
s 69
s 70
v n18
* 71 72
+ 63 73
v n17
* 71 75
v n16
* 15 77
+ 76 78
+ 74 79
v n34
v n31
* 15 82
v n30
* 24 84
+ 83 85
v n29
* 15 87
v n28
* 15 89
+ 88 90
+ 86 91
+ 81 92
+ 80 93
* 71 62
* 15 72
+ 95 96
* 15 75
* 71 77
+ 98 99
+ 97 100
v n35
* 24 82
* 15 84
+ 103 104
+ 105 91
+ 102 106
+ 101 107
= 94 108
+ 100 74
+ 110 79
v n32
* 24 89
+ 88 113
+ 83 104
+ 114 115
+ 116 91
+ 112 117
+ 111 118
+ 79 97
+ 120 100
v n33
* 24 87
+ 123 90
+ 124 115
+ 125 91
+ 122 126
+ 121 127
= 119 128
imp 129 46
imp 109 130
imp 131 46
v n15
* 15 133
v n14
* 24 135
+ 134 136
v n13
* 15 138
v n12
* 24 140
+ 139 141
+ 137 142
+ 115 124
+ 81 144
+ 143 145
* 24 133
* 15 135
+ 147 148
* 24 138
* 15 140
+ 150 151
+ 149 152
+ 115 114
+ 102 154
+ 153 155
= 146 156
+ 142 149
+ 158 142
+ 91 86
+ 160 124
+ 112 161
+ 159 162
+ 152 137
+ 164 152
+ 91 105
+ 166 114
+ 122 167
+ 165 168
= 163 169
imp 170 46
imp 157 171
imp 172 46
v n11
* 15 174
v n10
* 24 176
+ 175 177
v n9
* 15 179
v n8
* 24 181
+ 180 182
+ 178 183
+ 105 114
+ 81 185
+ 184 186
* 24 174
* 15 176
+ 188 189
* 24 179
* 15 181
+ 191 192
+ 190 193
+ 86 124
+ 102 195
+ 194 196
= 187 197
+ 183 190
+ 199 183
+ 124 105
+ 201 114
+ 112 202
+ 200 203
+ 193 178
+ 205 193
+ 114 86
+ 207 124
+ 122 208
+ 206 209
= 204 210
imp 211 46
imp 198 212
imp 213 46
v n7
* 15 215
v n6
* 15 217
+ 216 218
v n5
* 65 220
v n4
* 15 222
+ 221 223
+ 219 224
+ 225 3
* 15 220
* 65 222
+ 227 228
+ 219 229
+ 230 0
= 226 231
+ 227 223
* 65 217
+ 216 234
+ 233 235
+ 236 224
+ 237 7
* 65 215
+ 239 218
+ 233 240
+ 241 229
+ 242 10
= 238 243
imp 244 46
imp 232 245
imp 246 46
* 174 174
* 176 176
+ 248 249
* 181 179
* 179 181
+ 251 252
+ 250 253
+ 254 4
* 176 174
* 174 176
+ 256 257
* 179 179
* 181 181
+ 259 260
+ 258 261
+ 262 1
= 255 263
* 174 179
* 176 181
+ 265 266
* 179 174
* 181 176
+ 268 269
+ 267 270
+ 271 253
+ 272 11
* 176 179
* 174 181
+ 274 275
* 181 174
* 179 176
+ 277 278
+ 276 279
+ 280 261
+ 281 8
= 273 282
imp 283 46
imp 264 284
imp 285 46
* 1 174
* 4 176
+ 287 288
* 11 179
* 8 181
+ 290 291
+ 289 292
+ 293 217
* 4 174
* 1 176
+ 295 296
* 8 179
* 11 181
+ 298 299
+ 297 300
+ 301 215
= 294 302
* 1 179
* 4 181
+ 304 305
* 8 174
* 11 176
+ 307 308
+ 306 309
+ 310 292
+ 311 222
* 4 179
* 1 181
+ 313 314
* 11 174
* 8 176
+ 316 317
+ 315 318
+ 319 300
+ 320 220
= 312 321
imp 322 46
imp 303 323
imp 324 46
imp 325 46
imp 286 326
imp 327 46
imp 328 46
all 329
imp 330 46
imp 331 46
all 332
imp 333 46
imp 334 46
all 335
imp 336 46
imp 337 46
all 338
imp 339 46
* 133 174
* 135 176
+ 341 342
* 140 179
* 138 181
+ 344 345
+ 343 346
* 62 347
* 135 174
* 133 176
+ 349 350
* 138 179
* 140 181
+ 352 353
+ 351 354
* 72 355
+ 348 356
* 133 179
* 135 181
+ 358 359
* 138 174
* 140 176
+ 361 362
+ 360 363
+ 364 346
* 77 365
* 135 179
* 133 181
+ 367 368
* 140 174
* 138 176
+ 370 371
+ 369 372
+ 373 354
* 75 374
+ 366 375
+ 357 376
v n22
* 378 1
v n23
* 380 4
+ 379 381
v n21
* 383 8
v n20
* 385 11
+ 384 386
+ 382 387
+ 377 388
* 72 347
* 62 355
+ 390 391
* 75 365
* 77 374
+ 393 394
+ 392 395
* 380 1
* 378 4
+ 397 398
* 385 8
* 383 11
+ 400 401
+ 399 402
+ 396 403
= 389 404
* 62 365
* 72 374
+ 406 407
* 75 347
* 77 355
+ 409 410
+ 408 411
+ 412 376
* 378 8
* 380 11
+ 414 415
* 385 1
* 383 4
+ 417 418
+ 416 419
+ 420 387
+ 413 421
* 72 365
* 62 374
+ 423 424
* 77 347
* 75 355
+ 426 427
+ 425 428
+ 429 395
* 380 8
* 378 11
+ 431 432
* 383 1
* 385 4
+ 434 435
+ 433 436
+ 437 402
+ 430 438
= 422 439
imp 440 46
imp 405 441
imp 442 46
* 15 1
* 24 4
+ 444 445
* 15 8
* 24 11
+ 447 448
+ 446 449
+ 450 72
* 24 1
* 15 4
+ 452 453
* 24 8
* 15 11
+ 455 456
+ 454 457
+ 458 62
= 451 459
+ 449 454
+ 461 449
+ 462 77
+ 457 446
+ 464 457
+ 465 75
= 463 466
imp 467 46
imp 460 468
imp 469 46
imp 470 46
all 471
imp 472 46
imp 473 46
all 474
imp 475 46
imp 476 46
all 477
imp 478 46
imp 479 46
all 480
imp 481 46
imp 482 46
+ 450 135
+ 458 133
= 484 485
+ 462 140
+ 465 138
= 487 488
imp 489 46
imp 486 490
imp 491 46
imp 492 46
all 493
imp 494 46
imp 495 46
all 496
imp 497 46
imp 498 46
all 499
imp 500 46
imp 501 46
all 502
imp 503 46
imp 504 46
* 215 0
* 217 3
+ 506 507
* 222 10
* 220 7
+ 509 510
+ 508 511
* 1 380
* 4 378
+ 513 514
* 11 383
* 8 385
+ 516 517
+ 515 518
+ 512 519
+ 520 15
* 217 0
* 215 3
+ 522 523
* 220 10
* 222 7
+ 525 526
+ 524 527
* 4 380
* 1 378
+ 529 530
* 8 383
* 11 385
+ 532 533
+ 531 534
+ 528 535
+ 536 24
= 521 537
* 215 10
* 217 7
+ 539 540
* 220 0
* 222 3
+ 542 543
+ 541 544
+ 545 511
* 1 383
* 4 385
+ 547 548
* 8 380
* 11 378
+ 550 551
+ 549 552
+ 553 518
+ 546 554
+ 555 15
* 217 10
* 215 7
+ 557 558
* 222 0
* 220 3
+ 560 561
+ 559 562
+ 563 527
* 4 383
* 1 385
+ 565 566
* 11 380
* 8 378
+ 568 569
+ 567 570
+ 571 534
+ 564 572
+ 573 15
= 556 574
imp 575 46
imp 538 576
imp 577 46
imp 578 46
all 579
imp 580 46
imp 581 46
all 582
imp 583 46
imp 584 46
all 585
imp 586 46
imp 587 46
all 588
imp 589 46
imp 590 46
all 591
imp 592 46
imp 593 46
all 594
imp 595 46
imp 596 46
all 597
imp 598 46
imp 599 46
all 600
imp 601 46
* 1 62
* 4 72
+ 603 604
* 11 75
* 8 77
+ 606 607
+ 605 608
+ 512 609
+ 610 15
* 4 62
* 1 72
+ 612 613
* 8 75
* 11 77
+ 615 616
+ 614 617
+ 528 618
+ 619 24
= 611 620
* 1 75
* 4 77
+ 622 623
* 8 62
* 11 72
+ 625 626
+ 624 627
+ 628 608
+ 546 629
+ 630 15
* 4 75
* 1 77
+ 632 633
* 11 62
* 8 72
+ 635 636
+ 634 637
+ 638 617
+ 564 639
+ 640 15
= 631 641
imp 642 46
imp 621 643
imp 644 46
imp 645 46
all 646
imp 647 46
imp 648 46
all 649
imp 650 46
imp 651 46
all 652
imp 653 46
imp 654 46
all 655
imp 656 46
imp 657 46
all 658
imp 659 46
imp 660 46
all 661
imp 662 46
imp 663 46
all 664
imp 665 46
imp 666 46
all 667
imp 668 46
* 215 380
* 217 378
+ 670 671
* 222 383
* 220 385
+ 673 674
+ 672 675
+ 676 609
+ 677 15
* 217 380
* 215 378
+ 679 680
* 220 383
* 222 385
+ 682 683
+ 681 684
+ 685 618
+ 686 24
= 678 687
* 215 383
* 217 385
+ 689 690
* 220 380
* 222 378
+ 692 693
+ 691 694
+ 695 675
+ 696 629
+ 697 15
* 217 383
* 215 385
+ 699 700
* 222 380
* 220 378
+ 702 703
+ 701 704
+ 705 684
+ 706 639
+ 707 15
= 698 708
imp 709 46
imp 688 710
imp 711 46
imp 712 46
all 713
imp 714 46
imp 715 46
all 716
imp 717 46
imp 718 46
all 719
imp 720 46
imp 721 46
all 722
imp 723 46
imp 724 46
all 725
imp 726 46
imp 727 46
all 728
imp 729 46
imp 730 46
all 731
imp 732 46
imp 733 46
all 734
imp 735 46
+ 62 15
+ 72 15
= 737 738
+ 75 15
+ 77 15
= 740 741
imp 742 46
imp 739 743
imp 744 46
imp 745 46
+ 133 15
+ 135 15
= 747 748
+ 138 15
+ 140 15
= 750 751
imp 752 46
imp 749 753
imp 754 46
imp 755 46
+ 174 15
+ 176 15
= 757 758
+ 179 15
+ 181 15
= 760 761
imp 762 46
imp 759 763
imp 764 46
imp 765 46
imp 766 46
imp 756 767
imp 768 46
imp 769 46
imp 746 770
imp 771 46
imp 772 46
imp 736 773
imp 774 46
imp 775 46
imp 669 776
imp 777 46
imp 778 46
imp 602 779
imp 780 46
imp 781 46
imp 505 782
imp 783 46
imp 784 46
imp 483 785
imp 786 46
imp 787 46
imp 443 788
imp 789 46
imp 790 46
imp 340 791
imp 792 46
imp 793 46
imp 247 794
imp 795 46
imp 796 46
imp 214 797
imp 798 46
imp 799 46
imp 173 800
imp 801 46
imp 802 46
imp 132 803
imp 804 46
v n39
* 806 806
v n38
* 808 808
+ 807 809
v n36
v n37
* 811 812
* 812 811
+ 813 814
+ 810 815
+ 816 4
* 808 806
* 806 808
+ 818 819
* 812 812
* 811 811
+ 821 822
+ 820 823
+ 824 1
= 817 825
* 806 812
* 808 811
+ 827 828
* 812 806
* 811 808
+ 830 831
+ 829 832
+ 833 815
+ 834 11
* 808 812
* 806 811
+ 836 837
* 811 806
* 812 808
+ 839 840
+ 838 841
+ 842 823
+ 843 8
= 835 844
imp 845 46
imp 826 846
imp 847 46
* 1 806
* 4 808
+ 849 850
* 11 812
* 8 811
+ 852 853
+ 851 854
+ 855 81
* 4 806
* 1 808
+ 857 858
* 8 812
* 11 811
+ 860 861
+ 859 862
+ 863 102
= 856 864
* 1 812
* 4 811
+ 866 867
* 8 806
* 11 808
+ 869 870
+ 868 871
+ 872 854
+ 873 112
* 4 812
* 1 811
+ 875 876
* 11 806
* 8 808
+ 878 879
+ 877 880
+ 881 862
+ 882 122
= 874 883
imp 884 46
imp 865 885
imp 886 46
imp 887 46
imp 848 888
imp 889 46
imp 890 46
all 891
imp 892 46
imp 893 46
all 894
imp 895 46
imp 896 46
all 897
imp 898 46
imp 899 46
all 900
imp 901 46
* 82 1
* 84 4
+ 903 904
* 89 8
* 87 11
+ 906 907
+ 905 908
+ 909 15
* 84 1
* 82 4
+ 911 912
* 87 8
* 89 11
+ 914 915
+ 913 916
+ 917 24
= 910 918
* 82 8
* 84 11
+ 920 921
* 87 1
* 89 4
+ 923 924
+ 922 925
+ 926 908
+ 927 15
* 84 8
* 82 11
+ 929 930
* 89 1
* 87 4
+ 932 933
+ 931 934
+ 935 916
+ 936 15
= 928 937
imp 938 46
imp 919 939
imp 940 46
imp 941 46
all 942
imp 943 46
imp 944 46
all 945
imp 946 46
imp 947 46
all 948
imp 949 46
imp 950 46
all 951
imp 952 46
* 82 0
* 84 3
+ 954 955
* 89 10
* 87 7
+ 957 958
+ 956 959
v n54
+ 960 961
* 84 0
* 82 3
+ 963 964
* 87 10
* 89 7
+ 966 967
+ 965 968
v n55
+ 969 970
= 962 971
* 82 10
* 84 7
+ 973 974
* 87 0
* 89 3
+ 976 977
+ 975 978
+ 979 959
v n52
+ 980 981
* 84 10
* 82 7
+ 983 984
* 89 0
* 87 3
+ 986 987
+ 985 988
+ 989 968
v n53
+ 990 991
= 982 992
imp 993 46
imp 972 994
imp 995 46
* 0 0
* 3 3
+ 997 998
* 7 10
* 10 7
+ 1000 1001
+ 999 1002
+ 1003 4
* 3 0
* 0 3
+ 1005 1006
* 10 10
* 7 7
+ 1008 1009
+ 1007 1010
+ 1011 1
= 1004 1012
* 0 10
* 3 7
+ 1014 1015
* 10 0
* 7 3
+ 1017 1018
+ 1016 1019
+ 1020 1002
+ 1021 11
* 3 10
* 0 7
+ 1023 1024
* 7 0
* 10 3
+ 1026 1027
+ 1025 1028
+ 1029 1010
+ 1030 8
= 1022 1031
imp 1032 46
imp 1013 1033
imp 1034 46
* 1 0
* 4 3
+ 1036 1037
* 11 10
* 8 7
+ 1039 1040
+ 1038 1041
+ 1042 378
* 4 0
* 1 3
+ 1044 1045
* 8 10
* 11 7
+ 1047 1048
+ 1046 1049
+ 1050 380
= 1043 1051
* 1 10
* 4 7
+ 1053 1054
* 8 0
* 11 3
+ 1056 1057
+ 1055 1058
+ 1059 1041
+ 1060 385
* 4 10
* 1 7
+ 1062 1063
* 11 0
* 8 3
+ 1065 1066
+ 1064 1067
+ 1068 1049
+ 1069 383
= 1061 1070
imp 1071 46
imp 1052 1072
imp 1073 46
imp 1074 46
imp 1035 1075
imp 1076 46
imp 1077 46
all 1078
imp 1079 46
imp 1080 46
all 1081
imp 1082 46
imp 1083 46
all 1084
imp 1085 46
imp 1086 46
all 1087
imp 1088 46
* 62 1
* 72 4
+ 1090 1091
* 77 8
* 75 11
+ 1093 1094
+ 1092 1095
+ 1096 15
* 72 1
* 62 4
+ 1098 1099
* 75 8
* 77 11
+ 1101 1102
+ 1100 1103
+ 1104 24
= 1097 1105
* 62 8
* 72 11
+ 1107 1108
* 75 1
* 77 4
+ 1110 1111
+ 1109 1112
+ 1113 1095
+ 1114 15
* 72 8
* 62 11
+ 1116 1117
* 77 1
* 75 4
+ 1119 1120
+ 1118 1121
+ 1122 1103
+ 1123 15
= 1115 1124
imp 1125 46
imp 1106 1126
imp 1127 46
imp 1128 46
all 1129
imp 1130 46
imp 1131 46
all 1132
imp 1133 46
imp 1134 46
all 1135
imp 1136 46
imp 1137 46
all 1138
imp 1139 46
* 62 133
* 72 135
+ 1141 1142
* 77 138
* 75 140
+ 1144 1145
+ 1143 1146
v n50
+ 1147 1148
* 72 133
* 62 135
+ 1150 1151
* 75 138
* 77 140
+ 1153 1154
+ 1152 1155
v n51
+ 1156 1157
= 1149 1158
* 62 138
* 72 140
+ 1160 1161
* 75 133
* 77 135
+ 1163 1164
+ 1162 1165
+ 1166 1146
v n48
+ 1167 1168
* 72 138
* 62 140
+ 1170 1171
* 77 133
* 75 135
+ 1173 1174
+ 1172 1175
+ 1176 1155
v n49
+ 1177 1178
= 1169 1179
imp 1180 46
imp 1159 1181
imp 1182 46
* 133 133
* 135 135
+ 1184 1185
* 140 138
* 138 140
+ 1187 1188
+ 1186 1189
+ 1190 4
* 135 133
* 133 135
+ 1192 1193
* 138 138
* 140 140
+ 1195 1196
+ 1194 1197
+ 1198 1
= 1191 1199
* 133 138
* 135 140
+ 1201 1202
* 138 133
* 140 135
+ 1204 1205
+ 1203 1206
+ 1207 1189
+ 1208 11
* 135 138
* 133 140
+ 1210 1211
* 140 133
* 138 135
+ 1213 1214
+ 1212 1215
+ 1216 1197
+ 1217 8
= 1209 1218
imp 1219 46
imp 1200 1220
imp 1221 46
* 1 133
* 4 135
+ 1223 1224
* 11 138
* 8 140
+ 1226 1227
+ 1225 1228
+ 1229 176
* 4 133
* 1 135
+ 1231 1232
* 8 138
* 11 140
+ 1234 1235
+ 1233 1236
+ 1237 174
= 1230 1238
* 1 138
* 4 140
+ 1240 1241
* 8 133
* 11 135
+ 1243 1244
+ 1242 1245
+ 1246 1228
+ 1247 181
* 4 138
* 1 140
+ 1249 1250
* 11 133
* 8 135
+ 1252 1253
+ 1251 1254
+ 1255 1236
+ 1256 179
= 1248 1257
imp 1258 46
imp 1239 1259
imp 1260 46
imp 1261 46
imp 1222 1262
imp 1263 46
imp 1264 46
all 1265
imp 1266 46
imp 1267 46
all 1268
imp 1269 46
imp 1270 46
all 1271
imp 1272 46
imp 1273 46
all 1274
imp 1275 46
* 215 1
* 217 4
+ 1277 1278
* 222 8
* 220 11
+ 1280 1281
+ 1279 1282
+ 1283 15
* 217 1
* 215 4
+ 1285 1286
* 220 8
* 222 11
+ 1288 1289
+ 1287 1290
+ 1291 24
= 1284 1292
* 215 8
* 217 11
+ 1294 1295
* 220 1
* 222 4
+ 1297 1298
+ 1296 1299
+ 1300 1282
+ 1301 15
* 217 8
* 215 11
+ 1303 1304
* 222 1
* 220 4
+ 1306 1307
+ 1305 1308
+ 1309 1290
+ 1310 15
= 1302 1311
imp 1312 46
imp 1293 1313
imp 1314 46
imp 1315 46
all 1316
imp 1317 46
imp 1318 46
all 1319
imp 1320 46
imp 1321 46
all 1322
imp 1323 46
imp 1324 46
all 1325
imp 1326 46
v n46
+ 1283 1328
v n47
+ 1291 1330
= 1329 1331
v n44
+ 1301 1333
v n45
+ 1310 1335
= 1334 1336
imp 1337 46
imp 1332 1338
imp 1339 46
+ 102 15
+ 81 15
= 1341 1342
+ 122 15
+ 112 15
= 1344 1345
imp 1346 46
imp 1343 1347
imp 1348 46
imp 1349 46
+ 450 3
+ 458 0
= 1351 1352
+ 462 7
+ 465 10
= 1354 1355
imp 1356 46
imp 1353 1357
imp 1358 46
imp 1359 46
all 1360
imp 1361 46
imp 1362 46
all 1363
imp 1364 46
imp 1365 46
all 1366
imp 1367 46
imp 1368 46
all 1369
imp 1370 46
imp 1371 46
* 215 82
* 217 84
+ 1373 1374
* 222 87
* 220 89
+ 1376 1377
+ 1375 1378
+ 1379 609
+ 1380 15
* 217 82
* 215 84
+ 1382 1383
* 220 87
* 222 89
+ 1385 1386
+ 1384 1387
+ 1388 618
+ 1389 24
= 1381 1390
* 215 87
* 217 89
+ 1392 1393
* 220 82
* 222 84
+ 1395 1396
+ 1394 1397
+ 1398 1378
+ 1399 629
+ 1400 15
* 217 87
* 215 89
+ 1402 1403
* 222 82
* 220 84
+ 1405 1406
+ 1404 1407
+ 1408 1387
+ 1409 639
+ 1410 15
= 1401 1411
imp 1412 46
imp 1391 1413
imp 1414 46
imp 1415 46
all 1416
imp 1417 46
imp 1418 46
all 1419
imp 1420 46
imp 1421 46
all 1422
imp 1423 46
imp 1424 46
all 1425
imp 1426 46
imp 1427 46
all 1428
imp 1429 46
imp 1430 46
all 1431
imp 1432 46
imp 1433 46
all 1434
imp 1435 46
imp 1436 46
all 1437
imp 1438 46
+ 134 148
+ 1440 142
* 1441 62
+ 1440 152
* 1443 72
+ 1442 1444
+ 139 151
+ 1446 137
+ 1447 152
* 1448 75
+ 1446 149
+ 1450 142
* 1451 77
+ 1449 1452
+ 1445 1453
+ 446 457
* 1455 215
+ 454 449
* 1457 217
+ 1456 1458
+ 457 454
+ 1460 449
* 1461 220
+ 449 446
+ 1463 457
* 1464 222
+ 1462 1465
+ 1459 1466
+ 1454 1467
* 65 82
+ 1469 104
* 68 89
+ 88 1471
+ 1470 1472
* 0 1473
* 65 84
+ 83 1475
* 68 87
+ 1477 90
+ 1476 1478
* 3 1479
+ 1474 1480
* 65 87
+ 1482 90
* 68 82
+ 1484 104
+ 1483 1485
+ 1486 1472
* 7 1487
* 65 89
+ 88 1489
* 68 84
+ 83 1491
+ 1490 1492
+ 1493 1478
* 10 1494
+ 1488 1495
+ 1481 1496
+ 1468 1497
* 1443 62
* 1441 72
+ 1499 1500
* 1451 75
* 1448 77
+ 1502 1503
+ 1501 1504
* 1457 215
* 1455 217
+ 1506 1507
* 1464 220
* 1461 222
+ 1509 1510
+ 1508 1511
+ 1505 1512
* 3 1473
* 0 1479
+ 1514 1515
* 10 1487
* 7 1494
+ 1517 1518
+ 1516 1519
+ 1513 1520
= 1498 1521
* 1441 75
* 1443 77
+ 1523 1524
* 1451 62
* 1448 72
+ 1526 1527
+ 1525 1528
+ 1529 1453
* 1455 220
* 1457 222
+ 1531 1532
* 1464 215
* 1461 217
+ 1534 1535
+ 1533 1536
+ 1537 1466
+ 1530 1538
* 0 1487
* 3 1494
+ 1540 1541
* 10 1473
* 7 1479
+ 1543 1544
+ 1542 1545
+ 1546 1496
+ 1539 1547
* 1443 75
* 1441 77
+ 1549 1550
* 1448 62
* 1451 72
+ 1552 1553
+ 1551 1554
+ 1555 1504
* 1457 220
* 1455 222
+ 1557 1558
* 1461 215
* 1464 217
+ 1560 1561
+ 1559 1562
+ 1563 1511
+ 1556 1564
* 3 1487
* 0 1494
+ 1566 1567
* 7 1473
* 10 1479
+ 1569 1570
+ 1568 1571
+ 1572 1519
+ 1565 1573
= 1548 1574
imp 1575 46
imp 1522 1576
imp 1577 46
imp 1578 46
imp 1439 1579
imp 1580 46
imp 1581 46
imp 505 1582
imp 1583 46
imp 1584 46
imp 1372 1585
imp 1586 46
imp 1587 46
imp 1350 1588
imp 1589 46
imp 1590 46
imp 1340 1591
imp 1592 46
imp 1593 46
imp 1327 1594
imp 1595 46
imp 1596 46
imp 1276 1597
imp 1598 46
imp 1599 46
imp 1183 1600
imp 1601 46
imp 1602 46
imp 1140 1603
imp 1604 46
imp 1605 46
imp 1089 1606
imp 1607 46
imp 1608 46
imp 996 1609
imp 1610 46
imp 1611 46
imp 953 1612
imp 1613 46
imp 1614 46
imp 902 1615
imp 1616 46
imp 1617 46
all 1618
imp 1619 46
imp 1620 46
all 1621
imp 1622 46
imp 1623 46
all 1624
imp 1625 46
imp 1626 46
all 1627
imp 1628 46
imp 1629 46
all 1630
imp 1631 46
imp 1632 46
all 1633
imp 1634 46
imp 1635 46
all 1636
imp 1637 46
imp 1638 46
all 1639
imp 1640 46
imp 1641 46
all 1642
imp 1643 46
imp 1644 46
all 1645
imp 1646 46
imp 1647 46
all 1648
imp 1649 46
imp 1650 46
all 1651
imp 1652 46
imp 1653 46
all 1654
imp 1655 46
imp 1656 46
all 1657
imp 1658 46
imp 1659 46
all 1660
imp 1661 46
imp 1662 46
all 1663
imp 1664 46
imp 1665 46
all 1666
imp 1667 46
imp 1668 46
all 1669
imp 1670 46
imp 1671 46
all 1672
imp 1673 46
imp 1674 46
all 1675
imp 1676 46
imp 1677 46
all 1678
imp 1679 46
imp 1680 46
all 1681
imp 1682 46
imp 1683 46
all 1684
imp 1685 46
imp 1686 46
all 1687
imp 1688 46
imp 1689 46
all 1690
imp 1691 46
imp 1692 46
all 1693
imp 1694 46
imp 1695 46
all 1696
imp 1697 46
imp 1698 46
all 1699
imp 1700 46
imp 1701 46
all 1702
imp 1703 46
imp 1704 46
all 1705
imp 1706 46
imp 1707 46
all 1708
imp 1709 46
imp 1710 46
all 1711
imp 1712 46
imp 1713 46
all 1714
imp 1715 46
imp 1716 46
all 1717
imp 1718 46
imp 1719 46
all 1720
imp 1721 46
imp 1722 46
all 1723
imp 1724 46
imp 805 1725
imp 61 1726
all 1727
all 1728
all 1729
all 1730
all 1731
all 1732
all 1733
all 1734
all 1735
all 1736
all 1737
all 1738
all 1739
all 1740
all 1741
all 1742
all 1743
all 1744
all 1745
all 1746
all 1747
all 1748
all 1749
all 1750
all 1751
all 1752
all 1753
all 1754
all 1755
all 1756
all 1757
all 1758
all 1759
all 1760
all 1761
all 1762
+ 89 15
+ 0 15
= 1764 1765
+ 3 15
+ 10 15
= 1767 1768
imp 1769 46
imp 1766 1770
imp 1771 46
imp 1772 46
+ 932 18
+ 20 28
+ 1774 1775
+ 1776 15
+ 2 924
+ 36 12
+ 1778 1779
+ 1780 24
= 1777 1781
+ 906 37
+ 17 40
+ 1783 1784
+ 1785 1775
+ 1786 15
+ 27 915
+ 30 5
+ 1788 1789
+ 1790 1779
+ 1791 15
= 1787 1792
imp 1793 46
imp 1782 1794
imp 1795 46
imp 1796 46
all 1797
imp 1798 46
imp 1799 46
all 1800
imp 1801 46
imp 1802 46
all 1803
imp 1804 46
imp 1805 46
all 1806
imp 1807 46
* 89 89
+ 1809 997
+ 1006 957
+ 1810 1811
+ 998 1008
+ 1812 1813
+ 1814 15
* 0 89
+ 1816 986
+ 977 1014
+ 1817 1818
+ 1027 1023
+ 1819 1820
+ 1821 11
= 1815 1822
* 15 385
+ 1824 95
+ 73 98
+ 1825 1826
* 15 112
+ 1828 103
+ 104 88
+ 1829 1830
+ 102 1831
+ 1827 1832
* 71 385
+ 1834 63
+ 96 76
+ 1835 1836
* 24 112
+ 1838 83
+ 1839 1830
+ 811 1840
+ 1837 1841
= 1833 1842
+ 1836 1825
+ 1844 1826
+ 104 123
+ 1828 83
+ 1846 1847
+ 1848 1830
+ 122 1849
+ 1845 1850
+ 1826 1835
+ 1852 1836
+ 85 88
+ 1854 1847
+ 1855 1830
+ 81 1856
+ 1853 1857
= 1851 1858
imp 1859 46
imp 1843 1860
imp 1861 46
+ 78 147
+ 148 150
+ 1863 1864
+ 1847 1854
+ 102 1866
+ 1865 1867
* 24 77
+ 1869 134
+ 136 139
+ 1870 1871
+ 1847 1846
+ 811 1873
+ 1872 1874
= 1868 1875
+ 1864 1870
+ 1877 1864
+ 1830 1829
+ 1879 1854
+ 122 1880
+ 1878 1881
+ 1871 1863
+ 1883 1871
+ 1830 1839
+ 1885 1846
+ 81 1886
+ 1884 1887
= 1882 1888
imp 1889 46
imp 1876 1890
imp 1891 46
+ 151 188
+ 189 191
+ 1893 1894
+ 1839 1846
+ 102 1896
+ 1895 1897
+ 141 175
+ 177 180
+ 1899 1900
+ 1829 1854
+ 811 1902
+ 1901 1903
= 1898 1904
+ 1894 1899
+ 1906 1894
+ 1854 1839
+ 1908 1846
+ 122 1909
+ 1907 1910
+ 1900 1893
+ 1912 1900
+ 1846 1829
+ 1914 1854
+ 81 1915
+ 1913 1916
= 1911 1917
imp 1918 46
imp 1905 1919
imp 1920 46
+ 192 216
+ 234 227
+ 1922 1923
+ 1924 0
+ 218 221
+ 1922 1926
+ 1927 89
= 1925 1928
+ 218 227
+ 192 239
+ 1930 1931
+ 1932 1923
+ 1933 10
* 65 181
+ 1935 216
+ 1930 1936
+ 1937 1926
+ 1938 3
= 1934 1939
imp 1940 46
imp 1929 1941
imp 1942 46
+ 1196 248
+ 278 274
+ 1944 1945
+ 1946 4
* 174 140
+ 1948 370
+ 249 259
+ 1949 1950
+ 1951 1
= 1947 1952
+ 362 265
* 176 140
+ 1955 268
+ 1954 1956
+ 1957 1945
+ 1958 11
+ 257 344
* 179 140
+ 1961 256
+ 1960 1962
+ 1963 1950
+ 1964 8
= 1959 1965
imp 1966 46
imp 1953 1967
imp 1968 46
+ 1250 295
+ 308 298
+ 1970 1971
+ 1972 215
+ 1241 287
+ 317 290
+ 1974 1975
+ 1976 181
= 1973 1977
+ 296 313
+ 1227 316
+ 1979 1980
+ 1981 1971
+ 1982 220
+ 288 304
+ 1235 307
+ 1984 1985
+ 1986 1975
+ 1987 217
= 1983 1988
imp 1989 46
imp 1978 1990
imp 1991 46
imp 1992 46
imp 1969 1993
imp 1994 46
imp 1995 46
all 1996
imp 1997 46
imp 1998 46
all 1999
imp 2000 46
imp 2001 46
all 2002
imp 2003 46
imp 2004 46
all 2005
imp 2006 46
+ 1154 341
+ 371 367
+ 2008 2009
* 385 2010
* 77 174
+ 1211 2012
+ 342 352
+ 2013 2014
* 62 2015
+ 2011 2016
* 77 176
+ 2018 358
+ 1202 361
+ 2019 2020
+ 2021 2009
* 75 2022
* 77 179
+ 350 2024
+ 1188 349
+ 2025 2026
+ 2027 2014
* 72 2028
+ 2023 2029
+ 2017 2030
* 380 222
+ 2032 39
+ 398 384
+ 2033 2034
+ 2031 2035
* 62 2010
* 385 2015
+ 2037 2038
* 72 2022
* 75 2028
+ 2040 2041
+ 2039 2042
* 7 222
+ 2044 397
+ 418 414
+ 2045 2046
+ 2043 2047
= 2036 2048
* 385 2022
* 62 2028
+ 2050 2051
* 72 2010
* 75 2015
+ 2053 2054
+ 2052 2055
+ 2056 2030
+ 381 9
* 383 222
+ 2059 379
+ 2058 2060
+ 2061 2034
+ 2057 2062
* 62 2022
* 385 2028
+ 2064 2065
* 75 2010
* 72 2015
+ 2067 2068
+ 2066 2069
+ 2070 2042
+ 31 431
* 378 222
+ 2073 434
+ 2072 2074
+ 2075 2046
+ 2071 2076
= 2063 2077
imp 2078 46
imp 2049 2079
imp 2080 46
+ 450 62
+ 458 385
= 2082 2083
+ 462 75
+ 465 72
= 2085 2086
imp 2087 46
imp 2084 2088
imp 2089 46
imp 2090 46
all 2091
imp 2092 46
imp 2093 46
all 2094
imp 2095 46
imp 2096 46
all 2097
imp 2098 46
imp 2099 46
all 2100
imp 2101 46
imp 2102 46
+ 450 133
+ 458 77
= 2104 2105
+ 462 138
+ 465 135
= 2107 2108
imp 2109 46
imp 2106 2110
imp 2111 46
imp 2112 46
all 2113
imp 2114 46
imp 2115 46
all 2116
imp 2117 46
imp 2118 46
all 2119
imp 2120 46
imp 2121 46
all 2122
imp 2123 46
imp 2124 46
+ 1403 522
+ 543 525
+ 2126 2127
+ 1063 529
+ 551 532
+ 2129 2130
+ 2128 2131
+ 2132 15
+ 1393 506
+ 561 509
+ 2134 2135
+ 1054 513
+ 569 516
+ 2137 2138
+ 2136 2139
+ 2140 24
= 2133 2141
+ 523 557
+ 1377 560
+ 2143 2144
+ 2145 2127
+ 530 565
+ 1040 568
+ 2147 2148
+ 2149 2130
+ 2146 2150
+ 2151 15
+ 507 539
+ 1386 542
+ 2153 2154
+ 2155 2135
+ 514 547
+ 1048 550
+ 2157 2158
+ 2159 2138
+ 2156 2160
+ 2161 15
= 2152 2162
imp 2163 46
imp 2142 2164
imp 2165 46
imp 2166 46
all 2167
imp 2168 46
imp 2169 46
all 2170
imp 2171 46
imp 2172 46
all 2173
imp 2174 46
imp 2175 46
all 2176
imp 2177 46
imp 2178 46
all 2179
imp 2180 46
imp 2181 46
all 2182
imp 2183 46
imp 2184 46
all 2185
imp 2186 46
imp 2187 46
all 2188
imp 2189 46
+ 566 612
+ 626 615
+ 2191 2192
+ 2128 2193
+ 2194 15
+ 548 603
+ 636 606
+ 2196 2197
+ 2136 2198
+ 2199 24
= 2195 2200
+ 613 632
+ 517 635
+ 2202 2203
+ 2204 2192
+ 2146 2205
+ 2206 15
+ 604 622
+ 533 625
+ 2208 2209
+ 2210 2197
+ 2156 2211
+ 2212 15
= 2207 2213
imp 2214 46
imp 2201 2215
imp 2216 46
imp 2217 46
all 2218
imp 2219 46
imp 2220 46
all 2221
imp 2222 46
imp 2223 46
all 2224
imp 2225 46
imp 2226 46
all 2227
imp 2228 46
imp 2229 46
all 2230
imp 2231 46
imp 2232 46
all 2233
imp 2234 46
imp 2235 46
all 2236
imp 2237 46
imp 2238 46
all 2239
imp 2240 46
+ 558 679
+ 693 682
+ 2242 2243
+ 2244 2193
+ 2245 15
+ 540 670
+ 703 673
+ 2247 2248
+ 2249 2198
+ 2250 24
= 2246 2251
+ 680 699
+ 510 702
+ 2253 2254
+ 2255 2243
+ 2256 2205
+ 2257 15
+ 671 689
+ 526 692
+ 2259 2260
+ 2261 2248
+ 2262 2211
+ 2263 15
= 2258 2264
imp 2265 46
imp 2252 2266
imp 2267 46
imp 2268 46
all 2269
imp 2270 46
imp 2271 46
all 2272
imp 2273 46
imp 2274 46
all 2275
imp 2276 46
imp 2277 46
all 2278
imp 2279 46
imp 2280 46
all 2281
imp 2282 46
imp 2283 46
all 2284
imp 2285 46
imp 2286 46
all 2287
imp 2288 46
imp 2289 46
all 2290
imp 2291 46
+ 385 15
= 2293 737
= 738 740
imp 2295 46
imp 2294 2296
imp 2297 46
imp 2298 46
= 741 747
= 748 750
imp 2301 46
imp 2300 2302
imp 2303 46
imp 2304 46
= 751 757
= 758 760
imp 2307 46
imp 2306 2308
imp 2309 46
imp 2310 46
imp 2311 46
imp 2305 2312
imp 2313 46
imp 2314 46
imp 2299 2315
imp 2316 46
imp 2317 46
imp 2292 2318
imp 2319 46
imp 2320 46
imp 2241 2321
imp 2322 46
imp 2323 46
imp 2190 2324
imp 2325 46
imp 2326 46
imp 2125 2327
imp 2328 46
imp 2329 46
imp 2103 2330
imp 2331 46
imp 2332 46
imp 2081 2333
imp 2334 46
imp 2335 46
imp 2007 2336
imp 2337 46
imp 2338 46
imp 1943 2339
imp 2340 46
imp 2341 46
imp 1921 2342
imp 2343 46
imp 2344 46
imp 1892 2345
imp 2346 46
imp 2347 46
imp 1862 2348
imp 2349 46
+ 960 970
v n56
+ 969 2352
= 2351 2353
+ 980 991
+ 990 961
= 2355 2356
imp 2357 46
imp 2354 2358
imp 2359 46
+ 1147 1157
+ 1156 981
= 2361 2362
+ 1167 1178
+ 1177 1148
= 2364 2365
imp 2366 46
imp 2363 2367
imp 2368 46
+ 1283 1330
+ 1291 1168
= 2370 2371
+ 1301 1335
+ 1310 1328
= 2373 2374
imp 2375 46
imp 2372 2376
imp 2377 46
imp 2378 1591
imp 2379 46
imp 2380 46
imp 1327 2381
imp 2382 46
imp 2383 46
imp 1276 2384
imp 2385 46
imp 2386 46
imp 2369 2387
imp 2388 46
imp 2389 46
imp 1140 2390
imp 2391 46
imp 2392 46
imp 1089 2393
imp 2394 46
imp 2395 46
imp 2360 2396
imp 2397 46
imp 2398 46
imp 953 2399
imp 2400 46
imp 2401 46
imp 902 2402
imp 2403 46
imp 2404 46
all 2405
imp 2406 46
imp 2407 46
all 2408
imp 2409 46
imp 2410 46
all 2411
imp 2412 46
imp 2413 46
all 2414
imp 2415 46
imp 2416 46
all 2417
imp 2418 46
imp 2419 46
all 2420
imp 2421 46
imp 2422 46
all 2423
imp 2424 46
imp 2425 46
all 2426
imp 2427 46
imp 2428 46
all 2429
imp 2430 46
imp 2431 46
all 2432
imp 2433 46
imp 2434 46
all 2435
imp 2436 46
imp 2437 46
all 2438
imp 2439 46
imp 2440 46
all 2441
imp 2442 46
imp 2443 46
all 2444
imp 2445 46
imp 2446 46
all 2447
imp 2448 46
imp 2449 46
all 2450
imp 2451 46
imp 2452 46
all 2453
imp 2454 46
imp 2455 46
all 2456
imp 2457 46
imp 2458 46
all 2459
imp 2460 46
imp 2461 46
all 2462
imp 2463 46
imp 2464 46
all 2465
imp 2466 46
imp 2467 46
all 2468
imp 2469 46
imp 2470 46
all 2471
imp 2472 46
imp 2473 46
all 2474
imp 2475 46
imp 2476 46
all 2477
imp 2478 46
imp 2479 46
all 2480
imp 2481 46
imp 2482 46
all 2483
imp 2484 46
imp 2485 46
all 2486
imp 2487 46
imp 2488 46
all 2489
imp 2490 46
imp 2491 46
all 2492
imp 2493 46
imp 2494 46
all 2495
imp 2496 46
imp 2497 46
all 2498
imp 2499 46
imp 2500 46
all 2501
imp 2502 46
imp 2503 46
all 2504
imp 2505 46
imp 2506 46
all 2507
imp 2508 46
imp 2509 46
all 2510
imp 2511 46
* 385 385
* 62 62
+ 2513 2514
* 62 72
* 385 75
+ 2516 2517
+ 2515 2518
* 72 72
* 75 75
+ 2520 2521
+ 2519 2522
+ 2523 15
* 62 385
* 385 62
+ 2525 2526
* 385 72
* 62 75
+ 2528 2529
+ 2527 2530
* 75 72
* 72 75
+ 2532 2533
+ 2531 2534
+ 2535 11
= 2524 2536
s 8
+ 2538 11
= 2539 84
imp 2540 46
all 2541
imp 2542 46
+ 450 82
+ 458 112
= 2544 2545
+ 462 87
+ 465 84
= 2547 2548
imp 2549 46
imp 2546 2550
imp 2551 46
imp 2552 46
all 2553
imp 2554 46
imp 2555 46
all 2556
imp 2557 46
imp 2558 46
all 2559
imp 2560 46
imp 2561 46
all 2562
imp 2563 46
imp 2564 46
+ 450 0
+ 458 89
= 2566 2567
+ 462 10
+ 465 3
= 2569 2570
imp 2571 46
imp 2568 2572
imp 2573 46
imp 2574 46
all 2575
imp 2576 46
imp 2577 46
all 2578
imp 2579 46
imp 2580 46
all 2581
imp 2582 46
imp 2583 46
all 2584
imp 2585 46
imp 2586 46
+ 450 380
+ 458 7
= 2588 2589
+ 462 383
+ 465 378
= 2591 2592
imp 2593 46
imp 2590 2594
imp 2595 46
imp 2596 46
all 2597
imp 2598 46
imp 2599 46
all 2600
imp 2601 46
imp 2602 46
all 2603
imp 2604 46
imp 2605 46
all 2606
imp 2607 46
* 215 811
* 217 102
+ 2609 2610
* 222 81
* 220 122
+ 2612 2613
+ 2611 2614
* 1 112
* 4 82
+ 2616 2617
* 11 84
* 8 87
+ 2619 2620
+ 2618 2621
+ 2615 2622
+ 2623 15
* 217 811
* 215 102
+ 2625 2626
* 220 81
* 222 122
+ 2628 2629
+ 2627 2630
* 4 112
* 1 82
+ 2632 2633
* 8 84
* 11 87
+ 2635 2636
+ 2634 2637
+ 2631 2638
+ 2639 24
= 2624 2640
* 215 81
* 217 122
+ 2642 2643
* 220 811
* 222 102
+ 2645 2646
+ 2644 2647
+ 2648 2614
* 1 84
* 4 87
+ 2650 2651
* 8 112
* 11 82
+ 2653 2654
+ 2652 2655
+ 2656 2621
+ 2649 2657
+ 2658 15
* 217 81
* 215 122
+ 2660 2661
* 222 811
* 220 102
+ 2663 2664
+ 2662 2665
+ 2666 2630
* 4 84
* 1 87
+ 2668 2669
* 11 112
* 8 82
+ 2671 2672
+ 2670 2673
+ 2674 2637
+ 2667 2675
+ 2676 15
= 2659 2677
imp 2678 46
imp 2641 2679
imp 2680 46
imp 2681 46
all 2682
imp 2683 46
imp 2684 46
all 2685
imp 2686 46
imp 2687 46
all 2688
imp 2689 46
imp 2690 46
all 2691
imp 2692 46
imp 2693 46
all 2694
imp 2695 46
imp 2696 46
all 2697
imp 2698 46
imp 2699 46
all 2700
imp 2701 46
imp 2702 46
all 2703
imp 2704 46
+ 417 1099
+ 1101 1108
+ 2706 2707
+ 2708 15
+ 1090 435
+ 1116 1094
+ 2710 2711
+ 2712 24
= 2709 2713
+ 400 1117
+ 1098 1120
+ 2715 2716
+ 2717 2707
+ 2718 15
+ 1107 386
+ 1110 1091
+ 2720 2721
+ 2722 2711
+ 2723 15
= 2719 2724
imp 2725 46
imp 2714 2726
imp 2727 46
imp 2728 46
all 2729
imp 2730 46
imp 2731 46
all 2732
imp 2733 46
imp 2734 46
all 2735
imp 2736 46
imp 2737 46
all 2738
imp 2739 46
* 112 112
* 82 82
+ 2741 2742
* 87 84
* 84 87
+ 2744 2745
+ 2743 2746
+ 2747 4
* 82 112
* 112 82
+ 2749 2750
* 84 84
* 87 87
+ 2752 2753
+ 2751 2754
+ 2755 1
= 2748 2756
* 112 84
* 82 87
+ 2758 2759
* 84 112
* 87 82
+ 2761 2762
+ 2760 2763
+ 2764 2746
+ 2765 11
* 82 84
* 112 87
+ 2767 2768
* 87 112
* 84 82
+ 2770 2771
+ 2769 2772
+ 2773 2754
+ 2774 8
= 2766 2775
imp 2776 46
imp 2757 2777
imp 2778 46
+ 2622 133
+ 2638 77
= 2780 2781
+ 2657 138
+ 2675 135
= 2783 2784
imp 2785 46
imp 2782 2786
imp 2787 46
imp 2788 46
imp 2779 2789
imp 2790 46
imp 2791 46
all 2792
imp 2793 46
imp 2794 46
all 2795
imp 2796 46
imp 2797 46
all 2798
imp 2799 46
imp 2800 46
all 2801
imp 2802 46
+ 1810 1820
+ 2804 4
+ 1817 1813
+ 2806 1
= 2805 2807
* 3 89
+ 2809 1017
+ 1818 2810
+ 2811 1820
+ 2812 11
* 10 89
+ 2814 1005
+ 1811 2815
+ 2816 1813
+ 2817 8
= 2813 2818
imp 2819 46
imp 2808 2820
imp 2821 46
* 1 89
+ 2823 1044
+ 1057 1047
+ 2824 2825
+ 2826 174
* 4 89
+ 2828 1036
+ 1066 1039
+ 2829 2830
+ 2831 140
= 2827 2832
+ 1045 1062
* 8 89
+ 2835 1065
+ 2834 2836
+ 2837 2825
+ 2838 179
+ 1037 1053
* 11 89
+ 2841 1056
+ 2840 2842
+ 2843 2830
+ 2844 176
= 2839 2845
imp 2846 46
imp 2833 2847
imp 2848 46
imp 2849 46
imp 2822 2850
imp 2851 46
imp 2852 46
all 2853
imp 2854 46
imp 2855 46
all 2856
imp 2857 46
imp 2858 46
all 2859
imp 2860 46
imp 2861 46
all 2862
imp 2863 46
* 380 380
+ 1009 2865
* 383 378
* 378 383
+ 2867 2868
+ 2866 2869
+ 2870 4
* 380 7
* 7 380
+ 2872 2873
* 378 378
* 383 383
+ 2875 2876
+ 2874 2877
+ 2878 1
= 2871 2879
* 7 378
* 380 383
+ 2881 2882
* 378 7
* 383 380
+ 2884 2885
+ 2883 2886
+ 2887 2869
+ 2888 11
* 380 378
* 7 383
+ 2890 2891
* 383 7
* 378 380
+ 2893 2894
+ 2892 2895
+ 2896 2877
+ 2897 8
= 2889 2898
imp 2899 46
imp 2880 2900
imp 2901 46
+ 2131 215
+ 2139 181
= 2903 2904
+ 2150 220
+ 2160 217
= 2906 2907
imp 2908 46
imp 2905 2909
imp 2910 46
imp 2911 46
imp 2902 2912
imp 2913 46
imp 2914 46
all 2915
imp 2916 46
imp 2917 46
all 2918
imp 2919 46
imp 2920 46
all 2921
imp 2922 46
imp 2923 46
all 2924
imp 2925 46
+ 140 181
* 133 222
+ 2928 1119
* 135 4
* 138 8
+ 2930 2931
+ 2929 2932
+ 2927 2933
+ 174 215
* 77 222
* 133 1
+ 2936 2937
* 138 4
* 135 8
+ 2939 2940
+ 2938 2941
+ 2935 2942
= 2934 2943
+ 176 217
* 133 4
+ 2946 1093
* 138 222
* 135 1
+ 2948 2949
+ 2947 2950
+ 2951 2932
+ 2945 2952
+ 179 220
* 133 8
+ 1111 2955
* 135 222
* 138 1
+ 2957 2958
+ 2956 2959
+ 2960 2941
+ 2954 2961
= 2953 2962
imp 2963 46
imp 2944 2964
imp 2965 46
imp 2966 46
imp 2926 2967
imp 2968 46
imp 2969 46
imp 2864 2970
imp 2971 46
imp 2972 46
imp 2803 2973
imp 2974 46
imp 2975 46
imp 2740 2976
imp 2977 46
imp 2978 46
imp 2705 2979
imp 2980 46
imp 2981 46
imp 2608 2982
imp 2983 46
imp 2984 46
imp 2587 2985
imp 2986 46
imp 2987 46
imp 2565 2988
imp 2989 46
imp 2990 46
imp 2299 2991
imp 2992 46
imp 2993 46
imp 2543 2994
imp 2995 46
imp 2996 46
imp 2537 2997
imp 2998 46
imp 2999 46
all 3000
imp 3001 46
imp 3002 46
all 3003
imp 3004 46
imp 3005 46
all 3006
imp 3007 46
imp 3008 46
all 3009
imp 3010 46
imp 3011 46
all 3012
imp 3013 46
imp 3014 46
all 3015
imp 3016 46
imp 3017 46
all 3018
imp 3019 46
imp 3020 46
all 3021
imp 3022 46
imp 3023 46
all 3024
imp 3025 46
imp 3026 46
all 3027
imp 3028 46
imp 3029 46
all 3030
imp 3031 46
imp 3032 46
all 3033
imp 3034 46
imp 3035 46
all 3036
imp 3037 46
imp 3038 46
all 3039
imp 3040 46
imp 3041 46
all 3042
imp 3043 46
imp 3044 46
all 3045
imp 3046 46
imp 3047 46
all 3048
imp 3049 46
imp 3050 46
all 3051
imp 3052 46
imp 3053 46
all 3054
imp 3055 46
imp 3056 46
all 3057
imp 3058 46
imp 3059 46
all 3060
imp 3061 46
imp 3062 46
all 3063
imp 3064 46
imp 3065 46
all 3066
imp 3067 46
imp 3068 46
all 3069
imp 3070 46
imp 3071 46
all 3072
imp 3073 46
imp 3074 46
all 3075
imp 3076 46
imp 3077 46
all 3078
imp 3079 46
imp 3080 46
all 3081
imp 3082 46
imp 3083 46
all 3084
imp 3085 46
imp 2512 3086
imp 2350 3087
imp 1823 3088
imp 1808 3089
imp 1773 3090
all 3091
all 3092
all 3093
all 3094
all 3095
all 3096
all 3097
all 3098
all 3099
all 3100
all 3101
all 3102
all 3103
all 3104
all 3105
all 3106
all 3107
all 3108
all 3109
all 3110
all 3111
all 3112
all 3113
all 3114
all 3115
all 3116
all 3117
all 3118
all 3119
all 3120
all 3121
all 3122
all 3123
all 3124
all 3125
all 3126
all 3127
imp 2350 3086
imp 1823 3129
imp 1808 3130
imp 1773 3131
all 3132
all 3133
all 3134
all 3135
all 3136
all 3137
all 3138
all 3139
all 3140
all 3141
all 3142
all 3143
all 3144
all 3145
all 3146
all 3147
all 3148
all 3149
all 3150
all 3151
all 3152
all 3153
all 3154
all 3155
all 3156
all 3157
all 3158
all 3159
all 3160
all 3161
all 3162
all 3163
all 3164
all 3165
all 3166
all 3167
all 3168
imp 3128 3169
imp 1763 3170"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n27
v n3
* 0 1
v n26
v n2
* 3 4
+ 2 5
v n24
v n1
* 7 8
v n25
v n0
* 10 11
+ 9 12
+ 6 13
z
+ 14 15
* 3 1
* 0 4
+ 17 18
* 10 8
* 7 11
+ 20 21
+ 19 22
s 15
+ 23 24
= 16 25
* 0 8
* 3 11
+ 27 28
* 10 1
* 7 4
+ 30 31
+ 29 32
+ 33 13
+ 34 15
* 3 8
* 0 11
+ 36 37
* 7 1
* 10 4
+ 39 40
+ 38 41
+ 42 22
+ 43 15
= 35 44
bot
imp 45 46
imp 26 47
imp 48 46
imp 49 46
all 50
imp 51 46
imp 52 46
all 53
imp 54 46
imp 55 46
all 56
imp 57 46
imp 58 46
all 59
imp 60 46
v n19
* 15 62
s 24
s 64
s 65
s 66
s 67
s 68
s 69
s 70
v n18
* 71 72
+ 63 73
v n17
* 71 75
v n16
* 15 77
+ 76 78
+ 74 79
v n34
v n31
* 15 82
v n30
* 24 84
+ 83 85
v n29
* 15 87
v n28
* 15 89
+ 88 90
+ 86 91
+ 81 92
+ 80 93
* 71 62
* 15 72
+ 95 96
* 15 75
* 71 77
+ 98 99
+ 97 100
v n35
* 24 82
* 15 84
+ 103 104
+ 105 91
+ 102 106
+ 101 107
= 94 108
+ 100 74
+ 110 79
v n32
* 24 89
+ 88 113
+ 83 104
+ 114 115
+ 116 91
+ 112 117
+ 111 118
+ 79 97
+ 120 100
v n33
* 24 87
+ 123 90
+ 124 115
+ 125 91
+ 122 126
+ 121 127
= 119 128
imp 129 46
imp 109 130
imp 131 46
v n15
* 15 133
v n14
* 24 135
+ 134 136
v n13
* 15 138
v n12
* 24 140
+ 139 141
+ 137 142
+ 115 124
+ 81 144
+ 143 145
* 24 133
* 15 135
+ 147 148
* 24 138
* 15 140
+ 150 151
+ 149 152
+ 115 114
+ 102 154
+ 153 155
= 146 156
+ 142 149
+ 158 142
+ 91 86
+ 160 124
+ 112 161
+ 159 162
+ 152 137
+ 164 152
+ 91 105
+ 166 114
+ 122 167
+ 165 168
= 163 169
imp 170 46
imp 157 171
imp 172 46
v n11
* 15 174
v n10
* 24 176
+ 175 177
v n9
* 15 179
v n8
* 24 181
+ 180 182
+ 178 183
+ 105 114
+ 81 185
+ 184 186
* 24 174
* 15 176
+ 188 189
* 24 179
* 15 181
+ 191 192
+ 190 193
+ 86 124
+ 102 195
+ 194 196
= 187 197
+ 183 190
+ 199 183
+ 124 105
+ 201 114
+ 112 202
+ 200 203
+ 193 178
+ 205 193
+ 114 86
+ 207 124
+ 122 208
+ 206 209
= 204 210
imp 211 46
imp 198 212
imp 213 46
v n7
* 15 215
v n6
* 15 217
+ 216 218
v n5
* 65 220
v n4
* 15 222
+ 221 223
+ 219 224
+ 225 3
* 15 220
* 65 222
+ 227 228
+ 219 229
+ 230 0
= 226 231
+ 227 223
* 65 217
+ 216 234
+ 233 235
+ 236 224
+ 237 7
* 65 215
+ 239 218
+ 233 240
+ 241 229
+ 242 10
= 238 243
imp 244 46
imp 232 245
imp 246 46
* 174 174
* 176 176
+ 248 249
* 181 179
* 179 181
+ 251 252
+ 250 253
+ 254 4
* 176 174
* 174 176
+ 256 257
* 179 179
* 181 181
+ 259 260
+ 258 261
+ 262 1
= 255 263
* 174 179
* 176 181
+ 265 266
* 179 174
* 181 176
+ 268 269
+ 267 270
+ 271 253
+ 272 11
* 176 179
* 174 181
+ 274 275
* 181 174
* 179 176
+ 277 278
+ 276 279
+ 280 261
+ 281 8
= 273 282
imp 283 46
imp 264 284
imp 285 46
* 1 174
* 4 176
+ 287 288
* 11 179
* 8 181
+ 290 291
+ 289 292
+ 293 217
* 4 174
* 1 176
+ 295 296
* 8 179
* 11 181
+ 298 299
+ 297 300
+ 301 215
= 294 302
* 1 179
* 4 181
+ 304 305
* 8 174
* 11 176
+ 307 308
+ 306 309
+ 310 292
+ 311 222
* 4 179
* 1 181
+ 313 314
* 11 174
* 8 176
+ 316 317
+ 315 318
+ 319 300
+ 320 220
= 312 321
imp 322 46
imp 303 323
imp 324 46
imp 325 46
imp 286 326
imp 327 46
imp 328 46
all 329
imp 330 46
imp 331 46
all 332
imp 333 46
imp 334 46
all 335
imp 336 46
imp 337 46
all 338
imp 339 46
* 133 174
* 135 176
+ 341 342
* 140 179
* 138 181
+ 344 345
+ 343 346
* 62 347
* 135 174
* 133 176
+ 349 350
* 138 179
* 140 181
+ 352 353
+ 351 354
* 72 355
+ 348 356
* 133 179
* 135 181
+ 358 359
* 138 174
* 140 176
+ 361 362
+ 360 363
+ 364 346
* 77 365
* 135 179
* 133 181
+ 367 368
* 140 174
* 138 176
+ 370 371
+ 369 372
+ 373 354
* 75 374
+ 366 375
+ 357 376
v n22
* 378 1
v n23
* 380 4
+ 379 381
v n21
* 383 8
v n20
* 385 11
+ 384 386
+ 382 387
+ 377 388
* 72 347
* 62 355
+ 390 391
* 75 365
* 77 374
+ 393 394
+ 392 395
* 380 1
* 378 4
+ 397 398
* 385 8
* 383 11
+ 400 401
+ 399 402
+ 396 403
= 389 404
* 62 365
* 72 374
+ 406 407
* 75 347
* 77 355
+ 409 410
+ 408 411
+ 412 376
* 378 8
* 380 11
+ 414 415
* 385 1
* 383 4
+ 417 418
+ 416 419
+ 420 387
+ 413 421
* 72 365
* 62 374
+ 423 424
* 77 347
* 75 355
+ 426 427
+ 425 428
+ 429 395
* 380 8
* 378 11
+ 431 432
* 383 1
* 385 4
+ 434 435
+ 433 436
+ 437 402
+ 430 438
= 422 439
imp 440 46
imp 405 441
imp 442 46
* 15 1
* 24 4
+ 444 445
* 15 8
* 24 11
+ 447 448
+ 446 449
+ 450 72
* 24 1
* 15 4
+ 452 453
* 24 8
* 15 11
+ 455 456
+ 454 457
+ 458 62
= 451 459
+ 449 454
+ 461 449
+ 462 77
+ 457 446
+ 464 457
+ 465 75
= 463 466
imp 467 46
imp 460 468
imp 469 46
imp 470 46
all 471
imp 472 46
imp 473 46
all 474
imp 475 46
imp 476 46
all 477
imp 478 46
imp 479 46
all 480
imp 481 46
imp 482 46
+ 450 135
+ 458 133
= 484 485
+ 462 140
+ 465 138
= 487 488
imp 489 46
imp 486 490
imp 491 46
imp 492 46
all 493
imp 494 46
imp 495 46
all 496
imp 497 46
imp 498 46
all 499
imp 500 46
imp 501 46
all 502
imp 503 46
imp 504 46
* 215 0
* 217 3
+ 506 507
* 222 10
* 220 7
+ 509 510
+ 508 511
* 1 380
* 4 378
+ 513 514
* 11 383
* 8 385
+ 516 517
+ 515 518
+ 512 519
+ 520 15
* 217 0
* 215 3
+ 522 523
* 220 10
* 222 7
+ 525 526
+ 524 527
* 4 380
* 1 378
+ 529 530
* 8 383
* 11 385
+ 532 533
+ 531 534
+ 528 535
+ 536 24
= 521 537
* 215 10
* 217 7
+ 539 540
* 220 0
* 222 3
+ 542 543
+ 541 544
+ 545 511
* 1 383
* 4 385
+ 547 548
* 8 380
* 11 378
+ 550 551
+ 549 552
+ 553 518
+ 546 554
+ 555 15
* 217 10
* 215 7
+ 557 558
* 222 0
* 220 3
+ 560 561
+ 559 562
+ 563 527
* 4 383
* 1 385
+ 565 566
* 11 380
* 8 378
+ 568 569
+ 567 570
+ 571 534
+ 564 572
+ 573 15
= 556 574
imp 575 46
imp 538 576
imp 577 46
imp 578 46
all 579
imp 580 46
imp 581 46
all 582
imp 583 46
imp 584 46
all 585
imp 586 46
imp 587 46
all 588
imp 589 46
imp 590 46
all 591
imp 592 46
imp 593 46
all 594
imp 595 46
imp 596 46
all 597
imp 598 46
imp 599 46
all 600
imp 601 46
* 1 62
* 4 72
+ 603 604
* 11 75
* 8 77
+ 606 607
+ 605 608
+ 512 609
+ 610 15
* 4 62
* 1 72
+ 612 613
* 8 75
* 11 77
+ 615 616
+ 614 617
+ 528 618
+ 619 24
= 611 620
* 1 75
* 4 77
+ 622 623
* 8 62
* 11 72
+ 625 626
+ 624 627
+ 628 608
+ 546 629
+ 630 15
* 4 75
* 1 77
+ 632 633
* 11 62
* 8 72
+ 635 636
+ 634 637
+ 638 617
+ 564 639
+ 640 15
= 631 641
imp 642 46
imp 621 643
imp 644 46
imp 645 46
all 646
imp 647 46
imp 648 46
all 649
imp 650 46
imp 651 46
all 652
imp 653 46
imp 654 46
all 655
imp 656 46
imp 657 46
all 658
imp 659 46
imp 660 46
all 661
imp 662 46
imp 663 46
all 664
imp 665 46
imp 666 46
all 667
imp 668 46
* 215 380
* 217 378
+ 670 671
* 222 383
* 220 385
+ 673 674
+ 672 675
+ 676 609
+ 677 15
* 217 380
* 215 378
+ 679 680
* 220 383
* 222 385
+ 682 683
+ 681 684
+ 685 618
+ 686 24
= 678 687
* 215 383
* 217 385
+ 689 690
* 220 380
* 222 378
+ 692 693
+ 691 694
+ 695 675
+ 696 629
+ 697 15
* 217 383
* 215 385
+ 699 700
* 222 380
* 220 378
+ 702 703
+ 701 704
+ 705 684
+ 706 639
+ 707 15
= 698 708
imp 709 46
imp 688 710
imp 711 46
imp 712 46
all 713
imp 714 46
imp 715 46
all 716
imp 717 46
imp 718 46
all 719
imp 720 46
imp 721 46
all 722
imp 723 46
imp 724 46
all 725
imp 726 46
imp 727 46
all 728
imp 729 46
imp 730 46
all 731
imp 732 46
imp 733 46
all 734
imp 735 46
+ 62 15
+ 72 15
= 737 738
+ 75 15
+ 77 15
= 740 741
imp 742 46
imp 739 743
imp 744 46
imp 745 46
+ 133 15
+ 135 15
= 747 748
+ 138 15
+ 140 15
= 750 751
imp 752 46
imp 749 753
imp 754 46
imp 755 46
+ 174 15
+ 176 15
= 757 758
+ 179 15
+ 181 15
= 760 761
imp 762 46
imp 759 763
imp 764 46
imp 765 46
imp 766 46
imp 756 767
imp 768 46
imp 769 46
imp 746 770
imp 771 46
imp 772 46
imp 736 773
imp 774 46
imp 775 46
imp 669 776
imp 777 46
imp 778 46
imp 602 779
imp 780 46
imp 781 46
imp 505 782
imp 783 46
imp 784 46
imp 483 785
imp 786 46
imp 787 46
imp 443 788
imp 789 46
imp 790 46
imp 340 791
imp 792 46
imp 793 46
imp 247 794
imp 795 46
imp 796 46
imp 214 797
imp 798 46
imp 799 46
imp 173 800
imp 801 46
imp 802 46
imp 132 803
imp 804 46
v n39
* 806 806
v n38
* 808 808
+ 807 809
v n36
v n37
* 811 812
* 812 811
+ 813 814
+ 810 815
+ 816 4
* 808 806
* 806 808
+ 818 819
* 812 812
* 811 811
+ 821 822
+ 820 823
+ 824 1
= 817 825
* 806 812
* 808 811
+ 827 828
* 812 806
* 811 808
+ 830 831
+ 829 832
+ 833 815
+ 834 11
* 808 812
* 806 811
+ 836 837
* 811 806
* 812 808
+ 839 840
+ 838 841
+ 842 823
+ 843 8
= 835 844
imp 845 46
imp 826 846
imp 847 46
* 1 806
* 4 808
+ 849 850
* 11 812
* 8 811
+ 852 853
+ 851 854
+ 855 81
* 4 806
* 1 808
+ 857 858
* 8 812
* 11 811
+ 860 861
+ 859 862
+ 863 102
= 856 864
* 1 812
* 4 811
+ 866 867
* 8 806
* 11 808
+ 869 870
+ 868 871
+ 872 854
+ 873 112
* 4 812
* 1 811
+ 875 876
* 11 806
* 8 808
+ 878 879
+ 877 880
+ 881 862
+ 882 122
= 874 883
imp 884 46
imp 865 885
imp 886 46
imp 887 46
imp 848 888
imp 889 46
imp 890 46
all 891
imp 892 46
imp 893 46
all 894
imp 895 46
imp 896 46
all 897
imp 898 46
imp 899 46
all 900
imp 901 46
* 82 1
* 84 4
+ 903 904
* 89 8
* 87 11
+ 906 907
+ 905 908
+ 909 15
* 84 1
* 82 4
+ 911 912
* 87 8
* 89 11
+ 914 915
+ 913 916
+ 917 24
= 910 918
* 82 8
* 84 11
+ 920 921
* 87 1
* 89 4
+ 923 924
+ 922 925
+ 926 908
+ 927 15
* 84 8
* 82 11
+ 929 930
* 89 1
* 87 4
+ 932 933
+ 931 934
+ 935 916
+ 936 15
= 928 937
imp 938 46
imp 919 939
imp 940 46
imp 941 46
all 942
imp 943 46
imp 944 46
all 945
imp 946 46
imp 947 46
all 948
imp 949 46
imp 950 46
all 951
imp 952 46
* 82 0
* 84 3
+ 954 955
* 89 10
* 87 7
+ 957 958
+ 956 959
v n54
+ 960 961
* 84 0
* 82 3
+ 963 964
* 87 10
* 89 7
+ 966 967
+ 965 968
v n55
+ 969 970
= 962 971
* 82 10
* 84 7
+ 973 974
* 87 0
* 89 3
+ 976 977
+ 975 978
+ 979 959
v n52
+ 980 981
* 84 10
* 82 7
+ 983 984
* 89 0
* 87 3
+ 986 987
+ 985 988
+ 989 968
v n53
+ 990 991
= 982 992
imp 993 46
imp 972 994
imp 995 46
* 0 0
* 3 3
+ 997 998
* 7 10
* 10 7
+ 1000 1001
+ 999 1002
+ 1003 4
* 3 0
* 0 3
+ 1005 1006
* 10 10
* 7 7
+ 1008 1009
+ 1007 1010
+ 1011 1
= 1004 1012
* 0 10
* 3 7
+ 1014 1015
* 10 0
* 7 3
+ 1017 1018
+ 1016 1019
+ 1020 1002
+ 1021 11
* 3 10
* 0 7
+ 1023 1024
* 7 0
* 10 3
+ 1026 1027
+ 1025 1028
+ 1029 1010
+ 1030 8
= 1022 1031
imp 1032 46
imp 1013 1033
imp 1034 46
* 1 0
* 4 3
+ 1036 1037
* 11 10
* 8 7
+ 1039 1040
+ 1038 1041
+ 1042 378
* 4 0
* 1 3
+ 1044 1045
* 8 10
* 11 7
+ 1047 1048
+ 1046 1049
+ 1050 380
= 1043 1051
* 1 10
* 4 7
+ 1053 1054
* 8 0
* 11 3
+ 1056 1057
+ 1055 1058
+ 1059 1041
+ 1060 385
* 4 10
* 1 7
+ 1062 1063
* 11 0
* 8 3
+ 1065 1066
+ 1064 1067
+ 1068 1049
+ 1069 383
= 1061 1070
imp 1071 46
imp 1052 1072
imp 1073 46
imp 1074 46
imp 1035 1075
imp 1076 46
imp 1077 46
all 1078
imp 1079 46
imp 1080 46
all 1081
imp 1082 46
imp 1083 46
all 1084
imp 1085 46
imp 1086 46
all 1087
imp 1088 46
* 62 1
* 72 4
+ 1090 1091
* 77 8
* 75 11
+ 1093 1094
+ 1092 1095
+ 1096 15
* 72 1
* 62 4
+ 1098 1099
* 75 8
* 77 11
+ 1101 1102
+ 1100 1103
+ 1104 24
= 1097 1105
* 62 8
* 72 11
+ 1107 1108
* 75 1
* 77 4
+ 1110 1111
+ 1109 1112
+ 1113 1095
+ 1114 15
* 72 8
* 62 11
+ 1116 1117
* 77 1
* 75 4
+ 1119 1120
+ 1118 1121
+ 1122 1103
+ 1123 15
= 1115 1124
imp 1125 46
imp 1106 1126
imp 1127 46
imp 1128 46
all 1129
imp 1130 46
imp 1131 46
all 1132
imp 1133 46
imp 1134 46
all 1135
imp 1136 46
imp 1137 46
all 1138
imp 1139 46
* 62 133
* 72 135
+ 1141 1142
* 77 138
* 75 140
+ 1144 1145
+ 1143 1146
v n50
+ 1147 1148
* 72 133
* 62 135
+ 1150 1151
* 75 138
* 77 140
+ 1153 1154
+ 1152 1155
v n51
+ 1156 1157
= 1149 1158
* 62 138
* 72 140
+ 1160 1161
* 75 133
* 77 135
+ 1163 1164
+ 1162 1165
+ 1166 1146
v n48
+ 1167 1168
* 72 138
* 62 140
+ 1170 1171
* 77 133
* 75 135
+ 1173 1174
+ 1172 1175
+ 1176 1155
v n49
+ 1177 1178
= 1169 1179
imp 1180 46
imp 1159 1181
imp 1182 46
* 133 133
* 135 135
+ 1184 1185
* 140 138
* 138 140
+ 1187 1188
+ 1186 1189
+ 1190 4
* 135 133
* 133 135
+ 1192 1193
* 138 138
* 140 140
+ 1195 1196
+ 1194 1197
+ 1198 1
= 1191 1199
* 133 138
* 135 140
+ 1201 1202
* 138 133
* 140 135
+ 1204 1205
+ 1203 1206
+ 1207 1189
+ 1208 11
* 135 138
* 133 140
+ 1210 1211
* 140 133
* 138 135
+ 1213 1214
+ 1212 1215
+ 1216 1197
+ 1217 8
= 1209 1218
imp 1219 46
imp 1200 1220
imp 1221 46
* 1 133
* 4 135
+ 1223 1224
* 11 138
* 8 140
+ 1226 1227
+ 1225 1228
+ 1229 176
* 4 133
* 1 135
+ 1231 1232
* 8 138
* 11 140
+ 1234 1235
+ 1233 1236
+ 1237 174
= 1230 1238
* 1 138
* 4 140
+ 1240 1241
* 8 133
* 11 135
+ 1243 1244
+ 1242 1245
+ 1246 1228
+ 1247 181
* 4 138
* 1 140
+ 1249 1250
* 11 133
* 8 135
+ 1252 1253
+ 1251 1254
+ 1255 1236
+ 1256 179
= 1248 1257
imp 1258 46
imp 1239 1259
imp 1260 46
imp 1261 46
imp 1222 1262
imp 1263 46
imp 1264 46
all 1265
imp 1266 46
imp 1267 46
all 1268
imp 1269 46
imp 1270 46
all 1271
imp 1272 46
imp 1273 46
all 1274
imp 1275 46
* 215 1
* 217 4
+ 1277 1278
* 222 8
* 220 11
+ 1280 1281
+ 1279 1282
+ 1283 15
* 217 1
* 215 4
+ 1285 1286
* 220 8
* 222 11
+ 1288 1289
+ 1287 1290
+ 1291 24
= 1284 1292
* 215 8
* 217 11
+ 1294 1295
* 220 1
* 222 4
+ 1297 1298
+ 1296 1299
+ 1300 1282
+ 1301 15
* 217 8
* 215 11
+ 1303 1304
* 222 1
* 220 4
+ 1306 1307
+ 1305 1308
+ 1309 1290
+ 1310 15
= 1302 1311
imp 1312 46
imp 1293 1313
imp 1314 46
imp 1315 46
all 1316
imp 1317 46
imp 1318 46
all 1319
imp 1320 46
imp 1321 46
all 1322
imp 1323 46
imp 1324 46
all 1325
imp 1326 46
v n46
+ 1283 1328
v n47
+ 1291 1330
= 1329 1331
v n44
+ 1301 1333
v n45
+ 1310 1335
= 1334 1336
imp 1337 46
imp 1332 1338
imp 1339 46
+ 102 15
+ 81 15
= 1341 1342
+ 122 15
+ 112 15
= 1344 1345
imp 1346 46
imp 1343 1347
imp 1348 46
imp 1349 46
+ 450 3
+ 458 0
= 1351 1352
+ 462 7
+ 465 10
= 1354 1355
imp 1356 46
imp 1353 1357
imp 1358 46
imp 1359 46
all 1360
imp 1361 46
imp 1362 46
all 1363
imp 1364 46
imp 1365 46
all 1366
imp 1367 46
imp 1368 46
all 1369
imp 1370 46
imp 1371 46
* 215 82
* 217 84
+ 1373 1374
* 222 87
* 220 89
+ 1376 1377
+ 1375 1378
+ 1379 609
+ 1380 15
* 217 82
* 215 84
+ 1382 1383
* 220 87
* 222 89
+ 1385 1386
+ 1384 1387
+ 1388 618
+ 1389 24
= 1381 1390
* 215 87
* 217 89
+ 1392 1393
* 220 82
* 222 84
+ 1395 1396
+ 1394 1397
+ 1398 1378
+ 1399 629
+ 1400 15
* 217 87
* 215 89
+ 1402 1403
* 222 82
* 220 84
+ 1405 1406
+ 1404 1407
+ 1408 1387
+ 1409 639
+ 1410 15
= 1401 1411
imp 1412 46
imp 1391 1413
imp 1414 46
imp 1415 46
all 1416
imp 1417 46
imp 1418 46
all 1419
imp 1420 46
imp 1421 46
all 1422
imp 1423 46
imp 1424 46
all 1425
imp 1426 46
imp 1427 46
all 1428
imp 1429 46
imp 1430 46
all 1431
imp 1432 46
imp 1433 46
all 1434
imp 1435 46
imp 1436 46
all 1437
imp 1438 46
+ 134 148
+ 1440 142
* 1441 62
+ 1440 152
* 1443 72
+ 1442 1444
+ 139 151
+ 1446 137
+ 1447 152
* 1448 75
+ 1446 149
+ 1450 142
* 1451 77
+ 1449 1452
+ 1445 1453
+ 446 457
* 1455 215
+ 454 449
* 1457 217
+ 1456 1458
+ 457 454
+ 1460 449
* 1461 220
+ 449 446
+ 1463 457
* 1464 222
+ 1462 1465
+ 1459 1466
+ 1454 1467
* 65 82
+ 1469 104
* 68 89
+ 88 1471
+ 1470 1472
* 0 1473
* 65 84
+ 83 1475
* 68 87
+ 1477 90
+ 1476 1478
* 3 1479
+ 1474 1480
* 65 87
+ 1482 90
* 68 82
+ 1484 104
+ 1483 1485
+ 1486 1472
* 7 1487
* 65 89
+ 88 1489
* 68 84
+ 83 1491
+ 1490 1492
+ 1493 1478
* 10 1494
+ 1488 1495
+ 1481 1496
+ 1468 1497
* 1443 62
* 1441 72
+ 1499 1500
* 1451 75
* 1448 77
+ 1502 1503
+ 1501 1504
* 1457 215
* 1455 217
+ 1506 1507
* 1464 220
* 1461 222
+ 1509 1510
+ 1508 1511
+ 1505 1512
* 3 1473
* 0 1479
+ 1514 1515
* 10 1487
* 7 1494
+ 1517 1518
+ 1516 1519
+ 1513 1520
= 1498 1521
* 1441 75
* 1443 77
+ 1523 1524
* 1451 62
* 1448 72
+ 1526 1527
+ 1525 1528
+ 1529 1453
* 1455 220
* 1457 222
+ 1531 1532
* 1464 215
* 1461 217
+ 1534 1535
+ 1533 1536
+ 1537 1466
+ 1530 1538
* 0 1487
* 3 1494
+ 1540 1541
* 10 1473
* 7 1479
+ 1543 1544
+ 1542 1545
+ 1546 1496
+ 1539 1547
* 1443 75
* 1441 77
+ 1549 1550
* 1448 62
* 1451 72
+ 1552 1553
+ 1551 1554
+ 1555 1504
* 1457 220
* 1455 222
+ 1557 1558
* 1461 215
* 1464 217
+ 1560 1561
+ 1559 1562
+ 1563 1511
+ 1556 1564
* 3 1487
* 0 1494
+ 1566 1567
* 7 1473
* 10 1479
+ 1569 1570
+ 1568 1571
+ 1572 1519
+ 1565 1573
= 1548 1574
imp 1575 46
imp 1522 1576
imp 1577 46
imp 1578 46
imp 1439 1579
imp 1580 46
imp 1581 46
imp 505 1582
imp 1583 46
imp 1584 46
imp 1372 1585
imp 1586 46
imp 1587 46
imp 1350 1588
imp 1589 46
imp 1590 46
imp 1340 1591
imp 1592 46
imp 1593 46
imp 1327 1594
imp 1595 46
imp 1596 46
imp 1276 1597
imp 1598 46
imp 1599 46
imp 1183 1600
imp 1601 46
imp 1602 46
imp 1140 1603
imp 1604 46
imp 1605 46
imp 1089 1606
imp 1607 46
imp 1608 46
imp 996 1609
imp 1610 46
imp 1611 46
imp 953 1612
imp 1613 46
imp 1614 46
imp 902 1615
imp 1616 46
imp 1617 46
all 1618
imp 1619 46
imp 1620 46
all 1621
imp 1622 46
imp 1623 46
all 1624
imp 1625 46
imp 1626 46
all 1627
imp 1628 46
imp 1629 46
all 1630
imp 1631 46
imp 1632 46
all 1633
imp 1634 46
imp 1635 46
all 1636
imp 1637 46
imp 1638 46
all 1639
imp 1640 46
imp 1641 46
all 1642
imp 1643 46
imp 1644 46
all 1645
imp 1646 46
imp 1647 46
all 1648
imp 1649 46
imp 1650 46
all 1651
imp 1652 46
imp 1653 46
all 1654
imp 1655 46
imp 1656 46
all 1657
imp 1658 46
imp 1659 46
all 1660
imp 1661 46
imp 1662 46
all 1663
imp 1664 46
imp 1665 46
all 1666
imp 1667 46
imp 1668 46
all 1669
imp 1670 46
imp 1671 46
all 1672
imp 1673 46
imp 1674 46
all 1675
imp 1676 46
imp 1677 46
all 1678
imp 1679 46
imp 1680 46
all 1681
imp 1682 46
imp 1683 46
all 1684
imp 1685 46
imp 1686 46
all 1687
imp 1688 46
imp 1689 46
all 1690
imp 1691 46
imp 1692 46
all 1693
imp 1694 46
imp 1695 46
all 1696
imp 1697 46
imp 1698 46
all 1699
imp 1700 46
imp 1701 46
all 1702
imp 1703 46
imp 1704 46
all 1705
imp 1706 46
imp 1707 46
all 1708
imp 1709 46
imp 1710 46
all 1711
imp 1712 46
imp 1713 46
all 1714
imp 1715 46
imp 1716 46
all 1717
imp 1718 46
imp 1719 46
all 1720
imp 1721 46
imp 1722 46
all 1723
imp 1724 46
imp 805 1725
imp 61 1726
all 1727
all 1728
all 1729
all 1730
all 1731
all 1732
all 1733
all 1734
all 1735
all 1736
all 1737
all 1738
all 1739
all 1740
all 1741
all 1742
all 1743
all 1744
all 1745
all 1746
all 1747
all 1748
all 1749
all 1750
all 1751
all 1752
all 1753
all 1754
all 1755
all 1756
all 1757
all 1758
all 1759
all 1760
all 1761
all 1762
imp 1763 1763
+ 89 15
+ 0 15
= 1765 1766
+ 3 15
+ 10 15
= 1768 1769
imp 1770 46
imp 1767 1771
imp 1772 46
imp 1773 46
+ 932 18
+ 20 28
+ 1775 1776
+ 1777 15
+ 2 924
+ 36 12
+ 1779 1780
+ 1781 24
= 1778 1782
+ 906 37
+ 17 40
+ 1784 1785
+ 1786 1776
+ 1787 15
+ 27 915
+ 30 5
+ 1789 1790
+ 1791 1780
+ 1792 15
= 1788 1793
imp 1794 46
imp 1783 1795
imp 1796 46
imp 1797 46
all 1798
imp 1799 46
imp 1800 46
all 1801
imp 1802 46
imp 1803 46
all 1804
imp 1805 46
imp 1806 46
all 1807
imp 1808 46
* 89 89
+ 1810 997
+ 1006 957
+ 1811 1812
+ 998 1008
+ 1813 1814
+ 1815 15
* 0 89
+ 1817 986
+ 977 1014
+ 1818 1819
+ 1027 1023
+ 1820 1821
+ 1822 11
= 1816 1823
* 15 385
+ 1825 95
+ 73 98
+ 1826 1827
* 15 112
+ 1829 103
+ 104 88
+ 1830 1831
+ 102 1832
+ 1828 1833
* 71 385
+ 1835 63
+ 96 76
+ 1836 1837
* 24 112
+ 1839 83
+ 1840 1831
+ 811 1841
+ 1838 1842
= 1834 1843
+ 1837 1826
+ 1845 1827
+ 104 123
+ 1829 83
+ 1847 1848
+ 1849 1831
+ 122 1850
+ 1846 1851
+ 1827 1836
+ 1853 1837
+ 85 88
+ 1855 1848
+ 1856 1831
+ 81 1857
+ 1854 1858
= 1852 1859
imp 1860 46
imp 1844 1861
imp 1862 46
+ 78 147
+ 148 150
+ 1864 1865
+ 1848 1855
+ 102 1867
+ 1866 1868
* 24 77
+ 1870 134
+ 136 139
+ 1871 1872
+ 1848 1847
+ 811 1874
+ 1873 1875
= 1869 1876
+ 1865 1871
+ 1878 1865
+ 1831 1830
+ 1880 1855
+ 122 1881
+ 1879 1882
+ 1872 1864
+ 1884 1872
+ 1831 1840
+ 1886 1847
+ 81 1887
+ 1885 1888
= 1883 1889
imp 1890 46
imp 1877 1891
imp 1892 46
+ 151 188
+ 189 191
+ 1894 1895
+ 1840 1847
+ 102 1897
+ 1896 1898
+ 141 175
+ 177 180
+ 1900 1901
+ 1830 1855
+ 811 1903
+ 1902 1904
= 1899 1905
+ 1895 1900
+ 1907 1895
+ 1855 1840
+ 1909 1847
+ 122 1910
+ 1908 1911
+ 1901 1894
+ 1913 1901
+ 1847 1830
+ 1915 1855
+ 81 1916
+ 1914 1917
= 1912 1918
imp 1919 46
imp 1906 1920
imp 1921 46
+ 192 216
+ 234 227
+ 1923 1924
+ 1925 0
+ 218 221
+ 1923 1927
+ 1928 89
= 1926 1929
+ 218 227
+ 192 239
+ 1931 1932
+ 1933 1924
+ 1934 10
* 65 181
+ 1936 216
+ 1931 1937
+ 1938 1927
+ 1939 3
= 1935 1940
imp 1941 46
imp 1930 1942
imp 1943 46
+ 1196 248
+ 278 274
+ 1945 1946
+ 1947 4
* 174 140
+ 1949 370
+ 249 259
+ 1950 1951
+ 1952 1
= 1948 1953
+ 362 265
* 176 140
+ 1956 268
+ 1955 1957
+ 1958 1946
+ 1959 11
+ 257 344
* 179 140
+ 1962 256
+ 1961 1963
+ 1964 1951
+ 1965 8
= 1960 1966
imp 1967 46
imp 1954 1968
imp 1969 46
+ 1250 295
+ 308 298
+ 1971 1972
+ 1973 215
+ 1241 287
+ 317 290
+ 1975 1976
+ 1977 181
= 1974 1978
+ 296 313
+ 1227 316
+ 1980 1981
+ 1982 1972
+ 1983 220
+ 288 304
+ 1235 307
+ 1985 1986
+ 1987 1976
+ 1988 217
= 1984 1989
imp 1990 46
imp 1979 1991
imp 1992 46
imp 1993 46
imp 1970 1994
imp 1995 46
imp 1996 46
all 1997
imp 1998 46
imp 1999 46
all 2000
imp 2001 46
imp 2002 46
all 2003
imp 2004 46
imp 2005 46
all 2006
imp 2007 46
+ 1154 341
+ 371 367
+ 2009 2010
* 385 2011
* 77 174
+ 1211 2013
+ 342 352
+ 2014 2015
* 62 2016
+ 2012 2017
* 77 176
+ 2019 358
+ 1202 361
+ 2020 2021
+ 2022 2010
* 75 2023
* 77 179
+ 350 2025
+ 1188 349
+ 2026 2027
+ 2028 2015
* 72 2029
+ 2024 2030
+ 2018 2031
* 380 222
+ 2033 39
+ 398 384
+ 2034 2035
+ 2032 2036
* 62 2011
* 385 2016
+ 2038 2039
* 72 2023
* 75 2029
+ 2041 2042
+ 2040 2043
* 7 222
+ 2045 397
+ 418 414
+ 2046 2047
+ 2044 2048
= 2037 2049
* 385 2023
* 62 2029
+ 2051 2052
* 72 2011
* 75 2016
+ 2054 2055
+ 2053 2056
+ 2057 2031
+ 381 9
* 383 222
+ 2060 379
+ 2059 2061
+ 2062 2035
+ 2058 2063
* 62 2023
* 385 2029
+ 2065 2066
* 75 2011
* 72 2016
+ 2068 2069
+ 2067 2070
+ 2071 2043
+ 31 431
* 378 222
+ 2074 434
+ 2073 2075
+ 2076 2047
+ 2072 2077
= 2064 2078
imp 2079 46
imp 2050 2080
imp 2081 46
+ 450 62
+ 458 385
= 2083 2084
+ 462 75
+ 465 72
= 2086 2087
imp 2088 46
imp 2085 2089
imp 2090 46
imp 2091 46
all 2092
imp 2093 46
imp 2094 46
all 2095
imp 2096 46
imp 2097 46
all 2098
imp 2099 46
imp 2100 46
all 2101
imp 2102 46
imp 2103 46
+ 450 133
+ 458 77
= 2105 2106
+ 462 138
+ 465 135
= 2108 2109
imp 2110 46
imp 2107 2111
imp 2112 46
imp 2113 46
all 2114
imp 2115 46
imp 2116 46
all 2117
imp 2118 46
imp 2119 46
all 2120
imp 2121 46
imp 2122 46
all 2123
imp 2124 46
imp 2125 46
+ 1403 522
+ 543 525
+ 2127 2128
+ 1063 529
+ 551 532
+ 2130 2131
+ 2129 2132
+ 2133 15
+ 1393 506
+ 561 509
+ 2135 2136
+ 1054 513
+ 569 516
+ 2138 2139
+ 2137 2140
+ 2141 24
= 2134 2142
+ 523 557
+ 1377 560
+ 2144 2145
+ 2146 2128
+ 530 565
+ 1040 568
+ 2148 2149
+ 2150 2131
+ 2147 2151
+ 2152 15
+ 507 539
+ 1386 542
+ 2154 2155
+ 2156 2136
+ 514 547
+ 1048 550
+ 2158 2159
+ 2160 2139
+ 2157 2161
+ 2162 15
= 2153 2163
imp 2164 46
imp 2143 2165
imp 2166 46
imp 2167 46
all 2168
imp 2169 46
imp 2170 46
all 2171
imp 2172 46
imp 2173 46
all 2174
imp 2175 46
imp 2176 46
all 2177
imp 2178 46
imp 2179 46
all 2180
imp 2181 46
imp 2182 46
all 2183
imp 2184 46
imp 2185 46
all 2186
imp 2187 46
imp 2188 46
all 2189
imp 2190 46
+ 566 612
+ 626 615
+ 2192 2193
+ 2129 2194
+ 2195 15
+ 548 603
+ 636 606
+ 2197 2198
+ 2137 2199
+ 2200 24
= 2196 2201
+ 613 632
+ 517 635
+ 2203 2204
+ 2205 2193
+ 2147 2206
+ 2207 15
+ 604 622
+ 533 625
+ 2209 2210
+ 2211 2198
+ 2157 2212
+ 2213 15
= 2208 2214
imp 2215 46
imp 2202 2216
imp 2217 46
imp 2218 46
all 2219
imp 2220 46
imp 2221 46
all 2222
imp 2223 46
imp 2224 46
all 2225
imp 2226 46
imp 2227 46
all 2228
imp 2229 46
imp 2230 46
all 2231
imp 2232 46
imp 2233 46
all 2234
imp 2235 46
imp 2236 46
all 2237
imp 2238 46
imp 2239 46
all 2240
imp 2241 46
+ 558 679
+ 693 682
+ 2243 2244
+ 2245 2194
+ 2246 15
+ 540 670
+ 703 673
+ 2248 2249
+ 2250 2199
+ 2251 24
= 2247 2252
+ 680 699
+ 510 702
+ 2254 2255
+ 2256 2244
+ 2257 2206
+ 2258 15
+ 671 689
+ 526 692
+ 2260 2261
+ 2262 2249
+ 2263 2212
+ 2264 15
= 2259 2265
imp 2266 46
imp 2253 2267
imp 2268 46
imp 2269 46
all 2270
imp 2271 46
imp 2272 46
all 2273
imp 2274 46
imp 2275 46
all 2276
imp 2277 46
imp 2278 46
all 2279
imp 2280 46
imp 2281 46
all 2282
imp 2283 46
imp 2284 46
all 2285
imp 2286 46
imp 2287 46
all 2288
imp 2289 46
imp 2290 46
all 2291
imp 2292 46
+ 385 15
= 2294 737
= 738 740
imp 2296 46
imp 2295 2297
imp 2298 46
imp 2299 46
= 741 747
= 748 750
imp 2302 46
imp 2301 2303
imp 2304 46
imp 2305 46
= 751 757
= 758 760
imp 2308 46
imp 2307 2309
imp 2310 46
imp 2311 46
imp 2312 46
imp 2306 2313
imp 2314 46
imp 2315 46
imp 2300 2316
imp 2317 46
imp 2318 46
imp 2293 2319
imp 2320 46
imp 2321 46
imp 2242 2322
imp 2323 46
imp 2324 46
imp 2191 2325
imp 2326 46
imp 2327 46
imp 2126 2328
imp 2329 46
imp 2330 46
imp 2104 2331
imp 2332 46
imp 2333 46
imp 2082 2334
imp 2335 46
imp 2336 46
imp 2008 2337
imp 2338 46
imp 2339 46
imp 1944 2340
imp 2341 46
imp 2342 46
imp 1922 2343
imp 2344 46
imp 2345 46
imp 1893 2346
imp 2347 46
imp 2348 46
imp 1863 2349
imp 2350 46
+ 960 970
v n56
+ 969 2353
= 2352 2354
+ 980 991
+ 990 961
= 2356 2357
imp 2358 46
imp 2355 2359
imp 2360 46
+ 1147 1157
+ 1156 981
= 2362 2363
+ 1167 1178
+ 1177 1148
= 2365 2366
imp 2367 46
imp 2364 2368
imp 2369 46
+ 1283 1330
+ 1291 1168
= 2371 2372
+ 1301 1335
+ 1310 1328
= 2374 2375
imp 2376 46
imp 2373 2377
imp 2378 46
imp 2379 1591
imp 2380 46
imp 2381 46
imp 1327 2382
imp 2383 46
imp 2384 46
imp 1276 2385
imp 2386 46
imp 2387 46
imp 2370 2388
imp 2389 46
imp 2390 46
imp 1140 2391
imp 2392 46
imp 2393 46
imp 1089 2394
imp 2395 46
imp 2396 46
imp 2361 2397
imp 2398 46
imp 2399 46
imp 953 2400
imp 2401 46
imp 2402 46
imp 902 2403
imp 2404 46
imp 2405 46
all 2406
imp 2407 46
imp 2408 46
all 2409
imp 2410 46
imp 2411 46
all 2412
imp 2413 46
imp 2414 46
all 2415
imp 2416 46
imp 2417 46
all 2418
imp 2419 46
imp 2420 46
all 2421
imp 2422 46
imp 2423 46
all 2424
imp 2425 46
imp 2426 46
all 2427
imp 2428 46
imp 2429 46
all 2430
imp 2431 46
imp 2432 46
all 2433
imp 2434 46
imp 2435 46
all 2436
imp 2437 46
imp 2438 46
all 2439
imp 2440 46
imp 2441 46
all 2442
imp 2443 46
imp 2444 46
all 2445
imp 2446 46
imp 2447 46
all 2448
imp 2449 46
imp 2450 46
all 2451
imp 2452 46
imp 2453 46
all 2454
imp 2455 46
imp 2456 46
all 2457
imp 2458 46
imp 2459 46
all 2460
imp 2461 46
imp 2462 46
all 2463
imp 2464 46
imp 2465 46
all 2466
imp 2467 46
imp 2468 46
all 2469
imp 2470 46
imp 2471 46
all 2472
imp 2473 46
imp 2474 46
all 2475
imp 2476 46
imp 2477 46
all 2478
imp 2479 46
imp 2480 46
all 2481
imp 2482 46
imp 2483 46
all 2484
imp 2485 46
imp 2486 46
all 2487
imp 2488 46
imp 2489 46
all 2490
imp 2491 46
imp 2492 46
all 2493
imp 2494 46
imp 2495 46
all 2496
imp 2497 46
imp 2498 46
all 2499
imp 2500 46
imp 2501 46
all 2502
imp 2503 46
imp 2504 46
all 2505
imp 2506 46
imp 2507 46
all 2508
imp 2509 46
imp 2510 46
all 2511
imp 2512 46
* 385 385
* 62 62
+ 2514 2515
* 62 72
* 385 75
+ 2517 2518
+ 2516 2519
* 72 72
* 75 75
+ 2521 2522
+ 2520 2523
+ 2524 15
* 62 385
* 385 62
+ 2526 2527
* 385 72
* 62 75
+ 2529 2530
+ 2528 2531
* 75 72
* 72 75
+ 2533 2534
+ 2532 2535
+ 2536 11
= 2525 2537
s 8
+ 2539 11
= 2540 84
imp 2541 46
all 2542
imp 2543 46
+ 450 82
+ 458 112
= 2545 2546
+ 462 87
+ 465 84
= 2548 2549
imp 2550 46
imp 2547 2551
imp 2552 46
imp 2553 46
all 2554
imp 2555 46
imp 2556 46
all 2557
imp 2558 46
imp 2559 46
all 2560
imp 2561 46
imp 2562 46
all 2563
imp 2564 46
imp 2565 46
+ 450 0
+ 458 89
= 2567 2568
+ 462 10
+ 465 3
= 2570 2571
imp 2572 46
imp 2569 2573
imp 2574 46
imp 2575 46
all 2576
imp 2577 46
imp 2578 46
all 2579
imp 2580 46
imp 2581 46
all 2582
imp 2583 46
imp 2584 46
all 2585
imp 2586 46
imp 2587 46
+ 450 380
+ 458 7
= 2589 2590
+ 462 383
+ 465 378
= 2592 2593
imp 2594 46
imp 2591 2595
imp 2596 46
imp 2597 46
all 2598
imp 2599 46
imp 2600 46
all 2601
imp 2602 46
imp 2603 46
all 2604
imp 2605 46
imp 2606 46
all 2607
imp 2608 46
* 215 811
* 217 102
+ 2610 2611
* 222 81
* 220 122
+ 2613 2614
+ 2612 2615
* 1 112
* 4 82
+ 2617 2618
* 11 84
* 8 87
+ 2620 2621
+ 2619 2622
+ 2616 2623
+ 2624 15
* 217 811
* 215 102
+ 2626 2627
* 220 81
* 222 122
+ 2629 2630
+ 2628 2631
* 4 112
* 1 82
+ 2633 2634
* 8 84
* 11 87
+ 2636 2637
+ 2635 2638
+ 2632 2639
+ 2640 24
= 2625 2641
* 215 81
* 217 122
+ 2643 2644
* 220 811
* 222 102
+ 2646 2647
+ 2645 2648
+ 2649 2615
* 1 84
* 4 87
+ 2651 2652
* 8 112
* 11 82
+ 2654 2655
+ 2653 2656
+ 2657 2622
+ 2650 2658
+ 2659 15
* 217 81
* 215 122
+ 2661 2662
* 222 811
* 220 102
+ 2664 2665
+ 2663 2666
+ 2667 2631
* 4 84
* 1 87
+ 2669 2670
* 11 112
* 8 82
+ 2672 2673
+ 2671 2674
+ 2675 2638
+ 2668 2676
+ 2677 15
= 2660 2678
imp 2679 46
imp 2642 2680
imp 2681 46
imp 2682 46
all 2683
imp 2684 46
imp 2685 46
all 2686
imp 2687 46
imp 2688 46
all 2689
imp 2690 46
imp 2691 46
all 2692
imp 2693 46
imp 2694 46
all 2695
imp 2696 46
imp 2697 46
all 2698
imp 2699 46
imp 2700 46
all 2701
imp 2702 46
imp 2703 46
all 2704
imp 2705 46
+ 417 1099
+ 1101 1108
+ 2707 2708
+ 2709 15
+ 1090 435
+ 1116 1094
+ 2711 2712
+ 2713 24
= 2710 2714
+ 400 1117
+ 1098 1120
+ 2716 2717
+ 2718 2708
+ 2719 15
+ 1107 386
+ 1110 1091
+ 2721 2722
+ 2723 2712
+ 2724 15
= 2720 2725
imp 2726 46
imp 2715 2727
imp 2728 46
imp 2729 46
all 2730
imp 2731 46
imp 2732 46
all 2733
imp 2734 46
imp 2735 46
all 2736
imp 2737 46
imp 2738 46
all 2739
imp 2740 46
* 112 112
* 82 82
+ 2742 2743
* 87 84
* 84 87
+ 2745 2746
+ 2744 2747
+ 2748 4
* 82 112
* 112 82
+ 2750 2751
* 84 84
* 87 87
+ 2753 2754
+ 2752 2755
+ 2756 1
= 2749 2757
* 112 84
* 82 87
+ 2759 2760
* 84 112
* 87 82
+ 2762 2763
+ 2761 2764
+ 2765 2747
+ 2766 11
* 82 84
* 112 87
+ 2768 2769
* 87 112
* 84 82
+ 2771 2772
+ 2770 2773
+ 2774 2755
+ 2775 8
= 2767 2776
imp 2777 46
imp 2758 2778
imp 2779 46
+ 2623 133
+ 2639 77
= 2781 2782
+ 2658 138
+ 2676 135
= 2784 2785
imp 2786 46
imp 2783 2787
imp 2788 46
imp 2789 46
imp 2780 2790
imp 2791 46
imp 2792 46
all 2793
imp 2794 46
imp 2795 46
all 2796
imp 2797 46
imp 2798 46
all 2799
imp 2800 46
imp 2801 46
all 2802
imp 2803 46
+ 1811 1821
+ 2805 4
+ 1818 1814
+ 2807 1
= 2806 2808
* 3 89
+ 2810 1017
+ 1819 2811
+ 2812 1821
+ 2813 11
* 10 89
+ 2815 1005
+ 1812 2816
+ 2817 1814
+ 2818 8
= 2814 2819
imp 2820 46
imp 2809 2821
imp 2822 46
* 1 89
+ 2824 1044
+ 1057 1047
+ 2825 2826
+ 2827 174
* 4 89
+ 2829 1036
+ 1066 1039
+ 2830 2831
+ 2832 140
= 2828 2833
+ 1045 1062
* 8 89
+ 2836 1065
+ 2835 2837
+ 2838 2826
+ 2839 179
+ 1037 1053
* 11 89
+ 2842 1056
+ 2841 2843
+ 2844 2831
+ 2845 176
= 2840 2846
imp 2847 46
imp 2834 2848
imp 2849 46
imp 2850 46
imp 2823 2851
imp 2852 46
imp 2853 46
all 2854
imp 2855 46
imp 2856 46
all 2857
imp 2858 46
imp 2859 46
all 2860
imp 2861 46
imp 2862 46
all 2863
imp 2864 46
* 380 380
+ 1009 2866
* 383 378
* 378 383
+ 2868 2869
+ 2867 2870
+ 2871 4
* 380 7
* 7 380
+ 2873 2874
* 378 378
* 383 383
+ 2876 2877
+ 2875 2878
+ 2879 1
= 2872 2880
* 7 378
* 380 383
+ 2882 2883
* 378 7
* 383 380
+ 2885 2886
+ 2884 2887
+ 2888 2870
+ 2889 11
* 380 378
* 7 383
+ 2891 2892
* 383 7
* 378 380
+ 2894 2895
+ 2893 2896
+ 2897 2878
+ 2898 8
= 2890 2899
imp 2900 46
imp 2881 2901
imp 2902 46
+ 2132 215
+ 2140 181
= 2904 2905
+ 2151 220
+ 2161 217
= 2907 2908
imp 2909 46
imp 2906 2910
imp 2911 46
imp 2912 46
imp 2903 2913
imp 2914 46
imp 2915 46
all 2916
imp 2917 46
imp 2918 46
all 2919
imp 2920 46
imp 2921 46
all 2922
imp 2923 46
imp 2924 46
all 2925
imp 2926 46
+ 140 181
* 133 222
+ 2929 1119
* 135 4
* 138 8
+ 2931 2932
+ 2930 2933
+ 2928 2934
+ 174 215
* 77 222
* 133 1
+ 2937 2938
* 138 4
* 135 8
+ 2940 2941
+ 2939 2942
+ 2936 2943
= 2935 2944
+ 176 217
* 133 4
+ 2947 1093
* 138 222
* 135 1
+ 2949 2950
+ 2948 2951
+ 2952 2933
+ 2946 2953
+ 179 220
* 133 8
+ 1111 2956
* 135 222
* 138 1
+ 2958 2959
+ 2957 2960
+ 2961 2942
+ 2955 2962
= 2954 2963
imp 2964 46
imp 2945 2965
imp 2966 46
imp 2967 46
imp 2927 2968
imp 2969 46
imp 2970 46
imp 2865 2971
imp 2972 46
imp 2973 46
imp 2804 2974
imp 2975 46
imp 2976 46
imp 2741 2977
imp 2978 46
imp 2979 46
imp 2706 2980
imp 2981 46
imp 2982 46
imp 2609 2983
imp 2984 46
imp 2985 46
imp 2588 2986
imp 2987 46
imp 2988 46
imp 2566 2989
imp 2990 46
imp 2991 46
imp 2300 2992
imp 2993 46
imp 2994 46
imp 2544 2995
imp 2996 46
imp 2997 46
imp 2538 2998
imp 2999 46
imp 3000 46
all 3001
imp 3002 46
imp 3003 46
all 3004
imp 3005 46
imp 3006 46
all 3007
imp 3008 46
imp 3009 46
all 3010
imp 3011 46
imp 3012 46
all 3013
imp 3014 46
imp 3015 46
all 3016
imp 3017 46
imp 3018 46
all 3019
imp 3020 46
imp 3021 46
all 3022
imp 3023 46
imp 3024 46
all 3025
imp 3026 46
imp 3027 46
all 3028
imp 3029 46
imp 3030 46
all 3031
imp 3032 46
imp 3033 46
all 3034
imp 3035 46
imp 3036 46
all 3037
imp 3038 46
imp 3039 46
all 3040
imp 3041 46
imp 3042 46
all 3043
imp 3044 46
imp 3045 46
all 3046
imp 3047 46
imp 3048 46
all 3049
imp 3050 46
imp 3051 46
all 3052
imp 3053 46
imp 3054 46
all 3055
imp 3056 46
imp 3057 46
all 3058
imp 3059 46
imp 3060 46
all 3061
imp 3062 46
imp 3063 46
all 3064
imp 3065 46
imp 3066 46
all 3067
imp 3068 46
imp 3069 46
all 3070
imp 3071 46
imp 3072 46
all 3073
imp 3074 46
imp 3075 46
all 3076
imp 3077 46
imp 3078 46
all 3079
imp 3080 46
imp 3081 46
all 3082
imp 3083 46
imp 3084 46
all 3085
imp 3086 46
imp 2513 3087
imp 2351 3088
imp 1824 3089
imp 1809 3090
imp 1774 3091
all 3092
all 3093
all 3094
all 3095
all 3096
all 3097
all 3098
all 3099
all 3100
all 3101
all 3102
all 3103
all 3104
all 3105
all 3106
all 3107
all 3108
all 3109
all 3110
all 3111
all 3112
all 3113
all 3114
all 3115
all 3116
all 3117
all 3118
all 3119
all 3120
all 3121
all 3122
all 3123
all 3124
all 3125
all 3126
all 3127
all 3128
imp 3129 3129
+ 87 15
= 3131 1765
= 1766 1768
imp 3133 46
imp 3132 3134
imp 3135 46
imp 3136 46
+ 925 38
+ 3138 15
+ 934 29
+ 3140 24
= 3139 3141
+ 916 6
+ 3143 38
+ 3144 15
+ 908 19
+ 3146 29
+ 3147 15
= 3145 3148
imp 3149 46
imp 3142 3150
imp 3151 46
imp 3152 46
all 3153
imp 3154 46
imp 3155 46
all 3156
imp 3157 46
imp 3158 46
all 3159
imp 3160 46
imp 3161 46
all 3162
imp 3163 46
+ 2754 1810
+ 3165 988
+ 3166 999
+ 3167 15
* 89 87
* 87 89
+ 3169 3170
+ 3171 978
+ 3172 1007
+ 3173 11
= 3168 3174
* 15 383
+ 3176 1835
+ 3177 97
* 15 122
+ 3179 1839
+ 3180 115
+ 811 3181
+ 3178 3182
* 71 383
+ 3184 1825
+ 3185 74
* 24 122
+ 3187 1829
+ 3188 115
+ 812 3189
+ 3186 3190
= 3183 3191
+ 74 3177
+ 3193 97
+ 3179 1829
+ 86 3195
+ 3196 115
+ 81 3197
+ 3194 3198
+ 97 3185
+ 3200 74
+ 105 3195
+ 3202 115
+ 102 3203
+ 3201 3204
= 3199 3205
imp 3206 46
imp 3192 3207
imp 3208 46
+ 98 1870
+ 3210 137
+ 3195 105
+ 811 3212
+ 3211 3213
* 24 75
+ 3215 78
+ 3216 149
+ 3195 86
+ 812 3218
+ 3217 3219
= 3214 3220
+ 137 3216
+ 3222 137
+ 115 3180
+ 3224 105
+ 81 3225
+ 3223 3226
+ 149 3210
+ 3228 149
+ 115 3188
+ 3230 86
+ 102 3231
+ 3229 3232
= 3227 3233
imp 3234 46
imp 3221 3235
imp 3236 46
+ 142 178
+ 3188 86
+ 811 3239
+ 3238 3240
+ 152 190
+ 3180 105
+ 812 3243
+ 3242 3244
= 3241 3245
+ 178 152
+ 3247 178
+ 105 3188
+ 3249 86
+ 81 3250
+ 3248 3251
+ 190 142
+ 3253 190
+ 86 3180
+ 3255 105
+ 102 3256
+ 3254 3257
= 3252 3258
imp 3259 46
imp 3246 3260
imp 3261 46
+ 180 192
+ 3263 240
+ 3264 89
+ 3263 235
+ 3266 87
= 3265 3267
+ 180 1936
+ 219 3269
+ 3270 240
+ 3271 3
* 65 179
+ 3273 192
+ 219 3274
+ 3275 235
+ 3276 0
= 3272 3277
imp 3278 46
imp 3268 3279
imp 3280 46
+ 1197 258
+ 3282 4
+ 1189 250
+ 3284 1
= 3283 3285
* 174 138
+ 3287 1956
+ 363 3288
+ 3289 258
+ 3290 11
* 176 138
+ 3292 1949
+ 372 3293
+ 3294 250
+ 3295 8
= 3291 3296
imp 3297 46
imp 3286 3298
imp 3299 46
+ 1242 318
+ 3301 181
+ 1251 309
+ 3303 179
= 3302 3304
+ 289 1236
+ 3306 318
+ 3307 217
+ 297 1228
+ 3309 309
+ 3310 215
= 3308 3311
imp 3312 46
imp 3305 3313
imp 3314 46
imp 3315 46
imp 3300 3316
imp 3317 46
imp 3318 46
all 3319
imp 3320 46
imp 3321 46
all 3322
imp 3323 46
imp 3324 46
all 3325
imp 3326 46
imp 3327 46
all 3328
imp 3329 46
+ 1155 351
* 383 3331
+ 1146 343
* 385 3333
+ 3332 3334
* 75 174
+ 3336 2019
+ 3337 1203
+ 3338 351
* 72 3339
* 75 176
+ 2013 3341
+ 3342 1212
+ 3343 343
* 62 3344
+ 3340 3345
+ 3335 3346
* 7 220
* 10 222
+ 3348 3349
+ 3350 399
+ 3347 3351
* 385 3331
* 383 3333
+ 3353 3354
* 62 3339
* 72 3344
+ 3356 3357
+ 3355 3358
* 10 220
+ 3360 2045
+ 3361 382
+ 3359 3362
= 3352 3363
* 383 3339
* 385 3344
+ 3365 3366
* 62 3331
* 72 3333
+ 3368 3369
+ 3367 3370
+ 3371 3346
* 378 220
+ 3373 2033
+ 41 3374
+ 3375 399
+ 3372 3376
* 385 3339
* 383 3344
+ 3378 3379
* 72 3331
* 62 3333
+ 3381 3382
+ 3380 3383
+ 3384 3358
* 380 220
+ 3386 2074
+ 32 3387
+ 3388 382
+ 3385 3389
= 3377 3390
imp 3391 46
imp 3364 3392
imp 3393 46
+ 450 385
+ 458 383
= 3395 3396
+ 462 72
+ 465 62
= 3398 3399
imp 3400 46
imp 3397 3401
imp 3402 46
imp 3403 46
all 3404
imp 3405 46
imp 3406 46
all 3407
imp 3408 46
imp 3409 46
all 3410
imp 3411 46
imp 3412 46
all 3413
imp 3414 46
imp 3415 46
+ 450 77
+ 458 75
= 3417 3418
+ 462 135
+ 465 133
= 3420 3421
imp 3422 46
imp 3419 3423
imp 3424 46
imp 3425 46
all 3426
imp 3427 46
imp 3428 46
all 3429
imp 3430 46
imp 3431 46
all 3432
imp 3433 46
imp 3434 46
all 3435
imp 3436 46
imp 3437 46
+ 1394 562
+ 1055 570
+ 3439 3440
+ 3441 15
+ 1404 544
+ 1064 552
+ 3443 3444
+ 3445 24
= 3442 3446
+ 508 1387
+ 3448 562
+ 515 1049
+ 3450 570
+ 3449 3451
+ 3452 15
+ 524 1378
+ 3454 544
+ 531 1041
+ 3456 552
+ 3455 3457
+ 3458 15
= 3453 3459
imp 3460 46
imp 3447 3461
imp 3462 46
imp 3463 46
all 3464
imp 3465 46
imp 3466 46
all 3467
imp 3468 46
imp 3469 46
all 3470
imp 3471 46
imp 3472 46
all 3473
imp 3474 46
imp 3475 46
all 3476
imp 3477 46
imp 3478 46
all 3479
imp 3480 46
imp 3481 46
all 3482
imp 3483 46
imp 3484 46
all 3485
imp 3486 46
+ 549 637
+ 3439 3488
+ 3489 15
+ 567 627
+ 3443 3491
+ 3492 24
= 3490 3493
+ 605 534
+ 3495 637
+ 3449 3496
+ 3497 15
+ 614 518
+ 3499 627
+ 3455 3500
+ 3501 15
= 3498 3502
imp 3503 46
imp 3494 3504
imp 3505 46
imp 3506 46
all 3507
imp 3508 46
imp 3509 46
all 3510
imp 3511 46
imp 3512 46
all 3513
imp 3514 46
imp 3515 46
all 3516
imp 3517 46
imp 3518 46
all 3519
imp 3520 46
imp 3521 46
all 3522
imp 3523 46
imp 3524 46
all 3525
imp 3526 46
imp 3527 46
all 3528
imp 3529 46
+ 541 704
+ 3531 3488
+ 3532 15
+ 559 694
+ 3534 3491
+ 3535 24
= 3533 3536
+ 672 527
+ 3538 704
+ 3539 3496
+ 3540 15
+ 681 511
+ 3542 694
+ 3543 3500
+ 3544 15
= 3541 3545
imp 3546 46
imp 3537 3547
imp 3548 46
imp 3549 46
all 3550
imp 3551 46
imp 3552 46
all 3553
imp 3554 46
imp 3555 46
all 3556
imp 3557 46
imp 3558 46
all 3559
imp 3560 46
imp 3561 46
all 3562
imp 3563 46
imp 3564 46
all 3565
imp 3566 46
imp 3567 46
all 3568
imp 3569 46
imp 3570 46
all 3571
imp 3572 46
+ 383 15
= 3574 2294
imp 739 46
imp 3575 3576
imp 3577 46
imp 3578 46
imp 749 46
imp 742 3580
imp 3581 46
imp 3582 46
imp 759 46
imp 752 3584
imp 3585 46
imp 3586 46
imp 3587 46
imp 3583 3588
imp 3589 46
imp 3590 46
imp 3579 3591
imp 3592 46
imp 3593 46
imp 3573 3594
imp 3595 46
imp 3596 46
imp 3530 3597
imp 3598 46
imp 3599 46
imp 3487 3600
imp 3601 46
imp 3602 46
imp 3438 3603
imp 3604 46
imp 3605 46
imp 3416 3606
imp 3607 46
imp 3608 46
imp 3394 3609
imp 3610 46
imp 3611 46
imp 3330 3612
imp 3613 46
imp 3614 46
imp 3281 3615
imp 3616 46
imp 3617 46
imp 3262 3618
imp 3619 46
imp 3620 46
imp 3237 3621
imp 3622 46
imp 3623 46
imp 3209 3624
imp 3625 46
+ 960 2353
v n57
+ 969 3628
= 3627 3629
+ 980 961
+ 990 970
= 3631 3632
imp 3633 46
imp 3630 3634
imp 3635 46
+ 1147 981
+ 1156 991
= 3637 3638
+ 1167 1148
+ 1177 1157
= 3640 3641
imp 3642 46
imp 3639 3643
imp 3644 46
+ 1283 1168
+ 1291 1178
= 3646 3647
+ 1301 1328
+ 1310 1330
= 3649 3650
imp 3651 46
imp 3648 3652
imp 3653 46
imp 3654 1591
imp 3655 46
imp 3656 46
imp 1327 3657
imp 3658 46
imp 3659 46
imp 1276 3660
imp 3661 46
imp 3662 46
imp 3645 3663
imp 3664 46
imp 3665 46
imp 1140 3666
imp 3667 46
imp 3668 46
imp 1089 3669
imp 3670 46
imp 3671 46
imp 3636 3672
imp 3673 46
imp 3674 46
imp 953 3675
imp 3676 46
imp 3677 46
imp 902 3678
imp 3679 46
imp 3680 46
all 3681
imp 3682 46
imp 3683 46
all 3684
imp 3685 46
imp 3686 46
all 3687
imp 3688 46
imp 3689 46
all 3690
imp 3691 46
imp 3692 46
all 3693
imp 3694 46
imp 3695 46
all 3696
imp 3697 46
imp 3698 46
all 3699
imp 3700 46
imp 3701 46
all 3702
imp 3703 46
imp 3704 46
all 3705
imp 3706 46
imp 3707 46
all 3708
imp 3709 46
imp 3710 46
all 3711
imp 3712 46
imp 3713 46
all 3714
imp 3715 46
imp 3716 46
all 3717
imp 3718 46
imp 3719 46
all 3720
imp 3721 46
imp 3722 46
all 3723
imp 3724 46
imp 3725 46
all 3726
imp 3727 46
imp 3728 46
all 3729
imp 3730 46
imp 3731 46
all 3732
imp 3733 46
imp 3734 46
all 3735
imp 3736 46
imp 3737 46
all 3738
imp 3739 46
imp 3740 46
all 3741
imp 3742 46
imp 3743 46
all 3744
imp 3745 46
imp 3746 46
all 3747
imp 3748 46
imp 3749 46
all 3750
imp 3751 46
imp 3752 46
all 3753
imp 3754 46
imp 3755 46
all 3756
imp 3757 46
imp 3758 46
all 3759
imp 3760 46
imp 3761 46
all 3762
imp 3763 46
imp 3764 46
all 3765
imp 3766 46
imp 3767 46
all 3768
imp 3769 46
imp 3770 46
all 3771
imp 3772 46
imp 3773 46
all 3774
imp 3775 46
imp 3776 46
all 3777
imp 3778 46
imp 3779 46
all 3780
imp 3781 46
imp 3782 46
all 3783
imp 3784 46
imp 3785 46
all 3786
imp 3787 46
imp 3788 3087
imp 3626 3789
imp 3175 3790
imp 3164 3791
imp 3137 3792
+ 84 15
= 3794 3131
imp 1767 46
imp 3795 3796
imp 3797 46
imp 3798 46
+ 911 933
+ 3800 1789
+ 3801 15
+ 923 904
+ 3803 1784
+ 3804 24
= 3802 3805
+ 929 907
+ 3807 1775
+ 3808 1789
+ 3809 15
+ 914 921
+ 3811 1779
+ 3812 1784
+ 3813 15
= 3810 3814
imp 3815 46
imp 3806 3816
imp 3817 46
imp 3818 46
all 3819
imp 3820 46
imp 3821 46
all 3822
imp 3823 46
imp 3824 46
all 3825
imp 3826 46
imp 3827 46
all 3828
imp 3829 46
+ 3170 963
+ 2755 3831
+ 3832 1811
+ 3833 15
* 84 89
+ 3835 976
+ 2747 3836
+ 3837 1818
+ 3838 11
= 3834 3839
* 15 378
+ 3841 3184
+ 3842 1836
* 15 81
+ 3844 3187
+ 3845 1848
+ 812 3846
+ 3843 3847
* 71 378
+ 3849 3176
+ 3850 1826
* 24 81
+ 3852 3179
+ 3853 1848
+ 808 3854
+ 3851 3855
= 3848 3856
+ 1826 3842
+ 3858 1836
+ 3844 3179
+ 1830 3860
+ 3861 1848
+ 102 3862
+ 3859 3863
+ 1836 3850
+ 3865 1826
+ 1840 3860
+ 3867 1848
+ 811 3868
+ 3866 3869
= 3864 3870
imp 3871 46
imp 3857 3872
imp 3873 46
+ 96 3215
+ 3875 1864
+ 3860 1840
+ 812 3877
+ 3876 3878
* 24 72
+ 3880 98
+ 3881 1871
+ 3860 1830
+ 808 3883
+ 3882 3884
= 3879 3885
+ 1864 3881
+ 3887 1864
+ 1848 3845
+ 3889 1840
+ 102 3890
+ 3888 3891
+ 1871 3875
+ 3893 1871
+ 1848 3853
+ 3895 1830
+ 811 3896
+ 3894 3897
= 3892 3898
imp 3899 46
imp 3886 3900
imp 3901 46
+ 1865 1894
+ 3853 1830
+ 812 3904
+ 3903 3905
+ 1872 1900
+ 3845 1840
+ 808 3908
+ 3907 3909
= 3906 3910
+ 1894 1872
+ 3912 1894
+ 1840 3853
+ 3914 1830
+ 102 3915
+ 3913 3916
+ 1900 1865
+ 3918 1900
+ 1830 3845
+ 3920 1840
+ 811 3921
+ 3919 3922
= 3917 3923
imp 3924 46
imp 3911 3925
imp 3926 46
+ 189 180
+ 3928 1937
+ 3929 87
+ 3928 1932
+ 3931 84
= 3930 3932
+ 189 3273
+ 1923 3934
+ 3935 1937
+ 3936 0
* 65 176
+ 3938 180
+ 1923 3939
+ 3940 1932
+ 3941 89
= 3937 3942
imp 3943 46
imp 3933 3944
imp 3945 46
+ 1185 1195
+ 3947 1950
+ 3948 4
+ 1214 1210
+ 3950 1945
+ 3951 1
= 3949 3952
+ 1205 3287
+ 2021 3954
+ 3955 1950
+ 3956 11
* 174 135
+ 3958 1187
+ 2027 3959
+ 3960 1945
+ 3961 8
= 3957 3962
imp 3963 46
imp 3953 3964
imp 3965 46
+ 1232 1249
+ 3967 1986
+ 3968 179
+ 1224 1240
+ 3970 1981
+ 3971 176
= 3969 3972
+ 1253 1226
+ 1971 3974
+ 3975 1986
+ 3976 220
+ 1244 1234
+ 1975 3978
+ 3979 1981
+ 3980 181
= 3977 3981
imp 3982 46
imp 3973 3983
imp 3984 46
imp 3985 46
imp 3966 3986
imp 3987 46
imp 3988 46
all 3989
imp 3990 46
imp 3991 46
all 3992
imp 3993 46
imp 3994 46
all 3995
imp 3996 46
imp 3997 46
all 3998
imp 3999 46
+ 1142 1153
+ 4001 2014
* 378 4002
+ 1174 1170
+ 4004 2009
* 383 4005
+ 4003 4006
+ 1161 3336
+ 1164 1201
+ 4008 4009
+ 4010 2014
* 62 4011
* 72 174
+ 1145 4013
+ 1193 1144
+ 4014 4015
+ 4016 2009
* 385 4017
+ 4012 4018
+ 4007 4019
* 10 217
* 3 220
+ 4021 4022
+ 2045 431
+ 4023 4024
+ 4020 4025
* 383 4002
* 378 4005
+ 4027 4028
* 385 4011
* 62 4017
+ 4030 4031
+ 4029 4032
* 3 217
+ 4034 3360
+ 2033 9
+ 4035 4036
+ 4033 4037
= 4026 4038
* 378 4011
* 383 4017
+ 4040 4041
* 385 4002
* 62 4005
+ 4043 4044
+ 4042 4045
+ 4046 4019
+ 3349 36
* 380 217
+ 4049 3348
+ 4048 4050
+ 4051 4024
+ 4047 4052
* 383 4011
* 378 4017
+ 4054 4055
* 62 4002
* 385 4005
+ 4057 4058
+ 4056 4059
+ 4060 4032
* 3 222
+ 4062 20
* 7 217
+ 4064 3386
+ 4063 4065
+ 4066 4036
+ 4061 4067
= 4053 4068
imp 4069 46
imp 4039 4070
imp 4071 46
+ 450 383
+ 458 378
= 4073 4074
+ 462 62
+ 465 385
= 4076 4077
imp 4078 46
imp 4075 4079
imp 4080 46
imp 4081 46
all 4082
imp 4083 46
imp 4084 46
all 4085
imp 4086 46
imp 4087 46
all 4088
imp 4089 46
imp 4090 46
all 4091
imp 4092 46
imp 4093 46
+ 450 75
+ 458 72
= 4095 4096
+ 462 133
+ 465 77
= 4098 4099
imp 4100 46
imp 4097 4101
imp 4102 46
imp 4103 46
all 4104
imp 4105 46
imp 4106 46
all 4107
imp 4108 46
imp 4109 46
all 4110
imp 4111 46
imp 4112 46
all 4113
imp 4114 46
imp 4115 46
+ 1383 1402
+ 4117 2155
+ 2835 2159
+ 4118 4119
+ 4120 15
+ 1374 1392
+ 4122 2145
+ 2841 2149
+ 4123 4124
+ 4125 24
= 4121 4126
+ 1406 1376
+ 2127 4128
+ 4129 2155
+ 2130 2831
+ 4131 2159
+ 4130 4132
+ 4133 15
+ 1396 1385
+ 2135 4135
+ 4136 2145
+ 2138 2826
+ 4138 2149
+ 4137 4139
+ 4140 15
= 4134 4141
imp 4142 46
imp 4127 4143
imp 4144 46
imp 4145 46
all 4146
imp 4147 46
imp 4148 46
all 4149
imp 4150 46
imp 4151 46
all 4152
imp 4153 46
imp 4154 46
all 4155
imp 4156 46
imp 4157 46
all 4158
imp 4159 46
imp 4160 46
all 4161
imp 4162 46
imp 4163 46
all 4164
imp 4165 46
imp 4166 46
all 4167
imp 4168 46
+ 2148 2210
+ 4118 4170
+ 4171 15
+ 2158 2204
+ 4123 4173
+ 4174 24
= 4172 4175
+ 2192 2139
+ 4177 2210
+ 4130 4178
+ 4179 15
+ 2197 2131
+ 4181 2204
+ 4137 4182
+ 4183 15
= 4180 4184
imp 4185 46
imp 4176 4186
imp 4187 46
imp 4188 46
all 4189
imp 4190 46
imp 4191 46
all 4192
imp 4193 46
imp 4194 46
all 4195
imp 4196 46
imp 4197 46
all 4198
imp 4199 46
imp 4200 46
all 4201
imp 4202 46
imp 4203 46
all 4204
imp 4205 46
imp 4206 46
all 4207
imp 4208 46
imp 4209 46
all 4210
imp 4211 46
+ 2144 2261
+ 4213 4170
+ 4214 15
+ 2154 2255
+ 4216 4173
+ 4217 24
= 4215 4218
+ 2243 2136
+ 4220 2261
+ 4221 4178
+ 4222 15
+ 2248 2128
+ 4224 2255
+ 4225 4182
+ 4226 15
= 4223 4227
imp 4228 46
imp 4219 4229
imp 4230 46
imp 4231 46
all 4232
imp 4233 46
imp 4234 46
all 4235
imp 4236 46
imp 4237 46
all 4238
imp 4239 46
imp 4240 46
all 4241
imp 4242 46
imp 4243 46
all 4244
imp 4245 46
imp 4246 46
all 4247
imp 4248 46
imp 4249 46
all 4250
imp 4251 46
imp 4252 46
all 4253
imp 4254 46
+ 378 15
= 4256 3574
imp 2295 46
imp 4257 4258
imp 4259 46
imp 4260 46
imp 2301 46
imp 2296 4262
imp 4263 46
imp 4264 46
imp 2307 46
imp 2302 4266
imp 4267 46
imp 4268 46
imp 4269 46
imp 4265 4270
imp 4271 46
imp 4272 46
imp 4261 4273
imp 4274 46
imp 4275 46
imp 4255 4276
imp 4277 46
imp 4278 46
imp 4212 4279
imp 4280 46
imp 4281 46
imp 4169 4282
imp 4283 46
imp 4284 46
imp 4116 4285
imp 4286 46
imp 4287 46
imp 4094 4288
imp 4289 46
imp 4290 46
imp 4072 4291
imp 4292 46
imp 4293 46
imp 4000 4294
imp 4295 46
imp 4296 46
imp 3946 4297
imp 4298 46
imp 4299 46
imp 3927 4300
imp 4301 46
imp 4302 46
imp 3902 4303
imp 4304 46
imp 4305 46
imp 3874 4306
imp 4307 46
+ 960 3628
v n58
+ 969 4310
= 4309 4311
+ 980 970
+ 990 2353
= 4313 4314
imp 4315 46
imp 4312 4316
imp 4317 46
+ 1147 991
+ 1156 961
= 4319 4320
+ 1167 1157
+ 1177 981
= 4322 4323
imp 4324 46
imp 4321 4325
imp 4326 46
+ 1283 1178
+ 1291 1148
= 4328 4329
+ 1301 1330
+ 1310 1168
= 4331 4332
imp 4333 46
imp 4330 4334
imp 4335 46
imp 4336 1591
imp 4337 46
imp 4338 46
imp 1327 4339
imp 4340 46
imp 4341 46
imp 1276 4342
imp 4343 46
imp 4344 46
imp 4327 4345
imp 4346 46
imp 4347 46
imp 1140 4348
imp 4349 46
imp 4350 46
imp 1089 4351
imp 4352 46
imp 4353 46
imp 4318 4354
imp 4355 46
imp 4356 46
imp 953 4357
imp 4358 46
imp 4359 46
imp 902 4360
imp 4361 46
imp 4362 46
all 4363
imp 4364 46
imp 4365 46
all 4366
imp 4367 46
imp 4368 46
all 4369
imp 4370 46
imp 4371 46
all 4372
imp 4373 46
imp 4374 46
all 4375
imp 4376 46
imp 4377 46
all 4378
imp 4379 46
imp 4380 46
all 4381
imp 4382 46
imp 4383 46
all 4384
imp 4385 46
imp 4386 46
all 4387
imp 4388 46
imp 4389 46
all 4390
imp 4391 46
imp 4392 46
all 4393
imp 4394 46
imp 4395 46
all 4396
imp 4397 46
imp 4398 46
all 4399
imp 4400 46
imp 4401 46
all 4402
imp 4403 46
imp 4404 46
all 4405
imp 4406 46
imp 4407 46
all 4408
imp 4409 46
imp 4410 46
all 4411
imp 4412 46
imp 4413 46
all 4414
imp 4415 46
imp 4416 46
all 4417
imp 4418 46
imp 4419 46
all 4420
imp 4421 46
imp 4422 46
all 4423
imp 4424 46
imp 4425 46
all 4426
imp 4427 46
imp 4428 46
all 4429
imp 4430 46
imp 4431 46
all 4432
imp 4433 46
imp 4434 46
all 4435
imp 4436 46
imp 4437 46
all 4438
imp 4439 46
imp 4440 46
all 4441
imp 4442 46
imp 4443 46
all 4444
imp 4445 46
imp 4446 46
all 4447
imp 4448 46
imp 4449 46
all 4450
imp 4451 46
imp 4452 46
all 4453
imp 4454 46
imp 4455 46
all 4456
imp 4457 46
imp 4458 46
all 4459
imp 4460 46
imp 4461 46
all 4462
imp 4463 46
imp 4464 46
all 4465
imp 4466 46
imp 4467 46
all 4468
imp 4469 46
imp 4470 3087
imp 4308 4471
imp 3840 4472
imp 3830 4473
imp 3799 4474
all 4475
+ 82 15
= 4477 3794
imp 3132 46
imp 4478 4479
imp 4480 46
imp 4481 46
+ 2743 2753
* 82 89
+ 2746 4484
+ 4483 4485
+ 4486 3165
+ 4487 15
+ 2772 2768
+ 2760 3835
+ 4489 4490
+ 4491 3171
+ 4492 11
= 4488 4493
* 15 380
+ 4495 3849
+ 4496 3185
* 15 102
+ 4498 3852
+ 4499 3195
+ 808 4500
+ 4497 4501
* 71 380
+ 4503 3841
+ 4504 3177
* 24 102
+ 4506 3844
+ 4507 3195
+ 806 4508
+ 4505 4509
= 4502 4510
+ 3177 4496
+ 4512 3185
+ 4498 3844
+ 3180 4514
+ 4515 3195
+ 811 4516
+ 4513 4517
+ 3185 4504
+ 4519 3177
+ 3188 4514
+ 4521 3195
+ 812 4522
+ 4520 4523
= 4518 4524
imp 4525 46
imp 4511 4526
imp 4527 46
+ 63 3880
+ 4529 3210
+ 4514 3188
+ 808 4531
+ 4530 4532
* 24 62
+ 4534 96
+ 4535 3216
+ 4514 3180
+ 806 4537
+ 4536 4538
= 4533 4539
+ 3210 4535
+ 4541 3210
+ 3195 4499
+ 4543 3188
+ 811 4544
+ 4542 4545
+ 3216 4529
+ 4547 3216
+ 3195 4507
+ 4549 3180
+ 812 4550
+ 4548 4551
= 4546 4552
imp 4553 46
imp 4540 4554
imp 4555 46
+ 4507 3180
+ 808 4557
+ 143 4558
+ 4499 3188
+ 806 4560
+ 153 4561
= 4559 4562
+ 3188 4507
+ 4564 3180
+ 811 4565
+ 159 4566
+ 3180 4499
+ 4568 3188
+ 812 4569
+ 165 4570
= 4567 4571
imp 4572 46
imp 4563 4573
imp 4574 46
+ 175 189
+ 4576 3274
+ 4577 84
+ 4576 3269
+ 4579 82
= 4578 4580
+ 175 3938
+ 3263 4582
+ 4583 3274
+ 4584 89
* 65 174
+ 4586 189
+ 3263 4587
+ 4588 3269
+ 4589 87
= 4585 4590
imp 4591 46
imp 4581 4592
imp 4593 46
+ 1247 220
+ 1256 217
= 4595 4596
imp 4597 46
imp 1239 4598
imp 4599 46
imp 4600 46
imp 1222 4601
imp 4602 46
imp 4603 46
all 4604
imp 4605 46
imp 4606 46
all 4607
imp 4608 46
imp 4609 46
all 4610
imp 4611 46
imp 4612 46
all 4613
imp 4614 46
* 380 1147
* 378 1156
+ 4616 4617
* 385 1167
* 383 1177
+ 4619 4620
+ 4618 4621
* 3 215
* 0 217
+ 4623 4624
+ 40 9
+ 4625 4626
+ 4622 4627
* 378 1147
* 380 1156
+ 4629 4630
* 383 1167
* 385 1177
+ 4632 4633
+ 4631 4634
* 0 215
+ 4636 4034
+ 31 20
+ 4637 4638
+ 4635 4639
= 4628 4640
* 380 1167
* 378 1177
+ 4642 4643
* 383 1147
* 385 1156
+ 4645 4646
+ 4644 4647
+ 4648 4621
+ 5 27
* 7 215
+ 4651 4021
+ 4650 4652
+ 4653 4626
+ 4649 4654
* 378 1167
* 380 1177
+ 4656 4657
* 385 1147
* 383 1156
+ 4659 4660
+ 4658 4661
+ 4662 4634
+ 18 36
* 10 215
+ 4665 4064
+ 4664 4666
+ 4667 4638
+ 4663 4668
= 4655 4669
imp 4670 46
imp 4641 4671
imp 4672 46
+ 450 378
+ 458 380
= 4674 4675
+ 462 385
+ 465 383
= 4677 4678
imp 4679 46
imp 4676 4680
imp 4681 46
imp 4682 46
all 4683
imp 4684 46
imp 4685 46
all 4686
imp 4687 46
imp 4688 46
all 4689
imp 4690 46
imp 4691 46
all 4692
imp 4693 46
imp 4694 46
+ 1379 1042
+ 4696 15
+ 1388 1050
+ 4698 24
= 4697 4699
+ 1399 1060
+ 4701 15
+ 1409 1069
+ 4703 15
= 4702 4704
imp 4705 46
imp 4700 4706
imp 4707 46
imp 4708 46
all 4709
imp 4710 46
imp 4711 46
all 4712
imp 4713 46
imp 4714 46
all 4715
imp 4716 46
imp 4717 46
all 4718
imp 4719 46
imp 4720 46
all 4721
imp 4722 46
imp 4723 46
all 4724
imp 4725 46
imp 4726 46
all 4727
imp 4728 46
imp 4729 46
all 4730
imp 4731 46
+ 1379 519
+ 4733 15
+ 1388 535
+ 4735 24
= 4734 4736
+ 1399 554
+ 4738 15
+ 1409 572
+ 4740 15
= 4739 4741
imp 4742 46
imp 4737 4743
imp 4744 46
imp 4745 46
all 4746
imp 4747 46
imp 4748 46
all 4749
imp 4750 46
imp 4751 46
all 4752
imp 4753 46
imp 4754 46
all 4755
imp 4756 46
imp 4757 46
all 4758
imp 4759 46
imp 4760 46
all 4761
imp 4762 46
imp 4763 46
all 4764
imp 4765 46
imp 4766 46
all 4767
imp 4768 46
+ 380 15
= 4770 4256
imp 3575 46
imp 4771 4772
imp 4773 46
imp 4774 46
imp 756 46
imp 746 4776
imp 4777 46
imp 4778 46
imp 4775 4779
imp 4780 46
imp 4781 46
imp 602 4782
imp 4783 46
imp 4784 46
imp 4769 4785
imp 4786 46
imp 4787 46
imp 4732 4788
imp 4789 46
imp 4790 46
imp 483 4791
imp 4792 46
imp 4793 46
imp 4695 4794
imp 4795 46
imp 4796 46
imp 4673 4797
imp 4798 46
imp 4799 46
imp 4615 4800
imp 4801 46
imp 4802 46
imp 4594 4803
imp 4804 46
imp 4805 46
imp 4575 4806
imp 4807 46
imp 4808 46
imp 4556 4809
imp 4810 46
imp 4811 46
imp 4528 4812
imp 4813 46
+ 960 4310
v n59
+ 969 4816
= 4815 4817
+ 980 2353
+ 990 3628
= 4819 4820
imp 4821 46
imp 4818 4822
imp 4823 46
+ 1147 961
+ 1156 970
= 4825 4826
+ 1167 981
+ 1177 991
= 4828 4829
imp 4830 46
imp 4827 4831
imp 4832 46
+ 1283 1148
+ 1291 1157
= 4834 4835
+ 1301 1168
+ 1310 1178
= 4837 4838
imp 4839 46
imp 4836 4840
imp 4841 46
imp 4842 1591
imp 4843 46
imp 4844 46
imp 1327 4845
imp 4846 46
imp 4847 46
imp 1276 4848
imp 4849 46
imp 4850 46
imp 4833 4851
imp 4852 46
imp 4853 46
imp 1140 4854
imp 4855 46
imp 4856 46
imp 1089 4857
imp 4858 46
imp 4859 46
imp 4824 4860
imp 4861 46
imp 4862 46
imp 953 4863
imp 4864 46
imp 4865 46
imp 902 4866
imp 4867 46
imp 4868 46
all 4869
imp 4870 46
imp 4871 46
all 4872
imp 4873 46
imp 4874 46
all 4875
imp 4876 46
imp 4877 46
all 4878
imp 4879 46
imp 4880 46
all 4881
imp 4882 46
imp 4883 46
all 4884
imp 4885 46
imp 4886 46
all 4887
imp 4888 46
imp 4889 46
all 4890
imp 4891 46
imp 4892 46
all 4893
imp 4894 46
imp 4895 46
all 4896
imp 4897 46
imp 4898 46
all 4899
imp 4900 46
imp 4901 46
all 4902
imp 4903 46
imp 4904 46
all 4905
imp 4906 46
imp 4907 46
all 4908
imp 4909 46
imp 4910 46
all 4911
imp 4912 46
imp 4913 46
all 4914
imp 4915 46
imp 4916 46
all 4917
imp 4918 46
imp 4919 46
all 4920
imp 4921 46
imp 4922 46
all 4923
imp 4924 46
imp 4925 46
all 4926
imp 4927 46
imp 4928 46
all 4929
imp 4930 46
imp 4931 46
all 4932
imp 4933 46
imp 4934 46
all 4935
imp 4936 46
imp 4937 46
all 4938
imp 4939 46
imp 4940 46
all 4941
imp 4942 46
imp 4943 46
all 4944
imp 4945 46
imp 4946 46
all 4947
imp 4948 46
imp 4949 46
all 4950
imp 4951 46
imp 4952 46
all 4953
imp 4954 46
imp 4955 46
all 4956
imp 4957 46
imp 4958 46
all 4959
imp 4960 46
imp 4961 46
all 4962
imp 4963 46
imp 4964 46
all 4965
imp 4966 46
imp 4967 46
all 4968
imp 4969 46
imp 4970 46
all 4971
imp 4972 46
imp 4973 46
all 4974
imp 4975 46
imp 4976 3087
imp 4814 4977
imp 4494 4978
imp 953 4979
imp 4482 4980
all 4981
all 4982
= 1345 4477
imp 3795 46
imp 4984 4985
imp 4986 46
imp 4987 46
* 112 1
+ 4989 912
+ 4990 3811
+ 4991 15
* 112 4
+ 903 4993
+ 4994 3807
+ 4995 24
= 4992 4996
* 112 8
+ 4998 930
+ 4999 3800
+ 5000 3811
+ 5001 15
* 112 11
+ 920 5003
+ 5004 3803
+ 5005 3807
+ 5006 15
= 5002 5007
imp 5008 46
imp 4997 5009
imp 5010 46
imp 5011 46
all 5012
imp 5013 46
imp 5014 46
all 5015
imp 5016 46
imp 5017 46
all 5018
imp 5019 46
imp 5020 46
all 5021
imp 5022 46
+ 2744 2770
+ 5024 2755
+ 5025 15
+ 2752 2761
+ 5027 2747
+ 5028 11
= 5026 5029
* 15 7
+ 5031 4503
+ 5032 3850
* 15 811
+ 5034 4506
+ 5035 3860
+ 806 5036
+ 5033 5037
* 71 7
+ 5039 4495
+ 5040 3842
v n40
* 24 811
+ 5043 4498
+ 5044 3860
+ 5042 5045
+ 5041 5046
= 5038 5047
+ 3842 5032
+ 5049 3850
+ 5034 4498
+ 3845 5051
+ 5052 3860
+ 812 5053
+ 5050 5054
+ 3850 5040
+ 5056 3842
+ 3853 5051
+ 5058 3860
+ 808 5059
+ 5057 5060
= 5055 5061
imp 5062 46
imp 5048 5063
imp 5064 46
+ 1825 4534
+ 5066 3875
+ 5051 3853
+ 806 5068
+ 5067 5069
* 24 385
+ 5071 63
+ 5072 3881
+ 5051 3845
+ 5042 5074
+ 5073 5075
= 5070 5076
+ 3875 5072
+ 5078 3875
+ 3860 5035
+ 5080 3853
+ 812 5081
+ 5079 5082
+ 3881 5066
+ 5084 3881
+ 3860 5044
+ 5086 3845
+ 808 5087
+ 5085 5088
= 5083 5089
imp 5090 46
imp 5077 5091
imp 5092 46
+ 5044 3845
+ 806 5094
+ 1866 5095
+ 5035 3853
+ 5042 5097
+ 1873 5098
= 5096 5099
+ 3853 5044
+ 5101 3845
+ 812 5102
+ 1879 5103
+ 3845 5035
+ 5105 3853
+ 808 5106
+ 1885 5107
= 5104 5108
imp 5109 46
imp 5100 5110
imp 5111 46
+ 151 175
+ 5113 3939
+ 5114 82
+ 5113 3934
+ 5116 112
= 5115 5117
+ 151 4586
+ 3928 5119
+ 5120 3939
+ 5121 87
* 65 140
+ 5123 175
+ 3928 5124
+ 5125 3934
+ 5126 84
= 5122 5127
imp 5128 46
imp 5118 5129
imp 5130 46
* 77 77
+ 5132 1184
+ 5133 3950
+ 5134 4
* 133 77
+ 5136 1173
+ 5137 3947
+ 5138 1
= 5135 5139
* 135 77
+ 5141 1204
+ 4009 5142
+ 5143 3950
+ 5144 11
* 138 77
+ 5146 1192
+ 4015 5147
+ 5148 3947
+ 5149 8
= 5145 5150
imp 5151 46
imp 5140 5152
imp 5153 46
+ 633 1231
+ 5155 3978
+ 5156 215
+ 623 1223
+ 5158 3974
+ 5159 140
= 5157 5160
+ 607 1252
+ 3967 5162
+ 5163 3978
+ 5164 220
+ 616 1243
+ 3970 5166
+ 5167 3974
+ 5168 217
= 5165 5169
imp 5170 46
imp 5161 5171
imp 5172 46
imp 5173 46
imp 5154 5174
imp 5175 46
imp 5176 46
all 5177
imp 5178 46
imp 5179 46
all 5180
imp 5181 46
imp 5182 46
all 5183
imp 5184 46
imp 5185 46
all 5186
imp 5187 46
* 385 77
+ 5189 1141
+ 5190 4004
* 7 5191
* 62 77
* 385 133
+ 5193 5194
+ 5195 4001
* 380 5196
+ 5192 5197
* 385 135
+ 5199 1160
* 72 77
+ 5201 1163
+ 5200 5202
+ 5203 4004
* 383 5204
* 385 138
+ 1151 5206
* 75 77
+ 5208 1150
+ 5207 5209
+ 5210 4001
* 378 5211
+ 5205 5212
+ 5198 5213
* 0 181
+ 5215 932
+ 5 20
+ 5216 5217
+ 5214 5218
* 380 5191
* 7 5196
+ 5220 5221
* 378 5204
* 383 5211
+ 5223 5224
+ 5222 5225
* 89 181
+ 5227 2
+ 40 36
+ 5228 5229
+ 5226 5230
= 5219 5231
* 7 5204
* 380 5211
+ 5233 5234
* 378 5191
* 383 5196
+ 5236 5237
+ 5235 5238
+ 5239 5213
+ 18 906
* 10 181
+ 5242 17
+ 5241 5243
+ 5244 5217
+ 5240 5245
* 380 5204
* 7 5211
+ 5247 5248
* 383 5191
* 378 5196
+ 5250 5251
+ 5249 5252
+ 5253 5225
+ 924 27
* 3 181
+ 5256 30
+ 5255 5257
+ 5258 5229
+ 5254 5259
= 5246 5260
imp 5261 46
imp 5232 5262
imp 5263 46
imp 2609 46
* 215 112
+ 5266 1382
+ 5267 4135
+ 5268 2827
+ 5269 15
* 217 112
+ 5271 1373
+ 5272 4128
+ 5273 2832
+ 5274 24
= 5270 5275
* 220 112
+ 5277 1405
+ 4117 5278
+ 5279 4135
+ 5280 2839
+ 5281 15
* 222 112
+ 5283 1395
+ 4122 5284
+ 5285 4128
+ 5286 2845
+ 5287 15
= 5282 5288
imp 5289 46
imp 5276 5290
imp 5291 46
imp 5292 46
all 5293
imp 5294 46
imp 5295 46
all 5296
imp 5297 46
imp 5298 46
all 5299
imp 5300 46
imp 5301 46
all 5302
imp 5303 46
imp 5304 46
all 5305
imp 5306 46
imp 5307 46
all 5308
imp 5309 46
imp 5310 46
all 5311
imp 5312 46
imp 5313 46
all 5314
imp 5315 46
+ 5268 2132
+ 5317 15
+ 5273 2140
+ 5319 24
= 5318 5320
+ 5280 2151
+ 5322 15
+ 5286 2161
+ 5324 15
= 5323 5325
imp 5326 46
imp 5321 5327
imp 5328 46
imp 5329 46
all 5330
imp 5331 46
imp 5332 46
all 5333
imp 5334 46
imp 5335 46
all 5336
imp 5337 46
imp 5338 46
all 5339
imp 5340 46
imp 5341 46
all 5342
imp 5343 46
imp 5344 46
all 5345
imp 5346 46
imp 5347 46
all 5348
imp 5349 46
imp 5350 46
all 5351
imp 5352 46
+ 7 15
= 5354 4770
imp 4257 46
imp 5355 5356
imp 5357 46
imp 5358 46
imp 2306 46
imp 2300 5360
imp 5361 46
imp 5362 46
imp 5359 5363
imp 5364 46
imp 5365 46
imp 2191 5366
imp 5367 46
imp 5368 46
imp 5353 5369
imp 5370 46
imp 5371 46
imp 5316 5372
imp 5373 46
imp 5374 46
imp 2104 5375
imp 5376 46
imp 5377 46
imp 5265 5378
imp 5379 46
imp 5380 46
imp 5264 5381
imp 5382 46
imp 5383 46
imp 5188 5384
imp 5385 46
imp 5386 46
imp 5131 5387
imp 5388 46
imp 5389 46
imp 5112 5390
imp 5391 46
imp 5392 46
imp 5093 5393
imp 5394 46
imp 5395 46
imp 5065 5396
imp 5397 46
+ 960 4816
v n60
+ 969 5400
= 5399 5401
+ 980 3628
+ 990 4310
= 5403 5404
imp 5405 46
imp 5402 5406
imp 5407 46
+ 1147 970
+ 1156 2353
= 5409 5410
+ 1167 991
+ 1177 961
= 5412 5413
imp 5414 46
imp 5411 5415
imp 5416 46
+ 1283 1157
+ 1291 981
= 5418 5419
+ 1301 1178
+ 1310 1148
= 5421 5422
imp 5423 46
imp 5420 5424
imp 5425 46
imp 5426 1591
imp 5427 46
imp 5428 46
imp 1327 5429
imp 5430 46
imp 5431 46
imp 1276 5432
imp 5433 46
imp 5434 46
imp 5417 5435
imp 5436 46
imp 5437 46
imp 1140 5438
imp 5439 46
imp 5440 46
imp 1089 5441
imp 5442 46
imp 5443 46
imp 5408 5444
imp 5445 46
imp 5446 46
imp 953 5447
imp 5448 46
imp 5449 46
imp 902 5450
imp 5451 46
imp 5452 46
all 5453
imp 5454 46
imp 5455 46
all 5456
imp 5457 46
imp 5458 46
all 5459
imp 5460 46
imp 5461 46
all 5462
imp 5463 46
imp 5464 46
all 5465
imp 5466 46
imp 5467 46
all 5468
imp 5469 46
imp 5470 46
all 5471
imp 5472 46
imp 5473 46
all 5474
imp 5475 46
imp 5476 46
all 5477
imp 5478 46
imp 5479 46
all 5480
imp 5481 46
imp 5482 46
all 5483
imp 5484 46
imp 5485 46
all 5486
imp 5487 46
imp 5488 46
all 5489
imp 5490 46
imp 5491 46
all 5492
imp 5493 46
imp 5494 46
all 5495
imp 5496 46
imp 5497 46
all 5498
imp 5499 46
imp 5500 46
all 5501
imp 5502 46
imp 5503 46
all 5504
imp 5505 46
imp 5506 46
all 5507
imp 5508 46
imp 5509 46
all 5510
imp 5511 46
imp 5512 46
all 5513
imp 5514 46
imp 5515 46
all 5516
imp 5517 46
imp 5518 46
all 5519
imp 5520 46
imp 5521 46
all 5522
imp 5523 46
imp 5524 46
all 5525
imp 5526 46
imp 5527 46
all 5528
imp 5529 46
imp 5530 46
all 5531
imp 5532 46
imp 5533 46
all 5534
imp 5535 46
imp 5536 46
all 5537
imp 5538 46
imp 5539 46
all 5540
imp 5541 46
imp 5542 46
all 5543
imp 5544 46
imp 5545 46
all 5546
imp 5547 46
imp 5548 46
all 5549
imp 5550 46
imp 5551 46
all 5552
imp 5553 46
imp 5554 46
all 5555
imp 5556 46
imp 5557 46
all 5558
imp 5559 46
imp 5560 3087
imp 5398 5561
imp 5030 5562
imp 5023 5563
imp 4988 5564
all 5565
all 5566
all 5567
imp 4478 46
imp 1346 5569
imp 5570 46
imp 5571 46
* 122 1
+ 5573 4993
+ 5574 931
+ 5575 15
* 122 4
+ 4989 5577
+ 5578 922
+ 5579 24
= 5576 5580
* 122 8
+ 5582 5003
+ 5583 905
+ 5584 931
+ 5585 15
* 122 11
+ 4998 5587
+ 5588 913
+ 5589 922
+ 5590 15
= 5586 5591
imp 5592 46
imp 5581 5593
imp 5594 46
imp 5595 46
all 5596
imp 5597 46
imp 5598 46
all 5599
imp 5600 46
imp 5601 46
all 5602
imp 5603 46
imp 5604 46
all 5605
imp 5606 46
* 122 122
+ 5608 2742
* 122 84
+ 2751 5610
+ 5609 5611
+ 5612 4483
+ 5613 15
* 112 122
* 122 112
+ 5615 5616
* 122 82
+ 5618 2759
+ 5617 5619
+ 5620 4489
+ 5621 11
= 5614 5622
* 15 10
+ 5624 5039
+ 5625 4504
* 15 812
+ 5627 5043
+ 5628 4514
+ 5042 5629
+ 5626 5630
* 71 10
+ 5632 5031
+ 5633 4496
v n41
* 24 812
+ 5636 5034
+ 5637 4514
+ 5635 5638
+ 5634 5639
= 5631 5640
+ 4496 5625
+ 5642 4504
+ 5627 5034
+ 4499 5644
+ 5645 4514
+ 808 5646
+ 5643 5647
+ 4504 5633
+ 5649 4496
+ 4507 5644
+ 5651 4514
+ 806 5652
+ 5650 5653
= 5648 5654
imp 5655 46
imp 5641 5656
imp 5657 46
+ 3176 5071
+ 5659 4529
+ 5644 4507
+ 5042 5661
+ 5660 5662
* 24 383
+ 5664 1825
+ 5665 4535
+ 5644 4499
+ 5635 5667
+ 5666 5668
= 5663 5669
+ 4529 5665
+ 5671 4529
+ 4514 5628
+ 5673 4507
+ 808 5674
+ 5672 5675
+ 4535 5659
+ 5677 4535
+ 4514 5637
+ 5679 4499
+ 806 5680
+ 5678 5681
= 5676 5682
imp 5683 46
imp 5670 5684
imp 5685 46
+ 5637 4499
+ 5042 5687
+ 3211 5688
+ 5628 4507
+ 5635 5690
+ 3217 5691
= 5689 5692
+ 4507 5637
+ 5694 4499
+ 808 5695
+ 3223 5696
+ 4499 5628
+ 5698 4507
+ 806 5699
+ 3229 5700
= 5697 5701
imp 5702 46
imp 5693 5703
imp 5704 46
+ 1446 4587
+ 5706 112
+ 1446 4582
+ 5708 122
= 5707 5709
+ 139 5123
+ 4576 5711
+ 5712 4587
+ 5713 84
* 65 138
+ 5715 151
+ 4576 5716
+ 5717 4582
+ 5718 82
= 5714 5719
imp 5720 46
imp 5710 5721
imp 5722 46
+ 2522 5132
+ 5724 1194
+ 5725 4
* 77 75
+ 5727 5208
+ 5728 1186
+ 5729 1
= 5726 5730
* 133 75
+ 5732 5141
+ 1165 5733
+ 5734 1194
+ 5735 11
* 135 75
+ 5737 5136
+ 1175 5738
+ 5739 1186
+ 5740 8
= 5736 5741
imp 5742 46
imp 5731 5743
imp 5744 46
+ 624 1254
+ 5746 215
+ 634 1245
+ 5748 181
= 5747 5749
+ 1225 617
+ 5751 1254
+ 5752 220
+ 1233 608
+ 5754 1245
+ 5755 217
= 5753 5756
imp 5757 46
imp 5750 5758
imp 5759 46
imp 5760 46
imp 5745 5761
imp 5762 46
imp 5763 46
all 5764
imp 5765 46
imp 5766 46
all 5767
imp 5768 46
imp 5769 46
all 5770
imp 5771 46
imp 5772 46
all 5773
imp 5774 46
* 383 75
+ 5776 5189
+ 5777 1152
* 10 5778
* 383 77
+ 2518 5780
+ 5781 1143
* 7 5782
+ 5779 5783
* 383 133
+ 5785 5199
+ 2530 5201
+ 5786 5787
+ 5788 1152
* 378 5789
* 383 135
+ 5194 5791
+ 2534 5193
+ 5792 5793
+ 5794 1143
* 380 5795
+ 5790 5796
+ 5784 5797
* 89 222
+ 5799 923
+ 5800 4664
+ 5798 5801
* 7 5778
* 10 5782
+ 5803 5804
* 380 5789
* 378 5795
+ 5806 5807
+ 5805 5808
* 87 222
+ 5810 932
+ 5811 4650
+ 5809 5812
= 5802 5813
* 10 5789
* 7 5795
+ 5815 5816
* 380 5778
* 378 5782
+ 5818 5819
+ 5817 5820
+ 5821 5797
+ 924 914
+ 4062 2
+ 5823 5824
+ 5825 4664
+ 5822 5826
* 7 5789
* 10 5795
+ 5828 5829
* 378 5778
* 380 5782
+ 5831 5832
+ 5830 5833
+ 5834 5808
+ 933 906
* 0 222
+ 5837 17
+ 5836 5838
+ 5839 4650
+ 5835 5840
= 5827 5841
imp 5842 46
imp 5814 5843
imp 5844 46
+ 450 7
+ 458 10
= 5846 5847
+ 462 378
+ 465 380
= 5849 5850
imp 5851 46
imp 5848 5852
imp 5853 46
imp 5854 46
all 5855
imp 5856 46
imp 5857 46
all 5858
imp 5859 46
imp 5860 46
all 5861
imp 5862 46
imp 5863 46
all 5864
imp 5865 46
imp 5866 46
+ 2662 5271
+ 5868 1407
+ 2670 2829
+ 5870 1067
+ 5869 5871
+ 5872 15
+ 2644 5266
+ 5874 1397
+ 2652 2824
+ 5876 1058
+ 5875 5877
+ 5878 24
= 5873 5879
+ 2614 5283
+ 1375 5881
+ 5882 1407
+ 2621 2842
+ 1038 5884
+ 5885 1067
+ 5883 5886
+ 5887 15
+ 2630 5277
+ 1384 5889
+ 5890 1397
+ 2637 2836
+ 1046 5892
+ 5893 1058
+ 5891 5894
+ 5895 15
= 5888 5896
imp 5897 46
imp 5880 5898
imp 5899 46
imp 5900 46
all 5901
imp 5902 46
imp 5903 46
all 5904
imp 5905 46
imp 5906 46
all 5907
imp 5908 46
imp 5909 46
all 5910
imp 5911 46
imp 5912 46
all 5913
imp 5914 46
imp 5915 46
all 5916
imp 5917 46
imp 5918 46
all 5919
imp 5920 46
imp 5921 46
all 5922
imp 5923 46
+ 5869 3440
+ 5925 15
+ 5875 3444
+ 5927 24
= 5926 5928
+ 5883 3451
+ 5930 15
+ 5891 3457
+ 5932 15
= 5931 5933
imp 5934 46
imp 5929 5935
imp 5936 46
imp 5937 46
all 5938
imp 5939 46
imp 5940 46
all 5941
imp 5942 46
imp 5943 46
all 5944
imp 5945 46
imp 5946 46
all 5947
imp 5948 46
imp 5949 46
all 5950
imp 5951 46
imp 5952 46
all 5953
imp 5954 46
imp 5955 46
all 5956
imp 5957 46
imp 5958 46
all 5959
imp 5960 46
= 1769 5354
imp 4771 46
imp 5962 5963
imp 5964 46
imp 5965 46
imp 3583 46
imp 3579 5967
imp 5968 46
imp 5969 46
imp 5966 5970
imp 5971 46
imp 5972 46
imp 3487 5973
imp 5974 46
imp 5975 46
imp 5961 5976
imp 5977 46
imp 5978 46
imp 5924 5979
imp 5980 46
imp 5981 46
imp 3416 5982
imp 5983 46
imp 5984 46
imp 5867 5985
imp 5986 46
imp 5987 46
imp 5845 5988
imp 5989 46
imp 5990 46
imp 5775 5991
imp 5992 46
imp 5993 46
imp 5723 5994
imp 5995 46
imp 5996 46
imp 5705 5997
imp 5998 46
imp 5999 46
imp 5686 6000
imp 6001 46
imp 6002 46
imp 5658 6003
imp 6004 46
+ 960 5400
v n61
+ 969 6007
= 6006 6008
+ 980 4310
+ 990 4816
= 6010 6011
imp 6012 46
imp 6009 6013
imp 6014 46
+ 1147 2353
+ 1156 3628
= 6016 6017
+ 1167 961
+ 1177 970
= 6019 6020
imp 6021 46
imp 6018 6022
imp 6023 46
+ 1283 981
+ 1291 991
= 6025 6026
+ 1301 1148
+ 1310 1157
= 6028 6029
imp 6030 46
imp 6027 6031
imp 6032 46
imp 6033 1591
imp 6034 46
imp 6035 46
imp 1327 6036
imp 6037 46
imp 6038 46
imp 1276 6039
imp 6040 46
imp 6041 46
imp 6024 6042
imp 6043 46
imp 6044 46
imp 1140 6045
imp 6046 46
imp 6047 46
imp 1089 6048
imp 6049 46
imp 6050 46
imp 6015 6051
imp 6052 46
imp 6053 46
imp 953 6054
imp 6055 46
imp 6056 46
imp 902 6057
imp 6058 46
imp 6059 46
all 6060
imp 6061 46
imp 6062 46
all 6063
imp 6064 46
imp 6065 46
all 6066
imp 6067 46
imp 6068 46
all 6069
imp 6070 46
imp 6071 46
all 6072
imp 6073 46
imp 6074 46
all 6075
imp 6076 46
imp 6077 46
all 6078
imp 6079 46
imp 6080 46
all 6081
imp 6082 46
imp 6083 46
all 6084
imp 6085 46
imp 6086 46
all 6087
imp 6088 46
imp 6089 46
all 6090
imp 6091 46
imp 6092 46
all 6093
imp 6094 46
imp 6095 46
all 6096
imp 6097 46
imp 6098 46
all 6099
imp 6100 46
imp 6101 46
all 6102
imp 6103 46
imp 6104 46
all 6105
imp 6106 46
imp 6107 46
all 6108
imp 6109 46
imp 6110 46
all 6111
imp 6112 46
imp 6113 46
all 6114
imp 6115 46
imp 6116 46
all 6117
imp 6118 46
imp 6119 46
all 6120
imp 6121 46
imp 6122 46
all 6123
imp 6124 46
imp 6125 46
all 6126
imp 6127 46
imp 6128 46
all 6129
imp 6130 46
imp 6131 46
all 6132
imp 6133 46
imp 6134 46
all 6135
imp 6136 46
imp 6137 46
all 6138
imp 6139 46
imp 6140 46
all 6141
imp 6142 46
imp 6143 46
all 6144
imp 6145 46
imp 6146 46
all 6147
imp 6148 46
imp 6149 46
all 6150
imp 6151 46
imp 6152 46
all 6153
imp 6154 46
imp 6155 46
all 6156
imp 6157 46
imp 6158 46
all 6159
imp 6160 46
imp 6161 46
all 6162
imp 6163 46
imp 6164 46
all 6165
imp 6166 46
imp 6167 3087
imp 6005 6168
imp 5623 6169
imp 5607 6170
imp 5572 6171
all 6172
all 6173
all 6174
all 6175
= 1342 1344
imp 4984 46
imp 6177 6178
imp 6179 46
imp 6180 46
* 81 1
+ 6182 5577
+ 6183 5004
+ 6184 15
* 81 4
+ 5573 6186
+ 6187 4999
+ 6188 24
= 6185 6189
* 81 8
+ 6191 5587
+ 6192 4990
+ 6193 5004
+ 6194 15
* 81 11
+ 5582 6196
+ 6197 4994
+ 6198 4999
+ 6199 15
= 6195 6200
imp 6201 46
imp 6190 6202
imp 6203 46
imp 6204 46
all 6205
imp 6206 46
imp 6207 46
all 6208
imp 6209 46
imp 6210 46
all 6211
imp 6212 46
imp 6213 46
all 6214
imp 6215 46
* 81 81
+ 6217 5608
* 81 82
+ 5616 6219
+ 6218 6220
+ 6221 2744
+ 6222 15
* 122 81
* 81 122
+ 6224 6225
* 81 112
+ 6227 5618
+ 6226 6228
+ 6229 2752
+ 6230 11
= 6223 6231
* 15 3
+ 6233 5632
+ 6234 5040
* 15 808
+ 6236 5636
+ 6237 5051
+ 5635 6238
+ 6235 6239
* 71 3
+ 6241 5624
+ 6242 5032
v n42
* 24 808
+ 6245 5627
+ 6246 5051
+ 6244 6247
+ 6243 6248
= 6240 6249
+ 5032 6234
+ 6251 5040
+ 6236 5627
+ 5035 6253
+ 6254 5051
+ 806 6255
+ 6252 6256
+ 5040 6242
+ 6258 5032
+ 5044 6253
+ 6260 5051
+ 5042 6261
+ 6259 6262
= 6257 6263
imp 6264 46
imp 6250 6265
imp 6266 46
+ 3841 5664
+ 6268 5066
+ 6253 5044
+ 5635 6270
+ 6269 6271
* 24 378
+ 6273 3176
+ 6274 5072
+ 6253 5035
+ 6244 6276
+ 6275 6277
= 6272 6278
+ 5066 6274
+ 6280 5066
+ 5051 6237
+ 6282 5044
+ 806 6283
+ 6281 6284
+ 5072 6268
+ 6286 5072
+ 5051 6246
+ 6288 5035
+ 5042 6289
+ 6287 6290
= 6285 6291
imp 6292 46
imp 6279 6293
imp 6294 46
+ 6246 5035
+ 5635 6296
+ 3876 6297
+ 6237 5044
+ 6244 6299
+ 3882 6300
= 6298 6301
+ 5044 6246
+ 6303 5035
+ 806 6304
+ 3888 6305
+ 5035 6237
+ 6307 5044
+ 5042 6308
+ 3894 6309
= 6306 6310
imp 6311 46
imp 6302 6312
imp 6313 46
+ 148 139
+ 5123 227
+ 6315 6316
+ 6317 122
+ 151 221
+ 6315 6319
+ 6320 81
= 6318 6321
+ 151 227
+ 148 5715
+ 6323 6324
+ 6325 6316
+ 6326 82
* 65 135
+ 6328 139
+ 6323 6329
+ 6330 6319
+ 6331 112
= 6327 6332
imp 6333 46
imp 6322 6334
imp 6335 46
* 179 77
+ 6337 2025
+ 2523 6338
+ 6339 4
+ 5132 259
+ 2535 6341
+ 6342 1
= 6340 6343
* 75 179
+ 5201 6345
* 77 72
* 179 75
+ 6347 6348
+ 6346 6349
+ 6350 6338
+ 6351 11
* 72 179
+ 5208 6353
* 179 72
+ 6355 5727
+ 6354 6356
+ 6357 6341
+ 6358 8
= 6352 6359
imp 6360 46
imp 6344 6361
imp 6362 46
+ 616 298
+ 2203 6364
+ 6365 215
+ 607 290
+ 2209 6367
+ 6368 181
= 6366 6369
+ 633 313
+ 6371 2198
+ 6372 6364
+ 6373 220
+ 623 304
+ 6375 2193
+ 6376 6367
+ 6377 217
= 6374 6378
imp 6379 46
imp 6370 6380
imp 6381 46
imp 6382 46
imp 6363 6383
imp 6384 46
imp 6385 46
all 6386
imp 6387 46
imp 6388 46
all 6389
imp 6390 46
imp 6391 46
all 6392
imp 6393 46
imp 6394 46
all 6395
imp 6396 46
* 378 72
+ 6398 5776
+ 6399 5195
* 3 6400
* 383 72
* 378 75
+ 6402 6403
+ 6404 5190
* 10 6405
+ 6401 6406
* 378 77
+ 6408 5785
+ 6409 2531
+ 6410 5195
* 380 6411
* 378 133
+ 5780 6413
+ 6414 2519
+ 6415 5190
* 7 6416
+ 6412 6417
+ 6407 6418
+ 5810 911
+ 6420 5255
+ 6419 6421
* 10 6400
* 3 6405
+ 6423 6424
* 7 6411
* 380 6416
+ 6426 6427
+ 6425 6428
* 84 222
+ 6430 923
+ 6431 5241
+ 6429 6432
= 6422 6433
* 3 6411
* 10 6416
+ 6435 6436
* 7 6400
* 380 6405
+ 6438 6439
+ 6437 6440
+ 6441 6418
+ 933 929
+ 5837 932
+ 6443 6444
+ 6445 5255
+ 6442 6446
* 10 6411
* 3 6416
+ 6448 6449
* 380 6400
* 7 6405
+ 6451 6452
+ 6450 6453
+ 6454 6428
+ 904 914
+ 5799 2
+ 6456 6457
+ 6458 5241
+ 6455 6459
= 6447 6460
imp 6461 46
imp 6434 6462
imp 6463 46
+ 450 10
+ 458 3
= 6465 6466
+ 462 380
+ 465 7
= 6468 6469
imp 6470 46
imp 6467 6471
imp 6472 46
imp 6473 46
all 6474
imp 6475 46
imp 6476 46
all 6477
imp 6478 46
imp 6479 46
all 6480
imp 6481 46
imp 6482 46
all 6483
imp 6484 46
imp 6485 46
+ 2645 5284
+ 2653 2843
+ 6487 6488
+ 6489 15
+ 2663 5278
+ 2671 2837
+ 6491 6492
+ 6493 24
= 6490 6494
+ 5267 2631
+ 6496 5284
+ 2825 2638
+ 6498 2843
+ 6497 6499
+ 6500 15
+ 5272 2615
+ 6502 5278
+ 2830 2622
+ 6504 2837
+ 6503 6505
+ 6506 15
= 6501 6507
imp 6508 46
imp 6495 6509
imp 6510 46
imp 6511 46
all 6512
imp 6513 46
imp 6514 46
all 6515
imp 6516 46
imp 6517 46
all 6518
imp 6519 46
imp 6520 46
all 6521
imp 6522 46
imp 6523 46
all 6524
imp 6525 46
imp 6526 46
all 6527
imp 6528 46
imp 6529 46
all 6530
imp 6531 46
imp 6532 46
all 6533
imp 6534 46
+ 6487 4119
+ 6536 15
+ 6491 4124
+ 6538 24
= 6537 6539
+ 6497 4132
+ 6541 15
+ 6503 4139
+ 6543 15
= 6542 6544
imp 6545 46
imp 6540 6546
imp 6547 46
imp 6548 46
all 6549
imp 6550 46
imp 6551 46
all 6552
imp 6553 46
imp 6554 46
all 6555
imp 6556 46
imp 6557 46
all 6558
imp 6559 46
imp 6560 46
all 6561
imp 6562 46
imp 6563 46
all 6564
imp 6565 46
imp 6566 46
all 6567
imp 6568 46
imp 6569 46
all 6570
imp 6571 46
imp 5355 46
imp 1770 6573
imp 6574 46
imp 6575 46
imp 4265 46
imp 4261 6577
imp 6578 46
imp 6579 46
imp 6576 6580
imp 6581 46
imp 6582 46
imp 4169 6583
imp 6584 46
imp 6585 46
imp 6572 6586
imp 6587 46
imp 6588 46
imp 6535 6589
imp 6590 46
imp 6591 46
imp 4094 6592
imp 6593 46
imp 6594 46
imp 6486 6595
imp 6596 46
imp 6597 46
imp 6464 6598
imp 6599 46
imp 6600 46
imp 6397 6601
imp 6602 46
imp 6603 46
imp 6336 6604
imp 6605 46
imp 6606 46
imp 6314 6607
imp 6608 46
imp 6609 46
imp 6295 6610
imp 6611 46
imp 6612 46
imp 6267 6613
imp 6614 46
+ 960 6007
v n62
+ 969 6617
= 6616 6618
+ 980 4816
+ 990 5400
= 6620 6621
imp 6622 46
imp 6619 6623
imp 6624 46
+ 1147 3628
+ 1156 4310
= 6626 6627
+ 1167 970
+ 1177 2353
= 6629 6630
imp 6631 46
imp 6628 6632
imp 6633 46
+ 1283 991
+ 1291 961
= 6635 6636
+ 1301 1157
+ 1310 981
= 6638 6639
imp 6640 46
imp 6637 6641
imp 6642 46
imp 6643 1591
imp 6644 46
imp 6645 46
imp 1327 6646
imp 6647 46
imp 6648 46
imp 1276 6649
imp 6650 46
imp 6651 46
imp 6634 6652
imp 6653 46
imp 6654 46
imp 1140 6655
imp 6656 46
imp 6657 46
imp 1089 6658
imp 6659 46
imp 6660 46
imp 6625 6661
imp 6662 46
imp 6663 46
imp 953 6664
imp 6665 46
imp 6666 46
imp 902 6667
imp 6668 46
imp 6669 46
all 6670
imp 6671 46
imp 6672 46
all 6673
imp 6674 46
imp 6675 46
all 6676
imp 6677 46
imp 6678 46
all 6679
imp 6680 46
imp 6681 46
all 6682
imp 6683 46
imp 6684 46
all 6685
imp 6686 46
imp 6687 46
all 6688
imp 6689 46
imp 6690 46
all 6691
imp 6692 46
imp 6693 46
all 6694
imp 6695 46
imp 6696 46
all 6697
imp 6698 46
imp 6699 46
all 6700
imp 6701 46
imp 6702 46
all 6703
imp 6704 46
imp 6705 46
all 6706
imp 6707 46
imp 6708 46
all 6709
imp 6710 46
imp 6711 46
all 6712
imp 6713 46
imp 6714 46
all 6715
imp 6716 46
imp 6717 46
all 6718
imp 6719 46
imp 6720 46
all 6721
imp 6722 46
imp 6723 46
all 6724
imp 6725 46
imp 6726 46
all 6727
imp 6728 46
imp 6729 46
all 6730
imp 6731 46
imp 6732 46
all 6733
imp 6734 46
imp 6735 46
all 6736
imp 6737 46
imp 6738 46
all 6739
imp 6740 46
imp 6741 46
all 6742
imp 6743 46
imp 6744 46
all 6745
imp 6746 46
imp 6747 46
all 6748
imp 6749 46
imp 6750 46
all 6751
imp 6752 46
imp 6753 46
all 6754
imp 6755 46
imp 6756 46
all 6757
imp 6758 46
imp 6759 46
all 6760
imp 6761 46
imp 6762 46
all 6763
imp 6764 46
imp 6765 46
all 6766
imp 6767 46
imp 6768 46
all 6769
imp 6770 46
imp 6771 46
all 6772
imp 6773 46
imp 6774 46
all 6775
imp 6776 46
imp 6777 3087
imp 6615 6778
imp 6232 6779
imp 6216 6780
imp 6181 6781
all 6782
all 6783
all 6784
all 6785
all 6786
* 102 1
+ 6788 6186
+ 6789 5588
+ 6790 15
* 102 4
+ 6182 6792
+ 6793 5583
+ 6794 24
= 6791 6795
* 102 8
+ 6797 6196
+ 6798 5574
+ 6799 5588
+ 6800 15
* 102 11
+ 6191 6802
+ 6803 5578
+ 6804 5583
+ 6805 15
= 6801 6806
imp 6807 46
imp 6796 6808
imp 6809 46
imp 6810 46
all 6811
imp 6812 46
imp 6813 46
all 6814
imp 6815 46
imp 6816 46
all 6817
imp 6818 46
imp 6819 46
all 6820
imp 6821 46
* 102 102
+ 6823 6217
* 102 112
+ 6225 6825
+ 6824 6826
+ 6827 5609
+ 6828 15
* 81 102
* 102 81
+ 6830 6831
* 102 122
+ 6833 6227
+ 6832 6834
+ 6835 5617
+ 6836 11
= 6829 6837
* 15 0
+ 6839 6241
+ 6840 5633
* 15 806
+ 6842 6245
+ 6843 5644
+ 6244 6844
+ 6841 6845
* 71 0
+ 6847 6233
+ 6848 5625
v n43
* 24 806
+ 6851 6236
+ 6852 5644
+ 6850 6853
+ 6849 6854
= 6846 6855
+ 5625 6840
+ 6857 5633
+ 6842 6236
+ 5628 6859
+ 6860 5644
+ 5042 6861
+ 6858 6862
+ 5633 6848
+ 6864 5625
+ 5637 6859
+ 6866 5644
+ 5635 6867
+ 6865 6868
= 6863 6869
imp 6870 46
imp 6856 6871
imp 6872 46
+ 4495 6273
+ 6874 5659
+ 6859 5637
+ 6244 6876
+ 6875 6877
* 24 380
+ 6879 3841
+ 6880 5665
+ 6859 5628
+ 6850 6882
+ 6881 6883
= 6878 6884
+ 5659 6880
+ 6886 5659
+ 5644 6843
+ 6888 5637
+ 5042 6889
+ 6887 6890
+ 5665 6874
+ 6892 5665
+ 5644 6852
+ 6894 5628
+ 5635 6895
+ 6893 6896
= 6891 6897
imp 6898 46
imp 6885 6899
imp 6900 46
+ 6852 5628
+ 6244 6902
+ 4530 6903
+ 6843 5637
+ 6850 6905
+ 4536 6906
= 6904 6907
+ 5637 6852
+ 6909 5628
+ 5042 6910
+ 4542 6911
+ 5628 6843
+ 6913 5637
+ 5635 6914
+ 4548 6915
= 6912 6916
imp 6917 46
imp 6908 6918
imp 6919 46
+ 1440 1924
+ 6921 81
+ 1440 1927
+ 6923 102
= 6922 6924
+ 134 6328
+ 1931 6926
+ 6927 1924
+ 6928 112
* 65 133
+ 6930 148
+ 1931 6931
+ 6932 1927
+ 6933 122
= 6929 6934
imp 6935 46
imp 6925 6936
imp 6937 46
+ 2515 2521
+ 6939 1946
+ 6940 4
* 72 62
+ 6942 2517
+ 6943 1951
+ 6944 1
= 6941 6945
* 62 176
+ 6947 6353
* 176 62
+ 6949 6355
+ 6948 6950
+ 6951 1946
+ 6952 11
* 72 176
* 62 179
+ 6954 6955
* 179 62
* 176 72
+ 6957 6958
+ 6956 6959
+ 6960 1951
+ 6961 8
= 6953 6962
imp 6963 46
imp 6946 6964
imp 6965 46
+ 605 1972
+ 6967 215
+ 614 1976
+ 6969 181
= 6968 6970
+ 1980 627
+ 6972 1972
+ 6973 220
+ 1985 637
+ 6975 1976
+ 6976 217
= 6974 6977
imp 6978 46
imp 6971 6979
imp 6980 46
imp 6981 46
imp 6966 6982
imp 6983 46
imp 6984 46
all 6985
imp 6986 46
imp 6987 46
all 6988
imp 6989 46
imp 6990 46
all 6991
imp 6992 46
imp 6993 46
all 6994
imp 6995 46
* 380 62
+ 6997 6398
+ 6998 5781
* 0 6999
* 378 62
* 380 72
+ 7001 7002
+ 7003 5777
* 3 7004
+ 7000 7005
* 380 75
+ 7007 6408
* 383 62
+ 7009 2529
+ 7008 7010
+ 7011 5781
* 7 7012
* 380 77
+ 6403 7014
+ 2527 6402
+ 7015 7016
+ 7017 5777
* 10 7018
+ 7013 7019
+ 7006 7020
+ 6430 903
+ 7022 5836
+ 7021 7023
* 3 6999
* 0 7004
+ 7025 7026
* 10 7012
* 7 7018
+ 7028 7029
+ 7027 7030
* 82 222
+ 7032 911
+ 7033 5823
+ 7031 7034
= 7024 7035
* 0 7012
* 3 7018
+ 7037 7038
* 10 6999
* 7 7004
+ 7040 7041
+ 7039 7042
+ 7043 7020
+ 904 920
+ 7045 5800
+ 7046 5836
+ 7044 7047
* 3 7012
* 0 7018
+ 7049 7050
* 7 6999
* 10 7004
+ 7052 7053
+ 7051 7054
+ 7055 7030
+ 912 929
+ 7057 5811
+ 7058 5823
+ 7056 7059
= 7048 7060
imp 7061 46
imp 7036 7062
imp 7063 46
+ 2627 2661
+ 7065 5889
+ 2634 2669
+ 7067 5892
+ 7066 7068
+ 7069 15
+ 2611 2643
+ 7071 5881
+ 2618 2651
+ 7073 5884
+ 7072 7074
+ 7075 24
= 7070 7076
+ 2665 2613
+ 5868 7078
+ 7079 5889
+ 2673 2620
+ 5870 7081
+ 7082 5892
+ 7080 7083
+ 7084 15
+ 2647 2629
+ 5874 7086
+ 7087 5881
+ 2655 2636
+ 5876 7089
+ 7090 5884
+ 7088 7091
+ 7092 15
= 7085 7093
imp 7094 46
imp 7077 7095
imp 7096 46
imp 7097 46
all 7098
imp 7099 46
imp 7100 46
all 7101
imp 7102 46
imp 7103 46
all 7104
imp 7105 46
imp 7106 46
all 7107
imp 7108 46
imp 7109 46
all 7110
imp 7111 46
imp 7112 46
all 7113
imp 7114 46
imp 7115 46
all 7116
imp 7117 46
imp 7118 46
all 7119
imp 7120 46
+ 7066 1042
+ 7122 15
+ 7072 1050
+ 7124 24
= 7123 7125
+ 7080 1060
+ 7127 15
+ 7088 1069
+ 7129 15
= 7128 7130
imp 7131 46
imp 7126 7132
imp 7133 46
imp 7134 46
all 7135
imp 7136 46
imp 7137 46
all 7138
imp 7139 46
imp 7140 46
all 7141
imp 7142 46
imp 7143 46
all 7144
imp 7145 46
imp 7146 46
all 7147
imp 7148 46
imp 7149 46
all 7150
imp 7151 46
imp 7152 46
all 7153
imp 7154 46
imp 7155 46
all 7156
imp 7157 46
imp 5962 46
imp 3133 7159
imp 7160 46
imp 7161 46
imp 746 46
imp 4775 7163
imp 7164 46
imp 7165 46
imp 7162 7166
imp 7167 46
imp 7168 46
imp 4732 7169
imp 7170 46
imp 7171 46
imp 7158 7172
imp 7173 46
imp 7174 46
imp 7121 7175
imp 7176 46
imp 7177 46
imp 4695 7178
imp 7179 46
imp 7180 46
imp 1372 7181
imp 7182 46
imp 7183 46
imp 7064 7184
imp 7185 46
imp 7186 46
imp 6996 7187
imp 7188 46
imp 7189 46
imp 6938 7190
imp 7191 46
imp 7192 46
imp 6920 7193
imp 7194 46
imp 7195 46
imp 6901 7196
imp 7197 46
imp 7198 46
imp 6873 7199
imp 7200 46
+ 960 6617
v n63
+ 969 7203
= 7202 7204
+ 980 5400
+ 990 6007
= 7206 7207
imp 7208 46
imp 7205 7209
imp 7210 46
+ 1147 4310
+ 1156 4816
= 7212 7213
+ 1167 2353
+ 1177 3628
= 7215 7216
imp 7217 46
imp 7214 7218
imp 7219 46
+ 1283 961
+ 1291 970
= 7221 7222
+ 1301 981
+ 1310 991
= 7224 7225
imp 7226 46
imp 7223 7227
imp 7228 46
imp 7229 1591
imp 7230 46
imp 7231 46
imp 1327 7232
imp 7233 46
imp 7234 46
imp 1276 7235
imp 7236 46
imp 7237 46
imp 7220 7238
imp 7239 46
imp 7240 46
imp 1140 7241
imp 7242 46
imp 7243 46
imp 1089 7244
imp 7245 46
imp 7246 46
imp 7211 7247
imp 7248 46
imp 7249 46
imp 953 7250
imp 7251 46
imp 7252 46
imp 902 7253
imp 7254 46
imp 7255 46
all 7256
imp 7257 46
imp 7258 46
all 7259
imp 7260 46
imp 7261 46
all 7262
imp 7263 46
imp 7264 46
all 7265
imp 7266 46
imp 7267 46
all 7268
imp 7269 46
imp 7270 46
all 7271
imp 7272 46
imp 7273 46
all 7274
imp 7275 46
imp 7276 46
all 7277
imp 7278 46
imp 7279 46
all 7280
imp 7281 46
imp 7282 46
all 7283
imp 7284 46
imp 7285 46
all 7286
imp 7287 46
imp 7288 46
all 7289
imp 7290 46
imp 7291 46
all 7292
imp 7293 46
imp 7294 46
all 7295
imp 7296 46
imp 7297 46
all 7298
imp 7299 46
imp 7300 46
all 7301
imp 7302 46
imp 7303 46
all 7304
imp 7305 46
imp 7306 46
all 7307
imp 7308 46
imp 7309 46
all 7310
imp 7311 46
imp 7312 46
all 7313
imp 7314 46
imp 7315 46
all 7316
imp 7317 46
imp 7318 46
all 7319
imp 7320 46
imp 7321 46
all 7322
imp 7323 46
imp 7324 46
all 7325
imp 7326 46
imp 7327 46
all 7328
imp 7329 46
imp 7330 46
all 7331
imp 7332 46
imp 7333 46
all 7334
imp 7335 46
imp 7336 46
all 7337
imp 7338 46
imp 7339 46
all 7340
imp 7341 46
imp 7342 46
all 7343
imp 7344 46
imp 7345 46
all 7346
imp 7347 46
imp 7348 46
all 7349
imp 7350 46
imp 7351 46
all 7352
imp 7353 46
imp 7354 46
all 7355
imp 7356 46
imp 7357 46
all 7358
imp 7359 46
imp 7360 46
all 7361
imp 7362 46
imp 7363 3087
imp 7201 7364
imp 6838 7365
imp 6822 7366
imp 1350 7367
all 7368
all 7369
all 7370
all 7371
all 7372
all 7373
+ 811 15
= 7375 1341
imp 6177 46
imp 7376 7377
imp 7378 46
imp 7379 46
* 811 1
+ 7381 6792
+ 7382 6197
+ 7383 15
* 811 4
+ 6788 7385
+ 7386 6192
+ 7387 24
= 7384 7388
* 811 8
+ 7390 6802
+ 7391 6183
+ 7392 6197
+ 7393 15
* 811 11
+ 6797 7395
+ 7396 6187
+ 7397 6192
+ 7398 15
= 7394 7399
imp 7400 46
imp 7389 7401
imp 7402 46
imp 7403 46
all 7404
imp 7405 46
imp 7406 46
all 7407
imp 7408 46
imp 7409 46
all 7410
imp 7411 46
imp 7412 46
all 7413
imp 7414 46
+ 822 6823
* 811 122
+ 6831 7417
+ 7416 7418
+ 7419 6218
+ 7420 15
* 102 811
* 811 102
+ 7422 7423
* 811 81
+ 7425 6833
+ 7424 7426
+ 7427 6226
+ 7428 11
= 7421 7429
+ 90 6847
+ 7431 6242
* 15 5042
+ 7433 6851
+ 7434 6253
+ 6850 7435
+ 7432 7436
* 71 89
+ 7438 6839
+ 7439 6234
* 24 5042
+ 7441 6842
+ 7442 6253
+ 1333 7443
+ 7440 7444
= 7437 7445
+ 6234 7431
+ 7447 6242
+ 7433 6842
+ 6237 7449
+ 7450 6253
+ 5635 7451
+ 7448 7452
+ 6242 7439
+ 7454 6234
+ 6246 7449
+ 7456 6253
+ 6244 7457
+ 7455 7458
= 7453 7459
imp 7460 46
imp 7446 7461
imp 7462 46
+ 5031 6879
+ 7464 6268
+ 7449 6246
+ 6850 7466
+ 7465 7467
* 24 7
+ 7469 4495
+ 7470 6274
+ 7449 6237
+ 1333 7472
+ 7471 7473
= 7468 7474
+ 6268 7470
+ 7476 6268
+ 6253 7434
+ 7478 6246
+ 5635 7479
+ 7477 7480
+ 6274 7464
+ 7482 6274
+ 6253 7442
+ 7484 6237
+ 6244 7485
+ 7483 7486
= 7481 7487
imp 7488 46
imp 7475 7489
imp 7490 46
+ 7442 6237
+ 6850 7492
+ 5067 7493
+ 7434 6246
+ 1333 7495
+ 5073 7496
= 7494 7497
+ 6246 7442
+ 7499 6237
+ 5635 7500
+ 5079 7501
+ 6237 7434
+ 7503 6246
+ 6244 7504
+ 5085 7505
= 7502 7506
imp 7507 46
imp 7498 7508
imp 7509 46
+ 78 216
+ 7511 1924
+ 7512 102
+ 7511 1927
+ 7514 811
= 7513 7515
+ 78 239
+ 1931 7517
+ 7518 1924
+ 7519 122
* 65 77
+ 7521 216
+ 1931 7522
+ 7523 1927
+ 7524 81
= 7520 7525
imp 7526 46
imp 7516 7527
imp 7528 46
+ 2514 248
+ 7530 1946
+ 7531 4
* 174 385
* 385 174
+ 7533 7534
+ 7535 1951
+ 7536 1
= 7532 7537
* 385 176
+ 7539 265
* 176 385
+ 7541 268
+ 7540 7542
+ 7543 1946
+ 7544 11
* 385 179
+ 257 7546
* 179 385
+ 7548 256
+ 7547 7549
+ 7550 1951
+ 7551 8
= 7545 7552
imp 7553 46
imp 7538 7554
imp 7555 46
+ 566 295
+ 7557 1972
+ 7558 215
+ 548 287
+ 7560 1976
+ 7561 181
= 7559 7562
+ 517 316
+ 1980 7564
+ 7565 1972
+ 7566 220
+ 533 307
+ 1985 7568
+ 7569 1976
+ 7570 217
= 7567 7571
imp 7572 46
imp 7563 7573
imp 7574 46
imp 7575 46
imp 7556 7576
imp 7577 46
imp 7578 46
all 7579
imp 7580 46
imp 7581 46
all 7582
imp 7583 46
imp 7584 46
all 7585
imp 7586 46
imp 7587 46
all 7588
imp 7589 46
* 7 385
+ 7591 6997
+ 7592 6404
* 89 7593
* 380 385
* 7 62
+ 7595 7596
+ 7597 6399
* 0 7598
+ 7594 7599
* 7 72
+ 7601 7007
* 378 385
+ 7603 7009
+ 7602 7604
+ 7605 6404
* 10 7606
* 7 75
+ 7002 7608
* 383 385
+ 7610 7001
+ 7609 7611
+ 7612 6399
* 3 7613
+ 7607 7614
+ 7600 7615
+ 7032 4989
+ 7617 6456
+ 7616 7618
* 0 7593
* 89 7598
+ 7620 7621
* 3 7606
* 10 7613
+ 7623 7624
+ 7622 7625
* 112 222
+ 7627 903
+ 7628 6443
+ 7626 7629
= 7619 7630
* 89 7606
* 0 7613
+ 7632 7633
* 3 7593
* 10 7598
+ 7635 7636
+ 7634 7637
+ 7638 7615
+ 912 4998
+ 7640 6420
+ 7641 6456
+ 7639 7642
* 0 7606
* 89 7613
+ 7644 7645
* 10 7593
* 3 7598
+ 7647 7648
+ 7646 7649
+ 7650 7625
+ 4993 920
+ 7652 6431
+ 7653 6443
+ 7651 7654
= 7643 7655
imp 7656 46
imp 7631 7657
imp 7658 46
+ 2616 2827
+ 7660 15
+ 2632 2832
+ 7662 24
= 7661 7663
+ 2650 2839
+ 7665 15
+ 2668 2845
+ 7667 15
= 7666 7668
imp 7669 46
imp 7664 7670
imp 7671 46
imp 7672 46
all 7673
imp 7674 46
imp 7675 46
all 7676
imp 7677 46
imp 7678 46
all 7679
imp 7680 46
imp 7681 46
all 7682
imp 7683 46
imp 7684 46
all 7685
imp 7686 46
imp 7687 46
all 7688
imp 7689 46
imp 7690 46
all 7691
imp 7692 46
imp 7693 46
all 7694
imp 7695 46
imp 2300 46
imp 5359 7697
imp 7698 46
imp 7699 46
imp 1774 7700
imp 7701 46
imp 7702 46
imp 5316 7703
imp 7704 46
imp 7705 46
imp 7696 7706
imp 7707 46
imp 7708 46
imp 2706 7709
imp 7710 46
imp 7711 46
imp 5265 7712
imp 7713 46
imp 7714 46
imp 2588 7715
imp 7716 46
imp 7717 46
imp 7659 7718
imp 7719 46
imp 7720 46
imp 7590 7721
imp 7722 46
imp 7723 46
imp 7529 7724
imp 7725 46
imp 7726 46
imp 7510 7727
imp 7728 46
imp 7729 46
imp 7491 7730
imp 7731 46
imp 7732 46
imp 7463 7733
imp 7734 46
+ 960 7203
v n64
+ 969 7737
= 7736 7738
+ 980 6007
+ 990 6617
= 7740 7741
imp 7742 46
imp 7739 7743
imp 7744 46
+ 1147 4816
+ 1156 5400
= 7746 7747
+ 1167 3628
+ 1177 4310
= 7749 7750
imp 7751 46
imp 7748 7752
imp 7753 46
+ 1283 970
+ 1291 2353
= 7755 7756
+ 1301 991
+ 1310 961
= 7758 7759
imp 7760 46
imp 7757 7761
imp 7762 46
imp 7763 1591
imp 7764 46
imp 7765 46
imp 1327 7766
imp 7767 46
imp 7768 46
imp 1276 7769
imp 7770 46
imp 7771 46
imp 7754 7772
imp 7773 46
imp 7774 46
imp 1140 7775
imp 7776 46
imp 7777 46
imp 1089 7778
imp 7779 46
imp 7780 46
imp 7745 7781
imp 7782 46
imp 7783 46
imp 953 7784
imp 7785 46
imp 7786 46
imp 902 7787
imp 7788 46
imp 7789 46
all 7790
imp 7791 46
imp 7792 46
all 7793
imp 7794 46
imp 7795 46
all 7796
imp 7797 46
imp 7798 46
all 7799
imp 7800 46
imp 7801 46
all 7802
imp 7803 46
imp 7804 46
all 7805
imp 7806 46
imp 7807 46
all 7808
imp 7809 46
imp 7810 46
all 7811
imp 7812 46
imp 7813 46
all 7814
imp 7815 46
imp 7816 46
all 7817
imp 7818 46
imp 7819 46
all 7820
imp 7821 46
imp 7822 46
all 7823
imp 7824 46
imp 7825 46
all 7826
imp 7827 46
imp 7828 46
all 7829
imp 7830 46
imp 7831 46
all 7832
imp 7833 46
imp 7834 46
all 7835
imp 7836 46
imp 7837 46
all 7838
imp 7839 46
imp 7840 46
all 7841
imp 7842 46
imp 7843 46
all 7844
imp 7845 46
imp 7846 46
all 7847
imp 7848 46
imp 7849 46
all 7850
imp 7851 46
imp 7852 46
all 7853
imp 7854 46
imp 7855 46
all 7856
imp 7857 46
imp 7858 46
all 7859
imp 7860 46
imp 7861 46
all 7862
imp 7863 46
imp 7864 46
all 7865
imp 7866 46
imp 7867 46
all 7868
imp 7869 46
imp 7870 46
all 7871
imp 7872 46
imp 7873 46
all 7874
imp 7875 46
imp 7876 46
all 7877
imp 7878 46
imp 7879 46
all 7880
imp 7881 46
imp 7882 46
all 7883
imp 7884 46
imp 7885 46
all 7886
imp 7887 46
imp 7888 46
all 7889
imp 7890 46
imp 7891 46
all 7892
imp 7893 46
imp 7894 46
all 7895
imp 7896 46
imp 7897 3087
imp 7735 7898
imp 7430 7899
imp 7415 7900
imp 7380 7901
all 7902
all 7903
all 7904
all 7905
all 7906
all 7907
all 7908
+ 812 15
= 7910 7375
imp 1343 46
imp 7911 7912
imp 7913 46
imp 7914 46
* 812 1
+ 7916 7385
+ 7917 6803
+ 7918 15
* 812 4
+ 7381 7920
+ 7921 6798
+ 7922 24
= 7919 7923
* 812 8
+ 7925 7395
+ 7926 6789
+ 7927 6803
+ 7928 15
* 812 11
+ 7390 7930
+ 7931 6793
+ 7932 6798
+ 7933 15
= 7929 7934
imp 7935 46
imp 7924 7936
imp 7937 46
imp 7938 46
all 7939
imp 7940 46
imp 7941 46
all 7942
imp 7943 46
imp 7944 46
all 7945
imp 7946 46
imp 7947 46
all 7948
imp 7949 46
* 812 81
+ 7423 7951
+ 823 7952
+ 7953 6824
+ 7954 15
* 812 102
+ 7956 7425
+ 815 7957
+ 7958 6832
+ 7959 11
= 7955 7960
+ 88 7438
+ 7962 6848
* 15 5635
+ 7964 7441
+ 7965 6859
+ 1333 7966
+ 7963 7967
* 71 87
+ 7969 90
+ 7970 6840
* 24 5635
+ 7972 7433
+ 7973 6859
+ 1335 7974
+ 7971 7975
= 7968 7976
+ 6840 7962
+ 7978 6848
+ 7964 7433
+ 6843 7980
+ 7981 6859
+ 6244 7982
+ 7979 7983
+ 6848 7970
+ 7985 6840
+ 6852 7980
+ 7987 6859
+ 6850 7988
+ 7986 7989
= 7984 7990
imp 7991 46
imp 7977 7992
imp 7993 46
+ 5624 7469
+ 7995 6874
+ 7980 6852
+ 1333 7997
+ 7996 7998
* 24 10
+ 8000 5031
+ 8001 6880
+ 7980 6843
+ 1335 8003
+ 8002 8004
= 7999 8005
+ 6874 8001
+ 8007 6874
+ 6859 7965
+ 8009 6852
+ 6244 8010
+ 8008 8011
+ 6880 7995
+ 8013 6880
+ 6859 7973
+ 8015 6843
+ 6850 8016
+ 8014 8017
= 8012 8018
imp 8019 46
imp 8006 8020
imp 8021 46
+ 7973 6843
+ 1333 8023
+ 5660 8024
+ 7965 6852
+ 1335 8026
+ 5666 8027
= 8025 8028
+ 6852 7973
+ 8030 6843
+ 6244 8031
+ 5672 8032
+ 6843 7965
+ 8034 6852
+ 6850 8035
+ 5678 8036
= 8033 8037
imp 8038 46
imp 8029 8039
imp 8040 46
+ 1925 811
+ 1928 812
= 8042 8043
+ 1934 81
+ 1939 102
= 8045 8046
imp 8047 46
imp 8044 8048
imp 8049 46
* 10 383
+ 8051 7591
+ 8052 7003
* 87 8053
* 10 385
+ 2892 8055
+ 8056 6998
* 89 8057
+ 8054 8058
* 10 62
+ 8060 7601
+ 2883 7603
+ 8061 8062
+ 8063 7003
* 3 8064
* 10 72
+ 7596 8066
+ 2869 7595
+ 8067 8068
+ 8069 6998
* 0 8070
+ 8065 8071
+ 8059 8072
+ 7627 5573
+ 8074 7057
+ 8073 8075
* 89 8053
* 87 8057
+ 8077 8078
* 0 8064
* 3 8070
+ 8080 8081
+ 8079 8082
* 122 222
+ 8084 4989
+ 8085 7045
+ 8083 8086
= 8076 8087
* 87 8064
* 89 8070
+ 8089 8090
* 0 8053
* 3 8057
+ 8092 8093
+ 8091 8094
+ 8095 8072
+ 4993 5582
+ 8097 7022
+ 8098 7057
+ 8096 8099
* 89 8064
* 87 8070
+ 8101 8102
* 3 8053
* 0 8057
+ 8104 8105
+ 8103 8106
+ 8107 8082
+ 5577 4998
+ 8109 7033
+ 8110 7045
+ 8108 8111
= 8100 8112
imp 8113 46
imp 8088 8114
imp 8115 46
+ 450 89
+ 458 87
= 8117 8118
+ 462 3
+ 465 0
= 8120 8121
imp 8122 46
imp 8119 8123
imp 8124 46
imp 8125 46
all 8126
imp 8127 46
imp 8128 46
all 8129
imp 8130 46
imp 8131 46
all 8132
imp 8133 46
imp 8134 46
all 8135
imp 8136 46
imp 8137 46
* 215 812
+ 8139 2626
+ 8140 7086
* 1 122
+ 8142 2633
+ 8143 7089
+ 8141 8144
+ 8145 15
* 217 812
+ 8147 2610
+ 8148 7078
* 4 122
+ 8150 2617
+ 8151 7081
+ 8149 8152
+ 8153 24
= 8146 8154
* 220 812
+ 8156 2664
+ 7065 8157
+ 8158 7086
* 8 122
+ 8160 2672
+ 7067 8161
+ 8162 7089
+ 8159 8163
+ 8164 15
* 222 812
+ 8166 2646
+ 7071 8167
+ 8168 7078
* 11 122
+ 8170 2654
+ 7073 8171
+ 8172 7081
+ 8169 8173
+ 8174 15
= 8165 8175
imp 8176 46
imp 8155 8177
imp 8178 46
imp 8179 46
all 8180
imp 8181 46
imp 8182 46
all 8183
imp 8184 46
imp 8185 46
all 8186
imp 8187 46
imp 8188 46
all 8189
imp 8190 46
imp 8191 46
all 8192
imp 8193 46
imp 8194 46
all 8195
imp 8196 46
imp 8197 46
all 8198
imp 8199 46
imp 8200 46
all 8201
imp 8202 46
+ 8141 5871
+ 8204 15
+ 8149 5877
+ 8206 24
= 8205 8207
+ 8159 5886
+ 8209 15
+ 8169 5894
+ 8211 15
= 8210 8212
imp 8213 46
imp 8208 8214
imp 8215 46
imp 8216 46
all 8217
imp 8218 46
imp 8219 46
all 8220
imp 8221 46
imp 8222 46
all 8223
imp 8224 46
imp 8225 46
all 8226
imp 8227 46
imp 8228 46
all 8229
imp 8230 46
imp 8231 46
all 8232
imp 8233 46
imp 8234 46
all 8235
imp 8236 46
imp 8237 46
all 8238
imp 8239 46
imp 3579 46
imp 5966 8241
imp 8242 46
imp 8243 46
imp 3137 8244
imp 8245 46
imp 8246 46
imp 5924 8247
imp 8248 46
imp 8249 46
imp 8240 8250
imp 8251 46
imp 8252 46
imp 8203 8253
imp 8254 46
imp 8255 46
imp 5867 8256
imp 8257 46
imp 8258 46
imp 8138 8259
imp 8260 46
imp 8261 46
imp 8116 8262
imp 8263 46
imp 8264 46
imp 2008 8265
imp 8266 46
imp 8267 46
imp 8050 8268
imp 8269 46
imp 8270 46
imp 8041 8271
imp 8272 46
imp 8273 46
imp 8022 8274
imp 8275 46
imp 8276 46
imp 7994 8277
imp 8278 46
+ 960 7737
v n65
+ 969 8281
= 8280 8282
+ 980 6617
+ 990 7203
= 8284 8285
imp 8286 46
imp 8283 8287
imp 8288 46
+ 1147 5400
+ 1156 6007
= 8290 8291
+ 1167 4310
+ 1177 4816
= 8293 8294
imp 8295 46
imp 8292 8296
imp 8297 46
+ 1283 2353
+ 1291 3628
= 8299 8300
+ 1301 961
+ 1310 970
= 8302 8303
imp 8304 46
imp 8301 8305
imp 8306 46
imp 8307 1591
imp 8308 46
imp 8309 46
imp 1327 8310
imp 8311 46
imp 8312 46
imp 1276 8313
imp 8314 46
imp 8315 46
imp 8298 8316
imp 8317 46
imp 8318 46
imp 1140 8319
imp 8320 46
imp 8321 46
imp 1089 8322
imp 8323 46
imp 8324 46
imp 8289 8325
imp 8326 46
imp 8327 46
imp 953 8328
imp 8329 46
imp 8330 46
imp 902 8331
imp 8332 46
imp 8333 46
all 8334
imp 8335 46
imp 8336 46
all 8337
imp 8338 46
imp 8339 46
all 8340
imp 8341 46
imp 8342 46
all 8343
imp 8344 46
imp 8345 46
all 8346
imp 8347 46
imp 8348 46
all 8349
imp 8350 46
imp 8351 46
all 8352
imp 8353 46
imp 8354 46
all 8355
imp 8356 46
imp 8357 46
all 8358
imp 8359 46
imp 8360 46
all 8361
imp 8362 46
imp 8363 46
all 8364
imp 8365 46
imp 8366 46
all 8367
imp 8368 46
imp 8369 46
all 8370
imp 8371 46
imp 8372 46
all 8373
imp 8374 46
imp 8375 46
all 8376
imp 8377 46
imp 8378 46
all 8379
imp 8380 46
imp 8381 46
all 8382
imp 8383 46
imp 8384 46
all 8385
imp 8386 46
imp 8387 46
all 8388
imp 8389 46
imp 8390 46
all 8391
imp 8392 46
imp 8393 46
all 8394
imp 8395 46
imp 8396 46
all 8397
imp 8398 46
imp 8399 46
all 8400
imp 8401 46
imp 8402 46
all 8403
imp 8404 46
imp 8405 46
all 8406
imp 8407 46
imp 8408 46
all 8409
imp 8410 46
imp 8411 46
all 8412
imp 8413 46
imp 8414 46
all 8415
imp 8416 46
imp 8417 46
all 8418
imp 8419 46
imp 8420 46
all 8421
imp 8422 46
imp 8423 46
all 8424
imp 8425 46
imp 8426 46
all 8427
imp 8428 46
imp 8429 46
all 8430
imp 8431 46
imp 8432 46
all 8433
imp 8434 46
imp 8435 46
all 8436
imp 8437 46
imp 8438 46
all 8439
imp 8440 46
imp 8441 3087
imp 8279 8442
imp 7961 8443
imp 7950 8444
imp 7915 8445
all 8446
all 8447
all 8448
all 8449
all 8450
all 8451
all 8452
all 8453
+ 808 15
= 8455 7910
imp 7376 46
imp 8456 8457
imp 8458 46
imp 8459 46
* 808 1
+ 8461 7920
+ 8462 7396
+ 8463 15
* 808 4
+ 7916 8465
+ 8466 7391
+ 8467 24
= 8464 8468
* 808 8
+ 8470 7930
+ 8471 7382
+ 8472 7396
+ 8473 15
* 808 11
+ 7925 8475
+ 8476 7386
+ 8477 7391
+ 8478 15
= 8474 8479
imp 8480 46
imp 8469 8481
imp 8482 46
imp 8483 46
all 8484
imp 8485 46
imp 8486 46
all 8487
imp 8488 46
imp 8489 46
all 8490
imp 8491 46
imp 8492 46
all 8493
imp 8494 46
+ 809 821
* 808 102
+ 814 8497
+ 8496 8498
+ 8499 7416
+ 8500 15
+ 840 836
+ 828 7956
+ 8502 8503
+ 8504 7424
+ 8505 11
= 8501 8506
+ 104 7969
+ 8508 7439
* 15 6244
+ 8510 7972
+ 8511 7449
+ 1335 8512
+ 8509 8513
* 71 84
+ 8515 88
+ 8516 7431
* 24 6244
+ 8518 7964
+ 8519 7449
+ 1328 8520
+ 8517 8521
= 8514 8522
+ 7431 8508
+ 8524 7439
+ 8510 7964
+ 7434 8526
+ 8527 7449
+ 6850 8528
+ 8525 8529
+ 7439 8516
+ 8531 7431
+ 7442 8526
+ 8533 7449
+ 1333 8534
+ 8532 8535
= 8530 8536
imp 8537 46
imp 8523 8538
imp 8539 46
+ 6233 8000
+ 8541 7464
+ 8526 7442
+ 1335 8543
+ 8542 8544
* 24 3
+ 8546 5624
+ 8547 7470
+ 8526 7434
+ 1328 8549
+ 8548 8550
= 8545 8551
+ 7464 8547
+ 8553 7464
+ 7449 8511
+ 8555 7442
+ 6850 8556
+ 8554 8557
+ 7470 8541
+ 8559 7470
+ 7449 8519
+ 8561 7434
+ 1333 8562
+ 8560 8563
= 8558 8564
imp 8565 46
imp 8552 8566
imp 8567 46
+ 1825 191
+ 6268 8569
+ 8519 7434
+ 1335 8571
+ 8570 8572
+ 5071 180
+ 6274 8574
+ 8511 7442
+ 1328 8576
+ 8575 8577
= 8573 8578
+ 8569 6274
+ 8580 8569
+ 7442 8519
+ 8582 7434
+ 6850 8583
+ 8581 8584
+ 8574 6268
+ 8586 8574
+ 7434 8511
+ 8588 7442
+ 1333 8589
+ 8587 8590
= 8585 8591
imp 8592 46
imp 8579 8593
imp 8594 46
+ 1925 812
+ 1928 808
= 8596 8597
+ 1934 102
+ 1939 811
= 8599 8600
imp 8601 46
imp 8598 8602
imp 8603 46
* 3 378
+ 8605 8051
* 7 179
+ 7595 8607
+ 8606 8608
* 84 8609
* 10 378
* 3 383
+ 8611 8612
* 380 179
+ 7591 8614
+ 8613 8615
* 87 8616
+ 8610 8617
* 3 385
* 10 179
+ 8619 8620
+ 8621 2884
+ 8622 8608
* 0 8623
* 3 179
+ 8055 8625
+ 8626 2893
+ 8627 8615
* 89 8628
+ 8624 8629
+ 8618 8630
+ 8084 6182
+ 8632 7652
+ 8631 8633
* 87 8609
* 84 8616
+ 8635 8636
* 89 8623
* 0 8628
+ 8638 8639
+ 8637 8640
* 81 222
+ 8642 5573
+ 8643 7640
+ 8641 8644
= 8634 8645
* 84 8623
* 87 8628
+ 8647 8648
* 89 8609
* 0 8616
+ 8650 8651
+ 8649 8652
+ 8653 8630
+ 5577 6191
+ 8655 7617
+ 8656 7652
+ 8654 8657
* 87 8623
* 84 8628
+ 8659 8660
* 0 8609
* 89 8616
+ 8662 8663
+ 8661 8664
+ 8665 8640
+ 6186 5582
+ 8667 7628
+ 8668 7640
+ 8666 8669
= 8658 8670
imp 8671 46
imp 8646 8672
imp 8673 46
+ 450 87
+ 458 84
= 8675 8676
+ 462 0
+ 465 89
= 8678 8679
imp 8680 46
imp 8677 8681
imp 8682 46
imp 8683 46
all 8684
imp 8685 46
imp 8686 46
all 8687
imp 8688 46
imp 8689 46
all 8690
imp 8691 46
imp 8692 46
all 8693
imp 8694 46
imp 8695 46
= 2108 6469
imp 8697 46
imp 6467 8698
imp 8699 46
imp 8700 46
all 8701
imp 8702 46
imp 8703 46
all 8704
imp 8705 46
imp 8706 46
all 8707
imp 8708 46
imp 8709 46
all 8710
imp 8711 46
imp 8712 46
* 215 808
+ 8714 8147
+ 8715 2666
* 1 81
+ 8717 8150
+ 8718 2674
+ 8716 8719
+ 8720 15
* 217 808
+ 8722 8139
+ 8723 2648
* 4 81
+ 8725 8142
+ 8726 2656
+ 8724 8727
+ 8728 24
= 8721 8729
* 220 808
+ 8731 8166
+ 2612 8732
+ 8733 2666
* 8 81
+ 8735 8170
+ 2619 8736
+ 8737 2674
+ 8734 8738
+ 8739 15
* 222 808
+ 8741 8156
+ 2628 8742
+ 8743 2648
* 11 81
+ 8745 8160
+ 2635 8746
+ 8747 2656
+ 8744 8748
+ 8749 15
= 8740 8750
imp 8751 46
imp 8730 8752
imp 8753 46
imp 8754 46
all 8755
imp 8756 46
imp 8757 46
all 8758
imp 8759 46
imp 8760 46
all 8761
imp 8762 46
imp 8763 46
all 8764
imp 8765 46
imp 8766 46
all 8767
imp 8768 46
imp 8769 46
all 8770
imp 8771 46
imp 8772 46
all 8773
imp 8774 46
imp 8775 46
all 8776
imp 8777 46
+ 2842 615
+ 2653 8779
+ 8716 8780
+ 8781 15
+ 2836 606
+ 2671 8783
+ 8724 8784
+ 8785 24
= 8782 8786
+ 2824 632
+ 8788 2638
+ 8789 8779
+ 8734 8790
+ 8791 15
+ 2829 622
+ 8793 2622
+ 8794 8783
+ 8744 8795
+ 8796 15
= 8792 8797
imp 8798 46
imp 8787 8799
imp 8800 46
imp 8801 46
all 8802
imp 8803 46
imp 8804 46
all 8805
imp 8806 46
imp 8807 46
all 8808
imp 8809 46
imp 8810 46
all 8811
imp 8812 46
imp 8813 46
all 8814
imp 8815 46
imp 8816 46
all 8817
imp 8818 46
imp 8819 46
all 8820
imp 8821 46
imp 8822 46
all 8823
imp 8824 46
+ 6487 8780
+ 8826 15
+ 6491 8784
+ 8828 24
= 8827 8829
+ 6497 8790
+ 8831 15
+ 6503 8795
+ 8833 15
= 8832 8834
imp 8835 46
imp 8830 8836
imp 8837 46
imp 8838 46
all 8839
imp 8840 46
imp 8841 46
all 8842
imp 8843 46
imp 8844 46
all 8845
imp 8846 46
imp 8847 46
all 8848
imp 8849 46
imp 8850 46
all 8851
imp 8852 46
imp 8853 46
all 8854
imp 8855 46
imp 8856 46
all 8857
imp 8858 46
imp 8859 46
all 8860
imp 8861 46
= 2294 760
imp 8863 46
imp 4257 8864
imp 8865 46
imp 8866 46
imp 8867 46
imp 6576 8868
imp 8869 46
imp 8870 46
imp 3799 8871
imp 8872 46
imp 8873 46
imp 8862 8874
imp 8875 46
imp 8876 46
imp 8825 8877
imp 8878 46
imp 8879 46
imp 8778 8880
imp 8881 46
imp 8882 46
imp 8713 8883
imp 8884 46
imp 8885 46
imp 8696 8886
imp 8887 46
imp 8888 46
imp 8674 8889
imp 8890 46
imp 8891 46
imp 2008 8892
imp 8893 46
imp 8894 46
imp 8604 8895
imp 8896 46
imp 8897 46
imp 8595 8898
imp 8899 46
imp 8900 46
imp 8568 8901
imp 8902 46
imp 8903 46
imp 8540 8904
imp 8905 46
+ 960 8281
v n66
+ 969 8908
= 8907 8909
+ 980 7203
+ 990 7737
= 8911 8912
imp 8913 46
imp 8910 8914
imp 8915 46
+ 1147 6007
+ 1156 6617
= 8917 8918
+ 1167 4816
+ 1177 5400
= 8920 8921
imp 8922 46
imp 8919 8923
imp 8924 46
+ 1283 3628
+ 1291 4310
= 8926 8927
+ 1310 2353
= 2374 8929
imp 8930 46
imp 8928 8931
imp 8932 46
imp 8933 1591
imp 8934 46
imp 8935 46
imp 1327 8936
imp 8937 46
imp 8938 46
imp 1276 8939
imp 8940 46
imp 8941 46
imp 8925 8942
imp 8943 46
imp 8944 46
imp 1140 8945
imp 8946 46
imp 8947 46
imp 1089 8948
imp 8949 46
imp 8950 46
imp 8916 8951
imp 8952 46
imp 8953 46
imp 953 8954
imp 8955 46
imp 8956 46
imp 902 8957
imp 8958 46
imp 8959 46
all 8960
imp 8961 46
imp 8962 46
all 8963
imp 8964 46
imp 8965 46
all 8966
imp 8967 46
imp 8968 46
all 8969
imp 8970 46
imp 8971 46
all 8972
imp 8973 46
imp 8974 46
all 8975
imp 8976 46
imp 8977 46
all 8978
imp 8979 46
imp 8980 46
all 8981
imp 8982 46
imp 8983 46
all 8984
imp 8985 46
imp 8986 46
all 8987
imp 8988 46
imp 8989 46
all 8990
imp 8991 46
imp 8992 46
all 8993
imp 8994 46
imp 8995 46
all 8996
imp 8997 46
imp 8998 46
all 8999
imp 9000 46
imp 9001 46
all 9002
imp 9003 46
imp 9004 46
all 9005
imp 9006 46
imp 9007 46
all 9008
imp 9009 46
imp 9010 46
all 9011
imp 9012 46
imp 9013 46
all 9014
imp 9015 46
imp 9016 46
all 9017
imp 9018 46
imp 9019 46
all 9020
imp 9021 46
imp 9022 46
all 9023
imp 9024 46
imp 9025 46
all 9026
imp 9027 46
imp 9028 46
all 9029
imp 9030 46
imp 9031 46
all 9032
imp 9033 46
imp 9034 46
all 9035
imp 9036 46
imp 9037 46
all 9038
imp 9039 46
imp 9040 46
all 9041
imp 9042 46
imp 9043 46
all 9044
imp 9045 46
imp 9046 46
all 9047
imp 9048 46
imp 9049 46
all 9050
imp 9051 46
imp 9052 46
all 9053
imp 9054 46
imp 9055 46
all 9056
imp 9057 46
imp 9058 46
all 9059
imp 9060 46
imp 9061 46
all 9062
imp 9063 46
imp 9064 46
all 9065
imp 9066 46
imp 9067 3087
imp 8906 9068
imp 8507 9069
imp 8495 9070
imp 8460 9071
all 9072
all 9073
all 9074
all 9075
all 9076
all 9077
all 9078
all 9079
all 9080
+ 806 15
= 9082 8455
imp 7911 46
imp 9083 9084
imp 9085 46
imp 9086 46
* 806 1
+ 9088 8465
+ 9089 7931
+ 9090 15
* 806 4
+ 8461 9092
+ 9093 7926
+ 9094 24
= 9091 9095
* 806 8
+ 9097 8475
+ 9098 7917
+ 9099 7931
+ 9100 15
* 806 11
+ 8470 9102
+ 9103 7921
+ 9104 7926
+ 9105 15
= 9101 9106
imp 9107 46
imp 9096 9108
imp 9109 46
imp 9110 46
all 9111
imp 9112 46
imp 9113 46
all 9114
imp 9115 46
imp 9116 46
all 9117
imp 9118 46
imp 9119 46
all 9120
imp 9121 46
+ 810 838
+ 9123 823
+ 9124 15
+ 820 829
+ 9126 815
+ 9127 11
= 9125 9128
+ 83 8515
+ 9130 7970
* 15 6850
+ 9132 8518
+ 9133 7980
+ 1328 9134
+ 9131 9135
* 71 82
+ 9137 104
+ 9138 7962
* 24 6850
+ 9140 8510
+ 9141 7980
+ 1330 9142
+ 9139 9143
= 9136 9144
+ 7962 9130
+ 9146 7970
+ 9132 8510
+ 7965 9148
+ 9149 7980
+ 1333 9150
+ 9147 9151
+ 7970 9138
+ 9153 7962
+ 7973 9148
+ 9155 7980
+ 1335 9156
+ 9154 9157
= 9152 9158
imp 9159 46
imp 9145 9160
imp 9161 46
+ 6839 8546
+ 9163 7995
+ 9148 7973
+ 1328 9165
+ 9164 9166
* 24 0
+ 9168 6233
+ 9169 8001
+ 9148 7965
+ 1330 9171
+ 9170 9172
= 9167 9173
+ 7995 9169
+ 9175 7995
+ 7980 9133
+ 9177 7973
+ 1333 9178
+ 9176 9179
+ 8001 9163
+ 9181 8001
+ 7980 9141
+ 9183 7965
+ 1335 9184
+ 9182 9185
= 9180 9186
imp 9187 46
imp 9174 9188
imp 9189 46
+ 6874 1895
+ 9141 7965
+ 1328 9192
+ 9191 9193
+ 6880 1901
+ 9133 7973
+ 1330 9196
+ 9195 9197
= 9194 9198
+ 1895 6880
+ 9200 1895
+ 7973 9141
+ 9202 7965
+ 1333 9203
+ 9201 9204
+ 1901 6874
+ 9206 1901
+ 7965 9133
+ 9208 7973
+ 1335 9209
+ 9207 9210
= 9205 9211
imp 9212 46
imp 9199 9213
imp 9214 46
+ 1925 808
+ 1928 806
= 9216 9217
+ 1934 811
+ 1939 812
= 9219 9220
imp 9221 46
imp 9218 9222
imp 9223 46
* 0 380
+ 9225 8605
* 7 176
+ 9227 8620
+ 9226 9228
* 82 9229
* 3 380
* 0 378
+ 9231 9232
* 10 176
+ 9234 8607
+ 9233 9235
* 84 9236
+ 9230 9237
* 0 176
+ 9239 8625
* 10 380
+ 9241 2882
+ 9240 9242
+ 9243 9228
* 89 9244
* 3 176
* 0 179
+ 9246 9247
+ 2874 8611
+ 9248 9249
+ 9250 9235
* 87 9251
+ 9245 9252
+ 9238 9253
+ 8642 6788
+ 9255 8109
+ 9254 9256
* 84 9229
* 82 9236
+ 9258 9259
* 87 9244
* 89 9251
+ 9261 9262
+ 9260 9263
* 102 222
+ 9265 6182
+ 9266 8097
+ 9264 9267
= 9257 9268
* 82 9244
* 84 9251
+ 9270 9271
* 87 9229
* 89 9236
+ 9273 9274
+ 9272 9275
+ 9276 9253
+ 6186 6797
+ 9278 8074
+ 9279 8109
+ 9277 9280
* 84 9244
* 82 9251
+ 9282 9283
* 89 9229
* 87 9236
+ 9285 9286
+ 9284 9287
+ 9288 9263
+ 6792 6191
+ 9290 8085
+ 9291 8097
+ 9289 9292
= 9281 9293
imp 9294 46
imp 9269 9295
imp 9296 46
+ 450 84
+ 458 82
= 9298 9299
+ 462 89
+ 465 87
= 9301 9302
imp 9303 46
imp 9300 9304
imp 9305 46
imp 9306 46
all 9307
imp 9308 46
imp 9309 46
all 9310
imp 9311 46
imp 9312 46
all 9313
imp 9314 46
imp 9315 46
all 9316
imp 9317 46
imp 9318 46
imp 1353 2111
imp 9320 46
imp 9321 46
all 9322
imp 9323 46
imp 9324 46
all 9325
imp 9326 46
imp 9327 46
all 9328
imp 9329 46
imp 9330 46
all 9331
imp 9332 46
imp 9333 46
* 215 806
+ 9335 8722
+ 9336 8167
* 1 102
+ 9338 8725
+ 9339 8171
+ 9337 9340
+ 9341 15
* 217 806
+ 9343 8714
+ 9344 8157
* 4 102
+ 9346 8717
+ 9347 8161
+ 9345 9348
+ 9349 24
= 9342 9350
* 220 806
+ 9352 8741
+ 8140 9353
+ 9354 8167
* 8 102
+ 9356 8745
+ 8143 9357
+ 9358 8171
+ 9355 9359
+ 9360 15
* 222 806
+ 9362 8731
+ 8148 9363
+ 9364 8157
* 11 102
+ 9366 8735
+ 8151 9367
+ 9368 8161
+ 9365 9369
+ 9370 15
= 9361 9371
imp 9372 46
imp 9351 9373
imp 9374 46
imp 9375 46
all 9376
imp 9377 46
imp 9378 46
all 9379
imp 9380 46
imp 9381 46
all 9382
imp 9383 46
imp 9384 46
all 9385
imp 9386 46
imp 9387 46
all 9388
imp 9389 46
imp 9390 46
all 9391
imp 9392 46
imp 9393 46
all 9394
imp 9395 46
imp 9396 46
all 9397
imp 9398 46
+ 7067 2193
+ 9337 9400
+ 9401 15
+ 7073 2198
+ 9345 9403
+ 9404 24
= 9402 9405
+ 2203 7081
+ 9407 2193
+ 9355 9408
+ 9409 15
+ 2209 7089
+ 9411 2198
+ 9365 9412
+ 9413 15
= 9410 9414
imp 9415 46
imp 9406 9416
imp 9417 46
imp 9418 46
all 9419
imp 9420 46
imp 9421 46
all 9422
imp 9423 46
imp 9424 46
all 9425
imp 9426 46
imp 9427 46
all 9428
imp 9429 46
imp 9430 46
all 9431
imp 9432 46
imp 9433 46
all 9434
imp 9435 46
imp 9436 46
all 9437
imp 9438 46
imp 9439 46
all 9440
imp 9441 46
+ 7066 9400
+ 9443 15
+ 7072 9403
+ 9445 24
= 9444 9446
+ 7080 9408
+ 9448 15
+ 7088 9412
+ 9450 15
= 9449 9451
imp 9452 46
imp 9447 9453
imp 9454 46
imp 9455 46
all 9456
imp 9457 46
imp 9458 46
all 9459
imp 9460 46
imp 9461 46
all 9462
imp 9463 46
imp 9464 46
all 9465
imp 9466 46
imp 9467 46
all 9468
imp 9469 46
imp 9470 46
all 9471
imp 9472 46
imp 9473 46
all 9474
imp 9475 46
imp 9476 46
all 9477
imp 9478 46
imp 4771 2309
imp 9480 46
imp 9481 46
imp 9482 46
imp 7162 9483
imp 9484 46
imp 9485 46
imp 4482 9486
imp 9487 46
imp 9488 46
imp 9479 9489
imp 9490 46
imp 9491 46
imp 9442 9492
imp 9493 46
imp 9494 46
imp 9399 9495
imp 9496 46
imp 9497 46
imp 9334 9498
imp 9499 46
imp 9500 46
imp 9319 9501
imp 9502 46
imp 9503 46
imp 9297 9504
imp 9505 46
imp 9506 46
imp 2008 9507
imp 9508 46
imp 9509 46
imp 9224 9510
imp 9511 46
imp 9512 46
imp 9215 9513
imp 9514 46
imp 9515 46
imp 9190 9516
imp 9517 46
imp 9518 46
imp 9162 9519
imp 9520 46
+ 960 8908
v n67
+ 969 9523
= 9522 9524
+ 980 7737
+ 990 8281
= 9526 9527
imp 9528 46
imp 9525 9529
imp 9530 46
+ 1147 6617
+ 1156 7203
= 9532 9533
+ 1167 5400
+ 1177 6007
= 9535 9536
imp 9537 46
imp 9534 9538
imp 9539 46
+ 1283 4310
+ 1291 4816
= 9541 9542
imp 9543 2377
imp 9544 46
imp 9545 1591
imp 9546 46
imp 9547 46
imp 1327 9548
imp 9549 46
imp 9550 46
imp 1276 9551
imp 9552 46
imp 9553 46
imp 9540 9554
imp 9555 46
imp 9556 46
imp 1140 9557
imp 9558 46
imp 9559 46
imp 1089 9560
imp 9561 46
imp 9562 46
imp 9531 9563
imp 9564 46
imp 9565 46
imp 953 9566
imp 9567 46
imp 9568 46
imp 902 9569
imp 9570 46
imp 9571 46
all 9572
imp 9573 46
imp 9574 46
all 9575
imp 9576 46
imp 9577 46
all 9578
imp 9579 46
imp 9580 46
all 9581
imp 9582 46
imp 9583 46
all 9584
imp 9585 46
imp 9586 46
all 9587
imp 9588 46
imp 9589 46
all 9590
imp 9591 46
imp 9592 46
all 9593
imp 9594 46
imp 9595 46
all 9596
imp 9597 46
imp 9598 46
all 9599
imp 9600 46
imp 9601 46
all 9602
imp 9603 46
imp 9604 46
all 9605
imp 9606 46
imp 9607 46
all 9608
imp 9609 46
imp 9610 46
all 9611
imp 9612 46
imp 9613 46
all 9614
imp 9615 46
imp 9616 46
all 9617
imp 9618 46
imp 9619 46
all 9620
imp 9621 46
imp 9622 46
all 9623
imp 9624 46
imp 9625 46
all 9626
imp 9627 46
imp 9628 46
all 9629
imp 9630 46
imp 9631 46
all 9632
imp 9633 46
imp 9634 46
all 9635
imp 9636 46
imp 9637 46
all 9638
imp 9639 46
imp 9640 46
all 9641
imp 9642 46
imp 9643 46
all 9644
imp 9645 46
imp 9646 46
all 9647
imp 9648 46
imp 9649 46
all 9650
imp 9651 46
imp 9652 46
all 9653
imp 9654 46
imp 9655 46
all 9656
imp 9657 46
imp 9658 46
all 9659
imp 9660 46
imp 9661 46
all 9662
imp 9663 46
imp 9664 46
all 9665
imp 9666 46
imp 9667 46
all 9668
imp 9669 46
imp 9670 46
all 9671
imp 9672 46
imp 9673 46
all 9674
imp 9675 46
imp 9676 46
all 9677
imp 9678 46
imp 9679 3087
imp 9521 9680
imp 9129 9681
imp 9122 9682
imp 9087 9683
all 9684
all 9685
all 9686
all 9687
all 9688
all 9689
all 9690
all 9691
all 9692
all 9693
+ 5042 15
= 9695 9082
imp 8456 46
imp 9696 9697
imp 9698 46
imp 9699 46
* 5042 1
+ 9701 9092
+ 9702 8476
+ 9703 15
* 5042 4
+ 9088 9705
+ 9706 8471
+ 9707 24
= 9704 9708
* 5042 8
+ 9710 9102
+ 9711 8462
+ 9712 8476
+ 9713 15
* 5042 11
+ 9097 9715
+ 9716 8466
+ 9717 8471
+ 9718 15
= 9714 9719
imp 9720 46
imp 9709 9721
imp 9722 46
imp 9723 46
all 9724
imp 9725 46
imp 9726 46
all 9727
imp 9728 46
imp 9729 46
all 9730
imp 9731 46
imp 9732 46
all 9733
imp 9734 46
* 5042 5042
+ 9736 807
* 5042 812
+ 819 9738
+ 9737 9739
+ 9740 8496
+ 9741 15
* 806 5042
* 5042 806
+ 9743 9744
* 5042 808
+ 9746 827
+ 9745 9747
+ 9748 8502
+ 9749 11
= 9742 9750
+ 1829 9137
+ 9752 8516
* 15 1333
+ 9754 9140
+ 9755 8526
+ 1330 9756
+ 9753 9757
* 71 112
+ 9759 83
+ 9760 8508
* 24 1333
+ 9762 9132
+ 9763 8526
+ 1168 9764
+ 9761 9765
= 9758 9766
+ 8508 9752
+ 9768 8516
+ 9754 9132
+ 8511 9770
+ 9771 8526
+ 1335 9772
+ 9769 9773
+ 8516 9760
+ 9775 8508
+ 8519 9770
+ 9777 8526
+ 1328 9778
+ 9776 9779
= 9774 9780
imp 9781 46
imp 9767 9782
imp 9783 46
+ 90 9168
+ 9785 8541
+ 9770 8519
+ 1330 9787
+ 9786 9788
+ 113 6839
+ 9790 8547
+ 9770 8511
+ 1168 9792
+ 9791 9793
= 9789 9794
+ 8541 9790
+ 9796 8541
+ 8526 9755
+ 9798 8519
+ 1335 9799
+ 9797 9800
+ 8547 9785
+ 9802 8547
+ 8526 9763
+ 9804 8511
+ 1328 9805
+ 9803 9806
= 9801 9807
imp 9808 46
imp 9795 9809
imp 9810 46
+ 5031 188
+ 9812 1895
+ 9763 8511
+ 1330 9814
+ 9813 9815
+ 7469 175
+ 9817 1901
+ 9755 8519
+ 1168 9819
+ 9818 9820
= 9816 9821
+ 1895 9817
+ 9823 1895
+ 8519 9763
+ 9825 8511
+ 1335 9826
+ 9824 9827
+ 1901 9812
+ 9829 1901
+ 8511 9755
+ 9831 8519
+ 1328 9832
+ 9830 9833
= 9828 9834
imp 9835 46
imp 9822 9836
imp 9837 46
+ 1925 806
+ 1928 5042
= 9839 9840
+ 1934 812
+ 1939 808
= 9842 9843
imp 9844 46
imp 9841 9845
imp 9846 46
* 0 174
+ 967 9848
+ 9234 8625
+ 9849 9850
* 112 9851
* 89 174
+ 1024 9853
+ 9246 8620
+ 9854 9855
* 82 9856
+ 9852 9857
* 89 176
+ 9859 9247
* 10 174
+ 1015 9861
+ 9860 9862
+ 9863 9850
* 87 9864
* 89 179
+ 9239 9866
* 3 174
+ 1001 9868
+ 9867 9869
+ 9870 9855
* 84 9871
+ 9865 9872
+ 9858 9873
+ 9265 7381
+ 9875 8667
+ 9874 9876
* 82 9851
* 112 9856
+ 9878 9879
* 84 9864
* 87 9871
+ 9881 9882
+ 9880 9883
* 811 222
+ 9885 6788
+ 9886 8655
+ 9884 9887
= 9877 9888
* 112 9864
* 82 9871
+ 9890 9891
* 84 9851
* 87 9856
+ 9893 9894
+ 9892 9895
+ 9896 9873
+ 6792 7390
+ 9898 8632
+ 9899 8667
+ 9897 9900
* 82 9864
* 112 9871
+ 9902 9903
* 87 9851
* 84 9856
+ 9905 9906
+ 9904 9907
+ 9908 9883
+ 7385 6797
+ 9910 8643
+ 9911 8655
+ 9909 9912
= 9901 9913
imp 9914 46
imp 9889 9915
imp 9916 46
= 2105 2568
imp 9918 2111
imp 9919 46
imp 9920 46
all 9921
imp 9922 46
imp 9923 46
all 9924
imp 9925 46
imp 9926 46
all 9927
imp 9928 46
imp 9929 46
all 9930
imp 9931 46
imp 9932 46
* 215 5042
+ 9934 9343
+ 9935 8742
+ 876 9346
+ 9937 8746
+ 9936 9938
+ 9939 15
* 217 5042
+ 9941 9335
+ 9942 8732
+ 867 9338
+ 9944 8736
+ 9943 9945
+ 9946 24
= 9940 9947
* 220 5042
+ 9949 9362
+ 8715 9950
+ 9951 8742
+ 853 9366
+ 8718 9953
+ 9954 8746
+ 9952 9955
+ 9956 15
* 222 5042
+ 9958 9352
+ 8723 9959
+ 9960 8732
+ 861 9356
+ 8726 9962
+ 9963 8736
+ 9961 9964
+ 9965 15
= 9957 9966
imp 9967 46
imp 9948 9968
imp 9969 46
imp 9970 46
all 9971
imp 9972 46
imp 9973 46
all 9974
imp 9975 46
imp 9976 46
all 9977
imp 9978 46
imp 9979 46
all 9980
imp 9981 46
imp 9982 46
all 9983
imp 9984 46
imp 9985 46
all 9986
imp 9987 46
imp 9988 46
all 9989
imp 9990 46
imp 9991 46
all 9992
imp 9993 46
+ 2617 612
+ 9995 2193
+ 9936 9996
+ 9997 15
+ 2633 603
+ 9999 2198
+ 9943 10000
+ 10001 24
= 9998 10002
+ 2654 635
+ 2203 10004
+ 10005 2193
+ 9952 10006
+ 10007 15
+ 2672 625
+ 2209 10009
+ 10010 2198
+ 9961 10011
+ 10012 15
= 10008 10013
imp 10014 46
imp 10003 10015
imp 10016 46
imp 10017 46
all 10018
imp 10019 46
imp 10020 46
all 10021
imp 10022 46
imp 10023 46
all 10024
imp 10025 46
imp 10026 46
all 10027
imp 10028 46
imp 10029 46
all 10030
imp 10031 46
imp 10032 46
all 10033
imp 10034 46
imp 10035 46
all 10036
imp 10037 46
imp 10038 46
all 10039
imp 10040 46
+ 2616 9996
+ 10042 15
+ 2632 10000
+ 10044 24
= 10043 10045
+ 2650 10006
+ 10047 15
+ 2668 10011
+ 10049 15
= 10048 10050
imp 10051 46
imp 10046 10052
imp 10053 46
imp 10054 46
all 10055
imp 10056 46
imp 10057 46
all 10058
imp 10059 46
imp 10060 46
all 10061
imp 10062 46
imp 10063 46
all 10064
imp 10065 46
imp 10066 46
all 10067
imp 10068 46
imp 10069 46
all 10070
imp 10071 46
imp 10072 46
all 10073
imp 10074 46
imp 10075 46
all 10076
imp 10077 46
= 5354 757
imp 10079 2309
imp 10080 46
imp 10081 46
imp 10082 46
imp 1774 10083
imp 10084 46
imp 10085 46
imp 4988 10086
imp 10087 46
imp 10088 46
imp 10078 10089
imp 10090 46
imp 10091 46
imp 10041 10092
imp 10093 46
imp 10094 46
imp 9994 10095
imp 10096 46
imp 10097 46
imp 9933 10098
imp 10099 46
imp 10100 46
imp 2566 10101
imp 10102 46
imp 10103 46
imp 9917 10104
imp 10105 46
imp 10106 46
imp 2008 10107
imp 10108 46
imp 10109 46
imp 9847 10110
imp 10111 46
imp 10112 46
imp 9838 10113
imp 10114 46
imp 10115 46
imp 9811 10116
imp 10117 46
imp 10118 46
imp 9784 10119
imp 10120 46
+ 960 9523
v n68
+ 969 10123
= 10122 10124
+ 980 8281
+ 990 8908
= 10126 10127
imp 10128 46
imp 10125 10129
imp 10130 46
+ 1147 7203
+ 1156 7737
= 10132 10133
+ 1167 6007
+ 1177 6617
= 10135 10136
imp 10137 46
imp 10134 10138
imp 10139 46
+ 1291 5400
= 2371 10141
imp 10142 2377
imp 10143 46
imp 10144 1591
imp 10145 46
imp 10146 46
imp 1327 10147
imp 10148 46
imp 10149 46
imp 1276 10150
imp 10151 46
imp 10152 46
imp 10140 10153
imp 10154 46
imp 10155 46
imp 1140 10156
imp 10157 46
imp 10158 46
imp 1089 10159
imp 10160 46
imp 10161 46
imp 10131 10162
imp 10163 46
imp 10164 46
imp 953 10165
imp 10166 46
imp 10167 46
imp 902 10168
imp 10169 46
imp 10170 46
all 10171
imp 10172 46
imp 10173 46
all 10174
imp 10175 46
imp 10176 46
all 10177
imp 10178 46
imp 10179 46
all 10180
imp 10181 46
imp 10182 46
all 10183
imp 10184 46
imp 10185 46
all 10186
imp 10187 46
imp 10188 46
all 10189
imp 10190 46
imp 10191 46
all 10192
imp 10193 46
imp 10194 46
all 10195
imp 10196 46
imp 10197 46
all 10198
imp 10199 46
imp 10200 46
all 10201
imp 10202 46
imp 10203 46
all 10204
imp 10205 46
imp 10206 46
all 10207
imp 10208 46
imp 10209 46
all 10210
imp 10211 46
imp 10212 46
all 10213
imp 10214 46
imp 10215 46
all 10216
imp 10217 46
imp 10218 46
all 10219
imp 10220 46
imp 10221 46
all 10222
imp 10223 46
imp 10224 46
all 10225
imp 10226 46
imp 10227 46
all 10228
imp 10229 46
imp 10230 46
all 10231
imp 10232 46
imp 10233 46
all 10234
imp 10235 46
imp 10236 46
all 10237
imp 10238 46
imp 10239 46
all 10240
imp 10241 46
imp 10242 46
all 10243
imp 10244 46
imp 10245 46
all 10246
imp 10247 46
imp 10248 46
all 10249
imp 10250 46
imp 10251 46
all 10252
imp 10253 46
imp 10254 46
all 10255
imp 10256 46
imp 10257 46
all 10258
imp 10259 46
imp 10260 46
all 10261
imp 10262 46
imp 10263 46
all 10264
imp 10265 46
imp 10266 46
all 10267
imp 10268 46
imp 10269 46
all 10270
imp 10271 46
imp 10272 46
all 10273
imp 10274 46
imp 10275 46
all 10276
imp 10277 46
imp 10278 3087
imp 10121 10279
imp 9751 10280
imp 9735 10281
imp 9700 10282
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
+ 5635 15
= 10295 9695
imp 9083 46
imp 10296 10297
imp 10298 46
imp 10299 46
* 5635 1
+ 10301 9705
+ 10302 9103
+ 10303 15
* 5635 4
+ 9701 10305
+ 10306 9098
+ 10307 24
= 10304 10308
* 5635 8
+ 10310 9715
+ 10311 9089
+ 10312 9103
+ 10313 15
* 5635 11
+ 9710 10315
+ 10316 9093
+ 10317 9098
+ 10318 15
= 10314 10319
imp 10320 46
imp 10309 10321
imp 10322 46
imp 10323 46
all 10324
imp 10325 46
imp 10326 46
all 10327
imp 10328 46
imp 10329 46
all 10330
imp 10331 46
imp 10332 46
all 10333
imp 10334 46
* 5635 5635
+ 10336 9736
* 5635 808
+ 9744 10338
+ 10337 10339
+ 10340 810
+ 10341 15
* 5042 5635
* 5635 5042
+ 10343 10344
* 5635 806
+ 10346 9746
+ 10345 10347
+ 10348 820
+ 10349 11
= 10342 10350
+ 3179 9759
+ 10352 9138
* 15 1335
+ 10354 9762
+ 10355 9148
+ 1168 10356
+ 10353 10357
* 71 122
+ 10359 1829
+ 10360 9130
* 24 1335
+ 10362 9754
+ 10363 9148
+ 1178 10364
+ 10361 10365
= 10358 10366
+ 9130 10352
+ 10368 9138
+ 10354 9754
+ 9133 10370
+ 10371 9148
+ 1328 10372
+ 10369 10373
+ 9138 10360
+ 10375 9130
+ 9141 10370
+ 10377 9148
+ 1330 10378
+ 10376 10379
= 10374 10380
imp 10381 46
imp 10367 10382
imp 10383 46
+ 114 9163
+ 10370 9141
+ 1168 10386
+ 10385 10387
+ 124 9169
+ 10370 9133
+ 1178 10390
+ 10389 10391
= 10388 10392
+ 9163 124
+ 10394 9163
+ 9148 10355
+ 10396 9141
+ 1328 10397
+ 10395 10398
+ 9169 114
+ 10400 9169
+ 9148 10363
+ 10402 9133
+ 1330 10403
+ 10401 10404
= 10399 10405
imp 10406 46
imp 10393 10407
imp 10408 46
+ 10363 9133
+ 1168 10410
+ 1896 10411
+ 10355 9141
+ 1178 10413
+ 1902 10414
= 10412 10415
+ 9141 10363
+ 10417 9133
+ 1328 10418
+ 1908 10419
+ 9133 10355
+ 10421 9141
+ 1330 10422
+ 1914 10423
= 10420 10424
imp 10425 46
imp 10416 10426
imp 10427 46
+ 1925 5042
+ 1928 5635
= 10429 10430
+ 1934 808
+ 1939 806
= 10432 10433
imp 10434 46
imp 10431 10435
imp 10436 46
* 87 140
+ 10438 9853
+ 10439 9248
* 122 10440
* 89 140
* 87 174
+ 10442 10443
+ 10444 9240
* 112 10445
+ 10441 10446
* 87 176
+ 10448 9866
* 0 140
+ 10450 9868
+ 10449 10451
+ 10452 9248
* 84 10453
* 87 179
+ 9859 10455
* 3 140
+ 10457 9848
+ 10456 10458
+ 10459 9240
* 82 10460
+ 10454 10461
+ 10447 10462
+ 9885 7916
+ 10464 9290
+ 10463 10465
* 112 10440
* 122 10445
+ 10467 10468
* 82 10453
* 84 10460
+ 10470 10471
+ 10469 10472
* 812 222
+ 10474 7381
+ 10475 9278
+ 10473 10476
= 10466 10477
* 122 10453
* 112 10460
+ 10479 10480
* 82 10440
* 84 10445
+ 10482 10483
+ 10481 10484
+ 10485 10462
+ 7385 7925
+ 10487 9255
+ 10488 9290
+ 10486 10489
* 112 10453
* 122 10460
+ 10491 10492
* 84 10440
* 82 10445
+ 10494 10495
+ 10493 10496
+ 10497 10472
+ 7920 7390
+ 10499 9266
+ 10500 9278
+ 10498 10501
= 10490 10502
imp 10503 46
imp 10478 10504
imp 10505 46
+ 450 112
+ 458 122
= 10507 10508
+ 462 84
+ 465 82
= 10510 10511
imp 10512 46
imp 10509 10513
imp 10514 46
imp 10515 46
all 10516
imp 10517 46
imp 10518 46
all 10519
imp 10520 46
imp 10521 46
all 10522
imp 10523 46
imp 10524 46
all 10525
imp 10526 46
imp 10527 46
* 215 5635
+ 10529 9941
+ 10530 9363
+ 868 9367
+ 10531 10532
+ 10533 15
* 217 5635
+ 10535 9934
+ 10536 9353
+ 877 9357
+ 10537 10538
+ 10539 24
= 10534 10540
* 220 5635
+ 10542 9958
+ 9336 10543
+ 10544 9363
+ 9339 862
+ 10546 9367
+ 10545 10547
+ 10548 15
* 222 5635
+ 10550 9949
+ 9344 10551
+ 10552 9353
+ 9347 854
+ 10554 9357
+ 10553 10555
+ 10556 15
= 10549 10557
imp 10558 46
imp 10541 10559
imp 10560 46
imp 10561 46
all 10562
imp 10563 46
imp 10564 46
all 10565
imp 10566 46
imp 10567 46
all 10568
imp 10569 46
imp 10570 46
all 10571
imp 10572 46
imp 10573 46
all 10574
imp 10575 46
imp 10576 46
all 10577
imp 10578 46
imp 10579 46
all 10580
imp 10581 46
imp 10582 46
all 10583
imp 10584 46
+ 10531 2194
+ 10586 15
+ 10537 2199
+ 10588 24
= 10587 10589
+ 10545 2206
+ 10591 15
+ 10553 2212
+ 10593 15
= 10592 10594
imp 10595 46
imp 10590 10596
imp 10597 46
imp 10598 46
all 10599
imp 10600 46
imp 10601 46
all 10602
imp 10603 46
imp 10604 46
all 10605
imp 10606 46
imp 10607 46
all 10608
imp 10609 46
imp 10610 46
all 10611
imp 10612 46
imp 10613 46
all 10614
imp 10615 46
imp 10616 46
all 10617
imp 10618 46
imp 10619 46
all 10620
imp 10621 46
+ 8141 2194
+ 10623 15
+ 8149 2199
+ 10625 24
= 10624 10626
+ 8159 2206
+ 10628 15
+ 8169 2212
+ 10630 15
= 10629 10631
imp 10632 46
imp 10627 10633
imp 10634 46
imp 10635 46
all 10636
imp 10637 46
imp 10638 46
all 10639
imp 10640 46
imp 10641 46
all 10642
imp 10643 46
imp 10644 46
all 10645
imp 10646 46
imp 10647 46
all 10648
imp 10649 46
imp 10650 46
all 10651
imp 10652 46
imp 10653 46
all 10654
imp 10655 46
imp 10656 46
all 10657
imp 10658 46
imp 3137 2313
imp 10660 46
imp 10661 46
imp 5572 10662
imp 10663 46
imp 10664 46
imp 10659 10665
imp 10666 46
imp 10667 46
imp 10622 10668
imp 10669 46
imp 10670 46
imp 10585 10671
imp 10672 46
imp 10673 46
imp 2126 10674
imp 10675 46
imp 10676 46
imp 10528 10677
imp 10678 46
imp 10679 46
imp 10506 10680
imp 10681 46
imp 10682 46
imp 2008 10683
imp 10684 46
imp 10685 46
imp 10437 10686
imp 10687 46
imp 10688 46
imp 10428 10689
imp 10690 46
imp 10691 46
imp 10409 10692
imp 10693 46
imp 10694 46
imp 10384 10695
imp 10696 46
+ 960 10123
v n69
+ 969 10699
= 10698 10700
+ 980 8908
+ 990 9523
= 10702 10703
imp 10704 46
imp 10701 10705
imp 10706 46
+ 1147 7737
+ 1156 8281
= 10708 10709
+ 1167 6617
+ 1177 7203
= 10711 10712
imp 10713 46
imp 10710 10714
imp 10715 46
imp 10716 2388
imp 10717 46
imp 10718 46
imp 1140 10719
imp 10720 46
imp 10721 46
imp 1089 10722
imp 10723 46
imp 10724 46
imp 10707 10725
imp 10726 46
imp 10727 46
imp 953 10728
imp 10729 46
imp 10730 46
imp 902 10731
imp 10732 46
imp 10733 46
all 10734
imp 10735 46
imp 10736 46
all 10737
imp 10738 46
imp 10739 46
all 10740
imp 10741 46
imp 10742 46
all 10743
imp 10744 46
imp 10745 46
all 10746
imp 10747 46
imp 10748 46
all 10749
imp 10750 46
imp 10751 46
all 10752
imp 10753 46
imp 10754 46
all 10755
imp 10756 46
imp 10757 46
all 10758
imp 10759 46
imp 10760 46
all 10761
imp 10762 46
imp 10763 46
all 10764
imp 10765 46
imp 10766 46
all 10767
imp 10768 46
imp 10769 46
all 10770
imp 10771 46
imp 10772 46
all 10773
imp 10774 46
imp 10775 46
all 10776
imp 10777 46
imp 10778 46
all 10779
imp 10780 46
imp 10781 46
all 10782
imp 10783 46
imp 10784 46
all 10785
imp 10786 46
imp 10787 46
all 10788
imp 10789 46
imp 10790 46
all 10791
imp 10792 46
imp 10793 46
all 10794
imp 10795 46
imp 10796 46
all 10797
imp 10798 46
imp 10799 46
all 10800
imp 10801 46
imp 10802 46
all 10803
imp 10804 46
imp 10805 46
all 10806
imp 10807 46
imp 10808 46
all 10809
imp 10810 46
imp 10811 46
all 10812
imp 10813 46
imp 10814 46
all 10815
imp 10816 46
imp 10817 46
all 10818
imp 10819 46
imp 10820 46
all 10821
imp 10822 46
imp 10823 46
all 10824
imp 10825 46
imp 10826 46
all 10827
imp 10828 46
imp 10829 46
all 10830
imp 10831 46
imp 10832 46
all 10833
imp 10834 46
imp 10835 46
all 10836
imp 10837 46
imp 10838 46
all 10839
imp 10840 46
imp 10841 3087
imp 10697 10842
imp 10351 10843
imp 10335 10844
imp 10300 10845
all 10846
all 10847
all 10848
all 10849
all 10850
all 10851
all 10852
all 10853
all 10854
all 10855
all 10856
all 10857
+ 6244 15
= 10859 10295
imp 9696 46
imp 10860 10861
imp 10862 46
imp 10863 46
* 6244 1
+ 10865 10305
+ 10866 9716
+ 10867 15
* 6244 4
+ 10301 10869
+ 10870 9711
+ 10871 24
= 10868 10872
* 6244 8
+ 10874 10315
+ 10875 9702
+ 10876 9716
+ 10877 15
* 6244 11
+ 10310 10879
+ 10880 9706
+ 10881 9711
+ 10882 15
= 10878 10883
imp 10884 46
imp 10873 10885
imp 10886 46
imp 10887 46
all 10888
imp 10889 46
imp 10890 46
all 10891
imp 10892 46
imp 10893 46
all 10894
imp 10895 46
imp 10896 46
all 10897
imp 10898 46
* 6244 6244
+ 10900 10336
* 6244 806
+ 10344 10902
+ 10901 10903
+ 10904 9737
+ 10905 15
* 5635 6244
* 6244 5635
+ 10907 10908
* 6244 5042
+ 10910 10346
+ 10909 10911
+ 10912 9745
+ 10913 11
= 10906 10914
+ 3844 10359
+ 10916 9760
* 15 1328
+ 10918 10362
+ 10919 9770
+ 1178 10920
+ 10917 10921
* 71 81
+ 10923 3179
+ 10924 9752
* 24 1328
+ 10926 10354
+ 10927 9770
+ 1148 10928
+ 10925 10929
= 10922 10930
+ 9752 10916
+ 10932 9760
+ 10918 10354
+ 9755 10934
+ 10935 9770
+ 1330 10936
+ 10933 10937
+ 9760 10924
+ 10939 9752
+ 9763 10934
+ 10941 9770
+ 1168 10942
+ 10940 10943
= 10938 10944
imp 10945 46
imp 10931 10946
imp 10947 46
+ 90 150
+ 1847 10949
+ 10934 9763
+ 1178 10951
+ 10950 10952
+ 113 139
+ 1855 10954
+ 10934 9755
+ 1148 10956
+ 10955 10957
= 10953 10958
+ 10949 1855
+ 10960 10949
+ 9770 10919
+ 10962 9763
+ 1330 10963
+ 10961 10964
+ 10954 1847
+ 10966 10954
+ 9770 10927
+ 10968 9755
+ 1168 10969
+ 10967 10970
= 10965 10971
imp 10972 46
imp 10959 10973
imp 10974 46
+ 10927 9755
+ 1178 10976
+ 1896 10977
+ 10919 9763
+ 1148 10979
+ 1902 10980
= 10978 10981
+ 9763 10927
+ 10983 9755
+ 1330 10984
+ 1908 10985
+ 9755 10919
+ 10987 9763
+ 1168 10988
+ 1914 10989
= 10986 10990
imp 10991 46
imp 10982 10992
imp 10993 46
+ 1925 5635
+ 1928 6244
= 10995 10996
+ 1934 806
+ 1939 5042
= 10998 10999
imp 11000 46
imp 10997 11001
imp 11002 46
* 84 140
+ 11004 10443
+ 371 9866
+ 11005 11006
* 81 11007
* 84 174
+ 10438 11009
+ 9859 352
+ 11010 11011
* 122 11012
+ 11008 11013
* 84 176
+ 11015 10455
+ 10442 361
+ 11016 11017
+ 11018 11006
* 82 11019
* 84 179
+ 10448 11021
+ 1188 9853
+ 11022 11023
+ 11024 11011
* 112 11025
+ 11020 11026
+ 11014 11027
+ 10474 8461
+ 11029 9910
+ 11028 11030
* 122 11007
* 81 11012
+ 11032 11033
* 112 11019
* 82 11025
+ 11035 11036
+ 11034 11037
* 808 222
+ 11039 7916
+ 11040 9898
+ 11038 11041
= 11031 11042
* 81 11019
* 122 11025
+ 11044 11045
* 112 11007
* 82 11012
+ 11047 11048
+ 11046 11049
+ 11050 11027
+ 7920 8470
+ 11052 9875
+ 11053 9910
+ 11051 11054
* 122 11019
* 81 11025
+ 11056 11057
* 82 11007
* 112 11012
+ 11059 11060
+ 11058 11061
+ 11062 11037
+ 8465 7925
+ 11064 9886
+ 11065 9898
+ 11063 11066
= 11055 11067
imp 11068 46
imp 11043 11069
imp 11070 46
+ 450 122
+ 458 81
= 11072 11073
+ 465 112
= 2086 11075
imp 11076 46
imp 11074 11077
imp 11078 46
imp 11079 46
all 11080
imp 11081 46
imp 11082 46
all 11083
imp 11084 46
imp 11085 46
all 11086
imp 11087 46
imp 11088 46
all 11089
imp 11090 46
imp 11091 46
* 215 6244
+ 11093 10535
+ 11094 9959
+ 858 875
+ 861 532
+ 11096 11097
+ 11095 11098
+ 11099 15
* 217 6244
+ 11101 10529
+ 11102 9950
+ 850 866
+ 853 516
+ 11104 11105
+ 11103 11106
+ 11107 24
= 11100 11108
* 220 6244
+ 11110 10550
+ 9935 11111
+ 11112 9959
+ 876 565
+ 879 852
+ 11114 11115
+ 11116 11097
+ 11113 11117
+ 11118 15
* 222 6244
+ 11120 10542
+ 9942 11121
+ 11122 9950
+ 867 547
+ 870 860
+ 11124 11125
+ 11126 11105
+ 11123 11127
+ 11128 15
= 11119 11129
imp 11130 46
imp 11109 11131
imp 11132 46
imp 11133 46
all 11134
imp 11135 46
imp 11136 46
all 11137
imp 11138 46
imp 11139 46
all 11140
imp 11141 46
imp 11142 46
all 11143
imp 11144 46
imp 11145 46
all 11146
imp 11147 46
imp 11148 46
all 11149
imp 11150 46
imp 11151 46
all 11152
imp 11153 46
imp 11154 46
all 11155
imp 11156 46
+ 11095 2194
+ 11158 15
+ 11103 2199
+ 11160 24
= 11159 11161
+ 11113 2206
+ 11163 15
+ 11123 2212
+ 11165 15
= 11164 11166
imp 11167 46
imp 11162 11168
imp 11169 46
imp 11170 46
all 11171
imp 11172 46
imp 11173 46
all 11174
imp 11175 46
imp 11176 46
all 11177
imp 11178 46
imp 11179 46
all 11180
imp 11181 46
imp 11182 46
all 11183
imp 11184 46
imp 11185 46
all 11186
imp 11187 46
imp 11188 46
all 11189
imp 11190 46
imp 11191 46
all 11192
imp 11193 46
+ 2664 682
+ 8715 11195
+ 11196 2194
+ 11197 15
+ 2646 673
+ 8723 11199
+ 11200 2199
+ 11201 24
= 11198 11202
+ 2610 699
+ 11204 8732
+ 11205 11195
+ 11206 2206
+ 11207 15
+ 2626 689
+ 11209 8742
+ 11210 11199
+ 11211 2212
+ 11212 15
= 11208 11213
imp 11214 46
imp 11203 11215
imp 11216 46
imp 11217 46
all 11218
imp 11219 46
imp 11220 46
all 11221
imp 11222 46
imp 11223 46
all 11224
imp 11225 46
imp 11226 46
all 11227
imp 11228 46
imp 11229 46
all 11230
imp 11231 46
imp 11232 46
all 11233
imp 11234 46
imp 11235 46
all 11236
imp 11237 46
imp 11238 46
all 11239
imp 11240 46
= 1765 750
imp 11242 46
imp 3795 11243
imp 11244 46
imp 11245 46
imp 11246 2313
imp 11247 46
imp 11248 46
imp 6181 11249
imp 11250 46
imp 11251 46
imp 11241 11252
imp 11253 46
imp 11254 46
imp 11194 11255
imp 11256 46
imp 11257 46
imp 11157 11258
imp 11259 46
imp 11260 46
imp 2126 11261
imp 11262 46
imp 11263 46
imp 11092 11264
imp 11265 46
imp 11266 46
imp 11071 11267
imp 11268 46
imp 11269 46
imp 2008 11270
imp 11271 46
imp 11272 46
imp 11003 11273
imp 11274 46
imp 11275 46
imp 10994 11276
imp 11277 46
imp 11278 46
imp 10975 11279
imp 11280 46
imp 11281 46
imp 10948 11282
imp 11283 46
+ 960 10699
v n70
+ 969 11286
= 11285 11287
+ 980 9523
+ 990 10123
= 11289 11290
imp 11291 46
imp 11288 11292
imp 11293 46
+ 1147 8281
+ 1156 8908
= 11295 11296
+ 1177 7737
= 2365 11298
imp 11299 46
imp 11297 11300
imp 11301 46
imp 11302 2388
imp 11303 46
imp 11304 46
imp 1140 11305
imp 11306 46
imp 11307 46
imp 1089 11308
imp 11309 46
imp 11310 46
imp 11294 11311
imp 11312 46
imp 11313 46
imp 953 11314
imp 11315 46
imp 11316 46
imp 902 11317
imp 11318 46
imp 11319 46
all 11320
imp 11321 46
imp 11322 46
all 11323
imp 11324 46
imp 11325 46
all 11326
imp 11327 46
imp 11328 46
all 11329
imp 11330 46
imp 11331 46
all 11332
imp 11333 46
imp 11334 46
all 11335
imp 11336 46
imp 11337 46
all 11338
imp 11339 46
imp 11340 46
all 11341
imp 11342 46
imp 11343 46
all 11344
imp 11345 46
imp 11346 46
all 11347
imp 11348 46
imp 11349 46
all 11350
imp 11351 46
imp 11352 46
all 11353
imp 11354 46
imp 11355 46
all 11356
imp 11357 46
imp 11358 46
all 11359
imp 11360 46
imp 11361 46
all 11362
imp 11363 46
imp 11364 46
all 11365
imp 11366 46
imp 11367 46
all 11368
imp 11369 46
imp 11370 46
all 11371
imp 11372 46
imp 11373 46
all 11374
imp 11375 46
imp 11376 46
all 11377
imp 11378 46
imp 11379 46
all 11380
imp 11381 46
imp 11382 46
all 11383
imp 11384 46
imp 11385 46
all 11386
imp 11387 46
imp 11388 46
all 11389
imp 11390 46
imp 11391 46
all 11392
imp 11393 46
imp 11394 46
all 11395
imp 11396 46
imp 11397 46
all 11398
imp 11399 46
imp 11400 46
all 11401
imp 11402 46
imp 11403 46
all 11404
imp 11405 46
imp 11406 46
all 11407
imp 11408 46
imp 11409 46
all 11410
imp 11411 46
imp 11412 46
all 11413
imp 11414 46
imp 11415 46
all 11416
imp 11417 46
imp 11418 46
all 11419
imp 11420 46
imp 11421 46
all 11422
imp 11423 46
imp 11424 46
all 11425
imp 11426 46
imp 11427 3087
imp 11284 11428
imp 10915 11429
imp 10899 11430
imp 10864 11431
all 11432
all 11433
all 11434
all 11435
all 11436
all 11437
all 11438
all 11439
all 11440
all 11441
all 11442
all 11443
all 11444
+ 6850 15
= 11446 10859
imp 10296 46
imp 11447 11448
imp 11449 46
imp 11450 46
* 6850 1
+ 11452 10869
+ 11453 10316
+ 11454 15
* 6850 4
+ 10865 11456
+ 11457 10311
+ 11458 24
= 11455 11459
* 6850 8
+ 11461 10879
+ 11462 10302
+ 11463 10316
+ 11464 15
* 6850 11
+ 10874 11466
+ 11467 10306
+ 11468 10311
+ 11469 15
= 11465 11470
imp 11471 46
imp 11460 11472
imp 11473 46
imp 11474 46
all 11475
imp 11476 46
imp 11477 46
all 11478
imp 11479 46
imp 11480 46
all 11481
imp 11482 46
imp 11483 46
all 11484
imp 11485 46
* 6850 6850
+ 11487 10900
* 6850 5042
+ 10908 11489
+ 11488 11490
+ 11491 10337
+ 11492 15
* 6244 6850
* 6850 6244
+ 11494 11495
* 6850 5635
+ 11497 10910
+ 11496 11498
+ 11499 10345
+ 11500 11
= 11493 11501
+ 4498 10923
+ 11503 10360
* 15 1330
+ 11505 10926
+ 11506 10370
+ 1148 11507
+ 11504 11508
* 71 102
+ 11510 3844
+ 11511 10352
* 24 1330
+ 11513 10918
+ 11514 10370
+ 1157 11515
+ 11512 11516
= 11509 11517
+ 10352 11503
+ 11519 10360
+ 11505 10918
+ 10355 11521
+ 11522 10370
+ 1168 11523
+ 11520 11524
+ 10360 11511
+ 11526 10352
+ 10363 11521
+ 11528 10370
+ 1178 11529
+ 11527 11530
= 11525 11531
imp 11532 46
imp 11518 11533
imp 11534 46
+ 86 1865
+ 11521 10363
+ 1148 11537
+ 11536 11538
+ 105 1872
+ 11521 10355
+ 1157 11541
+ 11540 11542
= 11539 11543
+ 1865 105
+ 11545 1865
+ 10370 11506
+ 11547 10363
+ 1168 11548
+ 11546 11549
+ 1872 86
+ 11551 1872
+ 10370 11514
+ 11553 10355
+ 1178 11554
+ 11552 11555
= 11550 11556
imp 11557 46
imp 11544 11558
imp 11559 46
+ 11514 10355
+ 1148 11561
+ 1896 11562
+ 11506 10363
+ 1157 11564
+ 1902 11565
= 11563 11566
+ 10363 11514
+ 11568 10355
+ 1168 11569
+ 1908 11570
+ 10355 11506
+ 11572 10363
+ 1178 11573
+ 1914 11574
= 11571 11575
imp 11576 46
imp 11567 11577
imp 11578 46
+ 1925 6244
+ 1928 6850
= 11580 11581
+ 1934 5042
+ 1939 5635
= 11583 11584
imp 11585 46
imp 11582 11586
imp 11587 46
* 82 140
+ 11589 11009
+ 11590 2010
* 102 11591
* 82 174
+ 11004 11593
+ 11594 2015
* 81 11595
+ 11592 11596
* 82 176
+ 11598 11021
+ 11599 2021
+ 11600 2010
* 112 11601
* 82 179
+ 11015 11603
+ 11604 2027
+ 11605 2015
* 122 11606
+ 11602 11607
+ 11597 11608
+ 11039 9088
+ 11610 10499
+ 11609 11611
* 81 11591
* 102 11595
+ 11613 11614
* 122 11601
* 112 11606
+ 11616 11617
+ 11615 11618
* 806 222
+ 11620 8461
+ 11621 10487
+ 11619 11622
= 11612 11623
* 102 11601
* 81 11606
+ 11625 11626
* 122 11591
* 112 11595
+ 11628 11629
+ 11627 11630
+ 11631 11608
+ 8465 9097
+ 11633 10464
+ 11634 10499
+ 11632 11635
* 81 11601
* 102 11606
+ 11637 11638
* 112 11591
* 122 11595
+ 11640 11641
+ 11639 11642
+ 11643 11618
+ 9092 8470
+ 11645 10475
+ 11646 10487
+ 11644 11647
= 11636 11648
imp 11649 46
imp 11624 11650
imp 11651 46
+ 450 81
+ 458 102
= 11653 11654
imp 11655 2089
imp 11656 46
imp 11657 46
all 11658
imp 11659 46
imp 11660 46
all 11661
imp 11662 46
imp 11663 46
all 11664
imp 11665 46
imp 11666 46
all 11667
imp 11668 46
imp 11669 46
* 215 6850
+ 11671 11101
+ 11672 10551
+ 851 2131
+ 11673 11674
+ 11675 15
* 217 6850
+ 11677 11093
+ 11678 10543
+ 859 2139
+ 11679 11680
+ 11681 24
= 11676 11682
* 220 6850
+ 11684 11120
+ 10530 11685
+ 11686 10551
+ 2148 871
+ 11688 2131
+ 11687 11689
+ 11690 15
* 222 6850
+ 11692 11110
+ 10536 11693
+ 11694 10543
+ 2158 880
+ 11696 2139
+ 11695 11697
+ 11698 15
= 11691 11699
imp 11700 46
imp 11683 11701
imp 11702 46
imp 11703 46
all 11704
imp 11705 46
imp 11706 46
all 11707
imp 11708 46
imp 11709 46
all 11710
imp 11711 46
imp 11712 46
all 11713
imp 11714 46
imp 11715 46
all 11716
imp 11717 46
imp 11718 46
all 11719
imp 11720 46
imp 11721 46
all 11722
imp 11723 46
imp 11724 46
all 11725
imp 11726 46
+ 11673 2194
+ 11728 15
+ 11679 2199
+ 11730 24
= 11729 11731
+ 11687 2206
+ 11733 15
+ 11695 2212
+ 11735 15
= 11734 11736
imp 11737 46
imp 11732 11738
imp 11739 46
imp 11740 46
all 11741
imp 11742 46
imp 11743 46
all 11744
imp 11745 46
imp 11746 46
all 11747
imp 11748 46
imp 11749 46
all 11750
imp 11751 46
imp 11752 46
all 11753
imp 11754 46
imp 11755 46
all 11756
imp 11757 46
imp 11758 46
all 11759
imp 11760 46
imp 11761 46
all 11762
imp 11763 46
+ 9336 2244
+ 11765 2194
+ 11766 15
+ 9344 2249
+ 11768 2199
+ 11769 24
= 11767 11770
+ 2254 9353
+ 11772 2244
+ 11773 2206
+ 11774 15
+ 2260 9363
+ 11776 2249
+ 11777 2212
+ 11778 15
= 11775 11779
imp 11780 46
imp 11771 11781
imp 11782 46
imp 11783 46
all 11784
imp 11785 46
imp 11786 46
all 11787
imp 11788 46
imp 11789 46
all 11790
imp 11791 46
imp 11792 46
all 11793
imp 11794 46
imp 11795 46
all 11796
imp 11797 46
imp 11798 46
all 11799
imp 11800 46
imp 11801 46
all 11802
imp 11803 46
imp 11804 46
all 11805
imp 11806 46
imp 4478 2303
imp 11808 46
imp 11809 46
imp 11810 2313
imp 11811 46
imp 11812 46
imp 1350 11813
imp 11814 46
imp 11815 46
imp 11807 11816
imp 11817 46
imp 11818 46
imp 11764 11819
imp 11820 46
imp 11821 46
imp 11727 11822
imp 11823 46
imp 11824 46
imp 2126 11825
imp 11826 46
imp 11827 46
imp 11670 11828
imp 11829 46
imp 11830 46
imp 11652 11831
imp 11832 46
imp 11833 46
imp 2008 11834
imp 11835 46
imp 11836 46
imp 11588 11837
imp 11838 46
imp 11839 46
imp 11579 11840
imp 11841 46
imp 11842 46
imp 11560 11843
imp 11844 46
imp 11845 46
imp 11535 11846
imp 11847 46
+ 960 11286
v n71
+ 969 11850
= 11849 11851
+ 980 10123
+ 990 10699
= 11853 11854
imp 11855 46
imp 11852 11856
imp 11857 46
+ 1147 8908
+ 1156 9523
= 11859 11860
imp 11861 2368
imp 11862 46
imp 11863 2388
imp 11864 46
imp 11865 46
imp 1140 11866
imp 11867 46
imp 11868 46
imp 1089 11869
imp 11870 46
imp 11871 46
imp 11858 11872
imp 11873 46
imp 11874 46
imp 953 11875
imp 11876 46
imp 11877 46
imp 902 11878
imp 11879 46
imp 11880 46
all 11881
imp 11882 46
imp 11883 46
all 11884
imp 11885 46
imp 11886 46
all 11887
imp 11888 46
imp 11889 46
all 11890
imp 11891 46
imp 11892 46
all 11893
imp 11894 46
imp 11895 46
all 11896
imp 11897 46
imp 11898 46
all 11899
imp 11900 46
imp 11901 46
all 11902
imp 11903 46
imp 11904 46
all 11905
imp 11906 46
imp 11907 46
all 11908
imp 11909 46
imp 11910 46
all 11911
imp 11912 46
imp 11913 46
all 11914
imp 11915 46
imp 11916 46
all 11917
imp 11918 46
imp 11919 46
all 11920
imp 11921 46
imp 11922 46
all 11923
imp 11924 46
imp 11925 46
all 11926
imp 11927 46
imp 11928 46
all 11929
imp 11930 46
imp 11931 46
all 11932
imp 11933 46
imp 11934 46
all 11935
imp 11936 46
imp 11937 46
all 11938
imp 11939 46
imp 11940 46
all 11941
imp 11942 46
imp 11943 46
all 11944
imp 11945 46
imp 11946 46
all 11947
imp 11948 46
imp 11949 46
all 11950
imp 11951 46
imp 11952 46
all 11953
imp 11954 46
imp 11955 46
all 11956
imp 11957 46
imp 11958 46
all 11959
imp 11960 46
imp 11961 46
all 11962
imp 11963 46
imp 11964 46
all 11965
imp 11966 46
imp 11967 46
all 11968
imp 11969 46
imp 11970 46
all 11971
imp 11972 46
imp 11973 46
all 11974
imp 11975 46
imp 11976 46
all 11977
imp 11978 46
imp 11979 46
all 11980
imp 11981 46
imp 11982 46
all 11983
imp 11984 46
imp 11985 46
all 11986
imp 11987 46
imp 11988 3087
imp 11848 11989
imp 11502 11990
imp 11486 11991
imp 11451 11992
all 11993
all 11994
all 11995
all 11996
all 11997
all 11998
all 11999
all 12000
all 12001
all 12002
all 12003
all 12004
all 12005
all 12006
+ 1333 15
= 12008 11446
imp 10860 46
imp 12009 12010
imp 12011 46
imp 12012 46
* 1333 1
+ 12014 11456
+ 12015 10880
+ 12016 15
* 1333 4
+ 11452 12018
+ 12019 10875
+ 12020 24
= 12017 12021
* 1333 8
+ 12023 11466
+ 12024 10866
+ 12025 10880
+ 12026 15
* 1333 11
+ 11461 12028
+ 12029 10870
+ 12030 10875
+ 12031 15
= 12027 12032
imp 12033 46
imp 12022 12034
imp 12035 46
imp 12036 46
all 12037
imp 12038 46
imp 12039 46
all 12040
imp 12041 46
imp 12042 46
all 12043
imp 12044 46
imp 12045 46
all 12046
imp 12047 46
* 1333 1333
+ 12049 11487
* 1333 5635
+ 11495 12051
+ 12050 12052
+ 12053 10901
+ 12054 15
* 6850 1333
* 1333 6850
+ 12056 12057
* 1333 6244
+ 12059 11497
+ 12058 12060
+ 12061 10909
+ 12062 11
= 12055 12063
+ 5034 11510
+ 12065 10924
* 15 1168
+ 12067 11513
+ 12068 10934
+ 1157 12069
+ 12066 12070
* 71 811
+ 12072 4498
+ 12073 10916
* 24 1168
+ 12075 11505
+ 12076 10934
+ 981 12077
+ 12074 12078
= 12071 12079
+ 10916 12065
+ 12081 10924
+ 12067 11505
+ 10919 12083
+ 12084 10934
+ 1178 12085
+ 12082 12086
+ 10924 12073
+ 12088 10916
+ 10927 12083
+ 12090 10934
+ 1148 12091
+ 12089 12092
= 12087 12093
imp 12094 46
imp 12080 12095
imp 12096 46
+ 1829 147
+ 12098 1865
+ 12083 10927
+ 1157 12100
+ 12099 12101
+ 1839 134
+ 12103 1872
+ 12083 10919
+ 981 12105
+ 12104 12106
= 12102 12107
+ 1865 12103
+ 12109 1865
+ 10934 12068
+ 12111 10927
+ 1178 12112
+ 12110 12113
+ 1872 12098
+ 12115 1872
+ 10934 12076
+ 12117 10919
+ 1148 12118
+ 12116 12119
= 12114 12120
imp 12121 46
imp 12108 12122
imp 12123 46
+ 12076 10919
+ 1157 12125
+ 1896 12126
+ 12068 10927
+ 981 12128
+ 1902 12129
= 12127 12130
+ 10927 12076
+ 12132 10919
+ 1178 12133
+ 1908 12134
+ 10919 12068
+ 12136 10927
+ 1148 12137
+ 1914 12138
= 12135 12139
imp 12140 46
imp 12131 12141
imp 12142 46
+ 1925 6850
+ 1928 1333
= 12144 12145
+ 1934 5635
+ 1939 6244
= 12147 12148
imp 12149 46
imp 12146 12150
imp 12151 46
* 112 140
+ 12153 341
+ 12154 2010
* 811 12155
* 112 174
+ 1211 12157
+ 12158 2015
* 102 12159
+ 12156 12160
* 112 176
+ 12162 358
+ 12163 2021
+ 12164 2010
* 122 12165
* 112 179
+ 350 12167
+ 12168 2027
+ 12169 2015
* 81 12170
+ 12166 12171
+ 12161 12172
+ 11620 9701
+ 12174 11064
+ 12173 12175
* 102 12155
* 811 12159
+ 12177 12178
* 81 12165
* 122 12170
+ 12180 12181
+ 12179 12182
* 5042 222
+ 12184 9088
+ 12185 11052
+ 12183 12186
= 12176 12187
* 811 12165
* 102 12170
+ 12189 12190
* 81 12155
* 122 12159
+ 12192 12193
+ 12191 12194
+ 12195 12172
+ 9092 9710
+ 12197 11029
+ 12198 11064
+ 12196 12199
* 102 12165
* 811 12170
+ 12201 12202
* 122 12155
* 81 12159
+ 12204 12205
+ 12203 12206
+ 12207 12182
+ 9705 9097
+ 12209 11040
+ 12210 11052
+ 12208 12211
= 12200 12212
imp 12213 46
imp 12188 12214
imp 12215 46
+ 458 811
= 2083 12217
imp 12218 2089
imp 12219 46
imp 12220 46
all 12221
imp 12222 46
imp 12223 46
all 12224
imp 12225 46
imp 12226 46
all 12227
imp 12228 46
imp 12229 46
all 12230
imp 12231 46
imp 12232 46
* 215 1333
+ 12234 11677
+ 12235 11121
* 1 5042
+ 12237 529
+ 12238 2131
+ 12236 12239
+ 12240 15
* 217 1333
+ 12242 11671
+ 12243 11111
* 4 5042
+ 12245 513
+ 12246 2139
+ 12244 12247
+ 12248 24
= 12241 12249
* 220 1333
+ 12251 11692
+ 11094 12252
+ 12253 11121
* 8 5042
+ 12255 568
+ 2148 12256
+ 12257 2131
+ 12254 12258
+ 12259 15
* 222 1333
+ 12261 11684
+ 11102 12262
+ 12263 11111
* 11 5042
+ 12265 550
+ 2158 12266
+ 12267 2139
+ 12264 12268
+ 12269 15
= 12260 12270
imp 12271 46
imp 12250 12272
imp 12273 46
imp 12274 46
all 12275
imp 12276 46
imp 12277 46
all 12278
imp 12279 46
imp 12280 46
all 12281
imp 12282 46
imp 12283 46
all 12284
imp 12285 46
imp 12286 46
all 12287
imp 12288 46
imp 12289 46
all 12290
imp 12291 46
imp 12292 46
all 12293
imp 12294 46
imp 12295 46
all 12296
imp 12297 46
+ 12236 2194
+ 12299 15
+ 12244 2199
+ 12301 24
= 12300 12302
+ 12254 2206
+ 12304 15
+ 12264 2212
+ 12306 15
= 12305 12307
imp 12308 46
imp 12303 12309
imp 12310 46
imp 12311 46
all 12312
imp 12313 46
imp 12314 46
all 12315
imp 12316 46
imp 12317 46
all 12318
imp 12319 46
imp 12320 46
all 12321
imp 12322 46
imp 12323 46
all 12324
imp 12325 46
imp 12326 46
all 12327
imp 12328 46
imp 12329 46
all 12330
imp 12331 46
imp 12332 46
all 12333
imp 12334 46
+ 9934 679
+ 12336 2244
+ 12337 2194
+ 12338 15
+ 9941 670
+ 12340 2249
+ 12341 2199
+ 12342 24
= 12339 12343
+ 9949 702
+ 2254 12345
+ 12346 2244
+ 12347 2206
+ 12348 15
+ 9958 692
+ 2260 12350
+ 12351 2249
+ 12352 2212
+ 12353 15
= 12349 12354
imp 12355 46
imp 12344 12356
imp 12357 46
imp 12358 46
all 12359
imp 12360 46
imp 12361 46
all 12362
imp 12363 46
imp 12364 46
all 12365
imp 12366 46
imp 12367 46
all 12368
imp 12369 46
imp 12370 46
all 12371
imp 12372 46
imp 12373 46
all 12374
imp 12375 46
imp 12376 46
all 12377
imp 12378 46
imp 12379 46
all 12380
imp 12381 46
= 1345 747
imp 12383 2303
imp 12384 46
imp 12385 46
imp 12386 2313
imp 12387 46
imp 12388 46
imp 7380 12389
imp 12390 46
imp 12391 46
imp 12382 12392
imp 12393 46
imp 12394 46
imp 12335 12395
imp 12396 46
imp 12397 46
imp 12298 12398
imp 12399 46
imp 12400 46
imp 2126 12401
imp 12402 46
imp 12403 46
imp 12233 12404
imp 12405 46
imp 12406 46
imp 12216 12407
imp 12408 46
imp 12409 46
imp 2008 12410
imp 12411 46
imp 12412 46
imp 12152 12413
imp 12414 46
imp 12415 46
imp 12143 12416
imp 12417 46
imp 12418 46
imp 12124 12419
imp 12420 46
imp 12421 46
imp 12097 12422
imp 12423 46
+ 960 11850
v n72
+ 969 12426
= 12425 12427
+ 980 10699
+ 990 11286
= 12429 12430
imp 12431 46
imp 12428 12432
imp 12433 46
+ 1156 10123
= 2362 12435
imp 12436 2368
imp 12437 46
imp 12438 2388
imp 12439 46
imp 12440 46
imp 1140 12441
imp 12442 46
imp 12443 46
imp 1089 12444
imp 12445 46
imp 12446 46
imp 12434 12447
imp 12448 46
imp 12449 46
imp 953 12450
imp 12451 46
imp 12452 46
imp 902 12453
imp 12454 46
imp 12455 46
all 12456
imp 12457 46
imp 12458 46
all 12459
imp 12460 46
imp 12461 46
all 12462
imp 12463 46
imp 12464 46
all 12465
imp 12466 46
imp 12467 46
all 12468
imp 12469 46
imp 12470 46
all 12471
imp 12472 46
imp 12473 46
all 12474
imp 12475 46
imp 12476 46
all 12477
imp 12478 46
imp 12479 46
all 12480
imp 12481 46
imp 12482 46
all 12483
imp 12484 46
imp 12485 46
all 12486
imp 12487 46
imp 12488 46
all 12489
imp 12490 46
imp 12491 46
all 12492
imp 12493 46
imp 12494 46
all 12495
imp 12496 46
imp 12497 46
all 12498
imp 12499 46
imp 12500 46
all 12501
imp 12502 46
imp 12503 46
all 12504
imp 12505 46
imp 12506 46
all 12507
imp 12508 46
imp 12509 46
all 12510
imp 12511 46
imp 12512 46
all 12513
imp 12514 46
imp 12515 46
all 12516
imp 12517 46
imp 12518 46
all 12519
imp 12520 46
imp 12521 46
all 12522
imp 12523 46
imp 12524 46
all 12525
imp 12526 46
imp 12527 46
all 12528
imp 12529 46
imp 12530 46
all 12531
imp 12532 46
imp 12533 46
all 12534
imp 12535 46
imp 12536 46
all 12537
imp 12538 46
imp 12539 46
all 12540
imp 12541 46
imp 12542 46
all 12543
imp 12544 46
imp 12545 46
all 12546
imp 12547 46
imp 12548 46
all 12549
imp 12550 46
imp 12551 46
all 12552
imp 12553 46
imp 12554 46
all 12555
imp 12556 46
imp 12557 46
all 12558
imp 12559 46
imp 12560 46
all 12561
imp 12562 46
imp 12563 3087
imp 12424 12564
imp 12064 12565
imp 12048 12566
imp 12013 12567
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
+ 1335 15
= 12584 12008
imp 11447 46
imp 12585 12586
imp 12587 46
imp 12588 46
* 1335 1
+ 12590 12018
+ 12591 11467
+ 12592 15
* 1335 4
+ 12014 12594
+ 12595 11462
+ 12596 24
= 12593 12597
* 1335 8
+ 12599 12028
+ 12600 11453
+ 12601 11467
+ 12602 15
* 1335 11
+ 12023 12604
+ 12605 11457
+ 12606 11462
+ 12607 15
= 12603 12608
imp 12609 46
imp 12598 12610
imp 12611 46
imp 12612 46
all 12613
imp 12614 46
imp 12615 46
all 12616
imp 12617 46
imp 12618 46
all 12619
imp 12620 46
imp 12621 46
all 12622
imp 12623 46
* 1335 1335
+ 12625 12049
* 1335 6244
+ 12057 12627
+ 12626 12628
+ 12629 11488
+ 12630 15
* 1333 1335
* 1335 1333
+ 12632 12633
* 1335 6850
+ 12635 12059
+ 12634 12636
+ 12637 11496
+ 12638 11
= 12631 12639
+ 5627 12072
+ 12641 11511
* 15 1178
+ 12643 12075
+ 12644 11521
+ 981 12645
+ 12642 12646
* 71 812
+ 12648 5034
+ 12649 11503
* 24 1178
+ 12651 12067
+ 12652 11521
+ 991 12653
+ 12650 12654
= 12647 12655
+ 11503 12641
+ 12657 11511
+ 12643 12067
+ 11506 12659
+ 12660 11521
+ 1148 12661
+ 12658 12662
+ 11511 12649
+ 12664 11503
+ 11514 12659
+ 12666 11521
+ 1157 12667
+ 12665 12668
= 12663 12669
imp 12670 46
imp 12656 12671
imp 12672 46
+ 12659 11514
+ 981 12674
+ 1866 12675
+ 12659 11506
+ 991 12677
+ 1873 12678
= 12676 12679
+ 11521 12644
+ 12681 11514
+ 1148 12682
+ 1879 12683
+ 11521 12652
+ 12685 11506
+ 1157 12686
+ 1885 12687
= 12684 12688
imp 12689 46
imp 12680 12690
imp 12691 46
+ 12652 11506
+ 981 12693
+ 1896 12694
+ 12644 11514
+ 991 12696
+ 1902 12697
= 12695 12698
+ 11514 12652
+ 12700 11506
+ 1148 12701
+ 1908 12702
+ 11506 12644
+ 12704 11514
+ 1157 12705
+ 1914 12706
= 12703 12707
imp 12708 46
imp 12699 12709
imp 12710 46
+ 1925 1333
+ 1928 1335
= 12712 12713
+ 1934 6244
+ 1939 6850
= 12715 12716
imp 12717 46
imp 12714 12718
imp 12719 46
* 812 2011
* 811 2016
+ 12721 12722
* 81 2023
* 102 2029
+ 12724 12725
+ 12723 12726
+ 12184 10301
+ 12728 11645
+ 12727 12729
* 811 2011
* 812 2016
+ 12731 12732
* 102 2023
* 81 2029
+ 12734 12735
+ 12733 12736
* 5635 222
+ 12738 9701
+ 12739 11633
+ 12737 12740
= 12730 12741
* 812 2023
* 811 2029
+ 12743 12744
* 102 2011
* 81 2016
+ 12746 12747
+ 12745 12748
+ 12749 12726
+ 9705 10310
+ 12751 11610
+ 12752 11645
+ 12750 12753
* 811 2023
* 812 2029
+ 12755 12756
* 81 2011
* 102 2016
+ 12758 12759
+ 12757 12760
+ 12761 12736
+ 10305 9710
+ 12763 11621
+ 12764 11633
+ 12762 12765
= 12754 12766
imp 12767 46
imp 12742 12768
imp 12769 46
* 215 1335
+ 12771 12242
+ 12772 11693
+ 12773 2132
+ 12774 15
* 217 1335
+ 12776 12234
+ 12777 11685
+ 12778 2140
+ 12779 24
= 12775 12780
* 220 1335
+ 12782 12261
+ 11672 12783
+ 12784 11693
+ 12785 2151
+ 12786 15
* 222 1335
+ 12788 12251
+ 11678 12789
+ 12790 11685
+ 12791 2161
+ 12792 15
= 12787 12793
imp 12794 46
imp 12781 12795
imp 12796 46
imp 12797 46
all 12798
imp 12799 46
imp 12800 46
all 12801
imp 12802 46
imp 12803 46
all 12804
imp 12805 46
imp 12806 46
all 12807
imp 12808 46
imp 12809 46
all 12810
imp 12811 46
imp 12812 46
all 12813
imp 12814 46
imp 12815 46
all 12816
imp 12817 46
imp 12818 46
all 12819
imp 12820 46
+ 12773 2194
+ 12822 15
+ 12778 2199
+ 12824 24
= 12823 12825
+ 12785 2206
+ 12827 15
+ 12791 2212
+ 12829 15
= 12828 12830
imp 12831 46
imp 12826 12832
imp 12833 46
imp 12834 46
all 12835
imp 12836 46
imp 12837 46
all 12838
imp 12839 46
imp 12840 46
all 12841
imp 12842 46
imp 12843 46
all 12844
imp 12845 46
imp 12846 46
all 12847
imp 12848 46
imp 12849 46
all 12850
imp 12851 46
imp 12852 46
all 12853
imp 12854 46
imp 12855 46
all 12856
imp 12857 46
imp 7915 2316
imp 12859 46
imp 12860 46
imp 2293 12861
imp 12862 46
imp 12863 46
imp 12858 12864
imp 12865 46
imp 12866 46
imp 12821 12867
imp 12868 46
imp 12869 46
imp 2126 12870
imp 12871 46
imp 12872 46
imp 2104 12873
imp 12874 46
imp 12875 46
imp 12770 12876
imp 12877 46
imp 12878 46
imp 2008 12879
imp 12880 46
imp 12881 46
imp 12720 12882
imp 12883 46
imp 12884 46
imp 12711 12885
imp 12886 46
imp 12887 46
imp 12692 12888
imp 12889 46
imp 12890 46
imp 12673 12891
imp 12892 46
+ 960 12426
v n73
+ 969 12895
= 12894 12896
+ 980 11286
+ 990 11850
= 12898 12899
imp 12900 46
imp 12897 12901
imp 12902 46
imp 12903 2397
imp 12904 46
imp 12905 46
imp 953 12906
imp 12907 46
imp 12908 46
imp 902 12909
imp 12910 46
imp 12911 46
all 12912
imp 12913 46
imp 12914 46
all 12915
imp 12916 46
imp 12917 46
all 12918
imp 12919 46
imp 12920 46
all 12921
imp 12922 46
imp 12923 46
all 12924
imp 12925 46
imp 12926 46
all 12927
imp 12928 46
imp 12929 46
all 12930
imp 12931 46
imp 12932 46
all 12933
imp 12934 46
imp 12935 46
all 12936
imp 12937 46
imp 12938 46
all 12939
imp 12940 46
imp 12941 46
all 12942
imp 12943 46
imp 12944 46
all 12945
imp 12946 46
imp 12947 46
all 12948
imp 12949 46
imp 12950 46
all 12951
imp 12952 46
imp 12953 46
all 12954
imp 12955 46
imp 12956 46
all 12957
imp 12958 46
imp 12959 46
all 12960
imp 12961 46
imp 12962 46
all 12963
imp 12964 46
imp 12965 46
all 12966
imp 12967 46
imp 12968 46
all 12969
imp 12970 46
imp 12971 46
all 12972
imp 12973 46
imp 12974 46
all 12975
imp 12976 46
imp 12977 46
all 12978
imp 12979 46
imp 12980 46
all 12981
imp 12982 46
imp 12983 46
all 12984
imp 12985 46
imp 12986 46
all 12987
imp 12988 46
imp 12989 46
all 12990
imp 12991 46
imp 12992 46
all 12993
imp 12994 46
imp 12995 46
all 12996
imp 12997 46
imp 12998 46
all 12999
imp 13000 46
imp 13001 46
all 13002
imp 13003 46
imp 13004 46
all 13005
imp 13006 46
imp 13007 46
all 13008
imp 13009 46
imp 13010 46
all 13011
imp 13012 46
imp 13013 46
all 13014
imp 13015 46
imp 13016 46
all 13017
imp 13018 46
imp 13019 3087
imp 12893 13020
imp 12640 13021
imp 12624 13022
imp 12589 13023
all 13024
all 13025
all 13026
all 13027
all 13028
all 13029
all 13030
all 13031
all 13032
all 13033
all 13034
all 13035
all 13036
all 13037
all 13038
all 13039
+ 1328 15
= 13041 12584
imp 12009 46
imp 13042 13043
imp 13044 46
imp 13045 46
* 1328 1
+ 13047 12594
+ 13048 12029
+ 13049 15
* 1328 4
+ 12590 13051
+ 13052 12024
+ 13053 24
= 13050 13054
* 1328 8
+ 13056 12604
+ 13057 12015
+ 13058 12029
+ 13059 15
* 1328 11
+ 12599 13061
+ 13062 12019
+ 13063 12024
+ 13064 15
= 13060 13065
imp 13066 46
imp 13055 13067
imp 13068 46
imp 13069 46
all 13070
imp 13071 46
imp 13072 46
all 13073
imp 13074 46
imp 13075 46
all 13076
imp 13077 46
imp 13078 46
all 13079
imp 13080 46
* 1328 1328
+ 13082 12625
* 1328 6850
+ 12633 13084
+ 13083 13085
+ 13086 12050
+ 13087 15
* 1335 1328
* 1328 1335
+ 13089 13090
* 1328 1333
+ 13092 12635
+ 13091 13093
+ 13094 12058
+ 13095 11
= 13088 13096
+ 6236 12648
+ 12072 98
+ 13098 13099
* 15 1148
+ 13101 12651
+ 13102 12083
+ 991 13103
+ 13100 13104
* 71 808
+ 13106 5627
+ 5034 76
+ 13107 13108
* 24 1148
+ 13110 12643
+ 13111 12083
+ 961 13112
+ 13109 13113
= 13105 13114
+ 13108 13098
+ 13116 13099
+ 13101 12643
+ 12068 13118
+ 13119 12083
+ 1157 13120
+ 13117 13121
+ 13099 13107
+ 13123 13108
+ 12076 13118
+ 13125 12083
+ 981 13126
+ 13124 13127
= 13122 13128
imp 13129 46
imp 13115 13130
imp 13131 46
+ 13118 12076
+ 991 13133
+ 1866 13134
+ 13118 12068
+ 961 13136
+ 1873 13137
= 13135 13138
+ 12083 13102
+ 13140 12076
+ 1157 13141
+ 1879 13142
+ 12083 13111
+ 13144 12068
+ 981 13145
+ 1885 13146
= 13143 13147
imp 13148 46
imp 13139 13149
imp 13150 46
+ 13111 12068
+ 991 13152
+ 1896 13153
+ 13102 12076
+ 961 13155
+ 1902 13156
= 13154 13157
+ 12076 13111
+ 13159 12068
+ 1157 13160
+ 1908 13161
+ 12068 13102
+ 13163 12076
+ 981 13164
+ 1914 13165
= 13162 13166
imp 13167 46
imp 13158 13168
imp 13169 46
+ 1925 1335
+ 1928 1328
= 13171 13172
+ 1934 6850
+ 1939 1333
= 13174 13175
imp 13176 46
imp 13173 13177
imp 13178 46
* 808 2011
+ 13180 12732
+ 2024 12744
+ 13181 13182
+ 12738 10865
+ 13184 12209
+ 13183 13185
* 808 2016
+ 12721 13187
+ 12755 2042
+ 13188 13189
* 6244 222
+ 13191 10301
+ 13192 12197
+ 13190 13193
= 13186 13194
* 808 2023
+ 13196 12756
+ 12731 2055
+ 13197 13198
+ 13199 13182
+ 10305 10874
+ 13201 12174
+ 13202 12209
+ 13200 13203
* 808 2029
+ 12743 13205
+ 2068 12722
+ 13206 13207
+ 13208 13189
+ 10869 10310
+ 13210 12185
+ 13211 12197
+ 13209 13212
= 13204 13213
imp 13214 46
imp 13195 13215
imp 13216 46
* 215 1328
+ 13218 12776
+ 12261 525
+ 13219 13220
+ 13221 2132
+ 13222 15
* 217 1328
+ 13224 12771
+ 12251 509
+ 13225 13226
+ 13227 2140
+ 13228 24
= 13223 13229
+ 12234 557
* 220 1328
+ 13232 12788
+ 13231 13233
+ 13234 13220
+ 13235 2151
+ 13236 15
+ 12242 539
* 222 1328
+ 13239 12782
+ 13238 13240
+ 13241 13226
+ 13242 2161
+ 13243 15
= 13237 13244
imp 13245 46
imp 13230 13246
imp 13247 46
imp 13248 46
all 13249
imp 13250 46
imp 13251 46
all 13252
imp 13253 46
imp 13254 46
all 13255
imp 13256 46
imp 13257 46
all 13258
imp 13259 46
imp 13260 46
all 13261
imp 13262 46
imp 13263 46
all 13264
imp 13265 46
imp 13266 46
all 13267
imp 13268 46
imp 13269 46
all 13270
imp 13271 46
+ 13221 2194
+ 13273 15
+ 13227 2199
+ 13275 24
= 13274 13276
+ 13235 2206
+ 13278 15
+ 13242 2212
+ 13280 15
= 13279 13281
imp 13282 46
imp 13277 13283
imp 13284 46
imp 13285 46
all 13286
imp 13287 46
imp 13288 46
all 13289
imp 13290 46
imp 13291 46
all 13292
imp 13293 46
imp 13294 46
all 13295
imp 13296 46
imp 13297 46
all 13298
imp 13299 46
imp 13300 46
all 13301
imp 13302 46
imp 13303 46
all 13304
imp 13305 46
imp 13306 46
all 13307
imp 13308 46
= 7375 740
imp 13310 46
imp 8456 13311
imp 13312 46
imp 13313 46
imp 13314 2316
imp 13315 46
imp 13316 46
imp 2293 13317
imp 13318 46
imp 13319 46
imp 13309 13320
imp 13321 46
imp 13322 46
imp 13272 13323
imp 13324 46
imp 13325 46
imp 2126 13326
imp 13327 46
imp 13328 46
imp 2104 13329
imp 13330 46
imp 13331 46
imp 13217 13332
imp 13333 46
imp 13334 46
imp 2008 13335
imp 13336 46
imp 13337 46
imp 13179 13338
imp 13339 46
imp 13340 46
imp 13170 13341
imp 13342 46
imp 13343 46
imp 13151 13344
imp 13345 46
imp 13346 46
imp 13132 13347
imp 13348 46
+ 960 12895
v n74
+ 969 13351
= 13350 13352
+ 990 12426
= 2356 13354
imp 13355 46
imp 13353 13356
imp 13357 46
imp 13358 2397
imp 13359 46
imp 13360 46
imp 953 13361
imp 13362 46
imp 13363 46
imp 902 13364
imp 13365 46
imp 13366 46
all 13367
imp 13368 46
imp 13369 46
all 13370
imp 13371 46
imp 13372 46
all 13373
imp 13374 46
imp 13375 46
all 13376
imp 13377 46
imp 13378 46
all 13379
imp 13380 46
imp 13381 46
all 13382
imp 13383 46
imp 13384 46
all 13385
imp 13386 46
imp 13387 46
all 13388
imp 13389 46
imp 13390 46
all 13391
imp 13392 46
imp 13393 46
all 13394
imp 13395 46
imp 13396 46
all 13397
imp 13398 46
imp 13399 46
all 13400
imp 13401 46
imp 13402 46
all 13403
imp 13404 46
imp 13405 46
all 13406
imp 13407 46
imp 13408 46
all 13409
imp 13410 46
imp 13411 46
all 13412
imp 13413 46
imp 13414 46
all 13415
imp 13416 46
imp 13417 46
all 13418
imp 13419 46
imp 13420 46
all 13421
imp 13422 46
imp 13423 46
all 13424
imp 13425 46
imp 13426 46
all 13427
imp 13428 46
imp 13429 46
all 13430
imp 13431 46
imp 13432 46
all 13433
imp 13434 46
imp 13435 46
all 13436
imp 13437 46
imp 13438 46
all 13439
imp 13440 46
imp 13441 46
all 13442
imp 13443 46
imp 13444 46
all 13445
imp 13446 46
imp 13447 46
all 13448
imp 13449 46
imp 13450 46
all 13451
imp 13452 46
imp 13453 46
all 13454
imp 13455 46
imp 13456 46
all 13457
imp 13458 46
imp 13459 46
all 13460
imp 13461 46
imp 13462 46
all 13463
imp 13464 46
imp 13465 46
all 13466
imp 13467 46
imp 13468 46
all 13469
imp 13470 46
imp 13471 46
all 13472
imp 13473 46
imp 13474 3087
imp 13349 13475
imp 13097 13476
imp 13081 13477
imp 13046 13478
all 13479
all 13480
all 13481
all 13482
all 13483
all 13484
all 13485
all 13486
all 13487
all 13488
all 13489
all 13490
all 13491
all 13492
all 13493
all 13494
all 13495
+ 1330 15
= 13497 13041
imp 12585 46
imp 13498 13499
imp 13500 46
imp 13501 46
* 1330 1
+ 13503 13051
+ 13504 12605
+ 13505 15
* 1330 4
+ 13047 13507
+ 13508 12600
+ 13509 24
= 13506 13510
* 1330 8
+ 13512 13061
+ 13513 12591
+ 13514 12605
+ 13515 15
* 1330 11
+ 13056 13517
+ 13518 12595
+ 13519 12600
+ 13520 15
= 13516 13521
imp 13522 46
imp 13511 13523
imp 13524 46
imp 13525 46
all 13526
imp 13527 46
imp 13528 46
all 13529
imp 13530 46
imp 13531 46
all 13532
imp 13533 46
imp 13534 46
all 13535
imp 13536 46
* 1330 1330
+ 13538 13082
* 1330 1333
+ 13090 13540
+ 13539 13541
+ 13542 12626
+ 13543 15
* 1328 1330
* 1330 1328
+ 13545 13546
* 1330 1335
+ 13548 13092
+ 13547 13549
+ 13550 12634
+ 13551 11
= 13544 13552
+ 6842 13106
+ 13554 1827
* 15 1157
+ 13556 13110
+ 13557 12659
+ 961 13558
+ 13555 13559
* 71 806
+ 13561 6236
+ 13562 1837
* 24 1157
+ 13564 13101
+ 13565 12659
+ 970 13566
+ 13563 13567
= 13560 13568
+ 1837 13554
+ 13570 1827
+ 13556 13101
+ 12644 13572
+ 13573 12659
+ 981 13574
+ 13571 13575
+ 1827 13562
+ 13577 1837
+ 12652 13572
+ 13579 12659
+ 991 13580
+ 13578 13581
= 13576 13582
imp 13583 46
imp 13569 13584
imp 13585 46
+ 13572 12652
+ 961 13587
+ 1866 13588
+ 13572 12644
+ 970 13590
+ 1873 13591
= 13589 13592
+ 12659 13557
+ 13594 12652
+ 981 13595
+ 1879 13596
+ 12659 13565
+ 13598 12644
+ 991 13599
+ 1885 13600
= 13597 13601
imp 13602 46
imp 13593 13603
imp 13604 46
+ 13565 12644
+ 961 13606
+ 1896 13607
+ 13557 12652
+ 970 13609
+ 1902 13610
= 13608 13611
+ 12652 13565
+ 13613 12644
+ 981 13614
+ 1908 13615
+ 12644 13557
+ 13617 12652
+ 991 13618
+ 1914 13619
= 13616 13620
imp 13621 46
imp 13612 13622
imp 13623 46
+ 1925 1328
+ 1928 1330
= 13625 13626
+ 1934 1333
+ 1939 1335
= 13628 13629
imp 13630 46
imp 13627 13631
imp 13632 46
* 806 2011
+ 13634 13187
+ 13635 2031
+ 13191 11452
+ 13637 12763
+ 13636 13638
* 806 2016
+ 13180 13640
+ 13641 2043
* 6850 222
+ 13643 10865
+ 13644 12751
+ 13642 13645
= 13639 13646
* 806 2023
+ 13648 13205
+ 13649 2056
+ 13650 2031
+ 10869 11461
+ 13652 12728
+ 13653 12763
+ 13651 13654
* 806 2029
+ 13196 13656
+ 13657 2070
+ 13658 2043
+ 11456 10874
+ 13660 12739
+ 13661 12751
+ 13659 13662
= 13655 13663
imp 13664 46
imp 13647 13665
imp 13666 46
* 215 1330
+ 13668 13224
+ 13669 2128
+ 13670 2132
+ 13671 15
* 217 1330
+ 13673 13218
+ 13674 2136
+ 13675 2140
+ 13676 24
= 13672 13677
* 220 1330
+ 13679 13239
+ 2144 13680
+ 13681 2128
+ 13682 2151
+ 13683 15
* 222 1330
+ 13685 13232
+ 2154 13686
+ 13687 2136
+ 13688 2161
+ 13689 15
= 13684 13690
imp 13691 46
imp 13678 13692
imp 13693 46
imp 13694 46
all 13695
imp 13696 46
imp 13697 46
all 13698
imp 13699 46
imp 13700 46
all 13701
imp 13702 46
imp 13703 46
all 13704
imp 13705 46
imp 13706 46
all 13707
imp 13708 46
imp 13709 46
all 13710
imp 13711 46
imp 13712 46
all 13713
imp 13714 46
imp 13715 46
all 13716
imp 13717 46
+ 13670 2194
+ 13719 15
+ 13675 2199
+ 13721 24
= 13720 13722
+ 13682 2206
+ 13724 15
+ 13688 2212
+ 13726 15
= 13725 13727
imp 13728 46
imp 13723 13729
imp 13730 46
imp 13731 46
all 13732
imp 13733 46
imp 13734 46
all 13735
imp 13736 46
imp 13737 46
all 13738
imp 13739 46
imp 13740 46
all 13741
imp 13742 46
imp 13743 46
all 13744
imp 13745 46
imp 13746 46
all 13747
imp 13748 46
imp 13749 46
all 13750
imp 13751 46
imp 13752 46
all 13753
imp 13754 46
imp 9083 2297
imp 13756 46
imp 13757 46
imp 13758 2316
imp 13759 46
imp 13760 46
imp 2293 13761
imp 13762 46
imp 13763 46
imp 13755 13764
imp 13765 46
imp 13766 46
imp 13718 13767
imp 13768 46
imp 13769 46
imp 2126 13770
imp 13771 46
imp 13772 46
imp 2104 13773
imp 13774 46
imp 13775 46
imp 13667 13776
imp 13777 46
imp 13778 46
imp 2008 13779
imp 13780 46
imp 13781 46
imp 13633 13782
imp 13783 46
imp 13784 46
imp 13624 13785
imp 13786 46
imp 13787 46
imp 13605 13788
imp 13789 46
imp 13790 46
imp 13586 13791
imp 13792 46
+ 960 13351
v n75
+ 969 13795
= 13794 13796
imp 13797 2359
imp 13798 46
imp 13799 2397
imp 13800 46
imp 13801 46
imp 953 13802
imp 13803 46
imp 13804 46
imp 902 13805
imp 13806 46
imp 13807 46
all 13808
imp 13809 46
imp 13810 46
all 13811
imp 13812 46
imp 13813 46
all 13814
imp 13815 46
imp 13816 46
all 13817
imp 13818 46
imp 13819 46
all 13820
imp 13821 46
imp 13822 46
all 13823
imp 13824 46
imp 13825 46
all 13826
imp 13827 46
imp 13828 46
all 13829
imp 13830 46
imp 13831 46
all 13832
imp 13833 46
imp 13834 46
all 13835
imp 13836 46
imp 13837 46
all 13838
imp 13839 46
imp 13840 46
all 13841
imp 13842 46
imp 13843 46
all 13844
imp 13845 46
imp 13846 46
all 13847
imp 13848 46
imp 13849 46
all 13850
imp 13851 46
imp 13852 46
all 13853
imp 13854 46
imp 13855 46
all 13856
imp 13857 46
imp 13858 46
all 13859
imp 13860 46
imp 13861 46
all 13862
imp 13863 46
imp 13864 46
all 13865
imp 13866 46
imp 13867 46
all 13868
imp 13869 46
imp 13870 46
all 13871
imp 13872 46
imp 13873 46
all 13874
imp 13875 46
imp 13876 46
all 13877
imp 13878 46
imp 13879 46
all 13880
imp 13881 46
imp 13882 46
all 13883
imp 13884 46
imp 13885 46
all 13886
imp 13887 46
imp 13888 46
all 13889
imp 13890 46
imp 13891 46
all 13892
imp 13893 46
imp 13894 46
all 13895
imp 13896 46
imp 13897 46
all 13898
imp 13899 46
imp 13900 46
all 13901
imp 13902 46
imp 13903 46
all 13904
imp 13905 46
imp 13906 46
all 13907
imp 13908 46
imp 13909 46
all 13910
imp 13911 46
imp 13912 46
all 13913
imp 13914 46
imp 13915 3087
imp 13793 13916
imp 13553 13917
imp 13537 13918
imp 13502 13919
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
+ 1168 15
= 13939 13497
imp 13042 46
imp 13940 13941
imp 13942 46
imp 13943 46
* 1168 1
+ 13945 13507
+ 13946 13062
+ 13947 15
* 1168 4
+ 13503 13949
+ 13950 13057
+ 13951 24
= 13948 13952
* 1168 8
+ 13954 13517
+ 13955 13048
+ 13956 13062
+ 13957 15
* 1168 11
+ 13512 13959
+ 13960 13052
+ 13961 13057
+ 13962 15
= 13958 13963
imp 13964 46
imp 13953 13965
imp 13966 46
imp 13967 46
all 13968
imp 13969 46
imp 13970 46
all 13971
imp 13972 46
imp 13973 46
all 13974
imp 13975 46
imp 13976 46
all 13977
imp 13978 46
* 1168 1168
+ 13980 13538
* 1168 1335
+ 13546 13982
+ 13981 13983
+ 13984 13083
+ 13985 15
* 1330 1168
* 1168 1330
+ 13987 13988
* 1168 1328
+ 13990 13548
+ 13989 13991
+ 13992 13091
+ 13993 11
= 13986 13994
+ 7433 95
+ 13996 1827
* 15 981
+ 13998 13564
+ 13999 13118
+ 970 14000
+ 13997 14001
* 71 5042
+ 14003 63
+ 14004 1837
* 24 981
+ 14006 13556
+ 14007 13118
+ 2353 14008
+ 14005 14009
= 14002 14010
+ 1837 13996
+ 14012 1827
+ 13998 13556
+ 13102 14014
+ 14015 13118
+ 991 14016
+ 14013 14017
+ 1827 14004
+ 14019 1837
+ 13111 14014
+ 14021 13118
+ 961 14022
+ 14020 14023
= 14018 14024
imp 14025 46
imp 14011 14026
imp 14027 46
+ 14014 13111
+ 970 14029
+ 1866 14030
+ 14014 13102
+ 2353 14032
+ 1873 14033
= 14031 14034
+ 13118 13999
+ 14036 13111
+ 991 14037
+ 1879 14038
+ 13118 14007
+ 14040 13102
+ 961 14041
+ 1885 14042
= 14039 14043
imp 14044 46
imp 14035 14045
imp 14046 46
+ 14007 13102
+ 970 14048
+ 1896 14049
+ 13999 13111
+ 2353 14051
+ 1902 14052
= 14050 14053
+ 13111 14007
+ 14055 13102
+ 991 14056
+ 1908 14057
+ 13102 13999
+ 14059 13111
+ 961 14060
+ 1914 14061
= 14058 14062
imp 14063 46
imp 14054 14064
imp 14065 46
+ 1925 1330
+ 1928 1168
= 14067 14068
+ 1934 1335
+ 1939 1328
= 14070 14071
imp 14072 46
imp 14069 14073
imp 14074 46
* 5042 2011
+ 14076 2017
+ 14077 2031
+ 13643 12014
+ 14079 13210
+ 14078 14080
* 5042 2016
+ 2038 14082
+ 14083 2043
* 1333 222
+ 14085 11452
+ 14086 13201
+ 14084 14087
= 14081 14088
* 5042 2023
+ 14090 2052
+ 14091 2056
+ 14092 2031
+ 11456 12023
+ 14094 13184
+ 14095 13210
+ 14093 14096
* 5042 2029
+ 2065 14098
+ 14099 2070
+ 14100 2043
+ 12018 11461
+ 14102 13192
+ 14103 13201
+ 14101 14104
= 14097 14105
imp 14106 46
imp 14089 14107
imp 14108 46
* 215 1168
+ 14110 522
+ 14111 2128
+ 14112 2132
+ 14113 15
* 217 1168
+ 14115 506
+ 14116 2136
+ 14117 2140
+ 14118 24
= 14114 14119
* 220 1168
+ 14121 560
+ 2144 14122
+ 14123 2128
+ 14124 2151
+ 14125 15
* 222 1168
+ 14127 542
+ 2154 14128
+ 14129 2136
+ 14130 2161
+ 14131 15
= 14126 14132
imp 14133 46
imp 14120 14134
imp 14135 46
imp 14136 46
all 14137
imp 14138 46
imp 14139 46
all 14140
imp 14141 46
imp 14142 46
all 14143
imp 14144 46
imp 14145 46
all 14146
imp 14147 46
imp 14148 46
all 14149
imp 14150 46
imp 14151 46
all 14152
imp 14153 46
imp 14154 46
all 14155
imp 14156 46
imp 14157 46
all 14158
imp 14159 46
+ 14112 2194
+ 14161 15
+ 14117 2199
+ 14163 24
= 14162 14164
+ 14124 2206
+ 14166 15
+ 14130 2212
+ 14168 15
= 14167 14169
imp 14170 46
imp 14165 14171
imp 14172 46
imp 14173 46
all 14174
imp 14175 46
imp 14176 46
all 14177
imp 14178 46
imp 14179 46
all 14180
imp 14181 46
imp 14182 46
all 14183
imp 14184 46
imp 14185 46
all 14186
imp 14187 46
imp 14188 46
all 14189
imp 14190 46
imp 14191 46
all 14192
imp 14193 46
imp 14194 46
all 14195
imp 14196 46
= 9695 737
imp 14198 2297
imp 14199 46
imp 14200 46
imp 14201 2316
imp 14202 46
imp 14203 46
imp 2293 14204
imp 14205 46
imp 14206 46
imp 14197 14207
imp 14208 46
imp 14209 46
imp 14160 14210
imp 14211 46
imp 14212 46
imp 2126 14213
imp 14214 46
imp 14215 46
imp 2104 14216
imp 14217 46
imp 14218 46
imp 14109 14219
imp 14220 46
imp 14221 46
imp 2008 14222
imp 14223 46
imp 14224 46
imp 14075 14225
imp 14226 46
imp 14227 46
imp 14066 14228
imp 14229 46
imp 14230 46
imp 14047 14231
imp 14232 46
imp 14233 46
imp 14028 14234
imp 14235 46
v n76
+ 969 14237
= 2352 14238
imp 14239 2359
imp 14240 46
imp 14241 2397
imp 14242 46
imp 14243 46
imp 953 14244
imp 14245 46
imp 14246 46
imp 902 14247
imp 14248 46
imp 14249 46
all 14250
imp 14251 46
imp 14252 46
all 14253
imp 14254 46
imp 14255 46
all 14256
imp 14257 46
imp 14258 46
all 14259
imp 14260 46
imp 14261 46
all 14262
imp 14263 46
imp 14264 46
all 14265
imp 14266 46
imp 14267 46
all 14268
imp 14269 46
imp 14270 46
all 14271
imp 14272 46
imp 14273 46
all 14274
imp 14275 46
imp 14276 46
all 14277
imp 14278 46
imp 14279 46
all 14280
imp 14281 46
imp 14282 46
all 14283
imp 14284 46
imp 14285 46
all 14286
imp 14287 46
imp 14288 46
all 14289
imp 14290 46
imp 14291 46
all 14292
imp 14293 46
imp 14294 46
all 14295
imp 14296 46
imp 14297 46
all 14298
imp 14299 46
imp 14300 46
all 14301
imp 14302 46
imp 14303 46
all 14304
imp 14305 46
imp 14306 46
all 14307
imp 14308 46
imp 14309 46
all 14310
imp 14311 46
imp 14312 46
all 14313
imp 14314 46
imp 14315 46
all 14316
imp 14317 46
imp 14318 46
all 14319
imp 14320 46
imp 14321 46
all 14322
imp 14323 46
imp 14324 46
all 14325
imp 14326 46
imp 14327 46
all 14328
imp 14329 46
imp 14330 46
all 14331
imp 14332 46
imp 14333 46
all 14334
imp 14335 46
imp 14336 46
all 14337
imp 14338 46
imp 14339 46
all 14340
imp 14341 46
imp 14342 46
all 14343
imp 14344 46
imp 14345 46
all 14346
imp 14347 46
imp 14348 46
all 14349
imp 14350 46
imp 14351 46
all 14352
imp 14353 46
imp 14354 46
all 14355
imp 14356 46
imp 14357 3087
imp 14236 14358
imp 13995 14359
imp 13979 14360
imp 13944 14361
all 14362
all 14363
all 14364
all 14365
all 14366
all 14367
all 14368
all 14369
all 14370
all 14371
all 14372
all 14373
all 14374
all 14375
all 14376
all 14377
all 14378
all 14379
all 14380
+ 1178 15
= 14382 13939
imp 13498 46
imp 14383 14384
imp 14385 46
imp 14386 46
* 1178 1
+ 14388 13949
+ 14389 13518
+ 14390 15
* 1178 4
+ 13945 14392
+ 14393 13513
+ 14394 24
= 14391 14395
* 1178 8
+ 14397 13959
+ 14398 13504
+ 14399 13518
+ 14400 15
* 1178 11
+ 13954 14402
+ 14403 13508
+ 14404 13513
+ 14405 15
= 14401 14406
imp 14407 46
imp 14396 14408
imp 14409 46
imp 14410 46
all 14411
imp 14412 46
imp 14413 46
all 14414
imp 14415 46
imp 14416 46
all 14417
imp 14418 46
imp 14419 46
all 14420
imp 14421 46
* 1178 1178
+ 14423 13980
* 1178 1328
+ 13988 14425
+ 14424 14426
+ 14427 13539
+ 14428 15
* 1168 1178
* 1178 1168
+ 14430 14431
* 1178 1330
+ 14433 13990
+ 14432 14434
+ 14435 13547
+ 14436 11
= 14429 14437
* 15 991
+ 14439 14006
+ 14440 13572
+ 2353 14441
+ 1828 14442
* 24 991
+ 14444 13998
+ 14445 13572
+ 3628 14446
+ 1838 14447
= 14443 14448
+ 14439 13998
+ 13557 14450
+ 14451 13572
+ 961 14452
+ 1846 14453
+ 13565 14450
+ 14455 13572
+ 970 14456
+ 1854 14457
= 14454 14458
imp 14459 46
imp 14449 14460
imp 14461 46
+ 14450 13565
+ 2353 14463
+ 1866 14464
+ 14450 13557
+ 3628 14466
+ 1873 14467
= 14465 14468
+ 13572 14440
+ 14470 13565
+ 961 14471
+ 1879 14472
+ 13572 14445
+ 14474 13557
+ 970 14475
+ 1885 14476
= 14473 14477
imp 14478 46
imp 14469 14479
imp 14480 46
+ 14445 13557
+ 2353 14482
+ 1896 14483
+ 14440 13565
+ 3628 14485
+ 1902 14486
= 14484 14487
+ 13565 14445
+ 14489 13557
+ 961 14490
+ 1908 14491
+ 13557 14440
+ 14493 13565
+ 970 14494
+ 1914 14495
= 14492 14496
imp 14497 46
imp 14488 14498
imp 14499 46
+ 1925 1168
+ 1928 1178
= 14501 14502
+ 1934 1328
+ 1939 1330
= 14504 14505
imp 14506 46
imp 14503 14507
imp 14508 46
+ 14085 12590
+ 14510 13660
+ 2032 14511
* 1335 222
+ 14513 12014
+ 14514 13652
+ 2044 14515
= 14512 14516
+ 12018 12599
+ 14518 13637
+ 14519 13660
+ 2058 14520
+ 12594 12023
+ 14522 13644
+ 14523 13652
+ 2072 14524
= 14521 14525
imp 14526 46
imp 14517 14527
imp 14528 46
imp 14529 2334
imp 14530 46
imp 14531 46
imp 2008 14532
imp 14533 46
imp 14534 46
imp 14509 14535
imp 14536 46
imp 14537 46
imp 14500 14538
imp 14539 46
imp 14540 46
imp 14481 14541
imp 14542 46
imp 14543 46
imp 14462 14544
imp 14545 46
imp 14546 3088
imp 14438 14547
imp 14422 14548
imp 14387 14549
all 14550
all 14551
all 14552
all 14553
all 14554
all 14555
all 14556
all 14557
all 14558
all 14559
all 14560
all 14561
all 14562
all 14563
all 14564
all 14565
all 14566
all 14567
all 14568
all 14569
+ 1148 15
= 14571 14382
imp 13940 46
imp 14572 14573
imp 14574 46
imp 14575 46
* 1148 1
+ 14577 14392
+ 20 13959
+ 14578 14579
+ 14580 15
* 1148 4
+ 14388 14582
+ 13954 12
+ 14583 14584
+ 14585 24
= 14581 14586
* 1148 8
+ 14588 14402
+ 13945 40
+ 14589 14590
+ 14591 14579
+ 14592 15
* 1148 11
+ 14397 14594
+ 30 13949
+ 14595 14596
+ 14597 14584
+ 14598 15
= 14593 14599
imp 14600 46
imp 14587 14601
imp 14602 46
imp 14603 46
all 14604
imp 14605 46
imp 14606 46
all 14607
imp 14608 46
imp 14609 46
all 14610
imp 14611 46
imp 14612 46
all 14613
imp 14614 46
* 1148 1148
+ 14616 14423
* 1148 1330
+ 14431 14618
+ 14617 14619
+ 14620 13981
+ 14621 15
* 1178 1148
* 1148 1178
+ 14623 14624
* 1148 1168
+ 14626 14433
+ 14625 14627
+ 14628 13989
+ 14629 11
= 14622 14630
* 15 961
+ 14632 14444
+ 14633 14014
+ 3628 14634
+ 1828 14635
* 24 961
+ 14637 14439
+ 14638 14014
+ 4310 14639
+ 1838 14640
= 14636 14641
+ 14632 14439
+ 13999 14643
+ 14644 14014
+ 970 14645
+ 1846 14646
+ 14007 14643
+ 14648 14014
+ 2353 14649
+ 1854 14650
= 14647 14651
imp 14652 46
imp 14642 14653
imp 14654 46
+ 14643 14007
+ 3628 14656
+ 1866 14657
+ 14643 13999
+ 4310 14659
+ 1873 14660
= 14658 14661
+ 14014 14633
+ 14663 14007
+ 970 14664
+ 1879 14665
+ 14014 14638
+ 14667 13999
+ 2353 14668
+ 1885 14669
= 14666 14670
imp 14671 46
imp 14662 14672
imp 14673 46
+ 14638 13999
+ 3628 14675
+ 1896 14676
+ 14633 14007
+ 4310 14678
+ 1902 14679
= 14677 14680
+ 14007 14638
+ 14682 13999
+ 970 14683
+ 1908 14684
+ 13999 14633
+ 14686 14007
+ 2353 14687
+ 1914 14688
= 14685 14689
imp 14690 46
imp 14681 14691
imp 14692 46
+ 1925 1178
+ 1928 1148
= 14694 14695
+ 1934 1330
+ 1939 1168
= 14697 14698
imp 14699 46
imp 14696 14700
imp 14701 46
+ 14513 13047
+ 12018 384
+ 14703 14704
+ 2032 14705
* 1328 222
+ 14707 12590
+ 418 12023
+ 14708 14709
+ 2044 14710
= 14706 14711
+ 12594 13056
+ 2060 12014
+ 14713 14714
+ 14715 14704
+ 2058 14716
+ 13051 12599
+ 14085 434
+ 14718 14719
+ 14720 14709
+ 2072 14721
= 14717 14722
imp 14723 46
imp 14712 14724
imp 14725 46
imp 14726 2334
imp 14727 46
imp 14728 46
imp 2008 14729
imp 14730 46
imp 14731 46
imp 14702 14732
imp 14733 46
imp 14734 46
imp 14693 14735
imp 14736 46
imp 14737 46
imp 14674 14738
imp 14739 46
imp 14740 46
imp 14655 14741
imp 14742 46
imp 14743 3088
imp 14631 14744
imp 14615 14745
imp 14576 14746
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
all 14759
all 14760
all 14761
all 14762
all 14763
all 14764
all 14765
all 14766
all 14767
+ 1157 15
= 14769 14571
imp 14383 46
imp 14770 14771
imp 14772 46
imp 14773 46
* 1157 1
+ 14775 14582
+ 14776 1776
+ 14777 15
* 1157 4
+ 14577 14779
+ 14780 1780
+ 14781 24
= 14778 14782
* 1157 8
+ 14784 14594
+ 14785 1785
+ 14786 1776
+ 14787 15
* 1157 11
+ 14588 14789
+ 14790 1790
+ 14791 1780
+ 14792 15
= 14788 14793
imp 14794 46
imp 14783 14795
imp 14796 46
imp 14797 46
all 14798
imp 14799 46
imp 14800 46
all 14801
imp 14802 46
imp 14803 46
all 14804
imp 14805 46
imp 14806 46
all 14807
imp 14808 46
* 1157 1157
+ 14810 14616
* 1157 1168
+ 14624 14812
+ 14811 14813
+ 14814 14424
+ 14815 15
* 1148 1157
* 1157 1148
+ 14817 14818
* 1157 1178
+ 14820 14626
+ 14819 14821
+ 14822 14432
+ 14823 11
= 14816 14824
* 15 970
+ 14826 14637
+ 14827 14450
+ 4310 14828
+ 1828 14829
* 24 970
+ 14831 14632
+ 14832 14450
+ 4816 14833
+ 1838 14834
= 14830 14835
+ 14826 14632
+ 14440 14837
+ 14838 14450
+ 2353 14839
+ 1846 14840
+ 14445 14837
+ 14842 14450
+ 3628 14843
+ 1854 14844
= 14841 14845
imp 14846 46
imp 14836 14847
imp 14848 46
+ 14837 14445
+ 4310 14850
+ 1866 14851
+ 14837 14440
+ 4816 14853
+ 1873 14854
= 14852 14855
+ 14450 14827
+ 14857 14445
+ 2353 14858
+ 1879 14859
+ 14450 14832
+ 14861 14440
+ 3628 14862
+ 1885 14863
= 14860 14864
imp 14865 46
imp 14856 14866
imp 14867 46
+ 14832 14440
+ 4310 14869
+ 1896 14870
+ 14827 14445
+ 4816 14872
+ 1902 14873
= 14871 14874
+ 14445 14832
+ 14876 14440
+ 2353 14877
+ 1908 14878
+ 14440 14827
+ 14880 14445
+ 3628 14881
+ 1914 14882
= 14879 14883
imp 14884 46
imp 14875 14885
imp 14886 46
+ 1925 1148
+ 1928 1157
= 14888 14889
+ 1934 1168
+ 1939 1178
= 14891 14892
imp 14893 46
imp 14890 14894
imp 14895 46
+ 14707 13503
+ 14897 2035
+ 2032 14898
* 1330 222
+ 14900 13047
+ 14901 2047
+ 2044 14902
= 14899 14903
+ 13051 13512
+ 14905 2061
+ 14906 2035
+ 2058 14907
+ 13507 13056
+ 14909 2075
+ 14910 2047
+ 2072 14911
= 14908 14912
imp 14913 46
imp 14904 14914
imp 14915 46
imp 14916 2334
imp 14917 46
imp 14918 46
imp 2008 14919
imp 14920 46
imp 14921 46
imp 14896 14922
imp 14923 46
imp 14924 46
imp 14887 14925
imp 14926 46
imp 14927 46
imp 14868 14928
imp 14929 46
imp 14930 46
imp 14849 14931
imp 14932 46
imp 14933 3088
imp 14825 14934
imp 14809 14935
imp 14774 14936
all 14937
all 14938
all 14939
all 14940
all 14941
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
+ 981 15
= 14960 14769
imp 14572 46
imp 14961 14962
imp 14963 46
imp 14964 46
* 981 1
+ 14966 18
+ 14967 1776
+ 14968 15
* 981 4
+ 2 14970
+ 14971 1780
+ 14972 24
= 14969 14973
* 981 8
+ 14975 37
+ 14976 1785
+ 14977 1776
+ 14978 15
* 981 11
+ 27 14980
+ 14981 1790
+ 14982 1780
+ 14983 15
= 14979 14984
imp 14985 46
imp 14974 14986
imp 14987 46
imp 14988 46
all 14989
imp 14990 46
imp 14991 46
all 14992
imp 14993 46
imp 14994 46
all 14995
imp 14996 46
imp 14997 46
all 14998
imp 14999 46
* 981 981
+ 15001 14810
* 981 1178
+ 14818 15003
+ 15002 15004
+ 15005 14617
+ 15006 15
* 1157 981
* 981 1157
+ 15008 15009
* 981 1148
+ 15011 14820
+ 15010 15012
+ 15013 14625
+ 15014 11
= 15007 15015
* 15 2353
+ 15017 14831
+ 15018 14643
+ 4816 15019
+ 1828 15020
* 24 2353
+ 15022 14826
+ 15023 14643
+ 5400 15024
+ 1838 15025
= 15021 15026
+ 15017 14826
+ 14633 15028
+ 15029 14643
+ 3628 15030
+ 1846 15031
+ 14638 15028
+ 15033 14643
+ 4310 15034
+ 1854 15035
= 15032 15036
imp 15037 46
imp 15027 15038
imp 15039 46
+ 15028 14638
+ 4816 15041
+ 1866 15042
+ 15028 14633
+ 5400 15044
+ 1873 15045
= 15043 15046
+ 14643 15018
+ 15048 14638
+ 3628 15049
+ 1879 15050
+ 14643 15023
+ 15052 14633
+ 4310 15053
+ 1885 15054
= 15051 15055
imp 15056 46
imp 15047 15057
imp 15058 46
+ 15023 14633
+ 4816 15060
+ 1896 15061
+ 15018 14638
+ 5400 15063
+ 1902 15064
= 15062 15065
+ 14638 15023
+ 15067 14633
+ 3628 15068
+ 1908 15069
+ 14633 15018
+ 15071 14638
+ 4310 15072
+ 1914 15073
= 15070 15074
imp 15075 46
imp 15066 15076
imp 15077 46
+ 1925 1157
+ 1928 981
= 15079 15080
+ 1934 1178
+ 1939 1148
= 15082 15083
imp 15084 46
imp 15081 15085
imp 15086 46
+ 2033 13945
+ 15088 2035
+ 2032 15089
* 1168 222
+ 15091 397
+ 15092 2047
+ 2044 15093
= 15090 15094
+ 381 13954
+ 15096 2061
+ 15097 2035
+ 2058 15098
+ 13949 431
+ 15100 2075
+ 15101 2047
+ 2072 15102
= 15099 15103
imp 15104 46
imp 15095 15105
imp 15106 46
imp 15107 2334
imp 15108 46
imp 15109 46
imp 2008 15110
imp 15111 46
imp 15112 46
imp 15087 15113
imp 15114 46
imp 15115 46
imp 15078 15116
imp 15117 46
imp 15118 46
imp 15059 15119
imp 15120 46
imp 15121 46
imp 15040 15122
imp 15123 46
imp 15124 3088
imp 15016 15125
imp 15000 15126
imp 14965 15127
all 15128
all 15129
all 15130
all 15131
all 15132
all 15133
all 15134
all 15135
all 15136
all 15137
all 15138
all 15139
all 15140
all 15141
all 15142
all 15143
all 15144
all 15145
all 15146
all 15147
all 15148
all 15149
all 15150
+ 991 15
= 15152 14960
imp 14770 46
imp 15153 15154
imp 15155 46
imp 15156 46
* 991 991
+ 15158 15001
* 991 1148
+ 15009 15160
+ 15159 15161
+ 15162 14811
+ 15163 15
* 981 991
* 991 981
+ 15165 15166
* 991 1157
+ 15168 15011
+ 15167 15169
+ 15170 14819
+ 15171 11
= 15164 15172
* 15 3628
+ 15174 15022
+ 15175 14837
+ 5400 15176
+ 1828 15177
* 24 3628
+ 15179 15017
+ 15180 14837
+ 6007 15181
+ 1838 15182
= 15178 15183
+ 15174 15017
+ 14827 15185
+ 15186 14837
+ 4310 15187
+ 1846 15188
+ 14832 15185
+ 15190 14837
+ 4816 15191
+ 1854 15192
= 15189 15193
imp 15194 46
imp 15184 15195
imp 15196 46
+ 15185 14832
+ 5400 15198
+ 1866 15199
+ 15185 14827
+ 6007 15201
+ 1873 15202
= 15200 15203
+ 14837 15175
+ 15205 14832
+ 4310 15206
+ 1879 15207
+ 14837 15180
+ 15209 14827
+ 4816 15210
+ 1885 15211
= 15208 15212
imp 15213 46
imp 15204 15214
imp 15215 46
+ 15180 14827
+ 5400 15217
+ 1896 15218
+ 15175 14832
+ 6007 15220
+ 1902 15221
= 15219 15222
+ 14832 15180
+ 15224 14827
+ 4310 15225
+ 1908 15226
+ 14827 15175
+ 15228 14832
+ 4816 15229
+ 1914 15230
= 15227 15231
imp 15232 46
imp 15223 15233
imp 15234 46
+ 1925 981
+ 1928 991
= 15236 15237
+ 1934 1148
+ 1939 1157
= 15239 15240
imp 15241 46
imp 15238 15242
imp 15243 46
imp 15244 2340
imp 15245 46
imp 15246 46
imp 15235 15247
imp 15248 46
imp 15249 46
imp 15216 15250
imp 15251 46
imp 15252 46
imp 15197 15253
imp 15254 46
imp 15255 3088
imp 15173 15256
imp 1809 15257
imp 15157 15258
all 15259
all 15260
all 15261
all 15262
all 15263
all 15264
all 15265
all 15266
all 15267
all 15268
all 15269
all 15270
all 15271
all 15272
all 15273
all 15274
all 15275
all 15276
all 15277
all 15278
all 15279
all 15280
all 15281
all 15282
+ 961 15
= 15284 15152
= 14960 1769
imp 15286 46
imp 15285 15287
imp 15288 46
imp 15289 46
* 961 961
+ 15291 15158
* 961 10
+ 15166 15293
+ 15292 15294
+ 15001 1008
+ 15295 15296
+ 15297 15
* 991 961
* 961 991
+ 15299 15300
* 961 981
* 991 10
+ 15302 15303
+ 15301 15304
* 10 981
* 981 10
+ 15306 15307
+ 15305 15308
+ 15309 11
= 15298 15310
* 15 4310
+ 15312 15179
+ 15313 15028
+ 6007 15314
+ 1828 15315
* 24 4310
+ 15317 15174
+ 15318 15028
+ 6617 15319
+ 1838 15320
= 15316 15321
+ 15312 15174
+ 15018 15323
+ 15324 15028
+ 4816 15325
+ 1846 15326
+ 15023 15323
+ 15328 15028
+ 5400 15329
+ 1854 15330
= 15327 15331
imp 15332 46
imp 15322 15333
imp 15334 46
+ 15323 15023
+ 6007 15336
+ 1866 15337
+ 15323 15018
+ 6617 15339
+ 1873 15340
= 15338 15341
+ 15028 15313
+ 15343 15023
+ 4816 15344
+ 1879 15345
+ 15028 15318
+ 15347 15018
+ 5400 15348
+ 1885 15349
= 15346 15350
imp 15351 46
imp 15342 15352
imp 15353 46
+ 15318 15018
+ 6007 15355
+ 1896 15356
+ 15313 15023
+ 6617 15358
+ 1902 15359
= 15357 15360
+ 15023 15318
+ 15362 15018
+ 4816 15363
+ 1908 15364
+ 15018 15313
+ 15366 15023
+ 5400 15367
+ 1914 15368
= 15365 15369
imp 15370 46
imp 15361 15371
imp 15372 46
+ 1925 991
+ 1928 961
= 15374 15375
+ 1939 981
= 1935 15377
imp 15378 46
imp 15376 15379
imp 15380 46
imp 15381 2340
imp 15382 46
imp 15383 46
imp 15373 15384
imp 15385 46
imp 15386 46
imp 15354 15387
imp 15388 46
imp 15389 46
imp 15335 15390
imp 15391 46
imp 15392 3088
imp 15311 15393
imp 1809 15394
imp 15290 15395
all 15396
all 15397
all 15398
all 15399
all 15400
all 15401
all 15402
all 15403
all 15404
all 15405
all 15406
all 15407
all 15408
all 15409
all 15410
all 15411
all 15412
all 15413
all 15414
all 15415
all 15416
all 15417
all 15418
all 15419
all 15420
+ 970 15
= 15422 15284
imp 15423 1771
imp 15424 46
imp 15425 46
* 970 970
+ 15427 15291
* 961 3
* 970 10
+ 15429 15430
+ 15428 15431
+ 15432 1814
+ 15433 15
* 961 970
* 970 961
+ 15435 15436
* 970 3
+ 15438 15293
+ 15437 15439
+ 15440 1821
+ 15441 11
= 15434 15442
* 15 4816
+ 15444 15317
+ 15445 15185
+ 6617 15446
+ 1828 15447
* 24 4816
+ 15449 15312
+ 15450 15185
+ 7203 15451
+ 1838 15452
= 15448 15453
+ 15444 15312
+ 15175 15455
+ 15456 15185
+ 5400 15457
+ 1846 15458
+ 15180 15455
+ 15460 15185
+ 6007 15461
+ 1854 15462
= 15459 15463
imp 15464 46
imp 15454 15465
imp 15466 46
+ 15455 15180
+ 6617 15468
+ 1866 15469
+ 15455 15175
+ 7203 15471
+ 1873 15472
= 15470 15473
+ 15185 15445
+ 15475 15180
+ 5400 15476
+ 1879 15477
+ 15185 15450
+ 15479 15175
+ 6007 15480
+ 1885 15481
= 15478 15482
imp 15483 46
imp 15474 15484
imp 15485 46
+ 15450 15175
+ 6617 15487
+ 1896 15488
+ 15445 15180
+ 7203 15490
+ 1902 15491
= 15489 15492
+ 15180 15450
+ 15494 15175
+ 5400 15495
+ 1908 15496
+ 15175 15445
+ 15498 15180
+ 6007 15499
+ 1914 15500
= 15497 15501
imp 15502 46
imp 15493 15503
imp 15504 46
+ 1925 961
+ 1928 970
= 15506 15507
imp 15508 1942
imp 15509 46
imp 15510 2340
imp 15511 46
imp 15512 46
imp 15505 15513
imp 15514 46
imp 15515 46
imp 15486 15516
imp 15517 46
imp 15518 46
imp 15467 15519
imp 15520 46
imp 15521 3088
imp 15443 15522
imp 1809 15523
imp 15426 15524
all 15525
all 15526
all 15527
all 15528
all 15529
all 15530
all 15531
all 15532
all 15533
all 15534
all 15535
all 15536
all 15537
all 15538
all 15539
all 15540
all 15541
all 15542
all 15543
all 15544
all 15545
all 15546
all 15547
all 15548
all 15549
all 15550
+ 2353 15
= 15552 1766
imp 15553 1771
imp 15554 46
imp 15555 46
* 2353 2353
+ 15557 997
* 2353 10
+ 1006 15559
+ 15558 15560
+ 15561 1814
+ 15562 15
* 0 2353
* 2353 0
+ 15564 15565
* 2353 3
+ 15567 1014
+ 15566 15568
+ 15569 1821
+ 15570 11
= 15563 15571
* 15 5400
+ 15573 15449
+ 15574 15323
+ 7203 15575
+ 1828 15576
* 24 5400
+ 15578 15444
+ 15579 15323
+ 7737 15580
+ 1838 15581
= 15577 15582
+ 15573 15444
+ 15313 15584
+ 15585 15323
+ 6007 15586
+ 1846 15587
+ 15318 15584
+ 15589 15323
+ 6617 15590
+ 1854 15591
= 15588 15592
imp 15593 46
imp 15583 15594
imp 15595 46
+ 15584 15318
+ 7203 15597
+ 1866 15598
+ 15584 15313
+ 7737 15600
+ 1873 15601
= 15599 15602
+ 15323 15574
+ 15604 15318
+ 6007 15605
+ 1879 15606
+ 15323 15579
+ 15608 15313
+ 6617 15609
+ 1885 15610
= 15607 15611
imp 15612 46
imp 15603 15613
imp 15614 46
+ 15579 15313
+ 7203 15616
+ 1896 15617
+ 15574 15318
+ 7737 15619
+ 1902 15620
= 15618 15621
+ 15318 15579
+ 15623 15313
+ 6007 15624
+ 1908 15625
+ 15313 15574
+ 15627 15318
+ 6617 15628
+ 1914 15629
= 15626 15630
imp 15631 46
imp 15622 15632
imp 15633 46
+ 1928 2353
= 1926 15635
imp 15636 1942
imp 15637 46
imp 15638 2340
imp 15639 46
imp 15640 46
imp 15634 15641
imp 15642 46
imp 15643 46
imp 15615 15644
imp 15645 46
imp 15646 46
imp 15596 15647
imp 15648 46
imp 15649 3088
imp 15572 15650
imp 1809 15651
imp 15556 15652
all 15653
all 15654
all 15655
all 15656
all 15657
all 15658
all 15659
all 15660
all 15661
all 15662
all 15663
all 15664
all 15665
all 15666
all 15667
all 15668
all 15669
all 15670
all 15671
all 15672
all 15673
all 15674
all 15675
all 15676
all 15677
all 15678
all 15679
* 15 6007
+ 15681 15578
+ 15682 15455
+ 7737 15683
+ 1828 15684
* 24 6007
+ 15686 15573
+ 15687 15455
+ 8281 15688
+ 1838 15689
= 15685 15690
+ 15681 15573
+ 15445 15692
+ 15693 15455
+ 6617 15694
+ 1846 15695
+ 15450 15692
+ 15697 15455
+ 7203 15698
+ 1854 15699
= 15696 15700
imp 15701 46
imp 15691 15702
imp 15703 46
+ 15692 15450
+ 7737 15705
+ 1866 15706
+ 15692 15445
+ 8281 15708
+ 1873 15709
= 15707 15710
+ 15455 15682
+ 15712 15450
+ 6617 15713
+ 1879 15714
+ 15455 15687
+ 15716 15445
+ 7203 15717
+ 1885 15718
= 15715 15719
imp 15720 46
imp 15711 15721
imp 15722 46
+ 15687 15445
+ 7737 15724
+ 1896 15725
+ 15682 15450
+ 8281 15727
+ 1902 15728
= 15726 15729
+ 15450 15687
+ 15731 15445
+ 6617 15732
+ 1908 15733
+ 15445 15682
+ 15735 15450
+ 7203 15736
+ 1914 15737
= 15734 15738
imp 15739 46
imp 15730 15740
imp 15741 46
imp 15742 2343
imp 15743 46
imp 15744 46
imp 15723 15745
imp 15746 46
imp 15747 46
imp 15704 15748
imp 15749 46
imp 15750 3088
imp 1824 15751
imp 1809 15752
imp 1774 15753
all 15754
all 15755
all 15756
all 15757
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
* 15 6617
+ 15783 15686
+ 15573 88
+ 15784 15785
+ 8281 15786
+ 1828 15787
* 24 6617
+ 15789 15681
+ 15790 15785
+ 8908 15791
+ 1838 15792
= 15788 15793
+ 15573 123
+ 15783 15681
+ 15795 15796
+ 15797 15785
+ 7203 15798
+ 1846 15799
+ 15578 88
+ 15801 15796
+ 15802 15785
+ 7737 15803
+ 1854 15804
= 15800 15805
imp 15806 46
imp 15794 15807
imp 15808 46
+ 15796 15801
+ 8281 15810
+ 1866 15811
+ 15796 15795
+ 8908 15813
+ 1873 15814
= 15812 15815
+ 15785 15784
+ 15817 15801
+ 7203 15818
+ 1879 15819
+ 15785 15790
+ 15821 15795
+ 7737 15822
+ 1885 15823
= 15820 15824
imp 15825 46
imp 15816 15826
imp 15827 46
+ 15790 15795
+ 8281 15829
+ 1896 15830
+ 15784 15801
+ 8908 15832
+ 1902 15833
= 15831 15834
+ 15801 15790
+ 15836 15795
+ 7203 15837
+ 1908 15838
+ 15795 15784
+ 15840 15801
+ 7737 15841
+ 1914 15842
= 15839 15843
imp 15844 46
imp 15835 15845
imp 15846 46
imp 15847 2343
imp 15848 46
imp 15849 46
imp 15828 15850
imp 15851 46
imp 15852 46
imp 15809 15853
imp 15854 46
imp 15855 3088
imp 1824 15856
imp 1809 15857
imp 1774 15858
all 15859
all 15860
all 15861
all 15862
all 15863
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
all 15874
all 15875
all 15876
all 15877
all 15878
all 15879
all 15880
all 15881
all 15882
all 15883
all 15884
all 15885
all 15886
all 15887
* 15 7203
+ 15889 15789
+ 15890 1831
+ 8908 15891
+ 1828 15892
* 24 7203
+ 15894 15783
+ 15895 1831
+ 9523 15896
+ 1838 15897
= 15893 15898
+ 15889 15783
+ 1847 15900
+ 15901 1831
+ 7737 15902
+ 1846 15903
+ 1855 15900
+ 15905 1831
+ 8281 15906
+ 1854 15907
= 15904 15908
imp 15909 46
imp 15899 15910
imp 15911 46
+ 15900 1855
+ 8908 15913
+ 1866 15914
+ 15900 1847
+ 9523 15916
+ 1873 15917
= 15915 15918
+ 1831 15890
+ 15920 1855
+ 7737 15921
+ 1879 15922
+ 1831 15895
+ 15924 1847
+ 8281 15925
+ 1885 15926
= 15923 15927
imp 15928 46
imp 15919 15929
imp 15930 46
+ 15895 1847
+ 8908 15932
+ 1896 15933
+ 15890 1855
+ 9523 15935
+ 1902 15936
= 15934 15937
+ 1855 15895
+ 15939 1847
+ 7737 15940
+ 1908 15941
+ 1847 15890
+ 15943 1855
+ 8281 15944
+ 1914 15945
= 15942 15946
imp 15947 46
imp 15938 15948
imp 15949 46
imp 15950 2343
imp 15951 46
imp 15952 46
imp 15931 15953
imp 15954 46
imp 15955 46
imp 15912 15956
imp 15957 46
imp 15958 3088
imp 1824 15959
imp 1809 15960
imp 1774 15961
all 15962
all 15963
all 15964
all 15965
all 15966
all 15967
all 15968
all 15969
all 15970
all 15971
all 15972
all 15973
all 15974
all 15975
all 15976
all 15977
all 15978
all 15979
all 15980
all 15981
all 15982
all 15983
all 15984
all 15985
all 15986
all 15987
all 15988
all 15989
all 15990
all 15991
* 15 7737
+ 15993 103
+ 15994 1831
+ 9523 15995
+ 1828 15996
* 24 7737
+ 15998 83
+ 15999 1831
+ 10123 16000
+ 1838 16001
= 15997 16002
+ 15993 83
+ 1847 16004
+ 16005 1831
+ 8281 16006
+ 1846 16007
+ 1855 16004
+ 16009 1831
+ 8908 16010
+ 1854 16011
= 16008 16012
imp 16013 46
imp 16003 16014
imp 16015 46
+ 16004 1855
+ 9523 16017
+ 1866 16018
+ 16004 1847
+ 10123 16020
+ 1873 16021
= 16019 16022
+ 1831 15994
+ 16024 1855
+ 8281 16025
+ 1879 16026
+ 1831 15999
+ 16028 1847
+ 8908 16029
+ 1885 16030
= 16027 16031
imp 16032 46
imp 16023 16033
imp 16034 46
+ 15999 1847
+ 9523 16036
+ 1896 16037
+ 15994 1855
+ 10123 16039
+ 1902 16040
= 16038 16041
+ 1855 15999
+ 16043 1847
+ 8281 16044
+ 1908 16045
+ 1847 15994
+ 16047 1855
+ 8908 16048
+ 1914 16049
= 16046 16050
imp 16051 46
imp 16042 16052
imp 16053 46
imp 16054 2343
imp 16055 46
imp 16056 46
imp 16035 16057
imp 16058 46
imp 16059 46
imp 16016 16060
imp 16061 46
imp 16062 3088
imp 1824 16063
imp 1809 16064
imp 1774 16065
all 16066
all 16067
all 16068
all 16069
all 16070
all 16071
all 16072
all 16073
all 16074
all 16075
all 16076
all 16077
all 16078
all 16079
all 16080
all 16081
all 16082
all 16083
all 16084
all 16085
all 16086
all 16087
all 16088
all 16089
all 16090
all 16091
all 16092
all 16093
all 16094
all 16095
all 16096
+ 10123 1832
+ 1828 16098
+ 10699 1841
+ 1838 16100
= 16099 16101
+ 8908 1850
+ 1846 16103
+ 9523 1857
+ 1854 16105
= 16104 16106
imp 16107 46
imp 16102 16108
imp 16109 46
+ 10123 1867
+ 1866 16111
+ 10699 1874
+ 1873 16113
= 16112 16114
+ 8908 1881
+ 1879 16116
+ 9523 1887
+ 1885 16118
= 16117 16119
imp 16120 46
imp 16115 16121
imp 16122 46
+ 10123 1897
+ 1896 16124
+ 10699 1903
+ 1902 16126
= 16125 16127
+ 8908 1910
+ 1908 16129
+ 9523 1916
+ 1914 16131
= 16130 16132
imp 16133 46
imp 16128 16134
imp 16135 46
imp 16136 2343
imp 16137 46
imp 16138 46
imp 16123 16139
imp 16140 46
imp 16141 46
imp 16110 16142
imp 16143 46
imp 16144 3088
imp 1824 16145
imp 1809 16146
imp 1774 16147
all 16148
all 16149
all 16150
all 16151
all 16152
all 16153
all 16154
all 16155
all 16156
all 16157
all 16158
all 16159
all 16160
all 16161
all 16162
all 16163
all 16164
all 16165
all 16166
all 16167
all 16168
all 16169
all 16170
all 16171
all 16172
all 16173
all 16174
all 16175
all 16176
all 16177
all 16178
all 16179
+ 10699 1832
+ 1828 16181
+ 11286 1841
+ 1838 16183
= 16182 16184
+ 10123 1857
+ 1854 16186
= 1852 16187
imp 16188 46
imp 16185 16189
imp 16190 46
+ 10699 1867
+ 1866 16192
+ 11286 1874
+ 1873 16194
= 16193 16195
+ 10123 1887
+ 1885 16197
= 1883 16198
imp 16199 46
imp 16196 16200
imp 16201 46
+ 10699 1897
+ 1896 16203
+ 11286 1903
+ 1902 16205
= 16204 16206
+ 10123 1916
+ 1914 16208
= 1912 16209
imp 16210 46
imp 16207 16211
imp 16212 46
imp 16213 2343
imp 16214 46
imp 16215 46
imp 16202 16216
imp 16217 46
imp 16218 46
imp 16191 16219
imp 16220 46
imp 16221 3088
imp 1824 16222
imp 1809 16223
imp 1774 16224
all 16225
all 16226
all 16227
all 16228
all 16229
all 16230
all 16231
all 16232
all 16233
all 16234
all 16235
all 16236
all 16237
all 16238
all 16239
all 16240
all 16241
all 16242
all 16243
all 16244
all 16245
all 16246
all 16247
all 16248
all 16249
all 16250
all 16251
all 16252
all 16253
all 16254
all 16255
all 16256
all 16257
+ 11286 1832
+ 1828 16259
+ 11850 1841
+ 1838 16261
= 16260 16262
imp 16263 1861
imp 16264 46
+ 11286 1867
+ 1866 16266
+ 11850 1874
+ 1873 16268
= 16267 16269
imp 16270 1891
imp 16271 46
+ 11286 1897
+ 1896 16273
+ 11850 1903
+ 1902 16275
= 16274 16276
imp 16277 1920
imp 16278 46
imp 16279 2343
imp 16280 46
imp 16281 46
imp 16272 16282
imp 16283 46
imp 16284 46
imp 16265 16285
imp 16286 46
imp 16287 3088
imp 1824 16288
imp 1809 16289
imp 1774 16290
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
all 16314
all 16315
all 16316
all 16317
all 16318
all 16319
all 16320
all 16321
all 16322
all 16323
all 16324
+ 12426 1841
+ 1838 16326
= 1834 16327
imp 16328 1861
imp 16329 46
+ 12426 1874
+ 1873 16331
= 1869 16332
imp 16333 1891
imp 16334 46
+ 12426 1903
+ 1902 16336
= 1899 16337
imp 16338 1920
imp 16339 46
imp 16340 2343
imp 16341 46
imp 16342 46
imp 16335 16343
imp 16344 46
imp 16345 46
imp 16330 16346
imp 16347 46
imp 16348 3088
imp 1824 16349
imp 1809 16350
imp 1774 16351
all 16352
all 16353
all 16354
all 16355
all 16356
all 16357
all 16358
all 16359
all 16360
all 16361
all 16362
all 16363
all 16364
all 16365
all 16366
all 16367
all 16368
all 16369
all 16370
all 16371
all 16372
all 16373
all 16374
all 16375
all 16376
all 16377
all 16378
all 16379
all 16380
all 16381
all 16382
all 16383
all 16384
all 16385
all 16386
hyp
mp 3129 16388 16388
spec 3128 811 16389
spec 16387 102 16390
spec 16325 81 16391
spec 16258 122 16392
spec 16180 112 16393
spec 16097 82 16394
spec 15992 84 16395
spec 15888 87 16396
spec 15782 89 16397
spec 15680 0 16398
spec 15551 3 16399
spec 15421 10 16400
spec 15283 7 16401
spec 15151 380 16402
spec 14959 378 16403
spec 14768 383 16404
spec 14570 385 16405
spec 14381 62 16406
spec 13938 72 16407
spec 13496 75 16408
spec 13040 77 16409
spec 12583 133 16410
spec 12007 135 16411
spec 11445 138 16412
spec 10858 140 16413
spec 10294 174 16414
spec 9694 176 16415
spec 9081 179 16416
spec 8454 181 16417
spec 7909 215 16418
spec 7374 217 16419
spec 6787 220 16420
spec 6176 222 16421
spec 5568 1 16422
spec 4983 4 16423
spec 4476 8 16424
spec 3793 11 16425
mp 1774 16426 16388
mp 1809 16427 16388
mp 1824 16428 16388
mp 2351 16429 16388
mp 2513 16430 16388
intro 16431
+ 3307 222
= 16433 3311
imp 16434 46
imp 3305 16435
imp 16436 46
imp 16437 46
imp 3300 16438
imp 16439 46
imp 16440 46
all 16441
imp 16442 46
imp 16443 46
all 16444
imp 16445 46
imp 16446 46
all 16447
imp 16448 46
imp 16449 46
all 16450
imp 16451 46
+ 397 432
+ 3350 16453
+ 3347 16454
+ 379 415
+ 3361 16456
+ 3359 16457
= 16455 16458
+ 39 12
+ 16460 3374
+ 16461 16453
+ 3372 16462
+ 30 21
+ 16464 3387
+ 16465 16456
+ 3385 16466
= 16463 16467
imp 16468 46
imp 16459 16469
imp 16470 46
imp 16471 3609
imp 16472 46
imp 16473 46
imp 16452 16474
imp 16475 46
imp 16476 46
imp 3281 16477
imp 16478 46
imp 16479 46
imp 3262 16480
imp 16481 46
imp 16482 46
imp 3237 16483
imp 16484 46
imp 16485 46
imp 3209 16486
imp 16487 46
imp 16488 3788
imp 3164 16489
+ 3976 222
+ 3980 220
= 16491 16492
imp 16493 46
imp 3973 16494
imp 16495 46
imp 16496 46
imp 3966 16497
imp 16498 46
imp 16499 46
all 16500
imp 16501 46
imp 16502 46
all 16503
imp 16504 46
imp 16505 46
all 16506
imp 16507 46
imp 16508 46
all 16509
imp 16510 46
+ 9 415
+ 4023 16512
+ 4020 16513
+ 431 21
+ 4035 16515
+ 4033 16516
= 16514 16517
+ 1776 4050
+ 16519 16512
+ 4047 16520
+ 1780 4065
+ 16522 16515
+ 4061 16523
= 16521 16524
imp 16525 46
imp 16518 16526
imp 16527 46
imp 16528 4291
imp 16529 46
imp 16530 46
imp 16511 16531
imp 16532 46
imp 16533 46
imp 3946 16534
imp 16535 46
imp 16536 46
imp 3927 16537
imp 16538 46
imp 16539 46
imp 3902 16540
imp 16541 46
imp 16542 46
imp 3874 16543
imp 16544 46
imp 16545 4470
imp 3830 16546
all 16547
+ 1229 217
= 16549 1238
+ 1247 222
+ 1256 220
= 16551 16552
imp 16553 46
imp 16550 16554
imp 16555 46
imp 16556 46
imp 1222 16557
imp 16558 46
imp 16559 46
all 16560
imp 16561 46
imp 16562 46
all 16563
imp 16564 46
imp 16565 46
all 16566
imp 16567 46
imp 16568 46
all 16569
imp 16570 46
+ 4623 18
+ 16572 22
+ 4622 16573
+ 4636 5
+ 16575 13
+ 4635 16576
= 16574 16577
+ 4651 40
+ 38 16579
+ 16580 22
+ 4649 16581
+ 4665 31
+ 29 16583
+ 16584 13
+ 4663 16585
= 16582 16586
imp 16587 46
imp 16578 16588
imp 16589 46
imp 16590 4797
imp 16591 46
imp 16592 46
imp 16571 16593
imp 16594 46
imp 16595 46
imp 4594 16596
imp 16597 46
imp 16598 46
imp 4575 16599
imp 16600 46
imp 16601 46
imp 4556 16602
imp 16603 46
imp 16604 46
imp 4528 16605
imp 16606 46
imp 16607 4976
imp 953 16608
all 16609
all 16610
+ 5156 217
+ 5159 215
= 16612 16613
+ 5164 222
+ 5168 220
= 16615 16616
imp 16617 46
imp 16614 16618
imp 16619 46
imp 16620 46
imp 5154 16621
imp 16622 46
imp 16623 46
all 16624
imp 16625 46
imp 16626 46
all 16627
imp 16628 46
imp 16629 46
all 16630
imp 16631 46
imp 16632 46
all 16633
imp 16634 46
+ 5214 1781
+ 5226 1777
= 16636 16637
+ 5240 1792
+ 5254 1787
= 16639 16640
imp 16641 46
imp 16638 16642
imp 16643 46
imp 16644 5381
imp 16645 46
imp 16646 46
imp 16635 16647
imp 16648 46
imp 16649 46
imp 5131 16650
imp 16651 46
imp 16652 46
imp 5112 16653
imp 16654 46
imp 16655 46
imp 5093 16656
imp 16657 46
imp 16658 46
imp 5065 16659
imp 16660 46
imp 16661 5560
imp 5023 16662
all 16663
all 16664
all 16665
+ 4586 223
+ 1446 16667
+ 16668 112
+ 175 228
+ 1446 16670
+ 16671 122
= 16669 16672
+ 175 223
+ 16674 5711
+ 16675 16667
+ 16676 84
+ 16674 5716
+ 16678 16670
+ 16679 82
= 16677 16680
imp 16681 46
imp 16673 16682
imp 16683 46
* 181 133
+ 16685 368
+ 5724 16686
+ 16687 4
+ 1184 260
+ 5728 16689
+ 16690 1
= 16688 16691
* 77 181
+ 1163 16693
* 181 77
+ 5732 16695
+ 16694 16696
+ 16697 16686
+ 16698 11
* 75 181
+ 1173 16700
* 181 75
+ 16702 5136
+ 16701 16703
+ 16704 16689
+ 16705 8
= 16699 16706
imp 16707 46
imp 16692 16708
imp 16709 46
+ 1252 291
+ 624 16711
+ 16712 217
+ 1243 299
+ 634 16714
+ 16715 215
= 16713 16716
+ 1223 305
+ 16718 617
+ 16719 16711
+ 16720 222
+ 1231 314
+ 16722 608
+ 16723 16714
+ 16724 220
= 16721 16725
imp 16726 46
imp 16717 16727
imp 16728 46
imp 16729 46
imp 16710 16730
imp 16731 46
imp 16732 46
all 16733
imp 16734 46
imp 16735 46
all 16736
imp 16737 46
imp 16738 46
all 16739
imp 16740 46
imp 16741 46
all 16742
imp 16743 46
+ 5798 3140
+ 5809 3138
= 16745 16746
+ 5822 3147
+ 5835 3144
= 16748 16749
imp 16750 46
imp 16747 16751
imp 16752 46
imp 16753 5988
imp 16754 46
imp 16755 46
imp 16744 16756
imp 16757 46
imp 16758 46
imp 16684 16759
imp 16760 46
imp 16761 46
imp 5705 16762
imp 16763 46
imp 16764 46
imp 5686 16765
imp 16766 46
imp 16767 46
imp 5658 16768
imp 16769 46
imp 16770 6167
imp 5607 16771
all 16772
all 16773
all 16774
all 16775
+ 6315 224
+ 16777 122
+ 6315 229
+ 16779 81
= 16778 16780
+ 233 6324
+ 16782 224
+ 16783 82
+ 233 6329
+ 16785 229
+ 16786 112
= 16784 16787
imp 16788 46
imp 16781 16789
imp 16790 46
+ 2523 253
+ 16792 4
+ 2535 261
+ 16794 1
= 16793 16795
+ 6353 16700
+ 6355 16702
+ 16797 16798
+ 16799 253
+ 16800 11
* 72 181
+ 6345 16802
* 181 72
+ 16804 6348
+ 16803 16805
+ 16806 261
+ 16807 8
= 16801 16808
imp 16809 46
imp 16796 16810
imp 16811 46
+ 2203 292
+ 16813 217
+ 2209 300
+ 16815 215
= 16814 16816
+ 306 2198
+ 16818 292
+ 16819 222
+ 315 2193
+ 16821 300
+ 16822 220
= 16820 16823
imp 16824 46
imp 16817 16825
imp 16826 46
imp 16827 46
imp 16812 16828
imp 16829 46
imp 16830 46
all 16831
imp 16832 46
imp 16833 46
all 16834
imp 16835 46
imp 16836 46
all 16837
imp 16838 46
imp 16839 46
all 16840
imp 16841 46
+ 6419 3804
+ 6429 3801
= 16843 16844
+ 6442 3813
+ 6455 3809
= 16846 16847
imp 16848 46
imp 16845 16849
imp 16850 46
imp 16851 6598
imp 16852 46
imp 16853 46
imp 16842 16854
imp 16855 46
imp 16856 46
imp 16791 16857
imp 16858 46
imp 16859 46
imp 6314 16860
imp 16861 46
imp 16862 46
imp 6295 16863
imp 16864 46
imp 16865 46
imp 6267 16866
imp 16867 46
imp 16868 6777
imp 6216 16869
all 16870
all 16871
all 16872
all 16873
all 16874
+ 134 218
+ 16876 224
+ 16877 81
+ 16876 229
+ 16879 102
= 16878 16880
+ 134 234
+ 233 16882
+ 16883 224
+ 16884 112
+ 6930 218
+ 233 16886
+ 16887 229
+ 16888 122
= 16885 16889
imp 16890 46
imp 16881 16891
imp 16892 46
+ 2515 249
+ 16894 253
+ 16895 4
+ 6949 6947
+ 16897 261
+ 16898 1
= 16896 16899
+ 6955 266
+ 6957 269
+ 16901 16902
+ 16903 253
+ 16904 11
* 62 181
+ 274 16906
* 181 62
+ 16908 278
+ 16907 16909
+ 16910 261
+ 16911 8
= 16905 16912
imp 16913 46
imp 16900 16914
imp 16915 46
+ 603 288
+ 16917 292
+ 16918 217
+ 612 296
+ 16920 300
+ 16921 215
= 16919 16922
+ 625 308
+ 306 16924
+ 16925 292
+ 16926 222
+ 635 317
+ 315 16928
+ 16929 300
+ 16930 220
= 16927 16931
imp 16932 46
imp 16923 16933
imp 16934 46
imp 16935 46
imp 16916 16936
imp 16937 46
imp 16938 46
all 16939
imp 16940 46
imp 16941 46
all 16942
imp 16943 46
imp 16944 46
all 16945
imp 16946 46
imp 16947 46
all 16948
imp 16949 46
+ 7021 917
+ 7031 909
= 16951 16952
+ 7044 936
+ 7056 927
= 16954 16955
imp 16956 46
imp 16953 16957
imp 16958 46
imp 16959 7184
imp 16960 46
imp 16961 46
imp 16950 16962
imp 16963 46
imp 16964 46
imp 16893 16965
imp 16966 46
imp 16967 46
imp 6920 16968
imp 16969 46
imp 16970 46
imp 6901 16971
imp 16972 46
imp 16973 46
imp 6873 16974
imp 16975 46
imp 16976 7363
imp 6822 16977
all 16978
all 16979
all 16980
all 16981
all 16982
all 16983
+ 225 102
+ 230 811
= 16985 16986
+ 237 122
+ 242 81
= 16988 16989
imp 16990 46
imp 16987 16991
imp 16992 46
+ 7616 4995
+ 7626 4991
= 16994 16995
+ 7639 5006
+ 7651 5001
= 16997 16998
imp 16999 46
imp 16996 17000
imp 17001 46
imp 17002 7718
imp 17003 46
imp 17004 46
imp 340 17005
imp 17006 46
imp 17007 46
imp 16993 17008
imp 17009 46
imp 17010 46
imp 7510 17011
imp 17012 46
imp 17013 46
imp 7491 17014
imp 17015 46
imp 17016 46
imp 7463 17017
imp 17018 46
imp 17019 7897
imp 7415 17020
all 17021
all 17022
all 17023
all 17024
all 17025
all 17026
all 17027
+ 63 182
+ 5659 17029
+ 17030 8024
+ 4534 192
+ 5665 17032
+ 17033 8027
= 17031 17034
+ 17029 5665
+ 17036 17029
+ 17037 8032
+ 17032 5659
+ 17039 17032
+ 17040 8036
= 17038 17041
imp 17042 46
imp 17035 17043
imp 17044 46
+ 225 811
+ 230 812
= 17046 17047
+ 237 81
+ 242 102
= 17049 17050
imp 17051 46
imp 17048 17052
imp 17053 46
* 380 181
+ 7001 17055
+ 8052 17056
* 87 17057
* 378 181
+ 6997 17059
+ 8056 17060
* 89 17061
+ 17058 17062
* 7 181
+ 8060 17064
+ 17065 8062
+ 17066 17056
* 3 17067
+ 7596 5242
+ 17069 8068
+ 17070 17060
* 0 17071
+ 17068 17072
+ 17063 17073
+ 17074 5579
* 89 17057
* 87 17061
+ 17076 17077
* 0 17067
* 3 17071
+ 17079 17080
+ 17078 17081
+ 17082 5575
= 17075 17083
* 87 17067
* 89 17071
+ 17085 17086
* 0 17057
* 3 17061
+ 17088 17089
+ 17087 17090
+ 17091 17073
+ 17092 5590
* 89 17067
* 87 17071
+ 17094 17095
* 3 17057
* 0 17061
+ 17097 17098
+ 17096 17099
+ 17100 17081
+ 17101 5585
= 17093 17102
imp 17103 46
imp 17084 17104
imp 17105 46
= 487 5850
imp 17107 46
imp 5848 17108
imp 17109 46
imp 17110 46
all 17111
imp 17112 46
imp 17113 46
all 17114
imp 17115 46
imp 17116 46
all 17117
imp 17118 46
imp 17119 46
all 17120
imp 17121 46
imp 17122 46
+ 1065 607
+ 5870 17124
+ 8141 17125
+ 17126 15
+ 1056 616
+ 5876 17128
+ 8149 17129
+ 17130 24
= 17127 17131
+ 1036 623
+ 17133 5884
+ 17134 17124
+ 8159 17135
+ 17136 15
+ 1044 633
+ 17138 5892
+ 17139 17128
+ 8169 17140
+ 17141 15
= 17137 17142
imp 17143 46
imp 17132 17144
imp 17145 46
imp 17146 46
all 17147
imp 17148 46
imp 17149 46
all 17150
imp 17151 46
imp 17152 46
all 17153
imp 17154 46
imp 17155 46
all 17156
imp 17157 46
imp 17158 46
all 17159
imp 17160 46
imp 17161 46
all 17162
imp 17163 46
imp 17164 46
all 17165
imp 17166 46
imp 17167 46
all 17168
imp 17169 46
+ 5869 17125
+ 17171 15
+ 5875 17129
+ 17173 24
= 17172 17174
+ 5883 17135
+ 17176 15
+ 5891 17140
+ 17178 15
= 17177 17179
imp 17180 46
imp 17175 17181
imp 17182 46
imp 17183 46
all 17184
imp 17185 46
imp 17186 46
all 17187
imp 17188 46
imp 17189 46
all 17190
imp 17191 46
imp 17192 46
all 17193
imp 17194 46
imp 17195 46
all 17196
imp 17197 46
imp 17198 46
all 17199
imp 17200 46
imp 17201 46
all 17202
imp 17203 46
imp 17204 46
all 17205
imp 17206 46
= 737 761
imp 17208 46
imp 3575 17209
imp 17210 46
imp 17211 46
imp 17212 46
imp 5966 17213
imp 17214 46
imp 17215 46
imp 3137 17216
imp 17217 46
imp 17218 46
imp 17207 17219
imp 17220 46
imp 17221 46
imp 17170 17222
imp 17223 46
imp 17224 46
imp 8203 17225
imp 17226 46
imp 17227 46
imp 17123 17228
imp 17229 46
imp 17230 46
imp 8138 17231
imp 17232 46
imp 17233 46
imp 17106 17234
imp 17235 46
imp 17236 46
imp 340 17237
imp 17238 46
imp 17239 46
imp 17054 17240
imp 17241 46
imp 17242 46
imp 17045 17243
imp 17244 46
imp 17245 46
imp 8022 17246
imp 17247 46
imp 17248 46
imp 7994 17249
imp 17250 46
= 1334 8303
imp 17252 46
imp 8301 17253
imp 17254 46
imp 17255 1591
imp 17256 46
imp 17257 46
imp 1327 17258
imp 17259 46
imp 17260 46
imp 1276 17261
imp 17262 46
imp 17263 46
imp 8298 17264
imp 17265 46
imp 17266 46
imp 1140 17267
imp 17268 46
imp 17269 46
imp 1089 17270
imp 17271 46
imp 17272 46
imp 8289 17273
imp 17274 46
imp 17275 46
imp 953 17276
imp 17277 46
imp 17278 46
imp 902 17279
imp 17280 46
imp 17281 46
all 17282
imp 17283 46
imp 17284 46
all 17285
imp 17286 46
imp 17287 46
all 17288
imp 17289 46
imp 17290 46
all 17291
imp 17292 46
imp 17293 46
all 17294
imp 17295 46
imp 17296 46
all 17297
imp 17298 46
imp 17299 46
all 17300
imp 17301 46
imp 17302 46
all 17303
imp 17304 46
imp 17305 46
all 17306
imp 17307 46
imp 17308 46
all 17309
imp 17310 46
imp 17311 46
all 17312
imp 17313 46
imp 17314 46
all 17315
imp 17316 46
imp 17317 46
all 17318
imp 17319 46
imp 17320 46
all 17321
imp 17322 46
imp 17323 46
all 17324
imp 17325 46
imp 17326 46
all 17327
imp 17328 46
imp 17329 46
all 17330
imp 17331 46
imp 17332 46
all 17333
imp 17334 46
imp 17335 46
all 17336
imp 17337 46
imp 17338 46
all 17339
imp 17340 46
imp 17341 46
all 17342
imp 17343 46
imp 17344 46
all 17345
imp 17346 46
imp 17347 46
all 17348
imp 17349 46
imp 17350 46
all 17351
imp 17352 46
imp 17353 46
all 17354
imp 17355 46
imp 17356 46
all 17357
imp 17358 46
imp 17359 46
all 17360
imp 17361 46
imp 17362 46
all 17363
imp 17364 46
imp 17365 46
all 17366
imp 17367 46
imp 17368 46
all 17369
imp 17370 46
imp 17371 46
all 17372
imp 17373 46
imp 17374 46
all 17375
imp 17376 46
imp 17377 46
all 17378
imp 17379 46
imp 17380 46
all 17381
imp 17382 46
imp 17383 46
all 17384
imp 17385 46
imp 17386 46
all 17387
imp 17388 46
imp 17251 17389
imp 7950 17390
all 17391
all 17392
all 17393
all 17394
all 17395
all 17396
all 17397
all 17398
+ 6268 183
+ 17400 8572
+ 6274 193
+ 17402 8577
= 17401 17403
+ 183 6274
+ 17405 183
+ 17406 8584
+ 193 6268
+ 17408 193
+ 17409 8590
= 17407 17410
imp 17411 46
imp 17404 17412
imp 17413 46
+ 225 812
+ 230 808
= 17415 17416
+ 237 102
+ 242 811
= 17418 17419
imp 17420 46
imp 17417 17421
imp 17422 46
+ 8614 17064
+ 8606 17424
* 84 17425
+ 8607 17055
+ 8613 17427
* 87 17428
+ 17426 17429
+ 8625 5242
+ 17431 2884
+ 17432 17424
* 0 17433
+ 8620 5256
+ 17435 2893
+ 17436 17427
* 89 17437
+ 17434 17438
+ 17430 17439
+ 17440 6188
* 87 17425
* 84 17428
+ 17442 17443
* 89 17433
* 0 17437
+ 17445 17446
+ 17444 17447
+ 17448 6184
= 17441 17449
* 84 17433
* 87 17437
+ 17451 17452
* 89 17425
* 0 17428
+ 17454 17455
+ 17453 17456
+ 17457 17439
+ 17458 6199
* 87 17433
* 84 17437
+ 17460 17461
* 0 17425
* 89 17428
+ 17463 17464
+ 17462 17465
+ 17466 17447
+ 17467 6194
= 17459 17468
imp 17469 46
imp 17450 17470
imp 17471 46
imp 6467 490
imp 17473 46
imp 17474 46
all 17475
imp 17476 46
imp 17477 46
all 17478
imp 17479 46
imp 17480 46
all 17481
imp 17482 46
imp 17483 46
all 17484
imp 17485 46
imp 17486 46
+ 2653 608
+ 8716 17488
+ 17489 15
+ 2671 617
+ 8724 17491
+ 17492 24
= 17490 17493
+ 624 2638
+ 17495 608
+ 8734 17496
+ 17497 15
+ 634 2622
+ 17499 617
+ 8744 17500
+ 17501 15
= 17498 17502
imp 17503 46
imp 17494 17504
imp 17505 46
imp 17506 46
all 17507
imp 17508 46
imp 17509 46
all 17510
imp 17511 46
imp 17512 46
all 17513
imp 17514 46
imp 17515 46
all 17516
imp 17517 46
imp 17518 46
all 17519
imp 17520 46
imp 17521 46
all 17522
imp 17523 46
imp 17524 46
all 17525
imp 17526 46
imp 17527 46
all 17528
imp 17529 46
+ 6487 17488
+ 17531 15
+ 6491 17491
+ 17533 24
= 17532 17534
+ 6497 17496
+ 17536 15
+ 6503 17500
+ 17538 15
= 17537 17539
imp 17540 46
imp 17535 17541
imp 17542 46
imp 17543 46
all 17544
imp 17545 46
imp 17546 46
all 17547
imp 17548 46
imp 17549 46
all 17550
imp 17551 46
imp 17552 46
all 17553
imp 17554 46
imp 17555 46
all 17556
imp 17557 46
imp 17558 46
all 17559
imp 17560 46
imp 17561 46
all 17562
imp 17563 46
imp 17564 46
all 17565
imp 17566 46
imp 4257 763
imp 17568 46
imp 17569 46
imp 17570 46
imp 6576 17571
imp 17572 46
imp 17573 46
imp 3799 17574
imp 17575 46
imp 17576 46
imp 17567 17577
imp 17578 46
imp 17579 46
imp 17530 17580
imp 17581 46
imp 17582 46
imp 8778 17583
imp 17584 46
imp 17585 46
imp 17487 17586
imp 17587 46
imp 17588 46
imp 8696 17589
imp 17590 46
imp 17591 46
imp 17472 17592
imp 17593 46
imp 17594 46
imp 340 17595
imp 17596 46
imp 17597 46
imp 17423 17598
imp 17599 46
imp 17600 46
imp 17414 17601
imp 17602 46
imp 17603 46
imp 8568 17604
imp 17605 46
imp 17606 46
imp 8540 17607
imp 17608 46
imp 8928 1338
imp 17610 46
imp 17611 1591
imp 17612 46
imp 17613 46
imp 1327 17614
imp 17615 46
imp 17616 46
imp 1276 17617
imp 17618 46
imp 17619 46
imp 8925 17620
imp 17621 46
imp 17622 46
imp 1140 17623
imp 17624 46
imp 17625 46
imp 1089 17626
imp 17627 46
imp 17628 46
imp 8916 17629
imp 17630 46
imp 17631 46
imp 953 17632
imp 17633 46
imp 17634 46
imp 902 17635
imp 17636 46
imp 17637 46
all 17638
imp 17639 46
imp 17640 46
all 17641
imp 17642 46
imp 17643 46
all 17644
imp 17645 46
imp 17646 46
all 17647
imp 17648 46
imp 17649 46
all 17650
imp 17651 46
imp 17652 46
all 17653
imp 17654 46
imp 17655 46
all 17656
imp 17657 46
imp 17658 46
all 17659
imp 17660 46
imp 17661 46
all 17662
imp 17663 46
imp 17664 46
all 17665
imp 17666 46
imp 17667 46
all 17668
imp 17669 46
imp 17670 46
all 17671
imp 17672 46
imp 17673 46
all 17674
imp 17675 46
imp 17676 46
all 17677
imp 17678 46
imp 17679 46
all 17680
imp 17681 46
imp 17682 46
all 17683
imp 17684 46
imp 17685 46
all 17686
imp 17687 46
imp 17688 46
all 17689
imp 17690 46
imp 17691 46
all 17692
imp 17693 46
imp 17694 46
all 17695
imp 17696 46
imp 17697 46
all 17698
imp 17699 46
imp 17700 46
all 17701
imp 17702 46
imp 17703 46
all 17704
imp 17705 46
imp 17706 46
all 17707
imp 17708 46
imp 17709 46
all 17710
imp 17711 46
imp 17712 46
all 17713
imp 17714 46
imp 17715 46
all 17716
imp 17717 46
imp 17718 46
all 17719
imp 17720 46
imp 17721 46
all 17722
imp 17723 46
imp 17724 46
all 17725
imp 17726 46
imp 17727 46
all 17728
imp 17729 46
imp 17730 46
all 17731
imp 17732 46
imp 17733 46
all 17734
imp 17735 46
imp 17736 46
all 17737
imp 17738 46
imp 17739 46
all 17740
imp 17741 46
imp 17742 46
all 17743
imp 17744 46
imp 17609 17745
imp 8495 17746
all 17747
all 17748
all 17749
all 17750
all 17751
all 17752
all 17753
all 17754
all 17755
+ 4495 177
+ 17757 183
+ 17758 9193
+ 6879 189
+ 17760 193
+ 17761 9197
= 17759 17762
+ 183 17760
+ 17764 183
+ 17765 9204
+ 193 17757
+ 17767 193
+ 17768 9210
= 17766 17769
imp 17770 46
imp 17763 17771
imp 17772 46
+ 225 808
+ 230 806
= 17774 17775
+ 237 811
+ 242 812
= 17777 17778
imp 17779 46
imp 17776 17780
imp 17781 46
+ 9225 9246
+ 8607 5242
+ 17783 17784
* 82 17785
+ 9231 9239
+ 8620 17064
+ 17787 17788
* 84 17789
+ 17786 17790
+ 9247 5256
+ 9241 9227
+ 17792 17793
+ 17794 17784
* 89 17795
+ 8625 5215
+ 2874 9234
+ 17797 17798
+ 17799 17788
* 87 17800
+ 17796 17801
+ 17791 17802
+ 17803 6794
* 84 17785
* 82 17789
+ 17805 17806
* 87 17795
* 89 17800
+ 17808 17809
+ 17807 17810
+ 17811 6790
= 17804 17812
* 82 17795
* 84 17800
+ 17814 17815
* 87 17785
* 89 17789
+ 17817 17818
+ 17816 17819
+ 17820 17802
+ 17821 6805
* 84 17795
* 82 17800
+ 17823 17824
* 89 17785
* 87 17789
+ 17826 17827
+ 17825 17828
+ 17829 17810
+ 17830 6800
= 17822 17831
imp 17832 46
imp 17813 17833
imp 17834 46
= 484 1352
imp 17836 490
imp 17837 46
imp 17838 46
all 17839
imp 17840 46
imp 17841 46
all 17842
imp 17843 46
imp 17844 46
all 17845
imp 17846 46
imp 17847 46
all 17848
imp 17849 46
imp 17850 46
+ 2634 604
+ 17852 608
+ 9337 17853
+ 17854 15
+ 2618 613
+ 17856 617
+ 9345 17857
+ 17858 24
= 17855 17859
+ 2673 626
+ 624 17861
+ 17862 608
+ 9355 17863
+ 17864 15
+ 2655 636
+ 634 17866
+ 17867 617
+ 9365 17868
+ 17869 15
= 17865 17870
imp 17871 46
imp 17860 17872
imp 17873 46
imp 17874 46
all 17875
imp 17876 46
imp 17877 46
all 17878
imp 17879 46
imp 17880 46
all 17881
imp 17882 46
imp 17883 46
all 17884
imp 17885 46
imp 17886 46
all 17887
imp 17888 46
imp 17889 46
all 17890
imp 17891 46
imp 17892 46
all 17893
imp 17894 46
imp 17895 46
all 17896
imp 17897 46
+ 7066 17853
+ 17899 15
+ 7072 17857
+ 17901 24
= 17900 17902
+ 7080 17863
+ 17904 15
+ 7088 17868
+ 17906 15
= 17905 17907
imp 17908 46
imp 17903 17909
imp 17910 46
imp 17911 46
all 17912
imp 17913 46
imp 17914 46
all 17915
imp 17916 46
imp 17917 46
all 17918
imp 17919 46
imp 17920 46
all 17921
imp 17922 46
imp 17923 46
all 17924
imp 17925 46
imp 17926 46
all 17927
imp 17928 46
imp 17929 46
all 17930
imp 17931 46
imp 17932 46
all 17933
imp 17934 46
= 4770 758
imp 17936 763
imp 17937 46
imp 17938 46
imp 17939 46
imp 7162 17940
imp 17941 46
imp 17942 46
imp 4482 17943
imp 17944 46
imp 17945 46
imp 17935 17946
imp 17947 46
imp 17948 46
imp 17898 17949
imp 17950 46
imp 17951 46
imp 9399 17952
imp 17953 46
imp 17954 46
imp 17851 17955
imp 17956 46
imp 17957 46
imp 9319 17958
imp 17959 46
imp 17960 46
imp 17835 17961
imp 17962 46
imp 17963 46
imp 340 17964
imp 17965 46
imp 17966 46
imp 17782 17967
imp 17968 46
imp 17969 46
imp 17773 17970
imp 17971 46
imp 17972 46
imp 9190 17973
imp 17974 46
imp 17975 46
imp 9162 17976
imp 17977 46
= 1329 9542
imp 17979 1338
imp 17980 46
imp 17981 1591
imp 17982 46
imp 17983 46
imp 1327 17984
imp 17985 46
imp 17986 46
imp 1276 17987
imp 17988 46
imp 17989 46
imp 9540 17990
imp 17991 46
imp 17992 46
imp 1140 17993
imp 17994 46
imp 17995 46
imp 1089 17996
imp 17997 46
imp 17998 46
imp 9531 17999
imp 18000 46
imp 18001 46
imp 953 18002
imp 18003 46
imp 18004 46
imp 902 18005
imp 18006 46
imp 18007 46
all 18008
imp 18009 46
imp 18010 46
all 18011
imp 18012 46
imp 18013 46
all 18014
imp 18015 46
imp 18016 46
all 18017
imp 18018 46
imp 18019 46
all 18020
imp 18021 46
imp 18022 46
all 18023
imp 18024 46
imp 18025 46
all 18026
imp 18027 46
imp 18028 46
all 18029
imp 18030 46
imp 18031 46
all 18032
imp 18033 46
imp 18034 46
all 18035
imp 18036 46
imp 18037 46
all 18038
imp 18039 46
imp 18040 46
all 18041
imp 18042 46
imp 18043 46
all 18044
imp 18045 46
imp 18046 46
all 18047
imp 18048 46
imp 18049 46
all 18050
imp 18051 46
imp 18052 46
all 18053
imp 18054 46
imp 18055 46
all 18056
imp 18057 46
imp 18058 46
all 18059
imp 18060 46
imp 18061 46
all 18062
imp 18063 46
imp 18064 46
all 18065
imp 18066 46
imp 18067 46
all 18068
imp 18069 46
imp 18070 46
all 18071
imp 18072 46
imp 18073 46
all 18074
imp 18075 46
imp 18076 46
all 18077
imp 18078 46
imp 18079 46
all 18080
imp 18081 46
imp 18082 46
all 18083
imp 18084 46
imp 18085 46
all 18086
imp 18087 46
imp 18088 46
all 18089
imp 18090 46
imp 18091 46
all 18092
imp 18093 46
imp 18094 46
all 18095
imp 18096 46
imp 18097 46
all 18098
imp 18099 46
imp 18100 46
all 18101
imp 18102 46
imp 18103 46
all 18104
imp 18105 46
imp 18106 46
all 18107
imp 18108 46
imp 18109 46
all 18110
imp 18111 46
imp 18112 46
all 18113
imp 18114 46
imp 17978 18115
imp 9122 18116
all 18117
all 18118
all 18119
all 18120
all 18121
all 18122
all 18123
all 18124
all 18125
all 18126
+ 184 9815
+ 194 9820
= 18128 18129
+ 200 9827
+ 206 9833
= 18131 18132
imp 18133 46
imp 18130 18134
imp 18135 46
+ 225 806
+ 230 5042
= 18137 18138
+ 237 812
+ 242 808
= 18140 18141
imp 18142 46
imp 18139 18143
imp 18144 46
+ 9853 9239
+ 18146 17435
* 112 18147
+ 9848 9859
+ 18149 17431
* 82 18150
+ 18148 18151
+ 9866 5215
+ 9868 9234
+ 18153 18154
+ 18155 17435
* 87 18156
+ 9247 5227
+ 9861 9246
+ 18158 18159
+ 18160 17431
* 84 18161
+ 18157 18162
+ 18152 18163
+ 18164 7387
* 82 18147
* 112 18150
+ 18166 18167
* 84 18156
* 87 18161
+ 18169 18170
+ 18168 18171
+ 18172 7383
= 18165 18173
* 112 18156
* 82 18161
+ 18175 18176
* 84 18147
* 87 18150
+ 18178 18179
+ 18177 18180
+ 18181 18163
+ 18182 7398
* 82 18156
* 112 18161
+ 18184 18185
* 87 18147
* 84 18150
+ 18187 18188
+ 18186 18189
+ 18190 18171
+ 18191 7393
= 18183 18192
imp 18193 46
imp 18174 18194
imp 18195 46
+ 9936 609
+ 18197 15
+ 9943 618
+ 18199 24
= 18198 18200
+ 9952 629
+ 18202 15
+ 9961 639
+ 18204 15
= 18203 18205
imp 18206 46
imp 18201 18207
imp 18208 46
imp 18209 46
all 18210
imp 18211 46
imp 18212 46
all 18213
imp 18214 46
imp 18215 46
all 18216
imp 18217 46
imp 18218 46
all 18219
imp 18220 46
imp 18221 46
all 18222
imp 18223 46
imp 18224 46
all 18225
imp 18226 46
imp 18227 46
all 18228
imp 18229 46
imp 18230 46
all 18231
imp 18232 46
+ 2616 609
+ 18234 15
+ 2632 618
+ 18236 24
= 18235 18237
+ 2650 629
+ 18239 15
+ 2668 639
+ 18241 15
= 18240 18242
imp 18243 46
imp 18238 18244
imp 18245 46
imp 18246 46
all 18247
imp 18248 46
imp 18249 46
all 18250
imp 18251 46
imp 18252 46
all 18253
imp 18254 46
imp 18255 46
all 18256
imp 18257 46
imp 18258 46
all 18259
imp 18260 46
imp 18261 46
all 18262
imp 18263 46
imp 18264 46
all 18265
imp 18266 46
imp 18267 46
all 18268
imp 18269 46
imp 1774 767
imp 18271 46
imp 18272 46
imp 4988 18273
imp 18274 46
imp 18275 46
imp 18270 18276
imp 18277 46
imp 18278 46
imp 18233 18279
imp 18280 46
imp 18281 46
imp 9994 18282
imp 18283 46
imp 18284 46
imp 505 18285
imp 18286 46
imp 18287 46
imp 2566 18288
imp 18289 46
imp 18290 46
imp 18196 18291
imp 18292 46
imp 18293 46
imp 340 18294
imp 18295 46
imp 18296 46
imp 18145 18297
imp 18298 46
imp 18299 46
imp 18136 18300
imp 18301 46
imp 18302 46
imp 9811 18303
imp 18304 46
imp 18305 46
imp 9784 18306
imp 18307 46
imp 10140 1600
imp 18309 46
imp 18310 46
imp 1140 18311
imp 18312 46
imp 18313 46
imp 1089 18314
imp 18315 46
imp 18316 46
imp 10131 18317
imp 18318 46
imp 18319 46
imp 953 18320
imp 18321 46
imp 18322 46
imp 902 18323
imp 18324 46
imp 18325 46
all 18326
imp 18327 46
imp 18328 46
all 18329
imp 18330 46
imp 18331 46
all 18332
imp 18333 46
imp 18334 46
all 18335
imp 18336 46
imp 18337 46
all 18338
imp 18339 46
imp 18340 46
all 18341
imp 18342 46
imp 18343 46
all 18344
imp 18345 46
imp 18346 46
all 18347
imp 18348 46
imp 18349 46
all 18350
imp 18351 46
imp 18352 46
all 18353
imp 18354 46
imp 18355 46
all 18356
imp 18357 46
imp 18358 46
all 18359
imp 18360 46
imp 18361 46
all 18362
imp 18363 46
imp 18364 46
all 18365
imp 18366 46
imp 18367 46
all 18368
imp 18369 46
imp 18370 46
all 18371
imp 18372 46
imp 18373 46
all 18374
imp 18375 46
imp 18376 46
all 18377
imp 18378 46
imp 18379 46
all 18380
imp 18381 46
imp 18382 46
all 18383
imp 18384 46
imp 18385 46
all 18386
imp 18387 46
imp 18388 46
all 18389
imp 18390 46
imp 18391 46
all 18392
imp 18393 46
imp 18394 46
all 18395
imp 18396 46
imp 18397 46
all 18398
imp 18399 46
imp 18400 46
all 18401
imp 18402 46
imp 18403 46
all 18404
imp 18405 46
imp 18406 46
all 18407
imp 18408 46
imp 18409 46
all 18410
imp 18411 46
imp 18412 46
all 18413
imp 18414 46
imp 18415 46
all 18416
imp 18417 46
imp 18418 46
all 18419
imp 18420 46
imp 18421 46
all 18422
imp 18423 46
imp 18424 46
all 18425
imp 18426 46
imp 18427 46
all 18428
imp 18429 46
imp 18430 46
all 18431
imp 18432 46
imp 18308 18433
imp 9735 18434
all 18435
all 18436
all 18437
all 18438
all 18439
all 18440
all 18441
all 18442
all 18443
all 18444
all 18445
+ 6839 141
+ 114 18447
+ 18448 10387
+ 9168 151
+ 124 18450
+ 18451 10391
= 18449 18452
+ 18447 124
+ 18454 18447
+ 18455 10398
+ 18450 114
+ 18457 18450
+ 18458 10404
= 18456 18459
imp 18460 46
imp 18453 18461
imp 18462 46
+ 184 10411
+ 194 10414
= 18464 18465
+ 200 10419
+ 206 10423
= 18467 18468
imp 18469 46
imp 18466 18470
imp 18471 46
+ 225 5042
+ 230 5635
= 18473 18474
+ 237 808
+ 242 806
= 18476 18477
imp 18478 46
imp 18475 18479
imp 18480 46
+ 10443 9859
+ 344 5215
+ 18482 18483
* 122 18484
+ 9853 10448
+ 9247 353
+ 18486 18487
* 112 18488
+ 18485 18489
+ 10455 5227
+ 9848 362
+ 18491 18492
+ 18493 18483
* 84 18494
* 87 181
+ 9866 18496
+ 370 9239
+ 18497 18498
+ 18499 18487
* 82 18500
+ 18495 18501
+ 18490 18502
+ 18503 7922
* 112 18484
* 122 18488
+ 18505 18506
* 82 18494
* 84 18500
+ 18508 18509
+ 18507 18510
+ 18511 7918
= 18504 18512
* 122 18494
* 112 18500
+ 18514 18515
* 82 18484
* 84 18488
+ 18517 18518
+ 18516 18519
+ 18520 18502
+ 18521 7933
* 112 18494
* 122 18500
+ 18523 18524
* 84 18484
* 82 18488
+ 18526 18527
+ 18525 18528
+ 18529 18510
+ 18530 7928
= 18522 18531
imp 18532 46
imp 18513 18533
imp 18534 46
= 463 10511
imp 18536 46
imp 10509 18537
imp 18538 46
imp 18539 46
all 18540
imp 18541 46
imp 18542 46
all 18543
imp 18544 46
imp 18545 46
all 18546
imp 18547 46
imp 18548 46
all 18549
imp 18550 46
imp 18551 46
+ 9366 517
+ 868 18553
+ 10531 18554
+ 18555 15
+ 9356 533
+ 877 18557
+ 10537 18558
+ 18559 24
= 18556 18560
+ 9338 548
+ 18562 862
+ 18563 18553
+ 10545 18564
+ 18565 15
+ 9346 566
+ 18567 854
+ 18568 18557
+ 10553 18569
+ 18570 15
= 18566 18571
imp 18572 46
imp 18561 18573
imp 18574 46
imp 18575 46
all 18576
imp 18577 46
imp 18578 46
all 18579
imp 18580 46
imp 18581 46
all 18582
imp 18583 46
imp 18584 46
all 18585
imp 18586 46
imp 18587 46
all 18588
imp 18589 46
imp 18590 46
all 18591
imp 18592 46
imp 18593 46
all 18594
imp 18595 46
imp 18596 46
all 18597
imp 18598 46
+ 10531 609
+ 18600 15
+ 10537 618
+ 18602 24
= 18601 18603
+ 10545 629
+ 18605 15
+ 10553 639
+ 18607 15
= 18606 18608
imp 18609 46
imp 18604 18610
imp 18611 46
imp 18612 46
all 18613
imp 18614 46
imp 18615 46
all 18616
imp 18617 46
imp 18618 46
all 18619
imp 18620 46
imp 18621 46
all 18622
imp 18623 46
imp 18624 46
all 18625
imp 18626 46
imp 18627 46
all 18628
imp 18629 46
imp 18630 46
all 18631
imp 18632 46
imp 18633 46
all 18634
imp 18635 46
+ 2647 674
+ 8140 18637
+ 18638 609
+ 18639 15
+ 2665 683
+ 8148 18641
+ 18642 618
+ 18643 24
= 18640 18644
+ 2627 690
+ 18646 8157
+ 18647 18637
+ 18648 629
+ 18649 15
+ 2611 700
+ 18651 8167
+ 18652 18641
+ 18653 639
+ 18654 15
= 18650 18655
imp 18656 46
imp 18645 18657
imp 18658 46
imp 18659 46
all 18660
imp 18661 46
imp 18662 46
all 18663
imp 18664 46
imp 18665 46
all 18666
imp 18667 46
imp 18668 46
all 18669
imp 18670 46
imp 18671 46
all 18672
imp 18673 46
imp 18674 46
all 18675
imp 18676 46
imp 18677 46
all 18678
imp 18679 46
imp 18680 46
all 18681
imp 18682 46
= 1766 751
imp 18684 46
imp 3132 18685
imp 18686 46
imp 18687 46
imp 18688 767
imp 18689 46
imp 18690 46
imp 5572 18691
imp 18692 46
imp 18693 46
imp 18683 18694
imp 18695 46
imp 18696 46
imp 18636 18697
imp 18698 46
imp 18699 46
imp 18599 18700
imp 18701 46
imp 18702 46
imp 505 18703
imp 18704 46
imp 18705 46
imp 18552 18706
imp 18707 46
imp 18708 46
imp 18535 18709
imp 18710 46
imp 18711 46
imp 340 18712
imp 18713 46
imp 18714 46
imp 18481 18715
imp 18716 46
imp 18717 46
imp 18472 18718
imp 18719 46
imp 18720 46
imp 18463 18721
imp 18722 46
imp 18723 46
imp 10384 18724
imp 18725 46
= 1169 10712
imp 18727 46
imp 10710 18728
imp 18729 46
imp 18730 1600
imp 18731 46
imp 18732 46
imp 1140 18733
imp 18734 46
imp 18735 46
imp 1089 18736
imp 18737 46
imp 18738 46
imp 10707 18739
imp 18740 46
imp 18741 46
imp 953 18742
imp 18743 46
imp 18744 46
imp 902 18745
imp 18746 46
imp 18747 46
all 18748
imp 18749 46
imp 18750 46
all 18751
imp 18752 46
imp 18753 46
all 18754
imp 18755 46
imp 18756 46
all 18757
imp 18758 46
imp 18759 46
all 18760
imp 18761 46
imp 18762 46
all 18763
imp 18764 46
imp 18765 46
all 18766
imp 18767 46
imp 18768 46
all 18769
imp 18770 46
imp 18771 46
all 18772
imp 18773 46
imp 18774 46
all 18775
imp 18776 46
imp 18777 46
all 18778
imp 18779 46
imp 18780 46
all 18781
imp 18782 46
imp 18783 46
all 18784
imp 18785 46
imp 18786 46
all 18787
imp 18788 46
imp 18789 46
all 18790
imp 18791 46
imp 18792 46
all 18793
imp 18794 46
imp 18795 46
all 18796
imp 18797 46
imp 18798 46
all 18799
imp 18800 46
imp 18801 46
all 18802
imp 18803 46
imp 18804 46
all 18805
imp 18806 46
imp 18807 46
all 18808
imp 18809 46
imp 18810 46
all 18811
imp 18812 46
imp 18813 46
all 18814
imp 18815 46
imp 18816 46
all 18817
imp 18818 46
imp 18819 46
all 18820
imp 18821 46
imp 18822 46
all 18823
imp 18824 46
imp 18825 46
all 18826
imp 18827 46
imp 18828 46
all 18829
imp 18830 46
imp 18831 46
all 18832
imp 18833 46
imp 18834 46
all 18835
imp 18836 46
imp 18837 46
all 18838
imp 18839 46
imp 18840 46
all 18841
imp 18842 46
imp 18843 46
all 18844
imp 18845 46
imp 18846 46
all 18847
imp 18848 46
imp 18849 46
all 18850
imp 18851 46
imp 18852 46
all 18853
imp 18854 46
imp 18726 18855
imp 10335 18856
all 18857
all 18858
all 18859
all 18860
all 18861
all 18862
all 18863
all 18864
all 18865
all 18866
all 18867
all 18868
+ 1847 142
+ 18870 10952
+ 1855 152
+ 18872 10957
= 18871 18873
+ 142 1855
+ 18875 142
+ 18876 10964
+ 152 1847
+ 18878 152
+ 18879 10970
= 18877 18880
imp 18881 46
imp 18874 18882
imp 18883 46
+ 184 10977
+ 194 10980
= 18885 18886
+ 200 10985
+ 206 10989
= 18888 18889
imp 18890 46
imp 18887 18891
imp 18892 46
+ 225 5635
+ 230 6244
= 18894 18895
+ 237 806
+ 242 5042
= 18897 18898
imp 18899 46
imp 18896 18900
imp 18901 46
+ 11009 10448
+ 18903 346
* 81 18904
+ 10443 11015
+ 18906 354
* 122 18907
+ 18905 18908
+ 11021 18496
+ 18910 363
+ 18911 346
* 82 18912
* 84 181
+ 10455 18914
+ 18915 372
+ 18916 354
* 112 18917
+ 18913 18918
+ 18909 18919
+ 18920 8467
* 122 18904
* 81 18907
+ 18922 18923
* 112 18912
* 82 18917
+ 18925 18926
+ 18924 18927
+ 18928 8463
= 18921 18929
* 81 18912
* 122 18917
+ 18931 18932
* 112 18904
* 82 18907
+ 18934 18935
+ 18933 18936
+ 18937 18919
+ 18938 8478
* 122 18912
* 81 18917
+ 18940 18941
* 82 18904
* 112 18907
+ 18943 18944
+ 18942 18945
+ 18946 18927
+ 18947 8473
= 18939 18948
imp 18949 46
imp 18930 18950
imp 18951 46
imp 11074 468
imp 18953 46
imp 18954 46
all 18955
imp 18956 46
imp 18957 46
all 18958
imp 18959 46
imp 18960 46
all 18961
imp 18962 46
imp 18963 46
all 18964
imp 18965 46
imp 18966 46
+ 11096 518
+ 11095 18968
+ 18969 15
+ 11104 534
+ 11103 18971
+ 18972 24
= 18970 18973
+ 549 11115
+ 18975 518
+ 11113 18976
+ 18977 15
+ 567 11125
+ 18979 534
+ 11123 18980
+ 18981 15
= 18978 18982
imp 18983 46
imp 18974 18984
imp 18985 46
imp 18986 46
all 18987
imp 18988 46
imp 18989 46
all 18990
imp 18991 46
imp 18992 46
all 18993
imp 18994 46
imp 18995 46
all 18996
imp 18997 46
imp 18998 46
all 18999
imp 19000 46
imp 19001 46
all 19002
imp 19003 46
imp 19004 46
all 19005
imp 19006 46
imp 19007 46
all 19008
imp 19009 46
+ 11095 609
+ 19011 15
+ 11103 618
+ 19013 24
= 19012 19014
+ 11113 629
+ 19016 15
+ 11123 639
+ 19018 15
= 19017 19019
imp 19020 46
imp 19015 19021
imp 19022 46
imp 19023 46
all 19024
imp 19025 46
imp 19026 46
all 19027
imp 19028 46
imp 19029 46
all 19030
imp 19031 46
imp 19032 46
all 19033
imp 19034 46
imp 19035 46
all 19036
imp 19037 46
imp 19038 46
all 19039
imp 19040 46
imp 19041 46
all 19042
imp 19043 46
imp 19044 46
all 19045
imp 19046 46
+ 8715 675
+ 19048 609
+ 19049 15
+ 8723 684
+ 19051 618
+ 19052 24
= 19050 19053
+ 691 8732
+ 19055 675
+ 19056 629
+ 19057 15
+ 701 8742
+ 19059 684
+ 19060 639
+ 19061 15
= 19058 19062
imp 19063 46
imp 19054 19064
imp 19065 46
imp 19066 46
all 19067
imp 19068 46
imp 19069 46
all 19070
imp 19071 46
imp 19072 46
all 19073
imp 19074 46
imp 19075 46
all 19076
imp 19077 46
imp 19078 46
all 19079
imp 19080 46
imp 19081 46
all 19082
imp 19083 46
imp 19084 46
all 19085
imp 19086 46
imp 19087 46
all 19088
imp 19089 46
imp 3795 753
imp 19091 46
imp 19092 46
imp 19093 767
imp 19094 46
imp 19095 46
imp 6181 19096
imp 19097 46
imp 19098 46
imp 19090 19099
imp 19100 46
imp 19101 46
imp 19047 19102
imp 19103 46
imp 19104 46
imp 19010 19105
imp 19106 46
imp 19107 46
imp 505 19108
imp 19109 46
imp 19110 46
imp 18967 19111
imp 19112 46
imp 19113 46
imp 18952 19114
imp 19115 46
imp 19116 46
imp 340 19117
imp 19118 46
imp 19119 46
imp 18902 19120
imp 19121 46
imp 19122 46
imp 18893 19123
imp 19124 46
imp 19125 46
imp 18884 19126
imp 19127 46
imp 19128 46
imp 10948 19129
imp 19130 46
imp 11297 1181
imp 19132 46
imp 19133 1600
imp 19134 46
imp 19135 46
imp 1140 19136
imp 19137 46
imp 19138 46
imp 1089 19139
imp 19140 46
imp 19141 46
imp 11294 19142
imp 19143 46
imp 19144 46
imp 953 19145
imp 19146 46
imp 19147 46
imp 902 19148
imp 19149 46
imp 19150 46
all 19151
imp 19152 46
imp 19153 46
all 19154
imp 19155 46
imp 19156 46
all 19157
imp 19158 46
imp 19159 46
all 19160
imp 19161 46
imp 19162 46
all 19163
imp 19164 46
imp 19165 46
all 19166
imp 19167 46
imp 19168 46
all 19169
imp 19170 46
imp 19171 46
all 19172
imp 19173 46
imp 19174 46
all 19175
imp 19176 46
imp 19177 46
all 19178
imp 19179 46
imp 19180 46
all 19181
imp 19182 46
imp 19183 46
all 19184
imp 19185 46
imp 19186 46
all 19187
imp 19188 46
imp 19189 46
all 19190
imp 19191 46
imp 19192 46
all 19193
imp 19194 46
imp 19195 46
all 19196
imp 19197 46
imp 19198 46
all 19199
imp 19200 46
imp 19201 46
all 19202
imp 19203 46
imp 19204 46
all 19205
imp 19206 46
imp 19207 46
all 19208
imp 19209 46
imp 19210 46
all 19211
imp 19212 46
imp 19213 46
all 19214
imp 19215 46
imp 19216 46
all 19217
imp 19218 46
imp 19219 46
all 19220
imp 19221 46
imp 19222 46
all 19223
imp 19224 46
imp 19225 46
all 19226
imp 19227 46
imp 19228 46
all 19229
imp 19230 46
imp 19231 46
all 19232
imp 19233 46
imp 19234 46
all 19235
imp 19236 46
imp 19237 46
all 19238
imp 19239 46
imp 19240 46
all 19241
imp 19242 46
imp 19243 46
all 19244
imp 19245 46
imp 19246 46
all 19247
imp 19248 46
imp 19249 46
all 19250
imp 19251 46
imp 19252 46
all 19253
imp 19254 46
imp 19255 46
all 19256
imp 19257 46
imp 19131 19258
imp 10899 19259
all 19260
all 19261
all 19262
all 19263
all 19264
all 19265
all 19266
all 19267
all 19268
all 19269
all 19270
all 19271
all 19272
+ 83 136
+ 19274 142
+ 19275 11538
+ 103 148
+ 19277 152
+ 19278 11542
= 19276 19279
+ 142 19277
+ 19281 142
+ 19282 11549
+ 152 19274
+ 19284 152
+ 19285 11555
= 19283 19286
imp 19287 46
imp 19280 19288
imp 19289 46
+ 184 11562
+ 194 11565
= 19291 19292
+ 200 11570
+ 206 11574
= 19294 19295
imp 19296 46
imp 19293 19297
imp 19298 46
+ 225 6244
+ 230 6850
= 19300 19301
+ 237 5042
+ 242 5635
= 19303 19304
imp 19305 46
imp 19302 19306
imp 19307 46
+ 11593 342
+ 19309 346
* 102 19310
+ 349 11598
+ 19312 354
* 81 19313
+ 19311 19314
+ 11603 359
+ 19316 363
+ 19317 346
* 112 19318
* 82 181
+ 367 19320
+ 19321 372
+ 19322 354
* 122 19323
+ 19319 19324
+ 19315 19325
+ 19326 9094
* 81 19310
* 102 19313
+ 19328 19329
* 122 19318
* 112 19323
+ 19331 19332
+ 19330 19333
+ 19334 9090
= 19327 19335
* 102 19318
* 81 19323
+ 19337 19338
* 122 19310
* 112 19313
+ 19340 19341
+ 19339 19342
+ 19343 19325
+ 19344 9105
* 81 19318
* 102 19323
+ 19346 19347
* 112 19310
* 122 19313
+ 19349 19350
+ 19348 19351
+ 19352 19333
+ 19353 9100
= 19345 19354
imp 19355 46
imp 19336 19356
imp 19357 46
= 451 11654
imp 19359 468
imp 19360 46
imp 19361 46
all 19362
imp 19363 46
imp 19364 46
all 19365
imp 19366 46
imp 19367 46
all 19368
imp 19369 46
imp 19370 46
all 19371
imp 19372 46
imp 19373 46
+ 849 514
+ 19375 518
+ 11673 19376
+ 19377 15
+ 857 530
+ 19379 534
+ 11679 19380
+ 19381 24
= 19378 19382
+ 869 551
+ 549 19384
+ 19385 518
+ 11687 19386
+ 19387 15
+ 878 569
+ 567 19389
+ 19390 534
+ 11695 19391
+ 19392 15
= 19388 19393
imp 19394 46
imp 19383 19395
imp 19396 46
imp 19397 46
all 19398
imp 19399 46
imp 19400 46
all 19401
imp 19402 46
imp 19403 46
all 19404
imp 19405 46
imp 19406 46
all 19407
imp 19408 46
imp 19409 46
all 19410
imp 19411 46
imp 19412 46
all 19413
imp 19414 46
imp 19415 46
all 19416
imp 19417 46
imp 19418 46
all 19419
imp 19420 46
+ 11673 609
+ 19422 15
+ 11679 618
+ 19424 24
= 19423 19425
+ 11687 629
+ 19427 15
+ 11695 639
+ 19429 15
= 19428 19430
imp 19431 46
imp 19426 19432
imp 19433 46
imp 19434 46
all 19435
imp 19436 46
imp 19437 46
all 19438
imp 19439 46
imp 19440 46
all 19441
imp 19442 46
imp 19443 46
all 19444
imp 19445 46
imp 19446 46
all 19447
imp 19448 46
imp 19449 46
all 19450
imp 19451 46
imp 19452 46
all 19453
imp 19454 46
imp 19455 46
all 19456
imp 19457 46
+ 9335 671
+ 19459 675
+ 19460 609
+ 19461 15
+ 9343 680
+ 19463 684
+ 19464 618
+ 19465 24
= 19462 19466
+ 9352 693
+ 691 19468
+ 19469 675
+ 19470 629
+ 19471 15
+ 9362 703
+ 701 19473
+ 19474 684
+ 19475 639
+ 19476 15
= 19472 19477
imp 19478 46
imp 19467 19479
imp 19480 46
imp 19481 46
all 19482
imp 19483 46
imp 19484 46
all 19485
imp 19486 46
imp 19487 46
all 19488
imp 19489 46
imp 19490 46
all 19491
imp 19492 46
imp 19493 46
all 19494
imp 19495 46
imp 19496 46
all 19497
imp 19498 46
imp 19499 46
all 19500
imp 19501 46
imp 19502 46
all 19503
imp 19504 46
= 4477 748
imp 19506 753
imp 19507 46
imp 19508 46
imp 19509 767
imp 19510 46
imp 19511 46
imp 1350 19512
imp 19513 46
imp 19514 46
imp 19505 19515
imp 19516 46
imp 19517 46
imp 19458 19518
imp 19519 46
imp 19520 46
imp 19421 19521
imp 19522 46
imp 19523 46
imp 505 19524
imp 19525 46
imp 19526 46
imp 19374 19527
imp 19528 46
imp 19529 46
imp 19358 19530
imp 19531 46
imp 19532 46
imp 340 19533
imp 19534 46
imp 19535 46
imp 19308 19536
imp 19537 46
imp 19538 46
imp 19299 19539
imp 19540 46
imp 19541 46
imp 19290 19542
imp 19543 46
imp 19544 46
imp 11535 19545
imp 19546 46
= 1149 11860
imp 19548 1181
imp 19549 46
imp 19550 1600
imp 19551 46
imp 19552 46
imp 1140 19553
imp 19554 46
imp 19555 46
imp 1089 19556
imp 19557 46
imp 19558 46
imp 11858 19559
imp 19560 46
imp 19561 46
imp 953 19562
imp 19563 46
imp 19564 46
imp 902 19565
imp 19566 46
imp 19567 46
all 19568
imp 19569 46
imp 19570 46
all 19571
imp 19572 46
imp 19573 46
all 19574
imp 19575 46
imp 19576 46
all 19577
imp 19578 46
imp 19579 46
all 19580
imp 19581 46
imp 19582 46
all 19583
imp 19584 46
imp 19585 46
all 19586
imp 19587 46
imp 19588 46
all 19589
imp 19590 46
imp 19591 46
all 19592
imp 19593 46
imp 19594 46
all 19595
imp 19596 46
imp 19597 46
all 19598
imp 19599 46
imp 19600 46
all 19601
imp 19602 46
imp 19603 46
all 19604
imp 19605 46
imp 19606 46
all 19607
imp 19608 46
imp 19609 46
all 19610
imp 19611 46
imp 19612 46
all 19613
imp 19614 46
imp 19615 46
all 19616
imp 19617 46
imp 19618 46
all 19619
imp 19620 46
imp 19621 46
all 19622
imp 19623 46
imp 19624 46
all 19625
imp 19626 46
imp 19627 46
all 19628
imp 19629 46
imp 19630 46
all 19631
imp 19632 46
imp 19633 46
all 19634
imp 19635 46
imp 19636 46
all 19637
imp 19638 46
imp 19639 46
all 19640
imp 19641 46
imp 19642 46
all 19643
imp 19644 46
imp 19645 46
all 19646
imp 19647 46
imp 19648 46
all 19649
imp 19650 46
imp 19651 46
all 19652
imp 19653 46
imp 19654 46
all 19655
imp 19656 46
imp 19657 46
all 19658
imp 19659 46
imp 19660 46
all 19661
imp 19662 46
imp 19663 46
all 19664
imp 19665 46
imp 19666 46
all 19667
imp 19668 46
imp 19669 46
all 19670
imp 19671 46
imp 19672 46
all 19673
imp 19674 46
imp 19547 19675
imp 11486 19676
all 19677
all 19678
all 19679
all 19680
all 19681
all 19682
all 19683
all 19684
all 19685
all 19686
all 19687
all 19688
all 19689
all 19690
+ 143 12101
+ 153 12106
= 19692 19693
+ 159 12113
+ 165 12119
= 19695 19696
imp 19697 46
imp 19694 19698
imp 19699 46
+ 184 12126
+ 194 12129
= 19701 19702
+ 200 12134
+ 206 12138
= 19704 19705
imp 19706 46
imp 19703 19707
imp 19708 46
+ 225 6850
+ 230 1333
= 19710 19711
+ 237 5635
+ 242 6244
= 19713 19714
imp 19715 46
imp 19712 19716
imp 19717 46
* 811 347
* 102 355
+ 19719 19720
* 122 365
* 81 374
+ 19722 19723
+ 19721 19724
+ 19725 9707
* 102 347
* 811 355
+ 19727 19728
* 81 365
* 122 374
+ 19730 19731
+ 19729 19732
+ 19733 9703
= 19726 19734
* 811 365
* 102 374
+ 19736 19737
* 81 347
* 122 355
+ 19739 19740
+ 19738 19741
+ 19742 19724
+ 19743 9718
* 102 365
* 811 374
+ 19745 19746
* 122 347
* 81 355
+ 19748 19749
+ 19747 19750
+ 19751 19732
+ 19752 9713
= 19744 19753
imp 19754 46
imp 19735 19755
imp 19756 46
+ 12236 519
+ 19758 15
+ 12244 535
+ 19760 24
= 19759 19761
+ 12254 554
+ 19763 15
+ 12264 572
+ 19765 15
= 19764 19766
imp 19767 46
imp 19762 19768
imp 19769 46
imp 19770 46
all 19771
imp 19772 46
imp 19773 46
all 19774
imp 19775 46
imp 19776 46
all 19777
imp 19778 46
imp 19779 46
all 19780
imp 19781 46
imp 19782 46
all 19783
imp 19784 46
imp 19785 46
all 19786
imp 19787 46
imp 19788 46
all 19789
imp 19790 46
imp 19791 46
all 19792
imp 19793 46
+ 12236 609
+ 19795 15
+ 12244 618
+ 19797 24
= 19796 19798
+ 12254 629
+ 19800 15
+ 12264 639
+ 19802 15
= 19801 19803
imp 19804 46
imp 19799 19805
imp 19806 46
imp 19807 46
all 19808
imp 19809 46
imp 19810 46
all 19811
imp 19812 46
imp 19813 46
all 19814
imp 19815 46
imp 19816 46
all 19817
imp 19818 46
imp 19819 46
all 19820
imp 19821 46
imp 19822 46
all 19823
imp 19824 46
imp 19825 46
all 19826
imp 19827 46
imp 19828 46
all 19829
imp 19830 46
imp 7380 770
imp 19832 46
imp 19833 46
imp 736 19834
imp 19835 46
imp 19836 46
imp 19831 19837
imp 19838 46
imp 19839 46
imp 19794 19840
imp 19841 46
imp 19842 46
imp 505 19843
imp 19844 46
imp 19845 46
imp 483 19846
imp 19847 46
imp 19848 46
imp 19757 19849
imp 19850 46
imp 19851 46
imp 340 19852
imp 19853 46
imp 19854 46
imp 19718 19855
imp 19856 46
imp 19857 46
imp 19709 19858
imp 19859 46
imp 19860 46
imp 19700 19861
imp 19862 46
imp 19863 46
imp 12097 19864
imp 19865 46
imp 12434 1609
imp 19867 46
imp 19868 46
imp 953 19869
imp 19870 46
imp 19871 46
imp 902 19872
imp 19873 46
imp 19874 46
all 19875
imp 19876 46
imp 19877 46
all 19878
imp 19879 46
imp 19880 46
all 19881
imp 19882 46
imp 19883 46
all 19884
imp 19885 46
imp 19886 46
all 19887
imp 19888 46
imp 19889 46
all 19890
imp 19891 46
imp 19892 46
all 19893
imp 19894 46
imp 19895 46
all 19896
imp 19897 46
imp 19898 46
all 19899
imp 19900 46
imp 19901 46
all 19902
imp 19903 46
imp 19904 46
all 19905
imp 19906 46
imp 19907 46
all 19908
imp 19909 46
imp 19910 46
all 19911
imp 19912 46
imp 19913 46
all 19914
imp 19915 46
imp 19916 46
all 19917
imp 19918 46
imp 19919 46
all 19920
imp 19921 46
imp 19922 46
all 19923
imp 19924 46
imp 19925 46
all 19926
imp 19927 46
imp 19928 46
all 19929
imp 19930 46
imp 19931 46
all 19932
imp 19933 46
imp 19934 46
all 19935
imp 19936 46
imp 19937 46
all 19938
imp 19939 46
imp 19940 46
all 19941
imp 19942 46
imp 19943 46
all 19944
imp 19945 46
imp 19946 46
all 19947
imp 19948 46
imp 19949 46
all 19950
imp 19951 46
imp 19952 46
all 19953
imp 19954 46
imp 19955 46
all 19956
imp 19957 46
imp 19958 46
all 19959
imp 19960 46
imp 19961 46
all 19962
imp 19963 46
imp 19964 46
all 19965
imp 19966 46
imp 19967 46
all 19968
imp 19969 46
imp 19970 46
all 19971
imp 19972 46
imp 19973 46
all 19974
imp 19975 46
imp 19976 46
all 19977
imp 19978 46
imp 19979 46
all 19980
imp 19981 46
imp 19866 19982
imp 12048 19983
all 19984
all 19985
all 19986
all 19987
all 19988
all 19989
all 19990
all 19991
all 19992
all 19993
all 19994
all 19995
all 19996
all 19997
all 19998
+ 11510 78
+ 12641 20000
+ 20001 12646
+ 4498 99
+ 12649 20003
+ 20004 12654
= 20002 20005
+ 20003 12641
+ 20007 20000
+ 20008 12662
+ 20000 12649
+ 20010 20003
+ 20011 12668
= 20009 20012
imp 20013 46
imp 20006 20014
imp 20015 46
+ 143 12675
+ 153 12678
= 20017 20018
+ 159 12683
+ 165 12687
= 20020 20021
imp 20022 46
imp 20019 20023
imp 20024 46
+ 184 12694
+ 194 12697
= 20026 20027
+ 200 12702
+ 206 12706
= 20029 20030
imp 20031 46
imp 20028 20032
imp 20033 46
+ 225 1333
+ 230 1335
= 20035 20036
+ 237 6244
+ 242 6850
= 20038 20039
imp 20040 46
imp 20037 20041
imp 20042 46
* 812 347
+ 20044 19728
+ 366 19737
+ 20045 20046
+ 20047 10307
* 812 355
+ 19719 20049
+ 19745 394
+ 20050 20051
+ 20052 10303
= 20048 20053
* 812 365
+ 20055 19746
+ 19727 410
+ 20056 20057
+ 20058 20046
+ 20059 10318
* 812 374
+ 19736 20061
+ 426 19720
+ 20062 20063
+ 20064 20051
+ 20065 10313
= 20060 20066
imp 20067 46
imp 20054 20068
imp 20069 46
+ 11692 510
+ 12772 20071
+ 20072 519
+ 20073 15
+ 11684 526
+ 12777 20075
+ 20076 535
+ 20077 24
= 20074 20078
+ 11671 540
+ 20080 12783
+ 20081 20071
+ 20082 554
+ 20083 15
+ 11677 558
+ 20085 12789
+ 20086 20075
+ 20087 572
+ 20088 15
= 20084 20089
imp 20090 46
imp 20079 20091
imp 20092 46
imp 20093 46
all 20094
imp 20095 46
imp 20096 46
all 20097
imp 20098 46
imp 20099 46
all 20100
imp 20101 46
imp 20102 46
all 20103
imp 20104 46
imp 20105 46
all 20106
imp 20107 46
imp 20108 46
all 20109
imp 20110 46
imp 20111 46
all 20112
imp 20113 46
imp 20114 46
all 20115
imp 20116 46
+ 20072 609
+ 20118 15
+ 20076 618
+ 20120 24
= 20119 20121
+ 20082 629
+ 20123 15
+ 20087 639
+ 20125 15
= 20124 20126
imp 20127 46
imp 20122 20128
imp 20129 46
imp 20130 46
all 20131
imp 20132 46
imp 20133 46
all 20134
imp 20135 46
imp 20136 46
all 20137
imp 20138 46
imp 20139 46
all 20140
imp 20141 46
imp 20142 46
all 20143
imp 20144 46
imp 20145 46
all 20146
imp 20147 46
imp 20148 46
all 20149
imp 20150 46
imp 20151 46
all 20152
imp 20153 46
= 1341 741
imp 20155 46
imp 7911 20156
imp 20157 46
imp 20158 46
imp 20159 770
imp 20160 46
imp 20161 46
imp 736 20162
imp 20163 46
imp 20164 46
imp 20154 20165
imp 20166 46
imp 20167 46
imp 20117 20168
imp 20169 46
imp 20170 46
imp 505 20171
imp 20172 46
imp 20173 46
imp 483 20174
imp 20175 46
imp 20176 46
imp 20070 20177
imp 20178 46
imp 20179 46
imp 340 20180
imp 20181 46
imp 20182 46
imp 20043 20183
imp 20184 46
imp 20185 46
imp 20034 20186
imp 20187 46
imp 20188 46
imp 20025 20189
imp 20190 46
imp 20191 46
imp 20016 20192
imp 20193 46
= 982 12899
imp 20195 46
imp 12897 20196
imp 20197 46
imp 20198 1609
imp 20199 46
imp 20200 46
imp 953 20201
imp 20202 46
imp 20203 46
imp 902 20204
imp 20205 46
imp 20206 46
all 20207
imp 20208 46
imp 20209 46
all 20210
imp 20211 46
imp 20212 46
all 20213
imp 20214 46
imp 20215 46
all 20216
imp 20217 46
imp 20218 46
all 20219
imp 20220 46
imp 20221 46
all 20222
imp 20223 46
imp 20224 46
all 20225
imp 20226 46
imp 20227 46
all 20228
imp 20229 46
imp 20230 46
all 20231
imp 20232 46
imp 20233 46
all 20234
imp 20235 46
imp 20236 46
all 20237
imp 20238 46
imp 20239 46
all 20240
imp 20241 46
imp 20242 46
all 20243
imp 20244 46
imp 20245 46
all 20246
imp 20247 46
imp 20248 46
all 20249
imp 20250 46
imp 20251 46
all 20252
imp 20253 46
imp 20254 46
all 20255
imp 20256 46
imp 20257 46
all 20258
imp 20259 46
imp 20260 46
all 20261
imp 20262 46
imp 20263 46
all 20264
imp 20265 46
imp 20266 46
all 20267
imp 20268 46
imp 20269 46
all 20270
imp 20271 46
imp 20272 46
all 20273
imp 20274 46
imp 20275 46
all 20276
imp 20277 46
imp 20278 46
all 20279
imp 20280 46
imp 20281 46
all 20282
imp 20283 46
imp 20284 46
all 20285
imp 20286 46
imp 20287 46
all 20288
imp 20289 46
imp 20290 46
all 20291
imp 20292 46
imp 20293 46
all 20294
imp 20295 46
imp 20296 46
all 20297
imp 20298 46
imp 20299 46
all 20300
imp 20301 46
imp 20302 46
all 20303
imp 20304 46
imp 20305 46
all 20306
imp 20307 46
imp 20308 46
all 20309
imp 20310 46
imp 20311 46
all 20312
imp 20313 46
imp 20194 20314
imp 12624 20315
all 20316
all 20317
all 20318
all 20319
all 20320
all 20321
all 20322
all 20323
all 20324
all 20325
all 20326
all 20327
all 20328
all 20329
all 20330
all 20331
+ 13098 79
+ 20333 13104
+ 13107 100
+ 20335 13113
= 20334 20336
+ 100 13098
+ 20338 79
+ 20339 13121
+ 79 13107
+ 20341 100
+ 20342 13127
= 20340 20343
imp 20344 46
imp 20337 20345
imp 20346 46
+ 143 13134
+ 153 13137
= 20348 20349
+ 159 13142
+ 165 13146
= 20351 20352
imp 20353 46
imp 20350 20354
imp 20355 46
+ 184 13153
+ 194 13156
= 20357 20358
+ 200 13161
+ 206 13165
= 20360 20361
imp 20362 46
imp 20359 20363
imp 20364 46
+ 225 1335
+ 230 1328
= 20366 20367
+ 237 6850
+ 242 1333
= 20369 20370
imp 20371 46
imp 20368 20372
imp 20373 46
* 808 347
+ 20375 20049
+ 20376 376
+ 20377 10871
* 808 355
+ 20044 20379
+ 20380 395
+ 20381 10867
= 20378 20382
* 808 365
+ 20384 20061
+ 20385 411
+ 20386 376
+ 20387 10882
* 808 374
+ 20055 20389
+ 20390 428
+ 20391 395
+ 20392 10877
= 20388 20393
imp 20394 46
imp 20383 20395
imp 20396 46
+ 13219 511
+ 20398 519
+ 20399 15
+ 13225 527
+ 20401 535
+ 20402 24
= 20400 20403
+ 541 13233
+ 20405 511
+ 20406 554
+ 20407 15
+ 559 13240
+ 20409 527
+ 20410 572
+ 20411 15
= 20408 20412
imp 20413 46
imp 20404 20414
imp 20415 46
imp 20416 46
all 20417
imp 20418 46
imp 20419 46
all 20420
imp 20421 46
imp 20422 46
all 20423
imp 20424 46
imp 20425 46
all 20426
imp 20427 46
imp 20428 46
all 20429
imp 20430 46
imp 20431 46
all 20432
imp 20433 46
imp 20434 46
all 20435
imp 20436 46
imp 20437 46
all 20438
imp 20439 46
+ 20398 609
+ 20441 15
+ 20401 618
+ 20443 24
= 20442 20444
+ 20406 629
+ 20446 15
+ 20410 639
+ 20448 15
= 20447 20449
imp 20450 46
imp 20445 20451
imp 20452 46
imp 20453 46
all 20454
imp 20455 46
imp 20456 46
all 20457
imp 20458 46
imp 20459 46
all 20460
imp 20461 46
imp 20462 46
all 20463
imp 20464 46
imp 20465 46
all 20466
imp 20467 46
imp 20468 46
all 20469
imp 20470 46
imp 20471 46
all 20472
imp 20473 46
imp 20474 46
all 20475
imp 20476 46
imp 8456 743
imp 20478 46
imp 20479 46
imp 20480 770
imp 20481 46
imp 20482 46
imp 736 20483
imp 20484 46
imp 20485 46
imp 20477 20486
imp 20487 46
imp 20488 46
imp 20440 20489
imp 20490 46
imp 20491 46
imp 505 20492
imp 20493 46
imp 20494 46
imp 483 20495
imp 20496 46
imp 20497 46
imp 20397 20498
imp 20499 46
imp 20500 46
imp 340 20501
imp 20502 46
imp 20503 46
imp 20374 20504
imp 20505 46
imp 20506 46
imp 20365 20507
imp 20508 46
imp 20509 46
imp 20356 20510
imp 20511 46
imp 20512 46
imp 20347 20513
imp 20514 46
imp 13353 994
imp 20516 46
imp 20517 1609
imp 20518 46
imp 20519 46
imp 953 20520
imp 20521 46
imp 20522 46
imp 902 20523
imp 20524 46
imp 20525 46
all 20526
imp 20527 46
imp 20528 46
all 20529
imp 20530 46
imp 20531 46
all 20532
imp 20533 46
imp 20534 46
all 20535
imp 20536 46
imp 20537 46
all 20538
imp 20539 46
imp 20540 46
all 20541
imp 20542 46
imp 20543 46
all 20544
imp 20545 46
imp 20546 46
all 20547
imp 20548 46
imp 20549 46
all 20550
imp 20551 46
imp 20552 46
all 20553
imp 20554 46
imp 20555 46
all 20556
imp 20557 46
imp 20558 46
all 20559
imp 20560 46
imp 20561 46
all 20562
imp 20563 46
imp 20564 46
all 20565
imp 20566 46
imp 20567 46
all 20568
imp 20569 46
imp 20570 46
all 20571
imp 20572 46
imp 20573 46
all 20574
imp 20575 46
imp 20576 46
all 20577
imp 20578 46
imp 20579 46
all 20580
imp 20581 46
imp 20582 46
all 20583
imp 20584 46
imp 20585 46
all 20586
imp 20587 46
imp 20588 46
all 20589
imp 20590 46
imp 20591 46
all 20592
imp 20593 46
imp 20594 46
all 20595
imp 20596 46
imp 20597 46
all 20598
imp 20599 46
imp 20600 46
all 20601
imp 20602 46
imp 20603 46
all 20604
imp 20605 46
imp 20606 46
all 20607
imp 20608 46
imp 20609 46
all 20610
imp 20611 46
imp 20612 46
all 20613
imp 20614 46
imp 20615 46
all 20616
imp 20617 46
imp 20618 46
all 20619
imp 20620 46
imp 20621 46
all 20622
imp 20623 46
imp 20624 46
all 20625
imp 20626 46
imp 20627 46
all 20628
imp 20629 46
imp 20630 46
all 20631
imp 20632 46
imp 20515 20633
imp 13081 20634
all 20635
all 20636
all 20637
all 20638
all 20639
all 20640
all 20641
all 20642
all 20643
all 20644
all 20645
all 20646
all 20647
all 20648
all 20649
all 20650
all 20651
+ 6842 73
+ 20653 79
+ 20654 13559
+ 13561 96
+ 20656 100
+ 20657 13567
= 20655 20658
+ 100 20653
+ 20660 79
+ 20661 13575
+ 79 20656
+ 20663 100
+ 20664 13581
= 20662 20665
imp 20666 46
imp 20659 20667
imp 20668 46
+ 143 13588
+ 153 13591
= 20670 20671
+ 159 13596
+ 165 13600
= 20673 20674
imp 20675 46
imp 20672 20676
imp 20677 46
+ 184 13607
+ 194 13610
= 20679 20680
+ 200 13615
+ 206 13619
= 20682 20683
imp 20684 46
imp 20681 20685
imp 20686 46
+ 225 1328
+ 230 1330
= 20688 20689
+ 237 1333
+ 242 1335
= 20691 20692
imp 20693 46
imp 20690 20694
imp 20695 46
* 806 347
+ 20697 356
+ 20698 376
+ 20699 11458
* 806 355
+ 390 20701
+ 20702 395
+ 20703 11454
= 20700 20704
* 806 365
+ 20706 407
+ 20707 411
+ 20708 376
+ 20709 11469
* 806 374
+ 423 20711
+ 20712 428
+ 20713 395
+ 20714 11464
= 20710 20715
imp 20716 46
imp 20705 20717
imp 20718 46
+ 13668 507
+ 20720 511
+ 20721 519
+ 20722 15
+ 13673 523
+ 20724 527
+ 20725 535
+ 20726 24
= 20723 20727
+ 13679 543
+ 541 20729
+ 20730 511
+ 20731 554
+ 20732 15
+ 13685 561
+ 559 20734
+ 20735 527
+ 20736 572
+ 20737 15
= 20733 20738
imp 20739 46
imp 20728 20740
imp 20741 46
imp 20742 46
all 20743
imp 20744 46
imp 20745 46
all 20746
imp 20747 46
imp 20748 46
all 20749
imp 20750 46
imp 20751 46
all 20752
imp 20753 46
imp 20754 46
all 20755
imp 20756 46
imp 20757 46
all 20758
imp 20759 46
imp 20760 46
all 20761
imp 20762 46
imp 20763 46
all 20764
imp 20765 46
+ 20721 609
+ 20767 15
+ 20725 618
+ 20769 24
= 20768 20770
+ 20731 629
+ 20772 15
+ 20736 639
+ 20774 15
= 20773 20775
imp 20776 46
imp 20771 20777
imp 20778 46
imp 20779 46
all 20780
imp 20781 46
imp 20782 46
all 20783
imp 20784 46
imp 20785 46
all 20786
imp 20787 46
imp 20788 46
all 20789
imp 20790 46
imp 20791 46
all 20792
imp 20793 46
imp 20794 46
all 20795
imp 20796 46
imp 20797 46
all 20798
imp 20799 46
imp 20800 46
all 20801
imp 20802 46
= 9082 738
imp 20804 743
imp 20805 46
imp 20806 46
imp 20807 770
imp 20808 46
imp 20809 46
imp 736 20810
imp 20811 46
imp 20812 46
imp 20803 20813
imp 20814 46
imp 20815 46
imp 20766 20816
imp 20817 46
imp 20818 46
imp 505 20819
imp 20820 46
imp 20821 46
imp 483 20822
imp 20823 46
imp 20824 46
imp 20719 20825
imp 20826 46
imp 20827 46
imp 340 20828
imp 20829 46
imp 20830 46
imp 20696 20831
imp 20832 46
imp 20833 46
imp 20687 20834
imp 20835 46
imp 20836 46
imp 20678 20837
imp 20838 46
imp 20839 46
imp 20669 20840
imp 20841 46
= 962 13796
imp 20843 994
imp 20844 46
imp 20845 1609
imp 20846 46
imp 20847 46
imp 953 20848
imp 20849 46
imp 20850 46
imp 902 20851
imp 20852 46
imp 20853 46
all 20854
imp 20855 46
imp 20856 46
all 20857
imp 20858 46
imp 20859 46
all 20860
imp 20861 46
imp 20862 46
all 20863
imp 20864 46
imp 20865 46
all 20866
imp 20867 46
imp 20868 46
all 20869
imp 20870 46
imp 20871 46
all 20872
imp 20873 46
imp 20874 46
all 20875
imp 20876 46
imp 20877 46
all 20878
imp 20879 46
imp 20880 46
all 20881
imp 20882 46
imp 20883 46
all 20884
imp 20885 46
imp 20886 46
all 20887
imp 20888 46
imp 20889 46
all 20890
imp 20891 46
imp 20892 46
all 20893
imp 20894 46
imp 20895 46
all 20896
imp 20897 46
imp 20898 46
all 20899
imp 20900 46
imp 20901 46
all 20902
imp 20903 46
imp 20904 46
all 20905
imp 20906 46
imp 20907 46
all 20908
imp 20909 46
imp 20910 46
all 20911
imp 20912 46
imp 20913 46
all 20914
imp 20915 46
imp 20916 46
all 20917
imp 20918 46
imp 20919 46
all 20920
imp 20921 46
imp 20922 46
all 20923
imp 20924 46
imp 20925 46
all 20926
imp 20927 46
imp 20928 46
all 20929
imp 20930 46
imp 20931 46
all 20932
imp 20933 46
imp 20934 46
all 20935
imp 20936 46
imp 20937 46
all 20938
imp 20939 46
imp 20940 46
all 20941
imp 20942 46
imp 20943 46
all 20944
imp 20945 46
imp 20946 46
all 20947
imp 20948 46
imp 20949 46
all 20950
imp 20951 46
imp 20952 46
all 20953
imp 20954 46
imp 20955 46
all 20956
imp 20957 46
imp 20958 46
all 20959
imp 20960 46
imp 20842 20961
imp 13537 20962
all 20963
all 20964
all 20965
all 20966
all 20967
all 20968
all 20969
all 20970
all 20971
all 20972
all 20973
all 20974
all 20975
all 20976
all 20977
all 20978
all 20979
all 20980
+ 80 14001
+ 101 14009
= 20982 20983
+ 111 14017
+ 121 14023
= 20985 20986
imp 20987 46
imp 20984 20988
imp 20989 46
+ 143 14030
+ 153 14033
= 20991 20992
+ 159 14038
+ 165 14042
= 20994 20995
imp 20996 46
imp 20993 20997
imp 20998 46
+ 184 14049
+ 194 14052
= 21000 21001
+ 200 14057
+ 206 14061
= 21003 21004
imp 21005 46
imp 21002 21006
imp 21007 46
+ 225 1330
+ 230 1168
= 21009 21010
+ 237 1335
+ 242 1328
= 21012 21013
imp 21014 46
imp 21011 21015
imp 21016 46
+ 377 12020
+ 396 12016
= 21018 21019
+ 413 12031
+ 430 12026
= 21021 21022
imp 21023 46
imp 21020 21024
imp 21025 46
imp 21026 788
imp 21027 46
imp 21028 46
imp 340 21029
imp 21030 46
imp 21031 46
imp 21017 21032
imp 21033 46
imp 21034 46
imp 21008 21035
imp 21036 46
imp 21037 46
imp 20999 21038
imp 21039 46
imp 21040 46
imp 20990 21041
imp 21042 46
imp 21043 1725
imp 13979 21044
all 21045
all 21046
all 21047
all 21048
all 21049
all 21050
all 21051
all 21052
all 21053
all 21054
all 21055
all 21056
all 21057
all 21058
all 21059
all 21060
all 21061
all 21062
all 21063
+ 9 13517
+ 14389 21065
+ 21066 15
+ 13512 21
+ 14393 21068
+ 21069 24
= 21067 21070
+ 13503 31
+ 14398 21072
+ 21073 21065
+ 21074 15
+ 39 13507
+ 14403 21076
+ 21077 21068
+ 21078 15
= 21075 21079
imp 21080 46
imp 21071 21081
imp 21082 46
imp 21083 46
all 21084
imp 21085 46
imp 21086 46
all 21087
imp 21088 46
imp 21089 46
all 21090
imp 21091 46
imp 21092 46
all 21093
imp 21094 46
+ 80 14442
+ 101 14447
= 21096 21097
+ 111 14453
+ 121 14457
= 21099 21100
imp 21101 46
imp 21098 21102
imp 21103 46
+ 143 14464
+ 153 14467
= 21105 21106
+ 159 14472
+ 165 14476
= 21108 21109
imp 21110 46
imp 21107 21111
imp 21112 46
+ 184 14483
+ 194 14486
= 21114 21115
+ 200 14491
+ 206 14495
= 21117 21118
imp 21119 46
imp 21116 21120
imp 21121 46
+ 225 1168
+ 230 1178
= 21123 21124
+ 237 1328
+ 242 1330
= 21126 21127
imp 21128 46
imp 21125 21129
imp 21130 46
+ 11461 386
+ 12595 21132
+ 377 21133
+ 400 11466
+ 12591 21135
+ 396 21136
= 21134 21137
+ 417 11456
+ 12605 21139
+ 21140 21132
+ 413 21141
+ 11452 435
+ 12600 21143
+ 21144 21135
+ 430 21145
= 21142 21146
imp 21147 46
imp 21138 21148
imp 21149 46
imp 21150 788
imp 21151 46
imp 21152 46
imp 340 21153
imp 21154 46
imp 21155 46
imp 21131 21156
imp 21157 46
imp 21158 46
imp 21122 21159
imp 21160 46
imp 21161 46
imp 21113 21162
imp 21163 46
imp 21164 46
imp 21104 21165
imp 21166 46
imp 21167 1725
imp 21095 21168
all 21169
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
+ 14578 13
+ 21190 15
+ 14583 22
+ 21192 24
= 21191 21193
+ 14589 32
+ 21195 13
+ 21196 15
+ 14595 41
+ 21198 22
+ 21199 15
= 21197 21200
imp 21201 46
imp 21194 21202
imp 21203 46
imp 21204 46
all 21205
imp 21206 46
imp 21207 46
all 21208
imp 21209 46
imp 21210 46
all 21211
imp 21212 46
imp 21213 46
all 21214
imp 21215 46
+ 80 14635
+ 101 14640
= 21217 21218
+ 111 14646
+ 121 14650
= 21220 21221
imp 21222 46
imp 21219 21223
imp 21224 46
+ 143 14657
+ 153 14660
= 21226 21227
+ 159 14665
+ 165 14669
= 21229 21230
imp 21231 46
imp 21228 21232
imp 21233 46
+ 184 14676
+ 194 14679
= 21235 21236
+ 200 14684
+ 206 14688
= 21238 21239
imp 21240 46
imp 21237 21241
imp 21242 46
+ 225 1178
+ 230 1148
= 21244 21245
+ 237 1330
+ 242 1168
= 21247 21248
imp 21249 46
imp 21246 21250
imp 21251 46
+ 13052 387
+ 377 21253
+ 13048 402
+ 396 21255
= 21254 21256
+ 13062 419
+ 21258 387
+ 413 21259
+ 13057 436
+ 21261 402
+ 430 21262
= 21260 21263
imp 21264 46
imp 21257 21265
imp 21266 46
imp 21267 788
imp 21268 46
imp 21269 46
imp 340 21270
imp 21271 46
imp 21272 46
imp 21252 21273
imp 21274 46
imp 21275 46
imp 21243 21276
imp 21277 46
imp 21278 46
imp 21234 21279
imp 21280 46
imp 21281 46
imp 21225 21282
imp 21283 46
imp 21284 1725
imp 21216 21285
all 21286
all 21287
all 21288
all 21289
all 21290
all 21291
all 21292
all 21293
all 21294
all 21295
all 21296
all 21297
all 21298
all 21299
all 21300
all 21301
all 21302
all 21303
all 21304
all 21305
all 21306
+ 14775 5
+ 21308 13
+ 21309 15
+ 17 14779
+ 21311 22
+ 21312 24
= 21310 21313
+ 14784 28
+ 21315 32
+ 21316 13
+ 21317 15
+ 36 14789
+ 21319 41
+ 21320 22
+ 21321 15
= 21318 21322
imp 21323 46
imp 21314 21324
imp 21325 46
imp 21326 46
all 21327
imp 21328 46
imp 21329 46
all 21330
imp 21331 46
imp 21332 46
all 21333
imp 21334 46
imp 21335 46
all 21336
imp 21337 46
+ 80 14829
+ 101 14834
= 21339 21340
+ 111 14840
+ 121 14844
= 21342 21343
imp 21344 46
imp 21341 21345
imp 21346 46
+ 143 14851
+ 153 14854
= 21348 21349
+ 159 14859
+ 165 14863
= 21351 21352
imp 21353 46
imp 21350 21354
imp 21355 46
+ 184 14870
+ 194 14873
= 21357 21358
+ 200 14878
+ 206 14882
= 21360 21361
imp 21362 46
imp 21359 21363
imp 21364 46
+ 225 1148
+ 230 1157
= 21366 21367
+ 237 1168
+ 242 1178
= 21369 21370
imp 21371 46
imp 21368 21372
imp 21373 46
+ 379 13507
+ 21375 387
+ 377 21376
+ 13503 398
+ 21378 402
+ 396 21379
= 21377 21380
+ 414 13517
+ 21382 419
+ 21383 387
+ 413 21384
+ 13512 432
+ 21386 436
+ 21387 402
+ 430 21388
= 21385 21389
imp 21390 46
imp 21381 21391
imp 21392 46
imp 21393 788
imp 21394 46
imp 21395 46
imp 340 21396
imp 21397 46
imp 21398 46
imp 21374 21399
imp 21400 46
imp 21401 46
imp 21365 21402
imp 21403 46
imp 21404 46
imp 21356 21405
imp 21406 46
imp 21407 46
imp 21347 21408
imp 21409 46
imp 21410 1725
imp 21338 21411
all 21412
all 21413
all 21414
all 21415
all 21416
all 21417
all 21418
all 21419
all 21420
all 21421
all 21422
all 21423
all 21424
all 21425
all 21426
all 21427
all 21428
all 21429
all 21430
all 21431
all 21432
all 21433
+ 80 15020
+ 101 15025
= 21435 21436
+ 111 15031
+ 121 15035
= 21438 21439
imp 21440 46
imp 21437 21441
imp 21442 46
+ 143 15042
+ 153 15045
= 21444 21445
+ 159 15050
+ 165 15054
= 21447 21448
imp 21449 46
imp 21446 21450
imp 21451 46
+ 184 15061
+ 194 15064
= 21453 21454
+ 200 15069
+ 206 15073
= 21456 21457
imp 21458 46
imp 21455 21459
imp 21460 46
+ 225 1157
+ 230 981
= 21462 21463
+ 237 1178
+ 242 1148
= 21465 21466
imp 21467 46
imp 21464 21468
imp 21469 46
imp 21470 794
imp 21471 46
imp 21472 46
imp 21461 21473
imp 21474 46
imp 21475 46
imp 21452 21476
imp 21477 46
imp 21478 46
imp 21443 21479
imp 21480 46
imp 21481 1725
imp 61 21482
all 21483
all 21484
all 21485
all 21486
all 21487
all 21488
all 21489
all 21490
all 21491
all 21492
all 21493
all 21494
all 21495
all 21496
all 21497
all 21498
all 21499
all 21500
all 21501
all 21502
all 21503
all 21504
all 21505
+ 80 15177
+ 101 15182
= 21507 21508
+ 111 15188
+ 121 15192
= 21510 21511
imp 21512 46
imp 21509 21513
imp 21514 46
+ 143 15199
+ 153 15202
= 21516 21517
+ 159 15207
+ 165 15211
= 21519 21520
imp 21521 46
imp 21518 21522
imp 21523 46
+ 184 15218
+ 194 15221
= 21525 21526
+ 200 15226
+ 206 15230
= 21528 21529
imp 21530 46
imp 21527 21531
imp 21532 46
+ 225 981
+ 230 991
= 21534 21535
+ 242 1157
= 238 21537
imp 21538 46
imp 21536 21539
imp 21540 46
imp 21541 794
imp 21542 46
imp 21543 46
imp 21533 21544
imp 21545 46
imp 21546 46
imp 21524 21547
imp 21548 46
imp 21549 46
imp 21515 21550
imp 21551 46
imp 21552 1725
imp 61 21553
all 21554
all 21555
all 21556
all 21557
all 21558
all 21559
all 21560
all 21561
all 21562
all 21563
all 21564
all 21565
all 21566
all 21567
all 21568
all 21569
all 21570
all 21571
all 21572
all 21573
all 21574
all 21575
all 21576
all 21577
+ 80 15315
+ 101 15320
= 21579 21580
+ 111 15326
+ 121 15330
= 21582 21583
imp 21584 46
imp 21581 21585
imp 21586 46
+ 143 15337
+ 153 15340
= 21588 21589
+ 159 15345
+ 165 15349
= 21591 21592
imp 21593 46
imp 21590 21594
imp 21595 46
+ 184 15356
+ 194 15359
= 21597 21598
+ 200 15364
+ 206 15368
= 21600 21601
imp 21602 46
imp 21599 21603
imp 21604 46
+ 225 991
+ 230 961
= 21606 21607
imp 21608 245
imp 21609 46
imp 21610 794
imp 21611 46
imp 21612 46
imp 21605 21613
imp 21614 46
imp 21615 46
imp 21596 21616
imp 21617 46
imp 21618 46
imp 21587 21619
imp 21620 46
imp 21621 1725
imp 61 21622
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
all 21637
all 21638
all 21639
all 21640
all 21641
all 21642
all 21643
all 21644
all 21645
all 21646
all 21647
+ 80 15447
+ 101 15452
= 21649 21650
+ 111 15458
+ 121 15462
= 21652 21653
imp 21654 46
imp 21651 21655
imp 21656 46
+ 143 15469
+ 153 15472
= 21658 21659
+ 159 15477
+ 165 15481
= 21661 21662
imp 21663 46
imp 21660 21664
imp 21665 46
+ 184 15488
+ 194 15491
= 21667 21668
+ 200 15496
+ 206 15500
= 21670 21671
imp 21672 46
imp 21669 21673
imp 21674 46
+ 230 970
= 226 21676
imp 21677 245
imp 21678 46
imp 21679 794
imp 21680 46
imp 21681 46
imp 21675 21682
imp 21683 46
imp 21684 46
imp 21666 21685
imp 21686 46
imp 21687 46
imp 21657 21688
imp 21689 46
imp 21690 1725
imp 61 21691
all 21692
all 21693
all 21694
all 21695
all 21696
all 21697
all 21698
all 21699
all 21700
all 21701
all 21702
all 21703
all 21704
all 21705
all 21706
all 21707
all 21708
all 21709
all 21710
all 21711
all 21712
all 21713
all 21714
all 21715
all 21716
all 21717
+ 80 15576
+ 101 15581
= 21719 21720
+ 111 15587
+ 121 15591
= 21722 21723
imp 21724 46
imp 21721 21725
imp 21726 46
+ 143 15598
+ 153 15601
= 21728 21729
+ 159 15606
+ 165 15610
= 21731 21732
imp 21733 46
imp 21730 21734
imp 21735 46
+ 184 15617
+ 194 15620
= 21737 21738
+ 200 15625
+ 206 15629
= 21740 21741
imp 21742 46
imp 21739 21743
imp 21744 46
imp 21745 797
imp 21746 46
imp 21747 46
imp 21736 21748
imp 21749 46
imp 21750 46
imp 21727 21751
imp 21752 46
imp 21753 1725
imp 61 21754
all 21755
all 21756
all 21757
all 21758
all 21759
all 21760
all 21761
all 21762
all 21763
all 21764
all 21765
all 21766
all 21767
all 21768
all 21769
all 21770
all 21771
all 21772
all 21773
all 21774
all 21775
all 21776
all 21777
all 21778
all 21779
all 21780
all 21781
+ 15444 90
+ 15682 21783
+ 7737 21784
+ 80 21785
+ 15687 21783
+ 8281 21787
+ 101 21788
= 21786 21789
+ 15444 113
+ 21791 15692
+ 21792 21783
+ 6617 21793
+ 111 21794
+ 15449 90
+ 21796 15692
+ 21797 21783
+ 7203 21798
+ 121 21799
= 21795 21800
imp 21801 46
imp 21790 21802
imp 21803 46
+ 15692 21796
+ 7737 21805
+ 143 21806
+ 15692 21791
+ 8281 21808
+ 153 21809
= 21807 21810
+ 21783 15682
+ 21812 21796
+ 6617 21813
+ 159 21814
+ 21783 15687
+ 21816 21791
+ 7203 21817
+ 165 21818
= 21815 21819
imp 21820 46
imp 21811 21821
imp 21822 46
+ 15687 21791
+ 7737 21824
+ 184 21825
+ 15682 21796
+ 8281 21827
+ 194 21828
= 21826 21829
+ 21796 15687
+ 21831 21791
+ 6617 21832
+ 200 21833
+ 21791 15682
+ 21835 21796
+ 7203 21836
+ 206 21837
= 21834 21838
imp 21839 46
imp 21830 21840
imp 21841 46
imp 21842 797
imp 21843 46
imp 21844 46
imp 21823 21845
imp 21846 46
imp 21847 46
imp 21804 21848
imp 21849 46
imp 21850 1725
imp 61 21851
all 21852
all 21853
all 21854
all 21855
all 21856
all 21857
all 21858
all 21859
all 21860
all 21861
all 21862
all 21863
all 21864
all 21865
all 21866
all 21867
all 21868
all 21869
all 21870
all 21871
all 21872
all 21873
all 21874
all 21875
all 21876
all 21877
all 21878
all 21879
+ 15784 91
+ 8281 21881
+ 80 21882
+ 15790 91
+ 8908 21884
+ 101 21885
= 21883 21886
+ 114 15796
+ 21888 91
+ 7203 21889
+ 111 21890
+ 124 15796
+ 21892 91
+ 7737 21893
+ 121 21894
= 21891 21895
imp 21896 46
imp 21887 21897
imp 21898 46
+ 15796 124
+ 8281 21900
+ 143 21901
+ 15796 114
+ 8908 21903
+ 153 21904
= 21902 21905
+ 91 15784
+ 21907 124
+ 7203 21908
+ 159 21909
+ 91 15790
+ 21911 114
+ 7737 21912
+ 165 21913
= 21910 21914
imp 21915 46
imp 21906 21916
imp 21917 46
+ 15790 114
+ 8281 21919
+ 184 21920
+ 15784 124
+ 8908 21922
+ 194 21923
= 21921 21924
+ 124 15790
+ 21926 114
+ 7203 21927
+ 200 21928
+ 114 15784
+ 21930 124
+ 7737 21931
+ 206 21932
= 21929 21933
imp 21934 46
imp 21925 21935
imp 21936 46
imp 21937 797
imp 21938 46
imp 21939 46
imp 21918 21940
imp 21941 46
imp 21942 46
imp 21899 21943
imp 21944 46
imp 21945 1725
imp 61 21946
all 21947
all 21948
all 21949
all 21950
all 21951
all 21952
all 21953
all 21954
all 21955
all 21956
all 21957
all 21958
all 21959
all 21960
all 21961
all 21962
all 21963
all 21964
all 21965
all 21966
all 21967
all 21968
all 21969
all 21970
all 21971
all 21972
all 21973
all 21974
all 21975
+ 15889 85
+ 21977 91
+ 8908 21978
+ 80 21979
+ 15894 104
+ 21981 91
+ 9523 21982
+ 101 21983
= 21980 21984
+ 15889 104
+ 114 21986
+ 21987 91
+ 7737 21988
+ 111 21989
+ 124 21986
+ 21991 91
+ 8281 21992
+ 121 21993
= 21990 21994
imp 21995 46
imp 21985 21996
imp 21997 46
+ 21986 124
+ 8908 21999
+ 143 22000
+ 21986 114
+ 9523 22002
+ 153 22003
= 22001 22004
+ 91 21977
+ 22006 124
+ 7737 22007
+ 159 22008
+ 91 21981
+ 22010 114
+ 8281 22011
+ 165 22012
= 22009 22013
imp 22014 46
imp 22005 22015
imp 22016 46
+ 21981 114
+ 8908 22018
+ 184 22019
+ 21977 124
+ 9523 22021
+ 194 22022
= 22020 22023
+ 124 21981
+ 22025 114
+ 7737 22026
+ 200 22027
+ 114 21977
+ 22029 124
+ 8281 22030
+ 206 22031
= 22028 22032
imp 22033 46
imp 22024 22034
imp 22035 46
imp 22036 797
imp 22037 46
imp 22038 46
imp 22017 22039
imp 22040 46
imp 22041 46
imp 21998 22042
imp 22043 46
imp 22044 1725
imp 61 22045
all 22046
all 22047
all 22048
all 22049
all 22050
all 22051
all 22052
all 22053
all 22054
all 22055
all 22056
all 22057
all 22058
all 22059
all 22060
all 22061
all 22062
all 22063
all 22064
all 22065
all 22066
all 22067
all 22068
all 22069
all 22070
all 22071
all 22072
all 22073
all 22074
all 22075
+ 9523 92
+ 80 22077
+ 10123 106
+ 101 22079
= 22078 22080
+ 8281 117
+ 111 22082
+ 8908 126
+ 121 22084
= 22083 22085
imp 22086 46
imp 22081 22087
imp 22088 46
+ 9523 144
+ 143 22090
+ 10123 154
+ 153 22092
= 22091 22093
+ 8281 161
+ 159 22095
+ 8908 167
+ 165 22097
= 22096 22098
imp 22099 46
imp 22094 22100
imp 22101 46
+ 9523 185
+ 184 22103
+ 10123 195
+ 194 22105
= 22104 22106
+ 8281 202
+ 200 22108
+ 8908 208
+ 206 22110
= 22109 22111
imp 22112 46
imp 22107 22113
imp 22114 46
imp 22115 797
imp 22116 46
imp 22117 46
imp 22102 22118
imp 22119 46
imp 22120 46
imp 22089 22121
imp 22122 46
imp 22123 1725
imp 61 22124
all 22125
all 22126
all 22127
all 22128
all 22129
all 22130
all 22131
all 22132
all 22133
all 22134
all 22135
all 22136
all 22137
all 22138
all 22139
all 22140
all 22141
all 22142
all 22143
all 22144
all 22145
all 22146
all 22147
all 22148
all 22149
all 22150
all 22151
all 22152
all 22153
all 22154
all 22155
+ 10123 92
+ 80 22157
+ 10699 106
+ 101 22159
= 22158 22160
+ 9523 126
+ 121 22162
= 119 22163
imp 22164 46
imp 22161 22165
imp 22166 46
+ 10123 144
+ 143 22168
+ 10699 154
+ 153 22170
= 22169 22171
+ 9523 167
+ 165 22173
= 163 22174
imp 22175 46
imp 22172 22176
imp 22177 46
+ 10123 185
+ 184 22179
+ 10699 195
+ 194 22181
= 22180 22182
+ 9523 208
+ 206 22184
= 204 22185
imp 22186 46
imp 22183 22187
imp 22188 46
imp 22189 797
imp 22190 46
imp 22191 46
imp 22178 22192
imp 22193 46
imp 22194 46
imp 22167 22195
imp 22196 46
imp 22197 1725
imp 61 22198
all 22199
all 22200
all 22201
all 22202
all 22203
all 22204
all 22205
all 22206
all 22207
all 22208
all 22209
all 22210
all 22211
all 22212
all 22213
all 22214
all 22215
all 22216
all 22217
all 22218
all 22219
all 22220
all 22221
all 22222
all 22223
all 22224
all 22225
all 22226
all 22227
all 22228
all 22229
all 22230
+ 10699 92
+ 80 22232
+ 11286 106
+ 101 22234
= 22233 22235
imp 22236 130
imp 22237 46
+ 10699 144
+ 143 22239
+ 11286 154
+ 153 22241
= 22240 22242
imp 22243 171
imp 22244 46
+ 10699 185
+ 184 22246
+ 11286 195
+ 194 22248
= 22247 22249
imp 22250 212
imp 22251 46
imp 22252 797
imp 22253 46
imp 22254 46
imp 22245 22255
imp 22256 46
imp 22257 46
imp 22238 22258
imp 22259 46
imp 22260 1725
imp 61 22261
all 22262
all 22263
all 22264
all 22265
all 22266
all 22267
all 22268
all 22269
all 22270
all 22271
all 22272
all 22273
all 22274
all 22275
all 22276
all 22277
all 22278
all 22279
all 22280
all 22281
all 22282
all 22283
all 22284
all 22285
all 22286
all 22287
all 22288
all 22289
all 22290
all 22291
all 22292
all 22293
all 22294
+ 11850 106
+ 101 22296
= 94 22297
imp 22298 130
imp 22299 46
+ 11850 154
+ 153 22301
= 146 22302
imp 22303 171
imp 22304 46
+ 11850 195
+ 194 22306
= 187 22307
imp 22308 212
imp 22309 46
imp 22310 797
imp 22311 46
imp 22312 46
imp 22305 22313
imp 22314 46
imp 22315 46
imp 22300 22316
imp 22317 46
imp 22318 1725
imp 61 22319
all 22320
all 22321
all 22322
all 22323
all 22324
all 22325
all 22326
all 22327
all 22328
all 22329
all 22330
all 22331
all 22332
all 22333
all 22334
all 22335
all 22336
all 22337
all 22338
all 22339
all 22340
all 22341
all 22342
all 22343
all 22344
all 22345
all 22346
all 22347
all 22348
all 22349
all 22350
all 22351
all 22352
all 22353
mp 1763 16388 16388
spec 1762 811 22355
spec 22354 102 22356
spec 22295 81 22357
spec 22231 122 22358
spec 22156 112 22359
spec 22076 82 22360
spec 21976 84 22361
spec 21880 87 22362
spec 21782 89 22363
spec 21718 0 22364
spec 21648 3 22365
spec 21578 10 22366
spec 21506 7 22367
spec 21434 380 22368
spec 21307 378 22369
spec 21189 383 22370
spec 21064 385 22371
spec 20981 62 22372
spec 20652 72 22373
spec 20332 75 22374
spec 19999 77 22375
spec 19691 133 22376
spec 19273 135 22377
spec 18869 138 22378
spec 18446 140 22379
spec 18127 174 22380
spec 17756 176 22381
spec 17399 179 22382
spec 17028 181 22383
spec 16984 215 22384
spec 16875 217 22385
spec 16776 220 22386
spec 16666 222 22387
spec 16611 1 22388
spec 16548 4 22389
spec 16490 8 22390
mp 1809 22391 16388
mp 2351 22392 16388
mp 2513 16432 22393
intro 22394
intro 22395
intro 22396
intro 22397
gen 22398
gen 22399
gen 22400
gen 22401
gen 22402
gen 22403
gen 22404
gen 22405
gen 22406
gen 22407
gen 22408
gen 22409
gen 22410
gen 22411
gen 22412
gen 22413
gen 22414
gen 22415
gen 22416
gen 22417
gen 22418
gen 22419
gen 22420
gen 22421
gen 22422
gen 22423
gen 22424
gen 22425
gen 22426
gen 22427
gen 22428
gen 22429
gen 22430
gen 22431
gen 22432
gen 22433
gen 22434
intro 22435
intro 22436
intro 22437
intro 16388
mp 3130 22438 22439
intro 22440
mp 1764 22441 22439"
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
