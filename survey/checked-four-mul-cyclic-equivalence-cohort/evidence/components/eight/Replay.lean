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
v n4
v n3
* 4 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
s 5
+ 12 2
v n7
v n6
* 14 15
= 13 16
imp 17 8
all 18
imp 19 8
* 4 4
v n8
* 22 14
v n1
* 23 24
+ 21 25
* 23 2
+ 1 27
= 26 28
imp 29 8
all 30
imp 31 8
imp 32 8
all 33
imp 34 8
imp 35 8
imp 20 36
imp 37 8
imp 38 8
imp 20 39
imp 40 8
+ 4 25
= 42 28
imp 43 8
all 44
imp 45 8
imp 46 8
all 47
imp 48 8
imp 49 8
imp 50 8
imp 41 51
imp 52 8
v n2
s 54
+ 55 2
= 56 16
imp 57 8
all 58
imp 59 8
* 5 5
+ 61 25
= 62 28
imp 63 8
all 64
imp 65 8
imp 66 8
all 67
imp 68 8
imp 69 8
imp 60 70
imp 71 8
imp 72 8
imp 60 73
imp 74 8
+ 5 25
= 76 28
imp 77 8
all 78
imp 79 8
imp 80 8
all 81
imp 82 8
imp 83 8
imp 84 8
imp 75 85
imp 86 8
s 24
+ 88 2
= 89 16
imp 90 8
all 91
imp 92 8
* 54 54
+ 94 25
= 95 28
imp 96 8
all 97
imp 98 8
imp 99 8
all 100
imp 101 8
imp 102 8
imp 93 103
imp 104 8
imp 105 8
imp 93 106
imp 107 8
+ 54 25
= 109 28
imp 110 8
all 111
imp 112 8
imp 113 8
all 114
imp 115 8
imp 116 8
imp 117 8
imp 108 118
imp 119 8
+ 5 27
= 42 121
imp 122 8
all 123
imp 124 8
imp 125 8
all 126
imp 127 8
imp 128 8
+ 54 27
= 42 130
imp 131 8
all 132
imp 133 8
imp 134 8
all 135
imp 136 8
imp 137 8
= 76 130
imp 139 8
all 140
imp 141 8
imp 142 8
all 143
imp 144 8
imp 145 8
imp 146 8
imp 138 147
imp 148 8
imp 149 8
imp 129 150
imp 151 8
imp 152 8
imp 120 153
imp 154 8
imp 155 8
imp 87 156
imp 157 8
imp 158 8
imp 53 159
imp 160 8
imp 161 8
all 162
imp 163 8
imp 164 8
all 165
imp 166 8
imp 167 8
all 168
imp 169 8
= 56 6
imp 171 8
all 172
imp 173 8
= 89 6
imp 175 8
all 176
imp 177 8
* 5 54
v n5
* 180 4
* 181 24
+ 179 182
* 181 2
+ 1 184
= 183 185
imp 186 8
all 187
imp 188 8
imp 189 8
all 190
imp 191 8
imp 192 8
imp 178 193
imp 194 8
imp 195 8
imp 174 196
imp 197 8
= 89 181
imp 199 8
all 200
imp 201 8
* 15 180
* 203 24
+ 94 204
* 203 2
+ 1 206
= 205 207
imp 208 8
all 209
imp 210 8
imp 211 8
all 212
imp 213 8
imp 214 8
imp 202 215
imp 216 8
imp 217 8
imp 202 218
imp 219 8
s 1
+ 221 2
* 1 24
s 223
= 222 224
imp 225 8
all 226
imp 227 8
* 2 224
+ 229 1
= 54 230
imp 231 8
all 232
imp 233 8
imp 234 8
imp 228 235
imp 236 8
= 56 15
imp 238 8
all 239
imp 240 8
* 55 5
s 242
= 89 243
imp 244 8
all 245
imp 246 8
* 2 243
+ 248 24
= 4 249
imp 250 8
all 251
imp 252 8
imp 253 8
imp 247 254
imp 255 8
v n9
* 24 257
s 258
+ 259 2
s 55
* 261 5
s 262
= 260 263
imp 264 8
all 265
imp 266 8
* 2 263
+ 268 258
= 4 269
imp 270 8
all 271
imp 272 8
imp 273 8
imp 267 274
imp 275 8
imp 256 276
imp 241 277
all 278
all 279
s 4
* 281 24
s 282
= 13 283
imp 284 8
all 285
imp 286 8
* 2 283
+ 288 5
= 54 289
imp 290 8
all 291
imp 292 8
imp 293 8
imp 287 294
imp 295 8
imp 296 8
imp 280 297
imp 298 8
imp 299 8
imp 237 300
imp 301 8
imp 302 8
all 303
imp 304 8
imp 305 8
all 306
imp 307 8
+ 4 27
= 109 309
imp 310 8
all 311
imp 312 8
imp 313 8
all 314
imp 315 8
imp 316 8
imp 308 317
* 24 22
s 319
+ 320 2
= 321 263
imp 322 8
all 323
imp 324 8
+ 268 319
= 4 326
imp 327 8
all 328
imp 329 8
imp 330 8
imp 325 331
imp 332 8
imp 256 333
imp 241 334
all 335
all 336
imp 337 297
imp 338 8
imp 339 8
imp 237 340
imp 341 8
imp 342 8
all 343
imp 344 8
imp 345 8
all 346
imp 347 8
imp 348 317
imp 349 8
imp 318 350
imp 351 8
all 352
all 353
imp 354 8
imp 220 355
imp 356 8
imp 357 8
all 358
imp 359 8
imp 198 360
imp 170 361
imp 11 362
all 363
all 364
all 365
all 366
s 221
s 368
s 369
s 370
s 371
s 372
* 373 281
= 13 374
imp 375 8
all 376
imp 377 8
s 180
* 373 379
* 380 24
+ 21 381
* 380 2
+ 1 383
= 382 384
imp 385 8
all 386
imp 387 8
imp 388 8
all 389
imp 390 8
imp 391 8
imp 378 392
imp 393 8
imp 394 8
imp 378 395
imp 396 8
+ 4 381
= 398 384
imp 399 8
all 400
imp 401 8
imp 402 8
all 403
imp 404 8
imp 405 8
imp 406 8
imp 397 407
imp 408 8
= 56 374
imp 410 8
all 411
imp 412 8
+ 61 381
= 414 384
imp 415 8
all 416
imp 417 8
imp 418 8
all 419
imp 420 8
imp 421 8
imp 413 422
imp 423 8
imp 424 8
imp 413 425
imp 426 8
+ 5 381
= 428 384
imp 429 8
all 430
imp 431 8
imp 432 8
all 433
imp 434 8
imp 435 8
imp 436 8
imp 427 437
imp 438 8
= 89 374
imp 440 8
all 441
imp 442 8
+ 94 381
= 444 384
imp 445 8
all 446
imp 447 8
imp 448 8
all 449
imp 450 8
imp 451 8
imp 443 452
imp 453 8
imp 454 8
imp 443 455
imp 456 8
+ 54 381
= 458 384
imp 459 8
all 460
imp 461 8
imp 462 8
all 463
imp 464 8
imp 465 8
imp 466 8
imp 457 467
imp 468 8
+ 5 383
= 398 470
imp 471 8
all 472
imp 473 8
imp 474 8
all 475
imp 476 8
imp 477 8
+ 54 383
= 398 479
imp 480 8
all 481
imp 482 8
imp 483 8
all 484
imp 485 8
imp 486 8
= 428 479
imp 488 8
all 489
imp 490 8
imp 491 8
all 492
imp 493 8
imp 494 8
imp 495 8
imp 487 496
imp 497 8
imp 498 8
imp 478 499
imp 500 8
imp 501 8
imp 469 502
imp 503 8
imp 504 8
imp 439 505
imp 506 8
imp 507 8
imp 409 508
imp 509 8
imp 510 8
all 511
imp 512 8
imp 513 8
all 514
imp 515 8
imp 516 8
all 517
imp 518 8
all 519
* 373 12
= 56 521
imp 522 8
all 523
imp 524 8
= 89 521
imp 526 8
all 527
imp 528 8
* 374 24
+ 179 530
* 374 2
+ 1 532
= 531 533
imp 534 8
all 535
imp 536 8
imp 537 8
all 538
imp 539 8
imp 540 8
imp 529 541
imp 542 8
imp 543 8
imp 525 544
imp 545 8
s 14
* 373 547
* 548 24
+ 54 549
* 548 2
+ 4 551
= 550 552
imp 553 8
all 554
imp 555 8
imp 556 8
all 557
imp 558 8
imp 559 8
imp 308 560
imp 348 560
imp 562 8
imp 561 563
imp 564 8
all 565
all 566
imp 567 8
imp 457 568
imp 569 8
imp 570 8
all 571
imp 572 8
imp 546 573
all 574
all 575
all 576
imp 520 577
imp 367 578"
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
* 0 1
= 36 0
all 37
s 0
* 1 39
= 40 1
all 41
* 39 1
= 43 1
all 44
* 6 1
* 5 1
+ 47 1
= 46 48
all 49
all 50
* 1 5
= 47 52
all 53
all 54
* 17 8
* 17 5
* 17 1
+ 57 58
= 56 59
all 60
all 61
all 62
* 18 1
+ 58 47
= 64 65
all 66
all 67
all 68
= 2 5
bot
imp 70 71
all 72
imp 73 71
all 74
= 5 1
= 25 5
imp 77 71
all 78
imp 79 71
imp 76 80
all 81
all 82
v n3
+ 84 1
= 85 17
imp 86 71
all 87
imp 88 71
= 85 5
imp 90 71
all 91
imp 92 71
imp 80 93
imp 89 94
all 95
all 96
all 97
v n4
+ 99 1
= 100 84
imp 101 71
all 102
imp 103 71
* 99 17
+ 105 1
* 84 5
= 106 107
imp 108 71
all 109
imp 110 71
imp 80 111
imp 104 112
all 113
all 114
all 115
all 116
s 17
+ 118 1
= 119 6
imp 120 71
all 121
imp 122 71
imp 80 123
all 124
all 125
+ 39 1
* 99 84
= 127 128
imp 129 71
all 130
imp 131 71
s 84
+ 133 1
v n7
v n6
* 135 136
= 134 137
imp 138 71
all 139
imp 140 71
* 99 99
v n8
* 143 135
* 144 5
+ 142 145
* 144 1
+ 39 147
= 146 148
imp 149 71
all 150
imp 151 71
imp 152 71
all 153
imp 154 71
imp 155 71
imp 141 156
imp 157 71
imp 158 71
imp 141 159
imp 160 71
+ 99 145
= 162 148
imp 163 71
all 164
imp 165 71
imp 166 71
all 167
imp 168 71
imp 169 71
imp 170 71
imp 161 171
imp 172 71
= 119 137
imp 174 71
all 175
imp 176 71
* 84 84
+ 178 145
= 179 148
imp 180 71
all 181
imp 182 71
imp 183 71
all 184
imp 185 71
imp 186 71
imp 177 187
imp 188 71
imp 189 71
imp 177 190
imp 191 71
+ 84 145
= 193 148
imp 194 71
all 195
imp 196 71
imp 197 71
all 198
imp 199 71
imp 200 71
imp 201 71
imp 192 202
imp 203 71
= 7 137
imp 205 71
all 206
imp 207 71
* 17 17
+ 209 145
= 210 148
imp 211 71
all 212
imp 213 71
imp 214 71
all 215
imp 216 71
imp 217 71
imp 208 218
imp 219 71
imp 220 71
imp 208 221
imp 222 71
+ 17 145
= 224 148
imp 225 71
all 226
imp 227 71
imp 228 71
all 229
imp 230 71
imp 231 71
imp 232 71
imp 223 233
imp 234 71
+ 84 147
= 162 236
imp 237 71
all 238
imp 239 71
imp 240 71
all 241
imp 242 71
imp 243 71
+ 17 147
= 162 245
imp 246 71
all 247
imp 248 71
imp 249 71
all 250
imp 251 71
imp 252 71
= 193 245
imp 254 71
all 255
imp 256 71
imp 257 71
all 258
imp 259 71
imp 260 71
imp 261 71
imp 253 262
imp 263 71
imp 264 71
imp 244 265
imp 266 71
imp 267 71
imp 235 268
imp 269 71
imp 270 71
imp 204 271
imp 272 71
imp 273 71
imp 173 274
imp 275 71
imp 276 71
all 277
imp 278 71
imp 279 71
all 280
imp 281 71
imp 282 71
all 283
imp 284 71
= 119 128
imp 286 71
all 287
imp 288 71
= 7 128
imp 290 71
all 291
imp 292 71
* 84 17
v n5
* 295 99
* 296 5
+ 294 297
* 296 1
+ 39 299
= 298 300
imp 301 71
all 302
imp 303 71
imp 304 71
all 305
imp 306 71
imp 307 71
imp 293 308
imp 309 71
imp 310 71
imp 289 311
imp 312 71
= 7 296
imp 314 71
all 315
imp 316 71
* 136 295
* 318 5
+ 209 319
* 318 1
+ 39 321
= 320 322
imp 323 71
all 324
imp 325 71
imp 326 71
all 327
imp 328 71
imp 329 71
imp 317 330
imp 331 71
imp 332 71
imp 317 333
imp 334 71
s 39
+ 336 1
* 39 5
s 338
= 337 339
imp 340 71
all 341
imp 342 71
* 1 339
+ 344 39
= 17 345
imp 346 71
all 347
imp 348 71
imp 349 71
imp 343 350
imp 351 71
= 119 136
imp 353 71
all 354
imp 355 71
* 118 84
s 357
= 7 358
imp 359 71
all 360
imp 361 71
* 1 358
+ 363 5
= 99 364
imp 365 71
all 366
imp 367 71
imp 368 71
imp 362 369
imp 370 71
v n9
* 5 372
s 373
+ 374 1
s 118
* 376 84
s 377
= 375 378
imp 379 71
all 380
imp 381 71
* 1 378
+ 383 373
= 99 384
imp 385 71
all 386
imp 387 71
imp 388 71
imp 382 389
imp 390 71
imp 371 391
imp 356 392
all 393
all 394
s 99
* 396 5
s 397
= 134 398
imp 399 71
all 400
imp 401 71
* 1 398
+ 403 84
= 17 404
imp 405 71
all 406
imp 407 71
imp 408 71
imp 402 409
imp 410 71
imp 411 71
imp 395 412
imp 413 71
imp 414 71
imp 352 415
imp 416 71
imp 417 71
all 418
imp 419 71
imp 420 71
all 421
imp 422 71
+ 99 147
= 224 424
imp 425 71
all 426
imp 427 71
imp 428 71
all 429
imp 430 71
imp 431 71
imp 423 432
* 5 143
s 434
+ 435 1
= 436 378
imp 437 71
all 438
imp 439 71
+ 383 434
= 99 441
imp 442 71
all 443
imp 444 71
imp 445 71
imp 440 446
imp 447 71
imp 371 448
imp 356 449
all 450
all 451
imp 452 412
imp 453 71
imp 454 71
imp 352 455
imp 456 71
imp 457 71
all 458
imp 459 71
imp 460 71
all 461
imp 462 71
imp 463 432
imp 464 71
imp 433 465
imp 466 71
all 467
all 468
imp 469 71
imp 335 470
imp 471 71
imp 472 71
all 473
imp 474 71
imp 313 475
imp 285 476
imp 132 477
all 478
all 479
all 480
all 481
s 336
s 483
s 484
s 485
s 486
s 487
* 488 396
= 134 489
imp 490 71
all 491
imp 492 71
s 295
* 488 494
* 495 5
+ 142 496
* 495 1
+ 39 498
= 497 499
imp 500 71
all 501
imp 502 71
imp 503 71
all 504
imp 505 71
imp 506 71
imp 493 507
imp 508 71
imp 509 71
imp 493 510
imp 511 71
+ 99 496
= 513 499
imp 514 71
all 515
imp 516 71
imp 517 71
all 518
imp 519 71
imp 520 71
imp 521 71
imp 512 522
imp 523 71
= 119 489
imp 525 71
all 526
imp 527 71
+ 178 496
= 529 499
imp 530 71
all 531
imp 532 71
imp 533 71
all 534
imp 535 71
imp 536 71
imp 528 537
imp 538 71
imp 539 71
imp 528 540
imp 541 71
+ 84 496
= 543 499
imp 544 71
all 545
imp 546 71
imp 547 71
all 548
imp 549 71
imp 550 71
imp 551 71
imp 542 552
imp 553 71
= 7 489
imp 555 71
all 556
imp 557 71
+ 209 496
= 559 499
imp 560 71
all 561
imp 562 71
imp 563 71
all 564
imp 565 71
imp 566 71
imp 558 567
imp 568 71
imp 569 71
imp 558 570
imp 571 71
+ 17 496
= 573 499
imp 574 71
all 575
imp 576 71
imp 577 71
all 578
imp 579 71
imp 580 71
imp 581 71
imp 572 582
imp 583 71
+ 84 498
= 513 585
imp 586 71
all 587
imp 588 71
imp 589 71
all 590
imp 591 71
imp 592 71
+ 17 498
= 513 594
imp 595 71
all 596
imp 597 71
imp 598 71
all 599
imp 600 71
imp 601 71
= 543 594
imp 603 71
all 604
imp 605 71
imp 606 71
all 607
imp 608 71
imp 609 71
imp 610 71
imp 602 611
imp 612 71
imp 613 71
imp 593 614
imp 615 71
imp 616 71
imp 584 617
imp 618 71
imp 619 71
imp 554 620
imp 621 71
imp 622 71
imp 524 623
imp 624 71
imp 625 71
all 626
imp 627 71
imp 628 71
all 629
imp 630 71
imp 631 71
all 632
imp 633 71
all 634
imp 635 478
imp 482 636
all 637
all 638
all 639
all 640
= 127 17
imp 642 71
all 643
imp 644 71
= 127 5
imp 646 71
all 647
imp 648 71
= 127 57
imp 650 71
all 651
imp 652 71
imp 649 653
imp 645 654
all 655
all 656
= 127 6
imp 658 71
all 659
imp 660 71
all 661
imp 635 634
imp 482 663
all 664
* 488 133
= 119 666
imp 667 71
all 668
imp 669 71
= 7 666
imp 671 71
all 672
imp 673 71
* 489 5
+ 294 675
* 489 1
+ 39 677
= 676 678
imp 679 71
all 680
imp 681 71
imp 682 71
all 683
imp 684 71
imp 685 71
imp 674 686
imp 687 71
imp 688 71
imp 670 689
imp 690 71
s 135
* 488 692
* 693 5
+ 17 694
* 693 1
+ 99 696
= 695 697
imp 698 71
all 699
imp 700 71
imp 701 71
all 702
imp 703 71
imp 704 71
imp 423 705
imp 463 705
imp 707 71
imp 706 708
imp 709 71
all 710
all 711
imp 712 71
imp 572 713
imp 714 71
imp 715 71
all 716
imp 717 71
imp 691 718
imp 635 719
imp 482 720
all 721
all 722
all 723
+ 105 496
= 725 499
imp 726 71
all 727
imp 728 71
imp 729 71
all 730
imp 731 71
imp 732 71
imp 558 733
imp 734 71
imp 735 71
imp 493 736
imp 737 71
= 7 495
imp 739 71
all 740
imp 741 71
s 136
* 488 743
* 744 5
+ 209 745
* 744 1
+ 39 747
= 746 748
imp 749 71
all 750
imp 751 71
imp 752 71
all 753
imp 754 71
imp 755 71
imp 742 756
imp 757 71
imp 758 71
imp 742 759
imp 760 71
v n10
* 5 762
s 763
+ 764 1
= 765 378
imp 766 71
all 767
imp 768 71
+ 383 763
= 99 770
imp 771 71
all 772
imp 773 71
imp 774 71
imp 769 775
imp 776 71
imp 371 777
imp 356 778
all 779
all 780
imp 781 412
imp 782 71
imp 783 71
imp 352 784
imp 785 71
imp 786 71
all 787
imp 788 71
imp 789 71
all 790
imp 791 71
s 143
* 488 793
* 794 5
+ 17 795
* 794 1
+ 99 797
= 796 798
imp 799 71
all 800
imp 801 71
imp 802 71
all 803
imp 804 71
imp 805 71
imp 792 806
imp 463 806
imp 808 71
imp 807 809
imp 810 71
all 811
all 812
imp 813 71
imp 761 814
imp 815 71
imp 816 71
all 817
imp 818 71
imp 738 819
imp 635 820
imp 482 821
= 119 495
imp 823 71
all 824
imp 825 71
+ 294 745
= 827 748
imp 828 71
all 829
imp 830 71
imp 831 71
all 832
imp 833 71
imp 834 71
imp 742 835
imp 836 71
imp 837 71
imp 826 838
imp 839 71
= 7 744
imp 841 71
all 842
imp 843 71
+ 209 694
+ 39 696
= 845 846
imp 847 71
all 848
imp 849 71
imp 850 71
all 851
imp 852 71
imp 853 71
imp 844 854
imp 855 71
imp 856 71
imp 844 857
imp 858 71
s 372
* 488 860
* 861 5
+ 17 862
* 861 1
+ 99 864
= 863 865
imp 866 71
all 867
imp 868 71
imp 869 71
all 870
imp 871 71
imp 872 71
imp 423 873
imp 463 873
imp 875 71
imp 874 876
imp 877 71
all 878
all 879
imp 880 71
imp 859 881
imp 882 71
imp 883 71
all 884
imp 885 71
imp 840 886
imp 635 887
imp 482 888
all 889
hyp
spec 723 17 891
spec 890 5 892
spec 822 1 893
mp 482 894 891
mp 635 895 891
gen 896
gen 897
gen 898
intro 899
intro 900
intro 901
= 7 17
imp 903 71
all 904
imp 905 71
+ 209 107
* 84 1
+ 39 908
= 907 909
imp 910 71
all 911
imp 912 71
imp 913 71
all 914
imp 915 71
imp 916 71
imp 906 917
imp 918 71
imp 919 71
imp 906 920
imp 921 71
* 295 5
+ 17 923
* 295 1
+ 99 925
= 924 926
imp 927 71
all 928
imp 929 71
imp 930 71
all 931
imp 932 71
imp 933 71
imp 792 934
imp 423 934
imp 936 71
imp 935 937
imp 938 71
all 939
all 940
imp 941 71
imp 922 942
imp 943 71
imp 944 71
all 945
imp 946 71
* 488 118
* 948 39
* 666 39
= 950 1
+ 17 17
+ 17 952
+ 17 953
+ 17 954
+ 17 955
+ 17 956
+ 17 957
+ 39 958
+ 39 959
+ 39 960
+ 39 961
+ 39 962
+ 39 963
+ 39 964
+ 39 965
= 1 666
= 666 1
+ 39 39
+ 39 969
+ 39 970
+ 39 971
+ 39 972
+ 39 973
+ 39 974
+ 39 17
* 975 976
+ 39 84
* 975 978
= 979 1
+ 39 957
+ 39 981
+ 39 982
+ 39 983
+ 39 984
+ 39 985
+ 39 986
+ 976 987
+ 84 84
+ 84 989
+ 84 990
+ 84 991
+ 84 992
+ 84 993
+ 39 994
+ 39 995
+ 39 996
+ 39 997
+ 39 998
+ 39 999
+ 39 1000
+ 978 1001
= 1002 1
+ 17 987
+ 39 1004
+ 84 1001
+ 39 1006
= 1007 127
= 1006 1
+ 17 986
+ 39 1010
+ 84 1000
+ 39 1012
= 1013 127
= 1012 1
+ 17 985
+ 39 1016
+ 84 999
+ 39 1018
= 1019 127
= 1018 1
+ 17 984
+ 39 1022
+ 84 998
+ 39 1024
= 1025 127
= 1024 1
+ 17 983
+ 39 1028
+ 84 997
+ 39 1030
= 1031 127
= 1030 1
+ 17 982
+ 39 1034
+ 84 996
+ 39 1036
= 1037 127
= 1036 1
+ 17 981
+ 39 1040
+ 84 995
+ 39 1042
= 1043 127
+ 84 127
+ 39 85
= 1045 1046
+ 99 8
+ 5 100
= 1048 1049
all 1050
spec 34 17 891
spec 1051 39 1052
spec 1047 957 1053
refl 1041
law 1055
subst 1044 1040 959 1054 1056
spec 1047 981 1053
subst 1039 1041 960 1057 1058
refl 1035
law 1060
subst 1038 1034 960 1059 1061
spec 1047 982 1053
subst 1033 1035 961 1062 1063
refl 1029
law 1065
subst 1032 1028 961 1064 1066
spec 1047 983 1053
subst 1027 1029 962 1067 1068
refl 1023
law 1070
subst 1026 1022 962 1069 1071
spec 1047 984 1053
subst 1021 1023 963 1072 1073
refl 1017
law 1075
subst 1020 1016 963 1074 1076
spec 1047 985 1053
subst 1015 1017 964 1077 1078
refl 1011
law 1080
subst 1014 1010 964 1079 1081
spec 1047 986 1053
subst 1009 1011 965 1082 1083
refl 1005
law 1085
subst 1008 1004 965 1084 1086
+ 978 1
= 1088 1046
+ 39 5
+ 1090 1
+ 39 8
= 1091 1092
all 1093
spec 23 39 891
spec 1094 17 1095
spec 1089 987 1096
subst 1003 1005 966 1087 1097
* 39 976
* 974 976
+ 1099 1100
* 39 978
* 974 978
+ 1102 1103
= 1104 1
+ 976 1100
+ 978 1103
= 1107 1088
= 1103 1
+ 39 956
+ 39 1110
+ 39 1111
+ 39 1112
+ 39 1113
+ 39 1114
+ 976 1115
+ 39 993
+ 39 1117
+ 39 1118
+ 39 1119
+ 39 1120
+ 39 1121
+ 978 1122
= 1123 1
+ 17 1115
+ 39 1125
+ 84 1122
+ 39 1127
= 1128 127
= 1127 1
+ 17 1114
+ 39 1131
+ 84 1121
+ 39 1133
= 1134 127
= 1133 1
+ 17 1113
+ 39 1137
+ 84 1120
+ 39 1139
= 1140 127
= 1139 1
+ 17 1112
+ 39 1143
+ 84 1119
+ 39 1145
= 1146 127
= 1145 1
+ 17 1111
+ 39 1149
+ 84 1118
+ 39 1151
= 1152 127
= 1151 1
+ 17 1110
+ 39 1155
+ 84 1117
+ 39 1157
= 1158 127
spec 1047 956 1053
refl 1156
law 1161
subst 1159 1155 981 1160 1162
spec 1047 1110 1053
subst 1154 1156 982 1163 1164
refl 1150
law 1166
subst 1153 1149 982 1165 1167
spec 1047 1111 1053
subst 1148 1150 983 1168 1169
refl 1144
law 1171
subst 1147 1143 983 1170 1172
spec 1047 1112 1053
subst 1142 1144 984 1173 1174
refl 1138
law 1176
subst 1141 1137 984 1175 1177
spec 1047 1113 1053
subst 1136 1138 985 1178 1179
refl 1132
law 1181
subst 1135 1131 985 1180 1182
spec 1047 1114 1053
subst 1130 1132 986 1183 1184
refl 1126
law 1186
subst 1129 1125 986 1185 1187
spec 1089 1115 1096
subst 1124 1126 987 1188 1189
* 973 976
+ 1099 1191
* 973 978
+ 1102 1193
= 1194 1
+ 976 1191
+ 978 1193
= 1197 1088
= 1193 1
+ 39 955
+ 39 1200
+ 39 1201
+ 39 1202
+ 39 1203
+ 976 1204
+ 39 992
+ 39 1206
+ 39 1207
+ 39 1208
+ 39 1209
+ 978 1210
= 1211 1
+ 17 1204
+ 39 1213
+ 84 1210
+ 39 1215
= 1216 127
= 1215 1
+ 17 1203
+ 39 1219
+ 84 1209
+ 39 1221
= 1222 127
= 1221 1
+ 17 1202
+ 39 1225
+ 84 1208
+ 39 1227
= 1228 127
= 1227 1
+ 17 1201
+ 39 1231
+ 84 1207
+ 39 1233
= 1234 127
= 1233 1
+ 17 1200
+ 39 1237
+ 84 1206
+ 39 1239
= 1240 127
spec 1047 955 1053
refl 1238
law 1243
subst 1241 1237 1110 1242 1244
spec 1047 1200 1053
subst 1236 1238 1111 1245 1246
refl 1232
law 1248
subst 1235 1231 1111 1247 1249
spec 1047 1201 1053
subst 1230 1232 1112 1250 1251
refl 1226
law 1253
subst 1229 1225 1112 1252 1254
spec 1047 1202 1053
subst 1224 1226 1113 1255 1256
refl 1220
law 1258
subst 1223 1219 1113 1257 1259
spec 1047 1203 1053
subst 1218 1220 1114 1260 1261
refl 1214
law 1263
subst 1217 1213 1114 1262 1264
spec 1089 1204 1096
subst 1212 1214 1115 1265 1266
* 972 976
+ 1099 1268
* 972 978
+ 1102 1270
= 1271 1
+ 976 1268
+ 978 1270
= 1274 1088
= 1270 1
+ 39 954
+ 39 1277
+ 39 1278
+ 39 1279
+ 976 1280
+ 39 991
+ 39 1282
+ 39 1283
+ 39 1284
+ 978 1285
= 1286 1
+ 17 1280
+ 39 1288
+ 84 1285
+ 39 1290
= 1291 127
= 1290 1
+ 17 1279
+ 39 1294
+ 84 1284
+ 39 1296
= 1297 127
= 1296 1
+ 17 1278
+ 39 1300
+ 84 1283
+ 39 1302
= 1303 127
= 1302 1
+ 17 1277
+ 39 1306
+ 84 1282
+ 39 1308
= 1309 127
spec 1047 954 1053
refl 1307
law 1312
subst 1310 1306 1200 1311 1313
spec 1047 1277 1053
subst 1305 1307 1201 1314 1315
refl 1301
law 1317
subst 1304 1300 1201 1316 1318
spec 1047 1278 1053
subst 1299 1301 1202 1319 1320
refl 1295
law 1322
subst 1298 1294 1202 1321 1323
spec 1047 1279 1053
subst 1293 1295 1203 1324 1325
refl 1289
law 1327
subst 1292 1288 1203 1326 1328
spec 1089 1280 1096
subst 1287 1289 1204 1329 1330
* 971 976
+ 1099 1332
* 971 978
+ 1102 1334
= 1335 1
+ 976 1332
+ 978 1334
= 1338 1088
= 1334 1
+ 39 953
+ 39 1341
+ 39 1342
+ 976 1343
+ 39 990
+ 39 1345
+ 39 1346
+ 978 1347
= 1348 1
+ 17 1343
+ 39 1350
+ 84 1347
+ 39 1352
= 1353 127
= 1352 1
+ 17 1342
+ 39 1356
+ 84 1346
+ 39 1358
= 1359 127
= 1358 1
+ 17 1341
+ 39 1362
+ 84 1345
+ 39 1364
= 1365 127
spec 1047 953 1053
refl 1363
law 1368
subst 1366 1362 1277 1367 1369
spec 1047 1341 1053
subst 1361 1363 1278 1370 1371
refl 1357
law 1373
subst 1360 1356 1278 1372 1374
spec 1047 1342 1053
subst 1355 1357 1279 1375 1376
refl 1351
law 1378
subst 1354 1350 1279 1377 1379
spec 1089 1343 1096
subst 1349 1351 1280 1380 1381
* 970 976
+ 1099 1383
* 970 978
+ 1102 1385
= 1386 1
+ 976 1383
+ 978 1385
= 1389 1088
= 1385 1
+ 39 952
+ 39 1392
+ 976 1393
+ 39 989
+ 39 1395
+ 978 1396
= 1397 1
+ 17 1393
+ 39 1399
+ 84 1396
+ 39 1401
= 1402 127
= 1401 1
+ 17 1392
+ 39 1405
+ 84 1395
+ 39 1407
= 1408 127
spec 1047 952 1053
refl 1406
law 1411
subst 1409 1405 1341 1410 1412
spec 1047 1392 1053
subst 1404 1406 1342 1413 1414
refl 1400
law 1416
subst 1403 1399 1342 1415 1417
spec 1089 1393 1096
subst 1398 1400 1343 1418 1419
* 969 976
+ 1099 1421
* 969 978
+ 1102 1423
= 1424 1
+ 976 1421
+ 978 1423
= 1427 1088
= 1423 1
+ 976 976
+ 978 978
= 1431 1
+ 17 976
+ 39 1433
+ 84 978
+ 39 1435
= 1436 127
spec 1047 17 1053
refl 1434
law 1439
subst 1437 1433 1392 1438 1440
spec 1089 976 1096
subst 1432 1434 1393 1441 1442
+ 1099 1099
+ 1102 1102
= 1445 1
+ 976 1099
+ 978 1102
= 1448 1088
= 1102 1
* 39 39
* 39 17
+ 1451 1452
* 39 84
+ 1451 1454
= 1455 1
+ 39 1452
+ 39 1454
= 1458 127
spec 44 17 891
refl 1457
law 1461
subst 1459 1452 17 1460 1462
+ 1 1454
= 1455 1464
spec 44 39 891
refl 1453
law 1467
subst 1465 1451 39 1466 1468
subst 1456 1457 976 1463 1469
* 39 127
+ 1451 43
= 1471 1472
* 39 8
+ 338 43
= 1474 1475
all 1476
spec 62 39 891
spec 1477 39 1478
spec 1473 17 1479
subst 1450 1453 976 1470 1480
refl 1447
law 1482
subst 1449 1099 976 1481 1483
+ 1 1102
= 1445 1485
refl 1444
law 1487
subst 1486 1099 976 1481 1488
subst 1446 1447 1430 1484 1489
* 969 1
+ 43 43
= 1491 1492
* 1090 1
+ 43 47
= 1494 1495
all 1496
spec 68 39 891
spec 1497 39 1498
spec 1493 976 1499
subst 1429 1444 1430 1490 1500
subst 1429 1430 1393 1443 1501
refl 1426
law 1503
subst 1428 1421 1393 1502 1504
+ 1 1423
= 1424 1506
refl 1422
law 1508
subst 1507 1099 976 1481 1509
subst 1425 1426 1394 1505 1510
* 970 1
+ 43 1491
= 1512 1513
spec 1497 969 1498
spec 1514 976 1515
subst 1391 1422 1394 1511 1516
subst 1391 1394 1343 1420 1517
refl 1388
law 1519
subst 1390 1383 1343 1518 1520
+ 1 1385
= 1386 1522
refl 1384
law 1524
subst 1523 1099 976 1481 1525
subst 1387 1388 1344 1521 1526
* 971 1
+ 43 1512
= 1528 1529
spec 1497 970 1498
spec 1530 976 1531
subst 1340 1384 1344 1527 1532
subst 1340 1344 1280 1382 1533
refl 1337
law 1535
subst 1339 1332 1280 1534 1536
+ 1 1334
= 1335 1538
refl 1333
law 1540
subst 1539 1099 976 1481 1541
subst 1336 1337 1281 1537 1542
* 972 1
+ 43 1528
= 1544 1545
spec 1497 971 1498
spec 1546 976 1547
subst 1276 1333 1281 1543 1548
subst 1276 1281 1204 1331 1549
refl 1273
law 1551
subst 1275 1268 1204 1550 1552
+ 1 1270
= 1271 1554
refl 1269
law 1556
subst 1555 1099 976 1481 1557
subst 1272 1273 1205 1553 1558
* 973 1
+ 43 1544
= 1560 1561
spec 1497 972 1498
spec 1562 976 1563
subst 1199 1269 1205 1559 1564
subst 1199 1205 1115 1267 1565
refl 1196
law 1567
subst 1198 1191 1115 1566 1568
+ 1 1193
= 1194 1570
refl 1192
law 1572
subst 1571 1099 976 1481 1573
subst 1195 1196 1116 1569 1574
* 974 1
+ 43 1560
= 1576 1577
spec 1497 973 1498
spec 1578 976 1579
subst 1109 1192 1116 1575 1580
subst 1109 1116 987 1190 1581
refl 1106
law 1583
subst 1108 1100 987 1582 1584
+ 1 1103
= 1104 1586
refl 1101
law 1588
subst 1587 1099 976 1481 1589
subst 1105 1106 988 1585 1590
* 975 1
+ 43 1576
= 1592 1593
spec 1497 974 1498
spec 1594 976 1595
subst 980 1101 988 1591 1596
subst 980 988 966 1098 1597
* 975 118
* 975 133
= 1600 1592
= 133 1
+ 17 39
+ 1 84
= 85 1604
spec 15 17 891
spec 1605 39 1606
+ 84 39
= 1 1608
= 1608 1
+ 17 0
s 1611
+ 84 0
s 1613
s 1
= 1614 1615
add0 17
law 1617
refl 1612
law 1619
subst 1616 1611 17 1618 1620
addS 17 0
law 1622
subst 1610 1612 118 1621 1623
refl 1603
law 1625
subst 1609 1603 118 1624 1626
subst 1602 1603 976 1607 1627
refl 1599
law 1629
subst 1601 118 976 1628 1630
* 1 133
= 666 1632
= 488 1
+ 974 39
= 1635 1
+ 973 39
+ 39 1637
= 1638 127
= 1637 1
+ 972 39
+ 39 1641
= 1642 127
= 1641 1
+ 971 39
+ 39 1645
= 1646 127
= 1645 1
+ 970 39
+ 39 1649
= 1650 127
= 1649 1
+ 969 39
+ 39 1653
= 1654 127
+ 969 1
+ 39 127
= 1656 1657
spec 1094 39 1095
spec 1658 39 1659
refl 1654
law 1661
subst 1655 1653 970 1660 1662
+ 970 1
+ 39 1656
= 1664 1665
spec 1094 969 1095
spec 1666 39 1667
subst 1652 1654 971 1663 1668
refl 1650
law 1670
subst 1651 1649 971 1669 1671
+ 971 1
+ 39 1664
= 1673 1674
spec 1094 970 1095
spec 1675 39 1676
subst 1648 1650 972 1672 1677
refl 1646
law 1679
subst 1647 1645 972 1678 1680
+ 972 1
+ 39 1673
= 1682 1683
spec 1094 971 1095
spec 1684 39 1685
subst 1644 1646 973 1681 1686
refl 1642
law 1688
subst 1643 1641 973 1687 1689
+ 973 1
+ 39 1682
= 1691 1692
spec 1094 972 1095
spec 1693 39 1694
subst 1640 1642 974 1690 1695
refl 1638
law 1697
subst 1639 1637 974 1696 1698
+ 974 1
+ 39 1691
= 1700 1701
spec 1094 973 1095
spec 1702 39 1703
subst 1636 1638 975 1699 1704
s 974
= 1 1635
+ 974 0
s 1708
= 1709 1615
add0 974
law 1711
refl 1709
law 1713
subst 1710 1708 974 1712 1714
addS 974 0
law 1716
subst 1636 1709 1706 1715 1717
refl 1635
law 1719
subst 1707 1635 1706 1718 1720
= 488 1615
= 487 1
s 973
= 1 1637
+ 973 0
s 1726
= 1727 1615
add0 973
law 1729
refl 1727
law 1731
subst 1728 1726 973 1730 1732
addS 973 0
law 1734
subst 1640 1727 1724 1733 1735
refl 1637
law 1737
subst 1725 1637 1724 1736 1738
= 487 1615
= 486 1
s 972
= 1 1641
+ 972 0
s 1744
= 1745 1615
add0 972
law 1747
refl 1745
law 1749
subst 1746 1744 972 1748 1750
addS 972 0
law 1752
subst 1644 1745 1742 1751 1753
refl 1641
law 1755
subst 1743 1641 1742 1754 1756
= 486 1615
= 485 1
s 971
= 1 1645
+ 971 0
s 1762
= 1763 1615
add0 971
law 1765
refl 1763
law 1767
subst 1764 1762 971 1766 1768
addS 971 0
law 1770
subst 1648 1763 1760 1769 1771
refl 1645
law 1773
subst 1761 1645 1760 1772 1774
= 485 1615
= 484 1
s 970
= 1 1649
+ 970 0
s 1780
= 1781 1615
add0 970
law 1783
refl 1781
law 1785
subst 1782 1780 970 1784 1786
addS 970 0
law 1788
subst 1652 1781 1778 1787 1789
refl 1649
law 1791
subst 1779 1649 1778 1790 1792
= 484 1615
= 483 1
s 969
= 1 1653
= 1653 1
+ 969 0
s 1799
= 1800 1615
add0 969
law 1802
refl 1800
law 1804
subst 1801 1799 969 1803 1805
addS 969 0
law 1807
subst 1798 1800 1796 1806 1808
refl 1653
law 1810
subst 1797 1653 1796 1809 1811
= 483 1615
= 1 969
= 969 1
+ 39 0
s 1816
= 1817 1615
add0 39
law 1819
refl 1817
law 1821
subst 1818 1816 39 1820 1822
addS 39 0
law 1824
subst 1815 1817 336 1823 1825
refl 969
law 1827
subst 1814 969 336 1826 1828
refl 483
law 1830
subst 1813 336 969 1829 1831
subst 1795 1796 1653 1812 1832
subst 1795 1653 970 1660 1833
refl 484
law 1835
subst 1794 483 970 1834 1836
subst 1777 1778 1649 1793 1837
subst 1777 1649 971 1669 1838
refl 485
law 1840
subst 1776 484 971 1839 1841
subst 1759 1760 1645 1775 1842
subst 1759 1645 972 1678 1843
refl 486
law 1845
subst 1758 485 972 1844 1846
subst 1741 1742 1641 1757 1847
subst 1741 1641 973 1687 1848
refl 487
law 1850
subst 1740 486 973 1849 1851
subst 1723 1724 1637 1739 1852
subst 1723 1637 974 1696 1853
refl 488
law 1855
subst 1722 487 974 1854 1856
subst 1634 1706 1635 1721 1857
subst 1634 1635 975 1705 1858
refl 948
law 1860
subst 1633 488 975 1859 1861
subst 968 1599 977 1631 1862
subst 968 977 966 1598 1863
subst 967 948 966 1864 1861
* 966 39
+ 84 994
+ 39 1867
+ 39 1868
+ 39 1869
+ 39 1870
+ 39 1871
+ 39 1872
+ 39 1873
+ 39 1874
* 1875 39
= 1876 1
* 965 39
+ 1451 1878
* 1874 39
+ 1451 1880
= 1881 1
+ 39 1878
+ 39 1880
= 1884 127
= 1880 1
* 964 39
+ 1451 1887
* 1873 39
+ 1451 1889
= 1890 1
+ 39 1887
+ 39 1889
= 1893 127
= 1889 1
* 963 39
+ 1451 1896
* 1872 39
+ 1451 1898
= 1899 1
+ 39 1896
+ 39 1898
= 1902 127
= 1898 1
* 962 39
+ 1451 1905
* 1871 39
+ 1451 1907
= 1908 1
+ 39 1905
+ 39 1907
= 1911 127
= 1907 1
* 961 39
+ 1451 1914
* 1870 39
+ 1451 1916
= 1917 1
+ 39 1914
+ 39 1916
= 1920 127
= 1916 1
* 960 39
+ 1451 1923
* 1869 39
+ 1451 1925
= 1926 1
+ 39 1923
+ 39 1925
= 1929 127
= 1925 1
* 959 39
+ 1451 1932
* 1868 39
+ 1451 1934
= 1935 1
+ 39 1932
+ 39 1934
= 1938 127
= 1934 1
* 958 39
+ 1451 1941
* 1867 39
+ 1451 1943
= 1944 1
+ 39 1941
+ 39 1943
= 1947 127
= 1943 1
* 17 39
* 957 39
+ 1950 1951
* 84 39
* 994 39
+ 1953 1954
= 1955 1
+ 17 1951
+ 84 1954
= 1958 85
= 1954 1
* 956 39
+ 1950 1961
* 993 39
+ 1953 1963
= 1964 1
+ 17 1961
+ 84 1963
= 1967 85
= 1963 1
* 955 39
+ 1950 1970
* 992 39
+ 1953 1972
= 1973 1
+ 17 1970
+ 84 1972
= 1976 85
= 1972 1
* 954 39
+ 1950 1979
* 991 39
+ 1953 1981
= 1982 1
+ 17 1979
+ 84 1981
= 1985 85
= 1981 1
* 953 39
+ 1950 1988
* 990 39
+ 1953 1990
= 1991 1
+ 17 1988
+ 84 1990
= 1994 85
= 1990 1
* 952 39
+ 1950 1997
* 989 39
+ 1953 1999
= 2000 1
+ 17 1997
+ 84 1999
= 2003 85
= 1999 1
+ 1950 1950
+ 1953 1953
= 2007 1
+ 17 1950
+ 84 1953
= 2010 85
spec 41 17 891
refl 2009
law 2013
subst 2011 1950 17 2012 2014
+ 1 1953
= 2007 2016
refl 2006
law 2018
subst 2017 1950 17 2012 2019
subst 2008 2009 952 2015 2020
* 989 1
+ 908 908
= 2022 2023
+ 99 5
* 2025 1
* 99 1
+ 2027 47
= 2026 2028
all 2029
spec 68 17 891
spec 2030 17 2031
spec 2024 39 2032
subst 2005 2006 952 2021 2033
refl 2002
law 2035
subst 2004 1997 952 2034 2036
+ 1 1999
= 2000 2038
refl 1998
law 2040
subst 2039 1950 17 2012 2041
subst 2001 2002 953 2037 2042
* 990 1
+ 908 2022
= 2044 2045
spec 2030 952 2031
spec 2046 39 2047
subst 1996 1998 953 2043 2048
refl 1993
law 2050
subst 1995 1988 953 2049 2051
+ 1 1990
= 1991 2053
refl 1989
law 2055
subst 2054 1950 17 2012 2056
subst 1992 1993 954 2052 2057
* 991 1
+ 908 2044
= 2059 2060
spec 2030 953 2031
spec 2061 39 2062
subst 1987 1989 954 2058 2063
refl 1984
law 2065
subst 1986 1979 954 2064 2066
+ 1 1981
= 1982 2068
refl 1980
law 2070
subst 2069 1950 17 2012 2071
subst 1983 1984 955 2067 2072
* 992 1
+ 908 2059
= 2074 2075
spec 2030 954 2031
spec 2076 39 2077
subst 1978 1980 955 2073 2078
refl 1975
law 2080
subst 1977 1970 955 2079 2081
+ 1 1972
= 1973 2083
refl 1971
law 2085
subst 2084 1950 17 2012 2086
subst 1974 1975 956 2082 2087
* 993 1
+ 908 2074
= 2089 2090
spec 2030 955 2031
spec 2091 39 2092
subst 1969 1971 956 2088 2093
refl 1966
law 2095
subst 1968 1961 956 2094 2096
+ 1 1963
= 1964 2098
refl 1962
law 2100
subst 2099 1950 17 2012 2101
subst 1965 1966 957 2097 2102
* 994 1
+ 908 2089
= 2104 2105
spec 2030 956 2031
spec 2106 39 2107
subst 1960 1962 957 2103 2108
refl 1957
law 2110
subst 1959 1951 957 2109 2111
+ 1 1954
= 1955 2113
refl 1952
law 2115
subst 2114 1950 17 2012 2116
subst 1956 1957 958 2112 2117
* 1867 1
+ 908 2104
= 2119 2120
spec 2030 957 2031
spec 2121 39 2122
subst 1949 1952 958 2118 2123
refl 1946
law 2125
subst 1948 1941 958 2124 2126
+ 1 1943
= 1944 2128
refl 1942
law 2130
subst 2129 1451 39 1466 2131
subst 1945 1946 959 2127 2132
* 1868 1
+ 43 2119
= 2134 2135
spec 1497 958 1498
spec 2136 39 2137
subst 1940 1942 959 2133 2138
refl 1937
law 2140
subst 1939 1932 959 2139 2141
+ 1 1934
= 1935 2143
refl 1933
law 2145
subst 2144 1451 39 1466 2146
subst 1936 1937 960 2142 2147
* 1869 1
+ 43 2134
= 2149 2150
spec 1497 959 1498
spec 2151 39 2152
subst 1931 1933 960 2148 2153
refl 1928
law 2155
subst 1930 1923 960 2154 2156
+ 1 1925
= 1926 2158
refl 1924
law 2160
subst 2159 1451 39 1466 2161
subst 1927 1928 961 2157 2162
* 1870 1
+ 43 2149
= 2164 2165
spec 1497 960 1498
spec 2166 39 2167
subst 1922 1924 961 2163 2168
refl 1919
law 2170
subst 1921 1914 961 2169 2171
+ 1 1916
= 1917 2173
refl 1915
law 2175
subst 2174 1451 39 1466 2176
subst 1918 1919 962 2172 2177
* 1871 1
+ 43 2164
= 2179 2180
spec 1497 961 1498
spec 2181 39 2182
subst 1913 1915 962 2178 2183
refl 1910
law 2185
subst 1912 1905 962 2184 2186
+ 1 1907
= 1908 2188
refl 1906
law 2190
subst 2189 1451 39 1466 2191
subst 1909 1910 963 2187 2192
* 1872 1
+ 43 2179
= 2194 2195
spec 1497 962 1498
spec 2196 39 2197
subst 1904 1906 963 2193 2198
refl 1901
law 2200
subst 1903 1896 963 2199 2201
+ 1 1898
= 1899 2203
refl 1897
law 2205
subst 2204 1451 39 1466 2206
subst 1900 1901 964 2202 2207
* 1873 1
+ 43 2194
= 2209 2210
spec 1497 963 1498
spec 2211 39 2212
subst 1895 1897 964 2208 2213
refl 1892
law 2215
subst 1894 1887 964 2214 2216
+ 1 1889
= 1890 2218
refl 1888
law 2220
subst 2219 1451 39 1466 2221
subst 1891 1892 965 2217 2222
* 1874 1
+ 43 2209
= 2224 2225
spec 1497 964 1498
spec 2226 39 2227
subst 1886 1888 965 2223 2228
refl 1883
law 2230
subst 1885 1878 965 2229 2231
+ 1 1880
= 1881 2233
refl 1879
law 2235
subst 2234 1451 39 1466 2236
subst 1882 1883 966 2232 2237
* 1875 1
+ 43 2224
= 2239 2240
spec 1497 965 1498
spec 2241 39 2242
subst 1877 1879 966 2238 2243
= 950 40
refl 949
law 2246
subst 2245 948 966 1864 2247
subst 951 1866 966 2244 2248
subst 951 966 948 1865 2249
= 119 950
imp 2251 71
all 2252
imp 2253 71
= 7 950
imp 2255 71
all 2256
imp 2257 71
* 489 39
* 2259 5
+ 294 2260
* 2259 1
+ 39 2262
= 2261 2263
imp 2264 71
all 2265
imp 2266 71
imp 2267 71
all 2268
imp 2269 71
imp 2270 71
imp 2258 2271
imp 2272 71
imp 2273 71
imp 2254 2274
imp 2275 71
* 744 39
= 134 2277
imp 2278 71
all 2279
imp 2280 71
* 693 39
* 2282 5
+ 142 2283
* 2282 1
+ 39 2285
= 2284 2286
imp 2287 71
all 2288
imp 2289 71
imp 2290 71
all 2291
imp 2292 71
imp 2293 71
imp 2281 2294
imp 2295 71
imp 2296 71
imp 2281 2297
imp 2298 71
+ 99 2283
= 2300 2286
imp 2301 71
all 2302
imp 2303 71
imp 2304 71
all 2305
imp 2306 71
imp 2307 71
imp 2308 71
imp 2299 2309
imp 2310 71
= 119 2277
imp 2312 71
all 2313
imp 2314 71
+ 178 2283
= 2316 2286
imp 2317 71
all 2318
imp 2319 71
imp 2320 71
all 2321
imp 2322 71
imp 2323 71
imp 2315 2324
imp 2325 71
imp 2326 71
imp 2315 2327
imp 2328 71
+ 84 2283
= 2330 2286
imp 2331 71
all 2332
imp 2333 71
imp 2334 71
all 2335
imp 2336 71
imp 2337 71
imp 2338 71
imp 2329 2339
imp 2340 71
= 7 2277
imp 2342 71
all 2343
imp 2344 71
+ 209 2283
= 2346 2286
imp 2347 71
all 2348
imp 2349 71
imp 2350 71
all 2351
imp 2352 71
imp 2353 71
imp 2345 2354
imp 2355 71
imp 2356 71
imp 2345 2357
imp 2358 71
+ 17 2283
= 2360 2286
imp 2361 71
all 2362
imp 2363 71
imp 2364 71
all 2365
imp 2366 71
imp 2367 71
imp 2368 71
imp 2359 2369
imp 2370 71
+ 84 2285
= 2300 2372
imp 2373 71
all 2374
imp 2375 71
imp 2376 71
all 2377
imp 2378 71
imp 2379 71
+ 17 2285
= 2300 2381
imp 2382 71
all 2383
imp 2384 71
imp 2385 71
all 2386
imp 2387 71
imp 2388 71
= 2330 2381
imp 2390 71
all 2391
imp 2392 71
imp 2393 71
all 2394
imp 2395 71
imp 2396 71
imp 2397 71
imp 2389 2398
imp 2399 71
imp 2400 71
imp 2380 2401
imp 2402 71
imp 2403 71
imp 2371 2404
imp 2405 71
imp 2406 71
imp 2341 2407
imp 2408 71
imp 2409 71
imp 2311 2410
imp 2411 71
imp 2412 71
all 2413
imp 2414 71
imp 2415 71
all 2416
imp 2417 71
imp 2418 71
all 2419
imp 2420 71
= 127 950
imp 2422 71
all 2423
imp 2424 71
= 127 2259
imp 2426 71
all 2427
imp 2428 71
= 134 2282
imp 2430 71
all 2431
imp 2432 71
* 794 39
* 2434 5
+ 142 2435
* 2434 1
+ 39 2437
= 2436 2438
imp 2439 71
all 2440
imp 2441 71
imp 2442 71
all 2443
imp 2444 71
imp 2445 71
imp 2433 2446
imp 2447 71
imp 2448 71
imp 2433 2449
imp 2450 71
+ 99 2435
= 2452 2438
imp 2453 71
all 2454
imp 2455 71
imp 2456 71
all 2457
imp 2458 71
imp 2459 71
imp 2460 71
imp 2451 2461
imp 2462 71
= 119 2282
imp 2464 71
all 2465
imp 2466 71
+ 178 2435
= 2468 2438
imp 2469 71
all 2470
imp 2471 71
imp 2472 71
all 2473
imp 2474 71
imp 2475 71
imp 2467 2476
imp 2477 71
imp 2478 71
imp 2467 2479
imp 2480 71
+ 84 2435
= 2482 2438
imp 2483 71
all 2484
imp 2485 71
imp 2486 71
all 2487
imp 2488 71
imp 2489 71
imp 2490 71
imp 2481 2491
imp 2492 71
= 7 2282
imp 2494 71
all 2495
imp 2496 71
+ 209 2435
= 2498 2438
imp 2499 71
all 2500
imp 2501 71
imp 2502 71
all 2503
imp 2504 71
imp 2505 71
imp 2497 2506
imp 2507 71
imp 2508 71
imp 2497 2509
imp 2510 71
+ 17 2435
= 2512 2438
imp 2513 71
all 2514
imp 2515 71
imp 2516 71
all 2517
imp 2518 71
imp 2519 71
imp 2520 71
imp 2511 2521
imp 2522 71
+ 84 2437
= 2452 2524
imp 2525 71
all 2526
imp 2527 71
imp 2528 71
all 2529
imp 2530 71
imp 2531 71
+ 17 2437
= 2452 2533
imp 2534 71
all 2535
imp 2536 71
imp 2537 71
all 2538
imp 2539 71
imp 2540 71
= 2482 2533
imp 2542 71
all 2543
imp 2544 71
imp 2545 71
all 2546
imp 2547 71
imp 2548 71
imp 2549 71
imp 2541 2550
imp 2551 71
imp 2552 71
imp 2532 2553
imp 2554 71
imp 2555 71
imp 2523 2556
imp 2557 71
imp 2558 71
imp 2493 2559
imp 2560 71
imp 2561 71
imp 2463 2562
imp 2563 71
imp 2564 71
all 2565
imp 2566 71
imp 2567 71
all 2568
imp 2569 71
imp 2570 71
all 2571
imp 2572 71
= 134 2259
imp 2574 71
all 2575
imp 2576 71
= 7 2259
imp 2578 71
all 2579
imp 2580 71
* 495 39
* 2582 5
+ 105 2583
* 2582 1
+ 39 2585
= 2584 2586
imp 2587 71
all 2588
imp 2589 71
imp 2590 71
all 2591
imp 2592 71
imp 2593 71
imp 2581 2594
imp 2595 71
imp 2596 71
imp 2577 2597
imp 2598 71
= 7 2582
imp 2600 71
all 2601
imp 2602 71
* 2277 5
+ 209 2604
* 2277 1
+ 39 2606
= 2605 2607
imp 2608 71
all 2609
imp 2610 71
imp 2611 71
all 2612
imp 2613 71
imp 2614 71
imp 2603 2615
imp 2616 71
imp 2617 71
imp 2603 2618
imp 2619 71
+ 99 2437
= 2512 2621
imp 2622 71
all 2623
imp 2624 71
imp 2625 71
all 2626
imp 2627 71
imp 2628 71
imp 792 2629
imp 463 2629
imp 2631 71
imp 2630 2632
imp 2633 71
all 2634
all 2635
imp 2636 71
imp 2620 2637
imp 2638 71
imp 2639 71
all 2640
imp 2641 71
imp 2599 2642
imp 2573 2643
imp 2429 2644
imp 635 2645
imp 482 2646
= 127 2582
imp 2648 71
all 2649
imp 2650 71
= 134 2434
imp 2652 71
all 2653
imp 2654 71
* 861 39
* 2656 5
+ 142 2657
* 2656 1
+ 39 2659
= 2658 2660
imp 2661 71
all 2662
imp 2663 71
imp 2664 71
all 2665
imp 2666 71
imp 2667 71
imp 2655 2668
imp 2669 71
imp 2670 71
imp 2655 2671
imp 2672 71
+ 99 2657
= 2674 2660
imp 2675 71
all 2676
imp 2677 71
imp 2678 71
all 2679
imp 2680 71
imp 2681 71
imp 2682 71
imp 2673 2683
imp 2684 71
= 119 2434
imp 2686 71
all 2687
imp 2688 71
+ 178 2657
= 2690 2660
imp 2691 71
all 2692
imp 2693 71
imp 2694 71
all 2695
imp 2696 71
imp 2697 71
imp 2689 2698
imp 2699 71
imp 2700 71
imp 2689 2701
imp 2702 71
+ 84 2657
= 2704 2660
imp 2705 71
all 2706
imp 2707 71
imp 2708 71
all 2709
imp 2710 71
imp 2711 71
imp 2712 71
imp 2703 2713
imp 2714 71
= 7 2434
imp 2716 71
all 2717
imp 2718 71
+ 209 2657
= 2720 2660
imp 2721 71
all 2722
imp 2723 71
imp 2724 71
all 2725
imp 2726 71
imp 2727 71
imp 2719 2728
imp 2729 71
imp 2730 71
imp 2719 2731
imp 2732 71
+ 17 2657
= 2734 2660
imp 2735 71
all 2736
imp 2737 71
imp 2738 71
all 2739
imp 2740 71
imp 2741 71
imp 2742 71
imp 2733 2743
imp 2744 71
+ 84 2659
= 2674 2746
imp 2747 71
all 2748
imp 2749 71
imp 2750 71
all 2751
imp 2752 71
imp 2753 71
+ 17 2659
= 2674 2755
imp 2756 71
all 2757
imp 2758 71
imp 2759 71
all 2760
imp 2761 71
imp 2762 71
= 2704 2755
imp 2764 71
all 2765
imp 2766 71
imp 2767 71
all 2768
imp 2769 71
imp 2770 71
imp 2771 71
imp 2763 2772
imp 2773 71
imp 2774 71
imp 2754 2775
imp 2776 71
imp 2777 71
imp 2745 2778
imp 2779 71
imp 2780 71
imp 2715 2781
imp 2782 71
imp 2783 71
imp 2685 2784
imp 2785 71
imp 2786 71
all 2787
imp 2788 71
imp 2789 71
all 2790
imp 2791 71
imp 2792 71
all 2793
imp 2794 71
= 119 2582
imp 2796 71
all 2797
imp 2798 71
+ 294 2604
= 2800 2607
imp 2801 71
all 2802
imp 2803 71
imp 2804 71
all 2805
imp 2806 71
imp 2807 71
imp 2603 2808
imp 2809 71
imp 2810 71
imp 2799 2811
imp 2812 71
+ 99 2659
= 2734 2814
imp 2815 71
all 2816
imp 2817 71
imp 2818 71
all 2819
imp 2820 71
imp 2821 71
imp 423 2822
imp 463 2822
imp 2824 71
imp 2823 2825
imp 2826 71
all 2827
all 2828
imp 2829 71
imp 2359 2830
imp 2831 71
imp 2832 71
all 2833
imp 2834 71
imp 2813 2835
imp 2795 2836
imp 2651 2837
imp 635 2838
imp 482 2839
all 2840
* 744 84
= 127 2842
imp 2843 71
all 2844
imp 2845 71
* 861 136
= 134 2847
imp 2848 71
all 2849
imp 2850 71
s 762
* 488 2852
* 2853 135
* 2854 5
+ 142 2855
* 2854 1
+ 39 2857
= 2856 2858
imp 2859 71
all 2860
imp 2861 71
imp 2862 71
all 2863
imp 2864 71
imp 2865 71
imp 2851 2866
imp 2867 71
imp 2868 71
imp 2851 2869
imp 2870 71
+ 99 2855
= 2872 2858
imp 2873 71
all 2874
imp 2875 71
imp 2876 71
all 2877
imp 2878 71
imp 2879 71
imp 2880 71
imp 2871 2881
imp 2882 71
= 119 2847
imp 2884 71
all 2885
imp 2886 71
+ 178 2855
= 2888 2858
imp 2889 71
all 2890
imp 2891 71
imp 2892 71
all 2893
imp 2894 71
imp 2895 71
imp 2887 2896
imp 2897 71
imp 2898 71
imp 2887 2899
imp 2900 71
+ 84 2855
= 2902 2858
imp 2903 71
all 2904
imp 2905 71
imp 2906 71
all 2907
imp 2908 71
imp 2909 71
imp 2910 71
imp 2901 2911
imp 2912 71
= 7 2847
imp 2914 71
all 2915
imp 2916 71
+ 209 2855
= 2918 2858
imp 2919 71
all 2920
imp 2921 71
imp 2922 71
all 2923
imp 2924 71
imp 2925 71
imp 2917 2926
imp 2927 71
imp 2928 71
imp 2917 2929
imp 2930 71
+ 17 2855
= 2932 2858
imp 2933 71
all 2934
imp 2935 71
imp 2936 71
all 2937
imp 2938 71
imp 2939 71
imp 2940 71
imp 2931 2941
imp 2942 71
+ 84 2857
= 2872 2944
imp 2945 71
all 2946
imp 2947 71
imp 2948 71
all 2949
imp 2950 71
imp 2951 71
+ 17 2857
= 2872 2953
imp 2954 71
all 2955
imp 2956 71
imp 2957 71
all 2958
imp 2959 71
imp 2960 71
= 2902 2953
imp 2962 71
all 2963
imp 2964 71
imp 2965 71
all 2966
imp 2967 71
imp 2968 71
imp 2969 71
imp 2961 2970
imp 2971 71
imp 2972 71
imp 2952 2973
imp 2974 71
imp 2975 71
imp 2943 2976
imp 2977 71
imp 2978 71
imp 2913 2979
imp 2980 71
imp 2981 71
imp 2883 2982
imp 2983 71
imp 2984 71
all 2985
imp 2986 71
imp 2987 71
all 2988
imp 2989 71
imp 2990 71
all 2991
imp 2992 71
= 119 2842
imp 2994 71
all 2995
imp 2996 71
= 7 2842
imp 2998 71
all 2999
imp 3000 71
* 693 99
* 3002 5
+ 294 3003
* 3002 1
+ 39 3005
= 3004 3006
imp 3007 71
all 3008
imp 3009 71
imp 3010 71
all 3011
imp 3012 71
imp 3013 71
imp 3001 3014
imp 3015 71
imp 3016 71
imp 2997 3017
imp 3018 71
= 7 3002
imp 3020 71
all 3021
imp 3022 71
* 794 295
* 3024 5
+ 209 3025
* 3024 1
+ 39 3027
= 3026 3028
imp 3029 71
all 3030
imp 3031 71
imp 3032 71
all 3033
imp 3034 71
imp 3035 71
imp 3023 3036
imp 3037 71
imp 3038 71
imp 3023 3039
imp 3040 71
+ 99 2857
= 2932 3042
imp 3043 71
all 3044
imp 3045 71
imp 3046 71
all 3047
imp 3048 71
imp 3049 71
imp 423 3050
imp 463 3050
imp 3052 71
imp 3051 3053
imp 3054 71
all 3055
all 3056
imp 3057 71
imp 3041 3058
imp 3059 71
imp 3060 71
all 3061
imp 3062 71
imp 3019 3063
imp 2993 3064
imp 2846 3065
imp 635 3066
imp 482 3067
all 3068
all 3069
spec 640 948 891
spec 3070 39 3071
spec 2841 5 3072
spec 2647 1 3073
mp 482 3074 891
mp 635 3075 891
= 1 950
subst 3077 949 966 2249 2247
subst 968 966 949 3078 1864
= 127 133
imp 3080 71
all 3081
imp 3082 71
= 127 488
imp 3084 71
all 3085
imp 3086 71
* 488 5
= 127 3088
imp 3089 71
all 3090
imp 3091 71
imp 649 3092
imp 3087 3093
spec 656 488 891
spec 3094 118 3095
+ 39 487
= 3097 488
spec 3085 487 891
= 3097 1
= 1 488
subst 3101 488 975 1859 1856
= 3097 127
refl 3097
law 3104
subst 3103 487 974 1854 3105
subst 3100 975 488 3102 3106
mp 3098 3099 3107
intro 3108
mp 3087 3096 3109
spec 661 17 891
mp 3083 3110 3111
subst 649 948 949 3079 3112
mp 2425 3076 3113
= 134 99
imp 3115 71
all 3116
imp 3117 71
+ 142 923
+ 39 925
= 3119 3120
imp 3121 71
all 3122
imp 3123 71
imp 3124 71
all 3125
imp 3126 71
imp 3127 71
imp 3118 3128
imp 3129 71
imp 3130 71
imp 3118 3131
imp 3132 71
+ 99 923
= 3134 3120
imp 3135 71
all 3136
imp 3137 71
imp 3138 71
all 3139
imp 3140 71
imp 3141 71
imp 3142 71
imp 3133 3143
imp 3144 71
= 119 99
imp 3146 71
all 3147
imp 3148 71
+ 178 923
= 3150 3120
imp 3151 71
all 3152
imp 3153 71
imp 3154 71
all 3155
imp 3156 71
imp 3157 71
imp 3149 3158
imp 3159 71
imp 3160 71
imp 3149 3161
imp 3162 71
+ 84 923
= 3164 3120
imp 3165 71
all 3166
imp 3167 71
imp 3168 71
all 3169
imp 3170 71
imp 3171 71
imp 3172 71
imp 3163 3173
imp 3174 71
= 7 99
imp 3176 71
all 3177
imp 3178 71
+ 209 923
= 3180 3120
imp 3181 71
all 3182
imp 3183 71
imp 3184 71
all 3185
imp 3186 71
imp 3187 71
imp 3179 3188
imp 3189 71
imp 3190 71
imp 3179 3191
imp 3192 71
= 924 3120
imp 3194 71
all 3195
imp 3196 71
imp 3197 71
all 3198
imp 3199 71
imp 3200 71
imp 3201 71
imp 3193 3202
imp 3203 71
+ 84 925
= 3134 3205
imp 3206 71
all 3207
imp 3208 71
imp 3209 71
all 3210
imp 3211 71
imp 3212 71
+ 17 925
= 3134 3214
imp 3215 71
all 3216
imp 3217 71
imp 3218 71
all 3219
imp 3220 71
imp 3221 71
= 3164 3214
imp 3223 71
all 3224
imp 3225 71
imp 3226 71
all 3227
imp 3228 71
imp 3229 71
imp 3230 71
imp 3222 3231
imp 3232 71
imp 3233 71
imp 3213 3234
imp 3235 71
imp 3236 71
imp 3204 3237
imp 3238 71
imp 3239 71
imp 3175 3240
imp 3241 71
imp 3242 71
imp 3145 3243
imp 3244 71
imp 3245 71
all 3246
imp 3247 71
imp 3248 71
all 3249
imp 3250 71
imp 3251 71
all 3252
imp 3253 71
spec 664 17 891
mp 482 3255 891
mp 635 3256 891
subst 3254 948 949 3079 3257
mp 2421 3114 3258
= 134 5
imp 3260 71
all 3261
imp 3262 71
= 119 5
imp 3264 71
all 3265
imp 3266 71
+ 128 57
+ 39 58
= 3268 3269
imp 3270 71
all 3271
imp 3272 71
imp 3273 71
all 3274
imp 3275 71
imp 3276 71
imp 3267 3277
imp 3278 71
imp 3279 71
imp 3263 3280
imp 3281 71
subst 3282 948 949 3079 891
mp 2276 3259 3283
subst 947 949 948 2250 3284
intro 3285
intro 3286
intro 3287
gen 3288
gen 3289
gen 3290
mp 724 902 3291
intro 3292
spec 634 1 891
intro 3294
intro 3295
gen 3296
mp 665 3293 3297
intro 3298
imp 74 661
spec 125 0 891
spec 3300 1 3301
spec 74 1 891
mp 74 3302 3303
gen 3304
mp 662 3299 3305
intro 3306
+ 1451 1
= 3308 57
imp 3309 71
all 3310
imp 3311 71
= 127 1451
imp 3313 71
all 3314
imp 3315 71
= 3308 5
imp 3317 71
all 3318
imp 3319 71
imp 3320 649
imp 3316 3321
imp 80 649
imp 645 3323
all 3324
spec 97 39 891
spec 3325 1451 3326
spec 3322 47 3327
= 39 1451
= 39 1
imp 3330 649
spec 82 39 891
spec 3331 1451 3332
= 1 1451
refl 1451
law 3335
subst 3334 1451 39 1466 3336
mp 3329 3333 3337
mp 3316 3328 3338
= 127 84
imp 3340 71
all 3341
imp 3342 71
= 3308 107
imp 3344 71
all 3345
imp 3346 71
imp 649 3347
imp 3343 3348
= 127 99
imp 3350 71
all 3351
imp 3352 71
+ 1452 1
* 99 5
= 3354 3355
imp 3356 71
all 3357
imp 3358 71
imp 80 3359
imp 3353 3360
all 3361
= 3354 107
imp 3363 71
all 3364
imp 3365 71
imp 80 3366
imp 3343 3367
all 3368
all 3369
spec 116 39 891
spec 3370 5 3371
spec 3362 39 3372
spec 3349 1 3373
mp 645 3374 891
mp 649 3375 891
mp 3312 3339 3376
intro 3377
intro 3378
gen 3379
gen 3380
mp 657 3307 3381
intro 3382
= 127 296
imp 3384 71
all 3385
imp 3386 71
= 134 144
imp 3388 71
all 3389
imp 3390 71
* 372 143
* 3392 5
+ 142 3393
* 3392 1
+ 39 3395
= 3394 3396
imp 3397 71
all 3398
imp 3399 71
imp 3400 71
all 3401
imp 3402 71
imp 3403 71
imp 3391 3404
imp 3405 71
imp 3406 71
imp 3391 3407
imp 3408 71
+ 99 3393
= 3410 3396
imp 3411 71
all 3412
imp 3413 71
imp 3414 71
all 3415
imp 3416 71
imp 3417 71
imp 3418 71
imp 3409 3419
imp 3420 71
= 119 144
imp 3422 71
all 3423
imp 3424 71
+ 178 3393
= 3426 3396
imp 3427 71
all 3428
imp 3429 71
imp 3430 71
all 3431
imp 3432 71
imp 3433 71
imp 3425 3434
imp 3435 71
imp 3436 71
imp 3425 3437
imp 3438 71
+ 84 3393
= 3440 3396
imp 3441 71
all 3442
imp 3443 71
imp 3444 71
all 3445
imp 3446 71
imp 3447 71
imp 3448 71
imp 3439 3449
imp 3450 71
= 7 144
imp 3452 71
all 3453
imp 3454 71
+ 209 3393
= 3456 3396
imp 3457 71
all 3458
imp 3459 71
imp 3460 71
all 3461
imp 3462 71
imp 3463 71
imp 3455 3464
imp 3465 71
imp 3466 71
imp 3455 3467
imp 3468 71
+ 17 3393
= 3470 3396
imp 3471 71
all 3472
imp 3473 71
imp 3474 71
all 3475
imp 3476 71
imp 3477 71
imp 3478 71
imp 3469 3479
imp 3480 71
+ 84 3395
= 3410 3482
imp 3483 71
all 3484
imp 3485 71
imp 3486 71
all 3487
imp 3488 71
imp 3489 71
+ 17 3395
= 3410 3491
imp 3492 71
all 3493
imp 3494 71
imp 3495 71
all 3496
imp 3497 71
imp 3498 71
= 3440 3491
imp 3500 71
all 3501
imp 3502 71
imp 3503 71
all 3504
imp 3505 71
imp 3506 71
imp 3507 71
imp 3499 3508
imp 3509 71
imp 3510 71
imp 3490 3511
imp 3512 71
imp 3513 71
imp 3481 3514
imp 3515 71
imp 3516 71
imp 3451 3517
imp 3518 71
imp 3519 71
imp 3421 3520
imp 3521 71
imp 3522 71
all 3523
imp 3524 71
imp 3525 71
all 3526
imp 3527 71
imp 3528 71
all 3529
imp 3530 71
= 134 296
imp 3532 71
all 3533
imp 3534 71
+ 105 319
= 3536 322
imp 3537 71
all 3538
imp 3539 71
imp 3540 71
all 3541
imp 3542 71
imp 3543 71
imp 317 3544
imp 3545 71
imp 3546 71
imp 3535 3547
imp 3548 71
= 7 318
imp 3550 71
all 3551
imp 3552 71
* 137 5
+ 209 3554
* 137 1
+ 39 3556
= 3555 3557
imp 3558 71
all 3559
imp 3560 71
imp 3561 71
all 3562
imp 3563 71
imp 3564 71
imp 3553 3565
imp 3566 71
imp 3567 71
imp 3553 3568
imp 3569 71
+ 99 3395
= 3470 3571
imp 3572 71
all 3573
imp 3574 71
imp 3575 71
all 3576
imp 3577 71
imp 3578 71
imp 792 3579
imp 463 3579
imp 3581 71
imp 3580 3582
imp 3583 71
all 3584
all 3585
imp 3586 71
imp 3570 3587
imp 3588 71
imp 3589 71
all 3590
imp 3591 71
imp 3549 3592
imp 3531 3593
imp 3387 3594
= 127 318
imp 3596 71
all 3597
imp 3598 71
= 134 3392
imp 3600 71
all 3601
imp 3602 71
* 762 372
* 3604 5
+ 142 3605
* 3604 1
+ 39 3607
= 3606 3608
imp 3609 71
all 3610
imp 3611 71
imp 3612 71
all 3613
imp 3614 71
imp 3615 71
imp 3603 3616
imp 3617 71
imp 3618 71
imp 3603 3619
imp 3620 71
+ 99 3605
= 3622 3608
imp 3623 71
all 3624
imp 3625 71
imp 3626 71
all 3627
imp 3628 71
imp 3629 71
imp 3630 71
imp 3621 3631
imp 3632 71
= 119 3392
imp 3634 71
all 3635
imp 3636 71
+ 178 3605
= 3638 3608
imp 3639 71
all 3640
imp 3641 71
imp 3642 71
all 3643
imp 3644 71
imp 3645 71
imp 3637 3646
imp 3647 71
imp 3648 71
imp 3637 3649
imp 3650 71
+ 84 3605
= 3652 3608
imp 3653 71
all 3654
imp 3655 71
imp 3656 71
all 3657
imp 3658 71
imp 3659 71
imp 3660 71
imp 3651 3661
imp 3662 71
= 7 3392
imp 3664 71
all 3665
imp 3666 71
+ 209 3605
= 3668 3608
imp 3669 71
all 3670
imp 3671 71
imp 3672 71
all 3673
imp 3674 71
imp 3675 71
imp 3667 3676
imp 3677 71
imp 3678 71
imp 3667 3679
imp 3680 71
+ 17 3605
= 3682 3608
imp 3683 71
all 3684
imp 3685 71
imp 3686 71
all 3687
imp 3688 71
imp 3689 71
imp 3690 71
imp 3681 3691
imp 3692 71
+ 84 3607
= 3622 3694
imp 3695 71
all 3696
imp 3697 71
imp 3698 71
all 3699
imp 3700 71
imp 3701 71
+ 17 3607
= 3622 3703
imp 3704 71
all 3705
imp 3706 71
imp 3707 71
all 3708
imp 3709 71
imp 3710 71
= 3652 3703
imp 3712 71
all 3713
imp 3714 71
imp 3715 71
all 3716
imp 3717 71
imp 3718 71
imp 3719 71
imp 3711 3720
imp 3721 71
imp 3722 71
imp 3702 3723
imp 3724 71
imp 3725 71
imp 3693 3726
imp 3727 71
imp 3728 71
imp 3663 3729
imp 3730 71
imp 3731 71
imp 3633 3732
imp 3733 71
imp 3734 71
all 3735
imp 3736 71
imp 3737 71
all 3738
imp 3739 71
imp 3740 71
all 3741
imp 3742 71
= 119 318
imp 3744 71
all 3745
imp 3746 71
+ 294 3554
= 3748 3557
imp 3749 71
all 3750
imp 3751 71
imp 3752 71
all 3753
imp 3754 71
imp 3755 71
imp 3553 3756
imp 3757 71
imp 3758 71
imp 3747 3759
imp 3760 71
+ 99 3607
= 3682 3762
imp 3763 71
all 3764
imp 3765 71
imp 3766 71
all 3767
imp 3768 71
imp 3769 71
imp 423 3770
imp 463 3770
imp 3772 71
imp 3771 3773
imp 3774 71
all 3775
all 3776
imp 3777 71
imp 223 3778
imp 3779 71
imp 3780 71
all 3781
imp 3782 71
imp 3761 3783
imp 3743 3784
imp 3599 3785
all 3786
* 135 84
= 127 3788
imp 3789 71
all 3790
imp 3791 71
* 762 136
= 134 3793
imp 3794 71
all 3795
imp 3796 71
v n11
* 3798 135
* 3799 5
+ 142 3800
* 3799 1
+ 39 3802
= 3801 3803
imp 3804 71
all 3805
imp 3806 71
imp 3807 71
all 3808
imp 3809 71
imp 3810 71
imp 3797 3811
imp 3812 71
imp 3813 71
imp 3797 3814
imp 3815 71
+ 99 3800
= 3817 3803
imp 3818 71
all 3819
imp 3820 71
imp 3821 71
all 3822
imp 3823 71
imp 3824 71
imp 3825 71
imp 3816 3826
imp 3827 71
= 119 3793
imp 3829 71
all 3830
imp 3831 71
+ 178 3800
= 3833 3803
imp 3834 71
all 3835
imp 3836 71
imp 3837 71
all 3838
imp 3839 71
imp 3840 71
imp 3832 3841
imp 3842 71
imp 3843 71
imp 3832 3844
imp 3845 71
+ 84 3800
= 3847 3803
imp 3848 71
all 3849
imp 3850 71
imp 3851 71
all 3852
imp 3853 71
imp 3854 71
imp 3855 71
imp 3846 3856
imp 3857 71
= 7 3793
imp 3859 71
all 3860
imp 3861 71
+ 209 3800
= 3863 3803
imp 3864 71
all 3865
imp 3866 71
imp 3867 71
all 3868
imp 3869 71
imp 3870 71
imp 3862 3871
imp 3872 71
imp 3873 71
imp 3862 3874
imp 3875 71
+ 17 3800
= 3877 3803
imp 3878 71
all 3879
imp 3880 71
imp 3881 71
all 3882
imp 3883 71
imp 3884 71
imp 3885 71
imp 3876 3886
imp 3887 71
+ 84 3802
= 3817 3889
imp 3890 71
all 3891
imp 3892 71
imp 3893 71
all 3894
imp 3895 71
imp 3896 71
+ 17 3802
= 3817 3898
imp 3899 71
all 3900
imp 3901 71
imp 3902 71
all 3903
imp 3904 71
imp 3905 71
= 3847 3898
imp 3907 71
all 3908
imp 3909 71
imp 3910 71
all 3911
imp 3912 71
imp 3913 71
imp 3914 71
imp 3906 3915
imp 3916 71
imp 3917 71
imp 3897 3918
imp 3919 71
imp 3920 71
imp 3888 3921
imp 3922 71
imp 3923 71
imp 3858 3924
imp 3925 71
imp 3926 71
imp 3828 3927
imp 3928 71
imp 3929 71
all 3930
imp 3931 71
imp 3932 71
all 3933
imp 3934 71
imp 3935 71
all 3936
imp 3937 71
= 119 3788
imp 3939 71
all 3940
imp 3941 71
= 7 3788
imp 3943 71
all 3944
imp 3945 71
* 143 99
* 3947 5
+ 294 3948
* 3947 1
+ 39 3950
= 3949 3951
imp 3952 71
all 3953
imp 3954 71
imp 3955 71
all 3956
imp 3957 71
imp 3958 71
imp 3946 3959
imp 3960 71
imp 3961 71
imp 3942 3962
imp 3963 71
= 7 3947
imp 3965 71
all 3966
imp 3967 71
* 372 295
* 3969 5
+ 209 3970
* 3969 1
+ 39 3972
= 3971 3973
imp 3974 71
all 3975
imp 3976 71
imp 3977 71
all 3978
imp 3979 71
imp 3980 71
imp 3968 3981
imp 3982 71
imp 3983 71
imp 3968 3984
imp 3985 71
+ 99 3802
= 3877 3987
imp 3988 71
all 3989
imp 3990 71
imp 3991 71
all 3992
imp 3993 71
imp 3994 71
imp 423 3995
imp 463 3995
imp 3997 71
imp 3996 3998
imp 3999 71
all 4000
all 4001
imp 4002 71
imp 3986 4003
imp 4004 71
imp 4005 71
all 4006
imp 4007 71
imp 3964 4008
imp 3938 4009
imp 3792 4010
all 4011
all 4012
spec 481 84 891
spec 4013 17 4014
spec 3787 5 4015
spec 3595 1 4016
intro 4017
intro 4018
gen 4019
gen 4020
gen 4021
gen 4022
mp 641 3383 4023
intro 4024
= 134 118
imp 4026 71
all 4027
imp 4028 71
spec 4027 1 891
+ 133 5
= 4031 1615
= 1 17
+ 84 5
= 1 4034
refl 25
law 4036
subst 4035 25 5 891 4037
refl 5
law 4039
subst 4033 5 25 4038 4040
= 4031 1
+ 1 17
+ 39 4043
s 25
s 4034
= 1 4046
= 4046 1
+ 4043 39
+ 5 84
+ 4050 39
= 4051 1
+ 1 976
+ 5 127
= 4054 1092
spec 34 1 891
spec 33 39 4056
spec 4055 17 4057
+ 1 1603
+ 5 1608
= 4060 8
refl 4059
law 4062
subst 4061 1603 976 1607 4063
+ 4050 1
+ 5 85
= 4065 4066
spec 23 1 891
spec 22 17 4068
spec 4067 39 4069
subst 4052 4059 4053 4064 4070
subst 4052 4053 4044 4058 4071
s 4043
= 1 4051
+ 4043 0
s 4075
+ 4050 0
s 4077
= 4078 1615
add0 4043
law 4080
refl 4076
law 4082
subst 4079 4075 4043 4081 4083
addS 4043 0
law 4085
subst 4052 4076 4073 4084 4086
refl 4049
law 4088
subst 4074 4049 4073 4087 4089
= 4046 1615
spec 1605 1 1606
refl 4045
law 4093
subst 4091 25 4043 4092 4094
subst 4048 4073 4049 4090 4095
subst 4048 4049 4044 4072 4096
subst 4047 4045 4044 4097 4094
+ 976 1
+ 978 5
= 4100 1
+ 39 25
+ 39 4034
= 4103 127
refl 4102
law 4105
subst 4104 25 4043 4092 4106
spec 1089 1 1096
subst 4101 4102 4044 4107 4108
= 4031 13
refl 119
law 4111
subst 4110 118 976 1628 4112
subst 4042 4099 4044 4109 4113
subst 4042 4044 4045 4098 4114
subst 4032 25 5 4041 4115
mp 120 4030 4116
intro 4117
mp 4029 891 4118
intro 4119
gen 4120
mp 79 891 4121
intro 4122
dne 4123
intro 4124
gen 4125
gen 4126
mp 126 4025 4127
intro 4128
* 295 84
+ 4130 1
= 4131 105
imp 4132 71
all 4133
imp 4134 71
* 136 99
+ 4136 1
= 4137 4130
imp 4138 71
all 4139
imp 4140 71
* 5 84
+ 4142 2027
+ 4130 4143
= 4144 105
spec 4139 4143 891
* 17 99
+ 4147 52
+ 4136 4148
* 1 84
= 4149 4150
+ 295 5
= 1 295
+ 136 17
= 1 4154
refl 4152
law 4156
subst 4155 4152 99 891 4157
refl 99
law 4159
subst 4153 99 4152 4158 4160
* 4154 5
+ 4147 4162
+ 4136 4163
* 4154 1
= 4164 4165
= 1 84
= 1 2025
refl 85
law 4169
subst 4168 85 17 891 4170
refl 17
law 4172
subst 4167 17 85 4171 4173
= 4164 1
* 1 295
* 84 295
+ 4142 4177
+ 4176 4178
+ 52 4179
* 4152 85
* 4154 2025
= 1 4182
= 4182 1
+ 5 295
* 4185 1604
+ 17 136
+ 5 99
* 4187 4188
= 4189 1
+ 52 4142
+ 4176 4177
+ 4191 4192
* 5 17
+ 4194 4147
* 5 136
* 99 136
+ 4196 4197
+ 4195 4198
= 4199 1
+ 4142 4192
+ 52 4201
+ 4147 4198
+ 4194 4203
+ 4194 1
= 4204 4205
+ 4196 1
+ 4147 4207
+ 4147 1
+ 4196 4209
= 4208 4210
+ 4177 8
+ 4177 1
+ 5 4213
= 4212 4214
all 4215
spec 34 4142 891
spec 4216 4176 4217
spec 4211 4177 4218
refl 4202
law 4220
subst 4206 4201 4179 4219 4221
+ 4195 1
+ 4194 4209
= 4223 4224
* 17 84
+ 4226 5
+ 4227 1
+ 4226 8
= 4228 4229
all 4230
spec 23 52 891
spec 4231 4142 4232
spec 4225 4192 4233
subst 4200 4202 4180 4222 4234
* 5 1604
* 295 1604
+ 4236 4237
* 17 4188
* 136 4188
+ 4239 4240
= 4241 1
+ 4191 4237
+ 4195 4240
= 4244 4223
= 4240 1
+ 925 4130
* 136 5
+ 4248 4136
= 4249 1
+ 4176 4130
+ 4196 4136
= 4252 4207
* 136 1
* 1 136
= 4254 4255
spec 54 295 891
spec 4256 84 4257
refl 4251
law 4259
subst 4253 4130 4177 4258 4260
+ 1 4136
= 4249 4262
spec 4256 1 4257
refl 4247
law 4265
subst 4263 925 4176 4264 4266
subst 4250 4251 4192 4261 4267
* 136 8
+ 4248 4254
= 4269 4270
* 135 8
* 135 5
* 135 1
+ 4273 4274
= 4272 4275
all 4276
spec 62 295 891
spec 4277 1 4278
spec 4271 84 4279
subst 4246 4247 4192 4268 4280
refl 4243
law 4282
subst 4245 4237 4192 4281 4283
+ 1 4240
= 4241 4285
= 4239 1
+ 47 4142
+ 57 4147
+ 1 4147
= 4289 4290
* 1 17
= 58 4292
spec 54 5 891
spec 4293 1 4294
refl 4288
law 4296
subst 4291 47 52 4295 4297
* 84 8
+ 107 908
= 4299 4300
all 4301
spec 62 5 891
spec 4302 1 4303
spec 60 84 4304
subst 4287 4288 4191 4298 4305
refl 4238
law 4307
subst 4286 4236 4191 4306 4308
subst 4242 4243 4193 4284 4309
* 4187 1
+ 58 4254
= 4311 4312
* 4034 1
+ 908 47
= 4314 4315
all 4316
spec 68 5 891
spec 4317 295 4318
spec 4313 1604 4319
subst 4190 4238 4193 4310 4320
subst 4190 4193 4180 4235 4321
* 4185 85
* 4187 2025
= 4324 4311
+ 1 99
= 100 4326
spec 15 84 891
spec 4327 1 4328
refl 4323
law 4330
subst 4325 85 1604 4329 4331
* 1 2025
= 4182 4333
+ 136 1
+ 1 136
= 4335 4336
spec 15 295 891
spec 4337 5 4338
refl 4181
law 4340
subst 4334 4152 4185 4339 4341
subst 4184 4323 4186 4332 4342
subst 4184 4186 4180 4322 4343
subst 4183 4181 4180 4344 4341
+ 4176 4142
+ 52 4346
+ 4177 4347
+ 4196 4147
+ 4194 4349
+ 4197 4350
= 4351 1
+ 4177 4346
+ 52 4353
+ 4197 4349
+ 4194 4355
= 4356 4205
= 4355 1
+ 4177 4142
+ 4176 4359
+ 4197 4147
+ 4196 4361
= 4362 4207
+ 4197 1
+ 1 4197
= 4364 4365
spec 15 4177 891
spec 4366 4142 4367
refl 4360
law 4369
subst 4363 4359 4178 4368 4370
+ 4197 4207
+ 4196 4364
= 4372 4373
* 295 135
+ 4375 8
+ 4375 1
+ 5 4377
= 4376 4378
all 4379
spec 34 4177 891
spec 4380 4176 4381
spec 4374 4142 4382
subst 4358 4360 4179 4371 4383
refl 4354
law 4385
subst 4357 4353 4179 4384 4386
+ 4197 4205
+ 4194 4364
= 4388 4389
spec 4380 52 4381
spec 4390 4346 4391
subst 4352 4354 4180 4387 4392
* 4152 1
+ 4142 4394
+ 4177 4395
+ 4197 4163
= 4397 4364
= 4163 1
+ 52 4176
+ 4142 4400
+ 4194 4196
+ 4147 4402
= 4403 1
+ 4142 4176
+ 52 4405
+ 4147 4196
+ 4194 4407
= 4408 4205
= 4209 4290
spec 15 4142 891
spec 4410 4176 4411
refl 4406
law 4413
subst 4409 4405 4346 4412 4414
+ 4147 4205
= 4416 4224
spec 4216 52 4217
spec 4417 4176 4418
subst 4404 4406 4347 4415 4419
= 4163 4209
= 4162 1
* 4185 1
* 4187 5
= 4424 1
+ 47 925
+ 57 4248
= 4427 1
+ 52 925
+ 4194 4248
= 4430 4205
refl 4429
law 4432
subst 4431 925 4176 4264 4433
+ 1 4248
= 4427 4435
refl 4426
law 4437
subst 4436 47 52 4295 4438
subst 4428 4429 4400 4434 4439
spec 4313 1 4319
subst 4425 4426 4400 4440 4441
= 4162 52
refl 4394
law 4444
subst 4443 4152 4185 4339 4445
subst 4422 4423 4400 4442 4446
refl 4395
law 4448
subst 4421 4394 4400 4447 4449
subst 4399 4401 4347 4420 4450
refl 4396
law 4452
subst 4398 4395 4347 4451 4453
+ 1 4163
= 4164 4455
+ 4130 4395
refl 4457
law 4458
subst 4456 4130 4177 4258 4459
subst 4175 4396 4348 4454 4460
subst 4175 4348 4180 4393 4461
subst 4175 4180 4181 4345 4462
subst 4166 85 17 4174 4463
subst 4151 4152 99 4161 4464
mp 4145 4146 4465
intro 4466
mp 4141 891 4467
intro 4468
gen 4469
mp 88 891 4470
intro 4471
dne 4472
mp 4135 891 4473
intro 4474
gen 4475
mp 103 891 4476
intro 4477
dne 4478
intro 4479
intro 4480
gen 4481
gen 4482
gen 4483
gen 4484
mp 117 4129 4485
intro 4486
= 100 17
imp 4488 71
all 4489
imp 4490 71
+ 295 1
= 4492 84
imp 4493 71
all 4494
imp 4495 71
= 1048 17
spec 4494 8 891
+ 295 18
= 4499 1
= 4499 13
= 1 99
+ 295 17
= 1 4503
refl 2025
law 4505
subst 4504 2025 84 891 4506
refl 84
law 4508
subst 4502 84 2025 4507 4509
+ 1 4188
+ 2025 1
+ 4503 5
= 1 4513
= 4513 1
+ 4188 1
+ 17 295
+ 4517 5
= 4518 1
+ 5 4326
+ 84 8
= 4521 4066
all 4522
spec 34 5 891
spec 4523 1 4524
spec 32 99 4525
+ 17 4152
= 4527 25
+ 1 295
= 4492 4529
spec 15 99 891
spec 4530 1 4531
refl 1049
law 4533
subst 4528 100 4326 4532 4534
+ 4517 1
+ 17 4492
= 4536 4537
+ 4034 1
= 4539 4521
all 4540
spec 23 5 891
spec 4541 99 4542
spec 4538 1 4543
subst 4519 1049 4520 4535 4544
subst 4519 4520 4511 4526 4545
= 4513 13
spec 4530 5 4531
refl 4512
law 4549
subst 4547 2025 4188 4548 4550
subst 4515 4516 4511 4546 4551
subst 4514 4512 4511 4552 4550
+ 99 13
+ 5 17
+ 295 4555
= 4556 1
+ 1 2025
+ 5 4503
= 4559 8
refl 4558
law 4561
subst 4560 2025 4188 4548 4562
+ 295 8
+ 5 4492
= 4564 4565
+ 136 8
+ 5 4335
= 4567 4568
all 4569
spec 34 99 891
spec 4570 1 4571
spec 4566 5 4572
subst 4557 4558 4511 4563 4573
= 4499 4492
= 25 4043
spec 15 5 891
spec 4576 1 4577
refl 1048
law 4579
subst 4575 8 13 4578 4580
subst 4500 4554 4511 4574 4581
subst 4500 4511 4512 4553 4582
subst 4501 2025 84 4510 4583
subst 4500 85 17 4174 4584
mp 4497 4498 4585
intro 4586
mp 4496 891 4587
intro 4588
gen 4589
mp 88 891 4590
intro 4591
dne 4592
mp 4491 891 4593
intro 4594
gen 4595
mp 88 891 4596
intro 4597
dne 4598
intro 4599
intro 4600
gen 4601
gen 4602
gen 4603
mp 98 4487 4604
intro 4605
+ 5 0
= 4607 1
spec 78 0 891
= 1611 1
add0 5
law 4611
subst 4610 5 1 891 4612
mp 4608 4609 4613
intro 4614
intro 4615
gen 4616
gen 4617
mp 83 4606 4618
intro 4619
spec 72 1 891
spec 3 1 891
mp 3 4621 4622
intro 4623
gen 4624
mp 75 4620 4625
intro 4626
+ 84 17
* 4628 5
= 4629 1
* 1 18
* 5 4628
= 4632 1
+ 4292 52
+ 4142 4194
= 4635 1
+ 58 52
+ 107 4194
+ 107 1
= 4638 4639
spec 54 1 891
spec 53 5 4641
refl 4637
law 4643
subst 4640 52 47 4642 4644
+ 1 4194
= 4635 4646
spec 53 17 4641
refl 4634
law 4649
subst 4647 4292 58 4648 4650
subst 4636 4637 65 4645 4651
* 5 85
+ 4142 47
= 4653 4654
spec 62 1 891
spec 61 17 4656
spec 4655 5 4657
subst 4633 4634 65 4652 4658
* 4628 1
* 1 4628
= 4660 4661
spec 54 18 891
spec 4662 1 4663
subst 4630 4631 65 4659 4664
gen 4665
gen 4666
gen 4667
mp 69 4627 4668
intro 4669
+ 5 1615
* 17 4671
* 17 1615
+ 57 4673
= 4672 4674
imp 60 4675
all 4676
+ 1 0
* 5 4678
* 5 0
+ 47 4680
= 4679 4681
ind 60
* 17 4607
= 4684 1
= 57 1
+ 47 0
+ 57 0
+ 57 1
= 4688 4689
* 17 0
= 1 4691
mul0 5
law 4693
refl 4680
law 4695
subst 4692 4680 0 4694 4696
refl 4687
law 4698
subst 4690 0 4680 4697 4699
= 1 4688
add0 47
law 4702
subst 4701 4687 47 4703 4699
subst 4686 4687 4681 4700 4704
= 4684 58
add0 1
law 4707
refl 4679
law 4709
subst 4706 4678 1 4708 4710
subst 4685 47 4681 4705 4711
mp 4682 4683 4712
+ 17 6
* 84 4714
= 4715 1
* 17 9
s 18
* 84 4718
= 4719 1
+ 56 17
* 84 18
+ 4722 84
= 4723 1
+ 59 17
+ 294 107
+ 4726 84
= 4727 1
+ 58 17
+ 57 4729
+ 107 84
+ 294 4731
+ 294 1
= 4732 4733
* 84 6
= 1 4735
mulS 17 1
law 4737
refl 4673
law 4739
subst 4736 4673 4729 4738 4740
refl 4730
law 4742
subst 4734 4729 4673 4741 4743
+ 4726 1
+ 294 4639
= 4745 4746
+ 128 5
+ 4748 1
+ 128 8
= 4749 4750
all 4751
spec 23 57 891
spec 4752 58 4753
spec 4747 17 4754
subst 4728 4730 4674 4744 4755
= 4723 1604
refl 4721
law 4758
subst 4757 56 59 891 4759
subst 4724 4725 4674 4756 4760
mulS 17 8
law 4762
subst 4720 4721 4674 4761 4763
= 4715 908
addS 5 1
law 4766
refl 4672
law 4768
subst 4765 4671 9 4767 4769
subst 4716 4717 4674 4764 4770
intro 4771
gen 4772
mp 4677 4713 4773
gen 4774
gen 4775
mp 63 4670 4776
intro 4777
* 5 1615
* 1615 5
= 4779 4780
imp 53 4781
all 4782
* 1 0
= 4784 36
ind 53
= 4680 1
* 0 5
= 1 4788
spec 37 1 891
refl 36
law 4791
subst 4789 36 0 4790 4792
mul0 1
law 4794
subst 4787 0 36 4793 4795
mp 4785 4786 4796
* 17 6
= 4798 1
+ 47 5
+ 57 17
= 4801 1
+ 52 5
* 6 17
= 1 4804
spec 50 1 891
spec 49 5 4806
refl 4780
law 4808
subst 4805 4780 4803 4807 4809
= 4801 4043
refl 4800
law 4812
subst 4811 47 52 891 4813
subst 4802 4803 4780 4810 4814
mulS 5 1
law 4816
subst 4799 4800 4780 4815 4817
intro 4818
gen 4819
mp 4783 4797 4820
gen 4821
mp 55 4778 4822
intro 4823
* 6 1615
+ 4779 1615
= 4825 4826
imp 49 4827
all 4828
* 1615 0
+ 4784 0
= 4830 4831
ind 49
* 6 0
= 4834 1
= 0 1
+ 4680 0
= 1 4837
add0 4784
law 4839
refl 4831
law 4841
subst 4838 4831 4784 4840 4842
= 1 4680
refl 4784
law 4845
subst 4844 4784 0 4795 4846
subst 4836 4784 4831 4843 4847
mul0 1615
law 4849
subst 4835 0 4831 4848 4850
mp 4832 4833 4851
* 118 6
= 4853 1
+ 46 6
* 118 5
+ 4856 118
= 4857 1
+ 48 6
+ 57 5
+ 4860 118
= 4861 1
+ 48 5
s 4863
+ 4860 17
s 4865
= 4866 1
+ 4800 1
s 4868
+ 4801 5
s 4870
= 4871 1
+ 4800 1615
+ 4801 6
+ 1 6
= 4874 4875
= 1 4798
refl 4779
law 4878
subst 4877 4779 4800 4817 4879
refl 4873
law 4881
subst 4876 4800 4779 4880 4882
= 1 4874
addS 4800 1
law 4885
subst 4884 4873 4869 4886 4882
subst 4872 4873 4826 4883 4887
= 4866 1615
+ 4860 1
+ 4689 5
= 4890 4891
+ 294 5
+ 4893 1
+ 4733 5
= 4894 4895
all 4896
spec 29 47 891
spec 4897 1 4898
spec 4892 5 4899
refl 4864
law 4901
subst 4889 4863 4868 4900 4902
subst 4867 4869 4826 4888 4903
addS 48 5
law 4905
subst 4862 4864 4826 4904 4906
+ 1 118
= 4857 4908
refl 4855
law 4910
subst 4909 46 48 891 4911
subst 4858 4859 4826 4907 4912
mulS 6 1
law 4914
subst 4854 4855 4826 4913 4915
intro 4916
gen 4917
mp 4829 4852 4918
gen 4919
mp 51 4824 4920
intro 4921
* 39 1615
= 4923 1615
imp 44 4924
all 4925
* 39 0
= 4927 0
ind 44
mul0 39
law 4930
mp 4928 4929 4931
* 39 6
= 4933 1
+ 43 39
+ 338 39
= 4936 1
+ 43 0
s 4938
+ 338 0
s 4940
= 4941 1
s 43
= 339 1615
refl 4943
law 4945
subst 4944 43 1 891 4946
= 4941 1615
add0 43
law 4949
refl 4939
law 4951
subst 4948 4938 43 4950 4952
subst 4942 4943 1615 4947 4953
addS 43 0
law 4955
subst 4937 4939 1615 4954 4956
mulS 39 1
law 4958
subst 4934 4935 1615 4957 4959
intro 4960
gen 4961
mp 4926 4932 4962
mp 45 4922 4963
intro 4964
* 5 39
= 4966 1
+ 4784 1
+ 4680 5
= 4969 1
= 4969 13
refl 4968
law 4972
subst 4971 4784 0 4795 4973
subst 4970 2 1 4622 4974
mulS 1 0
law 4976
subst 4967 4968 1 4975 4977
gen 4978
mp 42 4965 4979
intro 4980
* 0 1615
= 4982 0
imp 37 4983
all 4984
* 0 0
= 4986 0
ind 37
mul0 0
law 4989
mp 4987 4988 4990
* 0 6
= 4992 1
+ 36 0
+ 4788 0
= 4995 1
add0 36
law 4997
subst 4996 36 0 891 4998
mulS 0 1
law 5000
subst 4993 4994 0 4999 5001
intro 5002
gen 5003
mp 4985 4991 5004
mp 38 4981 5005
intro 5006
+ 84 18
= 5008 1
+ 4628 5
= 5010 1
+ 4555 1
+ 17 84
+ 5013 1
+ 17 85
= 5014 5015
spec 4541 17 4542
spec 5016 1 5017
= 5010 13
spec 1605 5 1606
refl 19
law 5021
subst 5019 18 4555 5020 5022
subst 5011 5012 31 5018 5023
= 1 5010
+ 4628 1
+ 84 25
= 5026 5027
= 4512 1048
all 5029
spec 23 17 891
spec 5030 5 5031
spec 5028 1 5032
subst 5025 19 20 5033 5022
subst 5009 19 31 5024 5034
gen 5035
gen 5036
gen 5037
mp 35 5007 5038
intro 5039
+ 17 13
+ 4034 17
= 1 5042
spec 5030 1 5031
spec 4540 5 5044
refl 26
law 5046
subst 5043 26 5041 5045 5047
= 5008 85
refl 20
law 5050
subst 5049 8 13 4578 5051
subst 5009 5041 26 5048 5052
subst 5011 20 26 5053 5033
gen 5054
gen 5055
gen 5056
mp 30 5040 5057
intro 5058
+ 18 1615
+ 17 4671
= 5060 5061
imp 21 5062
all 5063
+ 8 0
+ 5 4678
= 5065 5066
ind 21
+ 18 0
= 5069 1
= 18 25
= 1 4607
refl 4678
law 5073
subst 5072 4678 1 4708 5074
refl 8
law 5076
subst 5071 1 4678 5075 5077
add0 8
law 5079
subst 5070 8 5066 5078 5080
mp 5067 5068 5081
+ 4628 6
= 5083 1
s 19
s 5010
= 5086 1
s 20
s 5008
= 5089 1
+ 17 9
+ 84 4718
= 5092 85
= 1 4714
refl 4671
law 5095
subst 5094 4671 9 4767 5096
refl 5091
law 5098
subst 5093 9 4671 5097 5099
= 1 5092
addS 17 8
law 5102
subst 5101 5091 5088 5103 5099
subst 5090 5091 5061 5100 5104
= 5086 1615
refl 5085
law 5107
subst 5106 19 20 891 5108
subst 5087 5088 5061 5105 5109
addS 18 1
law 5111
subst 5084 5085 5061 5110 5112
intro 5113
gen 5114
mp 5064 5082 5115
gen 5116
gen 5117
mp 24 5059 5118
intro 5119
+ 1615 5
= 4671 5121
imp 14 5122
all 5123
= 4678 2
ind 14
+ 0 5
= 1 5127
refl 2
law 5129
subst 5128 2 1 4622 5130
subst 4608 1 2 5131 4708
mp 5125 5126 5132
= 4714 1
= 4718 1
s 13
+ 6 17
= 1 5137
spec 11 1 891
spec 10 5 5139
refl 5121
law 5141
subst 5138 5121 5136 5140 5142
= 4718 1615
refl 9
law 5145
subst 5144 8 13 891 5146
subst 5135 5136 5121 5143 5147
subst 5134 9 5121 5148 4767
intro 5149
gen 5150
mp 5124 5133 5151
gen 5152
mp 16 5120 5153
intro 5154
+ 6 1615
s 4671
= 5156 5157
imp 10 5158
all 5159
+ 1615 0
s 4678
= 5161 5162
ind 10
+ 6 0
= 5165 1
= 6 1615
refl 1615
law 5168
subst 5167 1 4678 5075 5169
add0 1615
law 5171
subst 5166 1615 5162 5170 5172
mp 5163 5164 5173
+ 118 6
= 5175 1
s 7
+ 118 5
s 5178
= 5179 1
s 9
s 4718
= 5182 1615
refl 5181
law 5184
subst 5183 9 4671 5097 5185
= 5179 1615
refl 5177
law 5188
subst 5187 7 9 891 5189
subst 5180 5181 5157 5186 5190
addS 6 1
law 5192
subst 5176 5177 5157 5191 5193
intro 5194
gen 5195
mp 5160 5174 5196
gen 5197
mp 12 5155 5198
intro 5199
+ 0 1615
= 5201 1615
imp 3 5202
all 5203
+ 0 0
= 5205 0
ind 3
add0 0
law 5208
mp 5206 5207 5209
+ 0 6
= 5211 1
s 2
s 5127
= 5214 1615
refl 5213
law 5216
subst 5215 2 1 891 5217
addS 0 1
law 5219
subst 5212 5213 1615 5218 5220
intro 5221
gen 5222
mp 5204 5210 5223
mp 4 5200 5224"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (n0 * n1)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (n0 * n1)) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (n0 * n1)) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, ((((n4 * n4) + ((n0 * n1) * n7)) = ((Nat.succ 0) + ((n0 * n1) * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((n4 + ((n0 * n1) * n7)) = ((Nat.succ 0) + ((n0 * n1) * n8))) → False)) → False) → False)) → False) → False) → False)) → False) → (((((((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (n0 * n1)) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (n0 * n1)) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, ((((n5 * n5) + ((n0 * n1) * n7)) = ((Nat.succ 0) + ((n0 * n1) * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((n5 + ((n0 * n1) * n7)) = ((Nat.succ 0) + ((n0 * n1) * n8))) → False)) → False) → False)) → False) → False) → False)) → False) → (((((((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (n0 * n1)) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (n0 * n1)) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, ((((n6 * n6) + ((n0 * n1) * n7)) = ((Nat.succ 0) + ((n0 * n1) * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + ((n0 * n1) * n7)) = ((Nat.succ 0) + ((n0 * n1) * n8))) → False)) → False) → False)) → False) → False) → False)) → False) → ((((((∀ n7 : Nat, (((∀ n8 : Nat, (((n4 + ((n0 * n1) * n7)) = (n5 + ((n0 * n1) * n8))) → False)) → False) → False)) → False) → False) → ((((((∀ n7 : Nat, (((∀ n8 : Nat, (((n4 + ((n0 * n1) * n7)) = (n6 + ((n0 * n1) * n8))) → False)) → False) → False)) → False) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((n5 + ((n0 * n1) * n7)) = (n6 + ((n0 * n1) * n8))) → False)) → False) → False)) → False) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = (n0 * n1)) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (n0 * n1)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, ((((n2 * n3) + ((n0 * n1) * n4)) = ((Nat.succ 0) + ((n0 * n1) * n5))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (n0 * n1)) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (n0 * n1)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + ((n0 * n1) * n5)) = ((Nat.succ 0) + ((n0 * n1) * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + ((n0 * n1) * n7)) = (n4 + ((n0 * n1) * n8))) → False)) → False) → False)) → False) → False)) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n3)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + ((n0 * n1) * n7)) = (n4 + ((n0 * n1) * n8))) → False)) → False) → False)) → False) → False)) → False)) → False))) → False)) → False) → False)) → False)))))))) → ((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0))) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0))) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, ((((n1 * n1) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n4)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n5))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((n1 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n4)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n5))) → False)) → False) → False)) → False) → False) → False)) → False) → (((((((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0))) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0))) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, ((((n2 * n2) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n4)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n5))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((n2 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n4)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n5))) → False)) → False) → False)) → False) → False) → False)) → False) → (((((((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0))) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0))) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, ((((n3 * n3) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n4)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n5))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n4)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n5))) → False)) → False) → False)) → False) → False) → False)) → False) → ((((((∀ n4 : Nat, (((∀ n5 : Nat, (((n1 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n4)) = (n2 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n5))) → False)) → False) → False)) → False) → False) → ((((((∀ n4 : Nat, (((∀ n5 : Nat, (((n1 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n4)) = (n3 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n5))) → False)) → False) → False)) → False) → False) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((n2 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n4)) = (n3 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n5))) → False)) → False) → False)) → False) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0))) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0))) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, ((((n1 * n2) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n3)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0))) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0))) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, ((((n3 * n3) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n4)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n5))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n6)) = (n3 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n7))) → False)) → False) → False)) → False) → False)) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n2)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n6)) = (n3 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n7))) → False)) → False) → False)) → False) → False)) → False)) → False))) → False)) → False) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (n0 * n1))) → ((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, ((((∃ n7 : Nat, (((Nat.succ n4) + n7) = (n0 * n1))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (n0 * n1))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, (((n4 * n4) + ((n0 * n1) * n7)) = ((Nat.succ 0) + ((n0 * n1) * n8))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, ((n4 + ((n0 * n1) * n7)) = ((Nat.succ 0) + ((n0 * n1) * n8))))) → False)) ∧ ((((∃ n7 : Nat, (((Nat.succ n5) + n7) = (n0 * n1))) ∧ ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (n0 * n1))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, (((n5 * n5) + ((n0 * n1) * n7)) = ((Nat.succ 0) + ((n0 * n1) * n8))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, ((n5 + ((n0 * n1) * n7)) = ((Nat.succ 0) + ((n0 * n1) * n8))))) → False)) ∧ ((((∃ n7 : Nat, (((Nat.succ n6) + n7) = (n0 * n1))) ∧ ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (n0 * n1))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, (((n6 * n6) + ((n0 * n1) * n7)) = ((Nat.succ 0) + ((n0 * n1) * n8))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, ((n6 + ((n0 * n1) * n7)) = ((Nat.succ 0) + ((n0 * n1) * n8))))) → False)) ∧ (((∃ n7 : Nat, (∃ n8 : Nat, ((n4 + ((n0 * n1) * n7)) = (n5 + ((n0 * n1) * n8))))) → False) ∧ (((∃ n7 : Nat, (∃ n8 : Nat, ((n4 + ((n0 * n1) * n7)) = (n6 + ((n0 * n1) * n8))))) → False) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, ((n5 + ((n0 * n1) * n7)) = (n6 + ((n0 * n1) * n8))))) → False))))))))) → (((∃ n4 : Nat, (((Nat.succ n2) + n4) = (n0 * n1))) ∧ ((∃ n4 : Nat, (((Nat.succ n3) + n4) = (n0 * n1))) ∧ (∃ n4 : Nat, (∃ n5 : Nat, (((n2 * n3) + ((n0 * n1) * n4)) = ((Nat.succ 0) + ((n0 * n1) * n5))))))) → (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (n0 * n1))) ∧ ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (n0 * n1))) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + ((n0 * n1) * n5)) = ((Nat.succ 0) + ((n0 * n1) * n6))))))) ∧ (∀ n5 : Nat, (∀ n6 : Nat, ((((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, ((n6 + ((n0 * n1) * n7)) = (n4 + ((n0 * n1) * n8))))) → False)) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n3)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n3))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + ((n0 * n1) * n7)) = (n4 + ((n0 * n1) * n8))))))) → False)))))))))))) → ((∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ n1) + n4) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)))) ∧ (∃ n4 : Nat, (∃ n5 : Nat, (((n1 * n1) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n4)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n5))))))) ∧ ((∃ n4 : Nat, (∃ n5 : Nat, ((n1 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n4)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n5))))) → False)) ∧ ((((∃ n4 : Nat, (((Nat.succ n2) + n4) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)))) ∧ ((∃ n4 : Nat, (((Nat.succ n2) + n4) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)))) ∧ (∃ n4 : Nat, (∃ n5 : Nat, (((n2 * n2) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n4)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n5))))))) ∧ ((∃ n4 : Nat, (∃ n5 : Nat, ((n2 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n4)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n5))))) → False)) ∧ ((((∃ n4 : Nat, (((Nat.succ n3) + n4) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)))) ∧ ((∃ n4 : Nat, (((Nat.succ n3) + n4) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)))) ∧ (∃ n4 : Nat, (∃ n5 : Nat, (((n3 * n3) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n4)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n5))))))) ∧ ((∃ n4 : Nat, (∃ n5 : Nat, ((n3 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n4)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n5))))) → False)) ∧ (((∃ n4 : Nat, (∃ n5 : Nat, ((n1 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n4)) = (n2 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n5))))) → False) ∧ (((∃ n4 : Nat, (∃ n5 : Nat, ((n1 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n4)) = (n3 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n5))))) → False) ∧ ((∃ n4 : Nat, (∃ n5 : Nat, ((n2 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n4)) = (n3 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n5))))) → False)))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ n1) + n3) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)))) ∧ ((∃ n3 : Nat, (((Nat.succ n2) + n3) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)))) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((n1 * n2) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n3)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n4))))))) → (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ n3) + n4) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)))) ∧ ((∃ n4 : Nat, (((Nat.succ n3) + n4) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)))) ∧ (∃ n4 : Nat, (∃ n5 : Nat, (((n3 * n3) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n4)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n5))))))) ∧ (∀ n4 : Nat, (∀ n5 : Nat, ((((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n6)) = (n3 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n7))))) → False)) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n2)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n2))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n6)) = (n3 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * (Nat.succ n0)) * n7))))))) → False))))))))))) :=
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
