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
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
s 10
+ 11 2
= 12 4
imp 13 6
all 14
imp 15 6
v n1
s 17
+ 18 2
= 19 4
imp 20 6
all 21
imp 22 6
* 4 10
v n4
* 25 17
+ 24 26
* 25 2
+ 1 28
= 27 29
imp 30 6
all 31
imp 32 6
imp 33 6
all 34
imp 35 6
imp 36 6
imp 23 37
imp 38 6
imp 39 6
imp 16 40
imp 41 6
= 3 17
imp 43 6
all 44
imp 45 6
s 1
+ 47 2
* 1 17
s 49
= 48 50
imp 51 6
all 52
imp 53 6
* 2 50
+ 55 1
= 10 56
imp 57 6
all 58
imp 59 6
imp 60 6
imp 54 61
imp 62 6
v n6
= 12 64
imp 65 6
all 66
imp 67 6
* 11 4
s 69
= 19 70
imp 71 6
all 72
imp 73 6
* 2 70
+ 75 17
= 25 76
imp 77 6
all 78
imp 79 6
imp 80 6
imp 74 81
imp 82 6
v n9
* 17 84
s 85
+ 86 2
s 11
* 88 4
s 89
= 87 90
imp 91 6
all 92
imp 93 6
* 2 90
+ 95 85
= 25 96
imp 97 6
all 98
imp 99 6
imp 100 6
imp 94 101
imp 102 6
imp 83 103
imp 68 104
all 105
all 106
s 4
+ 108 2
s 25
* 110 17
s 111
= 109 112
imp 113 6
all 114
imp 115 6
* 2 112
+ 117 4
= 10 118
imp 119 6
all 120
imp 121 6
imp 122 6
imp 116 123
imp 124 6
imp 125 6
imp 107 126
imp 127 6
imp 128 6
imp 63 129
imp 130 6
imp 131 6
all 132
imp 133 6
imp 134 6
all 135
imp 136 6
v n7
* 138 17
+ 10 139
* 138 2
+ 1 141
= 140 142
imp 143 6
all 144
imp 145 6
imp 146 6
all 147
imp 148 6
imp 149 6
imp 137 150
imp 151 6
imp 152 6
all 153
imp 154 6
* 10 2
= 156 17
imp 157 6
all 158
imp 159 6
imp 155 160
imp 160 155
imp 162 6
imp 161 163
imp 164 6
all 165
imp 166 6
imp 46 167
imp 168 6
imp 169 6
all 170
imp 171 6
imp 42 172
imp 9 173
all 174
all 175
all 176
v n10
* 17 178
s 179
+ 180 2
= 181 90
imp 182 6
all 183
imp 184 6
+ 95 179
= 25 186
imp 187 6
all 188
imp 189 6
imp 190 6
imp 185 191
imp 192 6
imp 83 193
imp 68 194
all 195
all 196
imp 197 126
imp 198 6
imp 199 6
imp 63 200
imp 201 6
imp 202 6
all 203
imp 204 6
imp 205 6
all 206
imp 207 6
v n8
* 84 209
* 210 17
+ 10 211
* 210 2
+ 1 213
= 212 214
imp 215 6
all 216
imp 217 6
imp 218 6
all 219
imp 220 6
imp 221 6
imp 208 222
imp 223 6
imp 224 6
all 225
imp 226 6
= 28 17
imp 228 6
all 229
imp 230 6
imp 227 231
imp 231 227
imp 233 6
imp 232 234
imp 235 6
all 236
imp 237 6
imp 9 238
imp 239 6
v n5
* 64 241
= 12 242
imp 243 6
all 244
imp 245 6
* 4 4
* 138 64
* 248 17
+ 247 249
* 248 2
+ 1 251
= 250 252
imp 253 6
all 254
imp 255 6
imp 256 6
all 257
imp 258 6
imp 259 6
imp 246 260
imp 261 6
imp 262 6
imp 246 263
imp 264 6
+ 4 249
= 266 252
imp 267 6
all 268
imp 269 6
imp 270 6
all 271
imp 272 6
imp 273 6
imp 274 6
imp 265 275
imp 276 6
= 19 242
imp 278 6
all 279
imp 280 6
* 10 10
+ 282 249
= 283 252
imp 284 6
all 285
imp 286 6
imp 287 6
all 288
imp 289 6
imp 290 6
imp 281 291
imp 292 6
imp 293 6
imp 281 294
imp 295 6
+ 10 249
= 297 252
imp 298 6
all 299
imp 300 6
imp 301 6
all 302
imp 303 6
imp 304 6
imp 305 6
imp 296 306
imp 307 6
+ 241 213
= 212 309
imp 310 6
all 311
imp 312 6
imp 313 6
all 314
imp 315 6
imp 316 6
imp 208 317
imp 318 6
imp 319 6
all 320
imp 321 6
imp 322 6
all 323
imp 324 6
+ 25 213
= 212 326
imp 327 6
all 328
imp 329 6
imp 330 6
all 331
imp 332 6
imp 333 6
imp 208 334
imp 335 6
imp 336 6
all 337
imp 338 6
imp 339 6
all 340
imp 341 6
+ 10 251
= 266 343
imp 344 6
all 345
imp 346 6
imp 347 6
all 348
imp 349 6
imp 342 350
imp 325 351
imp 308 352
imp 277 353
imp 240 354
all 355
all 356
all 357
all 358
all 359
all 360
* 25 4
= 3 362
imp 363 6
all 364
imp 365 6
= 109 248
imp 367 6
all 368
imp 369 6
* 25 25
* 209 138
* 372 17
+ 371 373
* 372 2
+ 1 375
= 374 376
imp 377 6
all 378
imp 379 6
imp 380 6
all 381
imp 382 6
imp 383 6
imp 370 384
imp 385 6
imp 386 6
imp 370 387
imp 388 6
+ 25 373
= 390 376
imp 391 6
all 392
imp 393 6
imp 394 6
all 395
imp 396 6
imp 397 6
imp 398 6
imp 389 399
imp 400 6
= 12 248
imp 402 6
all 403
imp 404 6
+ 247 373
= 406 376
imp 407 6
all 408
imp 409 6
imp 410 6
all 411
imp 412 6
imp 413 6
imp 405 414
imp 415 6
imp 416 6
imp 405 417
imp 418 6
+ 4 373
= 420 376
imp 421 6
all 422
imp 423 6
imp 424 6
all 425
imp 426 6
imp 427 6
imp 428 6
imp 419 429
imp 430 6
= 19 248
imp 432 6
all 433
imp 434 6
+ 282 373
= 436 376
imp 437 6
all 438
imp 439 6
imp 440 6
all 441
imp 442 6
imp 443 6
imp 435 444
imp 445 6
imp 446 6
imp 435 447
imp 448 6
+ 10 373
= 450 376
imp 451 6
all 452
imp 453 6
imp 454 6
all 455
imp 456 6
imp 457 6
imp 458 6
imp 449 459
imp 460 6
+ 4 375
= 390 462
imp 463 6
all 464
imp 465 6
imp 466 6
all 467
imp 468 6
imp 469 6
+ 10 375
= 390 471
imp 472 6
all 473
imp 474 6
imp 475 6
all 476
imp 477 6
imp 478 6
= 420 471
imp 480 6
all 481
imp 482 6
imp 483 6
all 484
imp 485 6
imp 486 6
imp 487 6
imp 479 488
imp 489 6
imp 490 6
imp 470 491
imp 492 6
imp 493 6
imp 461 494
imp 495 6
imp 496 6
imp 431 497
imp 498 6
imp 499 6
imp 401 500
imp 501 6
imp 502 6
all 503
imp 504 6
imp 505 6
all 506
imp 507 6
imp 508 6
all 509
imp 510 6
= 12 362
imp 512 6
all 513
imp 514 6
= 19 362
imp 516 6
all 517
imp 518 6
* 241 25
* 520 17
+ 24 521
* 520 2
+ 1 523
= 522 524
imp 525 6
all 526
imp 527 6
imp 528 6
all 529
imp 530 6
imp 531 6
imp 519 532
imp 533 6
imp 534 6
imp 515 535
imp 536 6
= 19 520
imp 538 6
all 539
imp 540 6
* 242 17
+ 282 542
* 242 2
+ 1 544
= 543 545
imp 546 6
all 547
imp 548 6
imp 549 6
all 550
imp 551 6
imp 552 6
imp 541 553
imp 554 6
imp 555 6
imp 541 556
imp 557 6
+ 25 375
= 450 559
imp 560 6
all 561
imp 562 6
imp 563 6
all 564
imp 565 6
imp 566 6
imp 137 567
* 17 209
s 569
+ 570 2
= 571 90
imp 572 6
all 573
imp 574 6
+ 95 569
= 25 576
imp 577 6
all 578
imp 579 6
imp 580 6
imp 575 581
imp 582 6
imp 83 583
imp 68 584
all 585
all 586
imp 587 126
imp 588 6
imp 589 6
imp 63 590
imp 591 6
imp 592 6
all 593
imp 594 6
imp 595 6
all 596
imp 597 6
imp 598 567
imp 599 6
imp 568 600
imp 601 6
all 602
all 603
imp 604 6
imp 558 605
imp 606 6
imp 607 6
all 608
imp 609 6
imp 537 610
imp 511 611
imp 366 612
all 613
all 614
all 615
all 616
imp 361 617
imp 177 618"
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
* 0 1
= 31 0
all 32
* 6 1
* 5 1
+ 35 1
= 34 36
all 37
all 38
* 1 5
= 35 40
all 41
all 42
s 0
+ 44 1
v n3
= 45 46
bot
imp 47 48
all 49
imp 50 48
s 17
+ 52 1
= 53 46
imp 54 48
all 55
imp 56 48
= 7 46
imp 58 48
all 59
imp 60 48
* 46 17
v n4
* 63 5
+ 62 64
* 63 1
+ 44 66
= 65 67
imp 68 48
all 69
imp 70 48
imp 71 48
all 72
imp 73 48
imp 74 48
imp 61 75
imp 76 48
imp 77 48
imp 57 78
imp 79 48
= 45 5
imp 81 48
all 82
imp 83 48
s 44
+ 85 1
* 44 5
s 87
= 86 88
imp 89 48
all 90
imp 91 48
* 1 88
+ 93 44
= 17 94
imp 95 48
all 96
imp 97 48
imp 98 48
imp 92 99
imp 100 48
v n6
= 53 102
imp 103 48
all 104
imp 105 48
* 52 46
s 107
= 7 108
imp 109 48
all 110
imp 111 48
* 1 108
+ 113 5
= 63 114
imp 115 48
all 116
imp 117 48
imp 118 48
imp 112 119
imp 120 48
v n9
* 5 122
s 123
+ 124 1
s 52
* 126 46
s 127
= 125 128
imp 129 48
all 130
imp 131 48
* 1 128
+ 133 123
= 63 134
imp 135 48
all 136
imp 137 48
imp 138 48
imp 132 139
imp 140 48
imp 121 141
imp 106 142
all 143
all 144
s 46
+ 146 1
s 63
* 148 5
s 149
= 147 150
imp 151 48
all 152
imp 153 48
* 1 150
+ 155 46
= 17 156
imp 157 48
all 158
imp 159 48
imp 160 48
imp 154 161
imp 162 48
imp 163 48
imp 145 164
imp 165 48
imp 166 48
imp 101 167
imp 168 48
imp 169 48
all 170
imp 171 48
imp 172 48
all 173
imp 174 48
v n7
* 176 5
+ 17 177
* 176 1
+ 44 179
= 178 180
imp 181 48
all 182
imp 183 48
imp 184 48
all 185
imp 186 48
imp 187 48
imp 175 188
imp 189 48
imp 190 48
all 191
imp 192 48
* 17 1
= 194 5
imp 195 48
all 196
imp 197 48
imp 193 198
imp 198 193
imp 200 48
imp 199 201
imp 202 48
all 203
imp 204 48
imp 84 205
imp 206 48
imp 207 48
all 208
imp 209 48
imp 80 210
imp 51 211
all 212
all 213
all 214
v n10
* 5 216
s 217
+ 218 1
= 219 128
imp 220 48
all 221
imp 222 48
+ 133 217
= 63 224
imp 225 48
all 226
imp 227 48
imp 228 48
imp 223 229
imp 230 48
imp 121 231
imp 106 232
all 233
all 234
imp 235 164
imp 236 48
imp 237 48
imp 101 238
imp 239 48
imp 240 48
all 241
imp 242 48
imp 243 48
all 244
imp 245 48
v n8
* 122 247
* 248 5
+ 17 249
* 248 1
+ 44 251
= 250 252
imp 253 48
all 254
imp 255 48
imp 256 48
all 257
imp 258 48
imp 259 48
imp 246 260
imp 261 48
imp 262 48
all 263
imp 264 48
= 66 5
imp 266 48
all 267
imp 268 48
imp 265 269
imp 269 265
imp 271 48
imp 270 272
imp 273 48
all 274
imp 275 48
imp 51 276
imp 277 48
v n5
* 102 279
= 53 280
imp 281 48
all 282
imp 283 48
* 46 46
* 176 102
* 286 5
+ 285 287
* 286 1
+ 44 289
= 288 290
imp 291 48
all 292
imp 293 48
imp 294 48
all 295
imp 296 48
imp 297 48
imp 284 298
imp 299 48
imp 300 48
imp 284 301
imp 302 48
+ 46 287
= 304 290
imp 305 48
all 306
imp 307 48
imp 308 48
all 309
imp 310 48
imp 311 48
imp 312 48
imp 303 313
imp 314 48
= 7 280
imp 316 48
all 317
imp 318 48
* 17 17
+ 320 287
= 321 290
imp 322 48
all 323
imp 324 48
imp 325 48
all 326
imp 327 48
imp 328 48
imp 319 329
imp 330 48
imp 331 48
imp 319 332
imp 333 48
+ 17 287
= 335 290
imp 336 48
all 337
imp 338 48
imp 339 48
all 340
imp 341 48
imp 342 48
imp 343 48
imp 334 344
imp 345 48
+ 279 251
= 250 347
imp 348 48
all 349
imp 350 48
imp 351 48
all 352
imp 353 48
imp 354 48
imp 246 355
imp 356 48
imp 357 48
all 358
imp 359 48
imp 360 48
all 361
imp 362 48
+ 63 251
= 250 364
imp 365 48
all 366
imp 367 48
imp 368 48
all 369
imp 370 48
imp 371 48
imp 246 372
imp 373 48
imp 374 48
all 375
imp 376 48
imp 377 48
all 378
imp 379 48
+ 17 289
= 304 381
imp 382 48
all 383
imp 384 48
imp 385 48
all 386
imp 387 48
imp 380 388
imp 363 389
imp 346 390
imp 315 391
imp 278 392
all 393
all 394
all 395
all 396
all 397
all 398
imp 399 212
imp 215 400
all 401
all 402
all 403
imp 399 393
imp 215 405
all 406
all 407
all 408
all 409
all 410
all 411
* 63 46
= 45 413
imp 414 48
all 415
imp 416 48
= 147 286
imp 418 48
all 419
imp 420 48
* 63 63
* 247 176
* 423 5
+ 422 424
* 423 1
+ 44 426
= 425 427
imp 428 48
all 429
imp 430 48
imp 431 48
all 432
imp 433 48
imp 434 48
imp 421 435
imp 436 48
imp 437 48
imp 421 438
imp 439 48
+ 63 424
= 441 427
imp 442 48
all 443
imp 444 48
imp 445 48
all 446
imp 447 48
imp 448 48
imp 449 48
imp 440 450
imp 451 48
= 53 286
imp 453 48
all 454
imp 455 48
+ 285 424
= 457 427
imp 458 48
all 459
imp 460 48
imp 461 48
all 462
imp 463 48
imp 464 48
imp 456 465
imp 466 48
imp 467 48
imp 456 468
imp 469 48
+ 46 424
= 471 427
imp 472 48
all 473
imp 474 48
imp 475 48
all 476
imp 477 48
imp 478 48
imp 479 48
imp 470 480
imp 481 48
= 7 286
imp 483 48
all 484
imp 485 48
+ 320 424
= 487 427
imp 488 48
all 489
imp 490 48
imp 491 48
all 492
imp 493 48
imp 494 48
imp 486 495
imp 496 48
imp 497 48
imp 486 498
imp 499 48
+ 17 424
= 501 427
imp 502 48
all 503
imp 504 48
imp 505 48
all 506
imp 507 48
imp 508 48
imp 509 48
imp 500 510
imp 511 48
+ 46 426
= 441 513
imp 514 48
all 515
imp 516 48
imp 517 48
all 518
imp 519 48
imp 520 48
+ 17 426
= 441 522
imp 523 48
all 524
imp 525 48
imp 526 48
all 527
imp 528 48
imp 529 48
= 471 522
imp 531 48
all 532
imp 533 48
imp 534 48
all 535
imp 536 48
imp 537 48
imp 538 48
imp 530 539
imp 540 48
imp 541 48
imp 521 542
imp 543 48
imp 544 48
imp 512 545
imp 546 48
imp 547 48
imp 482 548
imp 549 48
imp 550 48
imp 452 551
imp 552 48
imp 553 48
all 554
imp 555 48
imp 556 48
all 557
imp 558 48
imp 559 48
all 560
imp 561 48
= 53 413
imp 563 48
all 564
imp 565 48
= 7 413
imp 567 48
all 568
imp 569 48
* 279 63
* 571 5
+ 62 572
* 571 1
+ 44 574
= 573 575
imp 576 48
all 577
imp 578 48
imp 579 48
all 580
imp 581 48
imp 582 48
imp 570 583
imp 584 48
imp 585 48
imp 566 586
imp 587 48
= 7 571
imp 589 48
all 590
imp 591 48
* 280 5
+ 320 593
* 280 1
+ 44 595
= 594 596
imp 597 48
all 598
imp 599 48
imp 600 48
all 601
imp 602 48
imp 603 48
imp 592 604
imp 605 48
imp 606 48
imp 592 607
imp 608 48
+ 63 426
= 501 610
imp 611 48
all 612
imp 613 48
imp 614 48
all 615
imp 616 48
imp 617 48
imp 175 618
* 5 247
s 620
+ 621 1
= 622 128
imp 623 48
all 624
imp 625 48
+ 133 620
= 63 627
imp 628 48
all 629
imp 630 48
imp 631 48
imp 626 632
imp 633 48
imp 121 634
imp 106 635
all 636
all 637
imp 638 164
imp 639 48
imp 640 48
imp 101 641
imp 642 48
imp 643 48
all 644
imp 645 48
imp 646 48
all 647
imp 648 48
imp 649 618
imp 650 48
imp 619 651
imp 652 48
all 653
all 654
imp 655 48
imp 609 656
imp 657 48
imp 658 48
all 659
imp 660 48
imp 588 661
imp 562 662
imp 417 663
imp 399 664
imp 215 665
all 666
all 667
all 668
all 669
= 45 571
imp 671 48
all 672
imp 673 48
= 147 423
imp 675 48
all 676
imp 677 48
+ 422 249
= 679 252
imp 680 48
all 681
imp 682 48
imp 683 48
all 684
imp 685 48
imp 686 48
imp 678 687
imp 688 48
imp 689 48
imp 678 690
imp 691 48
+ 63 249
= 693 252
imp 694 48
all 695
imp 696 48
imp 697 48
all 698
imp 699 48
imp 700 48
imp 701 48
imp 692 702
imp 703 48
= 53 423
imp 705 48
all 706
imp 707 48
+ 285 249
= 709 252
imp 710 48
all 711
imp 712 48
imp 713 48
all 714
imp 715 48
imp 716 48
imp 708 717
imp 718 48
imp 719 48
imp 708 720
imp 721 48
+ 46 249
= 723 252
imp 724 48
all 725
imp 726 48
imp 727 48
all 728
imp 729 48
imp 730 48
imp 731 48
imp 722 732
imp 733 48
= 7 423
imp 735 48
all 736
imp 737 48
+ 320 249
= 739 252
imp 740 48
all 741
imp 742 48
imp 743 48
all 744
imp 745 48
imp 746 48
imp 738 747
imp 748 48
imp 749 48
imp 738 750
imp 751 48
imp 260 48
imp 752 753
imp 754 48
+ 46 251
= 693 756
imp 757 48
all 758
imp 759 48
imp 760 48
all 761
imp 762 48
imp 763 48
+ 17 251
= 693 765
imp 766 48
all 767
imp 768 48
imp 769 48
all 770
imp 771 48
imp 772 48
= 723 765
imp 774 48
all 775
imp 776 48
imp 777 48
all 778
imp 779 48
imp 780 48
imp 781 48
imp 773 782
imp 783 48
imp 784 48
imp 764 785
imp 786 48
imp 787 48
imp 755 788
imp 789 48
imp 790 48
imp 734 791
imp 792 48
imp 793 48
imp 704 794
imp 795 48
imp 796 48
all 797
imp 798 48
imp 799 48
all 800
imp 801 48
imp 802 48
all 803
imp 804 48
= 147 571
imp 806 48
all 807
imp 808 48
* 63 17
+ 810 593
= 811 596
imp 812 48
all 813
imp 814 48
imp 815 48
all 816
imp 817 48
imp 818 48
imp 592 819
imp 820 48
imp 821 48
imp 809 822
imp 823 48
imp 649 372
imp 825 48
imp 373 826
imp 827 48
all 828
all 829
imp 830 48
imp 334 831
imp 832 48
imp 833 48
all 834
imp 835 48
imp 824 836
imp 805 837
imp 674 838
imp 399 839
imp 215 840
= 45 280
imp 842 48
all 843
imp 844 48
= 147 248
imp 846 48
all 847
imp 848 48
* 216 122
* 850 5
+ 422 851
* 850 1
+ 44 853
= 852 854
imp 855 48
all 856
imp 857 48
imp 858 48
all 859
imp 860 48
imp 861 48
imp 849 862
imp 863 48
imp 864 48
imp 849 865
imp 866 48
+ 63 851
= 868 854
imp 869 48
all 870
imp 871 48
imp 872 48
all 873
imp 874 48
imp 875 48
imp 876 48
imp 867 877
imp 878 48
= 53 248
imp 880 48
all 881
imp 882 48
+ 285 851
= 884 854
imp 885 48
all 886
imp 887 48
imp 888 48
all 889
imp 890 48
imp 891 48
imp 883 892
imp 893 48
imp 894 48
imp 883 895
imp 896 48
+ 46 851
= 898 854
imp 899 48
all 900
imp 901 48
imp 902 48
all 903
imp 904 48
imp 905 48
imp 906 48
imp 897 907
imp 908 48
= 7 248
imp 910 48
all 911
imp 912 48
+ 320 851
= 914 854
imp 915 48
all 916
imp 917 48
imp 918 48
all 919
imp 920 48
imp 921 48
imp 913 922
imp 923 48
imp 924 48
imp 913 925
imp 926 48
+ 17 851
= 928 854
imp 929 48
all 930
imp 931 48
imp 932 48
all 933
imp 934 48
imp 935 48
imp 936 48
imp 927 937
imp 938 48
+ 46 853
= 868 940
imp 941 48
all 942
imp 943 48
imp 944 48
all 945
imp 946 48
imp 947 48
+ 17 853
= 868 949
imp 950 48
all 951
imp 952 48
imp 953 48
all 954
imp 955 48
imp 956 48
= 898 949
imp 958 48
all 959
imp 960 48
imp 961 48
all 962
imp 963 48
imp 964 48
imp 965 48
imp 957 966
imp 967 48
imp 968 48
imp 948 969
imp 970 48
imp 971 48
imp 939 972
imp 973 48
imp 974 48
imp 909 975
imp 976 48
imp 977 48
imp 879 978
imp 979 48
imp 980 48
all 981
imp 982 48
imp 983 48
all 984
imp 985 48
imp 986 48
all 987
imp 988 48
+ 62 287
= 990 290
imp 991 48
all 992
imp 993 48
imp 994 48
all 995
imp 996 48
imp 997 48
imp 319 998
imp 999 48
imp 1000 48
imp 284 1001
imp 1002 48
+ 63 853
= 928 1004
imp 1005 48
all 1006
imp 1007 48
imp 1008 48
all 1009
imp 1010 48
imp 1011 48
imp 175 1012
imp 649 1012
imp 1014 48
imp 1013 1015
imp 1016 48
all 1017
all 1018
imp 1019 48
imp 500 1020
imp 1021 48
imp 1022 48
all 1023
imp 1024 48
imp 1003 1025
imp 989 1026
imp 845 1027
imp 399 1028
imp 215 1029
all 1030
* 176 46
= 45 1032
imp 1033 48
all 1034
imp 1035 48
* 216 102
= 147 1037
imp 1038 48
all 1039
imp 1040 48
v n11
* 1042 176
* 1043 5
+ 422 1044
* 1043 1
+ 44 1046
= 1045 1047
imp 1048 48
all 1049
imp 1050 48
imp 1051 48
all 1052
imp 1053 48
imp 1054 48
imp 1041 1055
imp 1056 48
imp 1057 48
imp 1041 1058
imp 1059 48
+ 63 1044
= 1061 1047
imp 1062 48
all 1063
imp 1064 48
imp 1065 48
all 1066
imp 1067 48
imp 1068 48
imp 1069 48
imp 1060 1070
imp 1071 48
= 53 1037
imp 1073 48
all 1074
imp 1075 48
+ 285 1044
= 1077 1047
imp 1078 48
all 1079
imp 1080 48
imp 1081 48
all 1082
imp 1083 48
imp 1084 48
imp 1076 1085
imp 1086 48
imp 1087 48
imp 1076 1088
imp 1089 48
+ 46 1044
= 1091 1047
imp 1092 48
all 1093
imp 1094 48
imp 1095 48
all 1096
imp 1097 48
imp 1098 48
imp 1099 48
imp 1090 1100
imp 1101 48
= 7 1037
imp 1103 48
all 1104
imp 1105 48
+ 320 1044
= 1107 1047
imp 1108 48
all 1109
imp 1110 48
imp 1111 48
all 1112
imp 1113 48
imp 1114 48
imp 1106 1115
imp 1116 48
imp 1117 48
imp 1106 1118
imp 1119 48
+ 17 1044
= 1121 1047
imp 1122 48
all 1123
imp 1124 48
imp 1125 48
all 1126
imp 1127 48
imp 1128 48
imp 1129 48
imp 1120 1130
imp 1131 48
+ 46 1046
= 1061 1133
imp 1134 48
all 1135
imp 1136 48
imp 1137 48
all 1138
imp 1139 48
imp 1140 48
+ 17 1046
= 1061 1142
imp 1143 48
all 1144
imp 1145 48
imp 1146 48
all 1147
imp 1148 48
imp 1149 48
= 1091 1142
imp 1151 48
all 1152
imp 1153 48
imp 1154 48
all 1155
imp 1156 48
imp 1157 48
imp 1158 48
imp 1150 1159
imp 1160 48
imp 1161 48
imp 1141 1162
imp 1163 48
imp 1164 48
imp 1132 1165
imp 1166 48
imp 1167 48
imp 1102 1168
imp 1169 48
imp 1170 48
imp 1072 1171
imp 1172 48
imp 1173 48
all 1174
imp 1175 48
imp 1176 48
all 1177
imp 1178 48
imp 1179 48
all 1180
imp 1181 48
= 53 1032
imp 1183 48
all 1184
imp 1185 48
= 7 1032
imp 1187 48
all 1188
imp 1189 48
* 247 63
* 1191 5
+ 62 1192
* 1191 1
+ 44 1194
= 1193 1195
imp 1196 48
all 1197
imp 1198 48
imp 1199 48
all 1200
imp 1201 48
imp 1202 48
imp 1190 1203
imp 1204 48
imp 1205 48
imp 1186 1206
imp 1207 48
= 7 1191
imp 1209 48
all 1210
imp 1211 48
* 122 279
* 1213 5
+ 320 1214
* 1213 1
+ 44 1216
= 1215 1217
imp 1218 48
all 1219
imp 1220 48
imp 1221 48
all 1222
imp 1223 48
imp 1224 48
imp 1212 1225
imp 1226 48
imp 1227 48
imp 1212 1228
imp 1229 48
+ 63 1046
= 1121 1231
imp 1232 48
all 1233
imp 1234 48
imp 1235 48
all 1236
imp 1237 48
imp 1238 48
imp 175 1239
imp 649 1239
imp 1241 48
imp 1240 1242
imp 1243 48
all 1244
all 1245
imp 1246 48
imp 1230 1247
imp 1248 48
imp 1249 48
all 1250
imp 1251 48
imp 1208 1252
imp 1182 1253
imp 1036 1254
imp 399 1255
imp 215 1256
all 1257
all 1258
hyp
spec 669 46 1260
spec 1259 17 1261
spec 1031 5 1262
spec 841 1 1263
mp 215 1264 1260
mp 399 1265 1260
gen 1266
gen 1267
gen 1268
gen 1269
intro 1270
intro 1271
intro 1272
imp 175 509
imp 1274 48
imp 1275 48
all 1276
imp 1277 48
imp 1278 198
imp 198 1278
imp 1280 48
imp 1279 1281
imp 1282 48
all 1283
imp 1284 48
imp 84 1285
imp 1286 48
imp 1287 48
all 1288
imp 265 198
imp 198 265
imp 1291 48
imp 1290 1292
imp 1293 48
all 1294
imp 1295 48
imp 84 1296
imp 1297 48
imp 1298 48
all 1299
imp 1300 48
imp 824 1301
imp 674 1302
imp 399 1303
imp 215 1304
imp 175 936
imp 1306 48
imp 1307 48
all 1308
imp 1309 48
imp 1310 198
imp 198 1310
imp 1312 48
imp 1311 1313
imp 1314 48
all 1315
imp 1316 48
imp 84 1317
imp 1318 48
imp 1319 48
all 1320
imp 1321 48
imp 1003 1322
imp 845 1323
imp 399 1324
imp 215 1325
all 1326
spec 403 62 1260
spec 1327 5 1328
spec 1305 1 1329
mp 215 1330 1260
mp 399 1331 1260
mp 417 1332 1260
mp 588 1333 1260
imp 175 372
imp 1335 48
imp 373 1336
imp 1337 48
all 1338
all 1339
imp 1340 48
imp 334 1341
imp 1342 48
imp 1343 48
all 1344
imp 1345 48
imp 175 260
imp 1347 48
imp 1348 48
all 1349
imp 1350 48
imp 1351 198
imp 198 1351
imp 1353 48
imp 1352 1354
imp 1355 48
all 1356
imp 1357 48
imp 84 1358
imp 1359 48
imp 1360 48
all 1361
= 53 571
imp 1363 48
all 1364
imp 1365 48
* 46 63
+ 1367 593
= 1368 596
imp 1369 48
all 1370
imp 1371 48
imp 1372 48
all 1373
imp 1374 48
imp 1375 48
imp 809 1376
imp 1377 48
imp 1378 48
imp 1366 1379
imp 1380 48
= 147 280
imp 1382 48
all 1383
imp 1384 48
+ 810 287
= 1386 290
imp 1387 48
all 1388
imp 1389 48
imp 1390 48
all 1391
imp 1392 48
imp 1393 48
imp 319 1394
imp 1395 48
imp 1396 48
imp 1385 1397
imp 1398 48
imp 246 936
imp 1400 48
imp 1401 48
all 1402
imp 1403 48
imp 1404 198
imp 198 1404
imp 1406 48
imp 1405 1407
imp 1408 48
all 1409
imp 1410 48
imp 84 1411
imp 1412 48
imp 1413 48
all 1414
imp 1415 48
imp 1399 1416
imp 845 1417
imp 399 1418
imp 215 1419
= 45 286
imp 1421 48
all 1422
imp 1423 48
+ 62 424
= 1425 427
imp 1426 48
all 1427
imp 1428 48
imp 1429 48
all 1430
imp 1431 48
imp 1432 48
imp 486 1433
imp 1434 48
imp 1435 48
imp 456 1436
imp 1437 48
* 1042 216
* 1439 5
+ 17 1440
* 1439 1
+ 44 1442
= 1441 1443
imp 1444 48
all 1445
imp 1446 48
imp 1447 48
all 1448
imp 1449 48
imp 1450 48
imp 175 1451
imp 1452 48
imp 1453 48
all 1454
imp 1455 48
imp 1456 198
imp 198 1456
imp 1458 48
imp 1457 1459
imp 1460 48
all 1461
imp 1462 48
imp 84 1463
imp 1464 48
imp 1465 48
all 1466
imp 1467 48
imp 1438 1468
imp 1424 1469
imp 399 1470
imp 215 1471
all 1472
spec 403 413 1260
spec 1473 5 1474
spec 1420 17 1475
mp 215 1476 1260
mp 399 1477 1260
mp 674 1478 1260
+ 413 593
= 1480 596
imp 1481 48
all 1482
imp 1483 48
imp 1484 48
all 1485
imp 1486 48
imp 1487 48
imp 1366 1488
imp 1489 48
imp 1490 48
imp 809 1491
mp 1490 1260 1260
intro 1493
intro 1494
mp 1492 1260 1495
intro 1496
dne 1497
mp 1366 1260 1260
intro 1499
intro 1500
mp 1489 1498 1501
intro 1502
dne 1503
mp 1366 1260 1504
mp 809 1260 1260
intro 1506
intro 1507
mp 1492 1260 1508
intro 1509
dne 1510
mp 809 1260 1511
* 17 5
* 5 17
* 46 1
* 1 46
= 1515 1516
spec 42 17 1260
spec 1517 5 1518
mp 1487 1260 1260
intro 1520
intro 1521
mp 1489 1498 1522
intro 1523
dne 1524
subst 342 1513 1514 1519 1525
mp 1375 1512 1526
intro 1527
mp 1378 1505 1528
intro 1529
mp 1381 1479 1530
* 5 1042
s 1532
+ 1533 1
= 1534 128
imp 1535 48
all 1536
imp 1537 48
+ 133 1532
= 63 1539
imp 1540 48
all 1541
imp 1542 48
imp 1543 48
imp 1538 1544
imp 1545 48
imp 121 1546
imp 106 1547
all 1548
all 1549
imp 1550 164
imp 1551 48
imp 1552 48
imp 101 1553
imp 1554 48
imp 1555 48
all 1556
imp 1557 48
imp 1558 48
all 1559
imp 1560 48
imp 1561 1012
imp 246 1012
imp 1563 48
imp 1562 1564
imp 1565 48
all 1566
all 1567
imp 1568 48
imp 500 1569
imp 1570 48
imp 1571 48
all 1572
imp 1573 48
v n12
* 5 1575
s 1576
+ 1577 1
= 1578 128
imp 1579 48
all 1580
imp 1581 48
+ 133 1576
= 63 1583
imp 1584 48
all 1585
imp 1586 48
imp 1587 48
imp 1582 1588
imp 1589 48
imp 121 1590
imp 106 1591
all 1592
all 1593
imp 1594 164
imp 1595 48
imp 1596 48
imp 101 1597
imp 1598 48
imp 1599 48
all 1600
imp 1601 48
imp 1602 48
all 1603
imp 1604 48
+ 63 1442
= 1441 1606
imp 1607 48
all 1608
imp 1609 48
imp 1610 48
all 1611
imp 1612 48
imp 1613 48
imp 1605 1614
imp 1561 1614
imp 1616 48
imp 1615 1617
imp 1618 48
all 1619
all 1620
imp 1621 48
imp 752 1622
imp 1623 48
imp 1624 48
all 1625
imp 1626 48
v n13
* 5 1628
s 1629
+ 1630 1
= 1631 128
imp 1632 48
all 1633
imp 1634 48
+ 133 1629
= 63 1636
imp 1637 48
all 1638
imp 1639 48
imp 1640 48
imp 1635 1641
imp 1642 48
imp 121 1643
imp 106 1644
all 1645
all 1646
imp 1647 164
imp 1648 48
imp 1649 48
imp 101 1650
imp 1651 48
imp 1652 48
all 1653
imp 1654 48
imp 1655 48
all 1656
imp 1657 48
* 1575 1042
* 1659 5
+ 17 1660
* 1659 1
+ 63 1662
= 1661 1663
imp 1664 48
all 1665
imp 1666 48
imp 1667 48
all 1668
imp 1669 48
imp 1670 48
imp 1658 1671
imp 1605 1671
imp 1673 48
imp 1672 1674
imp 1675 48
all 1676
all 1677
imp 1678 48
imp 927 1679
imp 1680 48
imp 1681 48
all 1682
imp 1683 48
= 7 850
imp 1685 48
all 1686
imp 1687 48
+ 320 1440
= 1689 1443
imp 1690 48
all 1691
imp 1692 48
imp 1693 48
all 1694
imp 1695 48
imp 1696 48
imp 1688 1697
imp 1698 48
imp 1699 48
imp 1688 1700
imp 1701 48
v n14
* 5 1703
s 1704
+ 1705 1
= 1706 128
imp 1707 48
all 1708
imp 1709 48
+ 133 1704
= 63 1711
imp 1712 48
all 1713
imp 1714 48
imp 1715 48
imp 1710 1716
imp 1717 48
imp 121 1718
imp 106 1719
all 1720
all 1721
imp 1722 164
imp 1723 48
imp 1724 48
imp 101 1725
imp 1726 48
imp 1727 48
all 1728
imp 1729 48
imp 1730 48
all 1731
imp 1732 48
* 1628 1575
* 1734 5
+ 17 1735
* 1734 1
+ 63 1737
= 1736 1738
imp 1739 48
all 1740
imp 1741 48
imp 1742 48
all 1743
imp 1744 48
imp 1745 48
imp 1733 1746
imp 1658 1746
imp 1748 48
imp 1747 1749
imp 1750 48
all 1751
all 1752
imp 1753 48
imp 1702 1754
imp 1755 48
imp 1756 48
all 1757
imp 1758 48
+ 102 1662
= 1661 1760
imp 1761 48
all 1762
imp 1763 48
imp 1764 48
all 1765
imp 1766 48
imp 1767 48
imp 1658 1768
imp 1769 48
imp 1770 48
all 1771
imp 1772 48
imp 1773 48
all 1774
imp 1775 48
imp 1776 48
imp 1605 1768
imp 1778 48
imp 1779 48
all 1780
imp 1781 48
imp 1782 48
all 1783
imp 1784 48
imp 1785 48
imp 1769 1779
imp 1787 48
all 1788
all 1789
imp 1790 48
imp 867 1791
imp 1792 48
spec 1757 17 1260
mp 867 1260 1260
intro 1795
intro 1796
mp 878 1260 1797
intro 1798
dne 1799
mp 867 1260 1800
v n15
* 5 1802
s 1803
+ 1804 1
= 1805 128
imp 1806 48
all 1807
imp 1808 48
+ 133 1803
= 63 1810
imp 1811 48
all 1812
imp 1813 48
imp 1814 48
imp 1809 1815
imp 1816 48
imp 121 1817
imp 106 1818
all 1819
all 1820
imp 1821 164
imp 1822 48
imp 1823 48
imp 101 1824
imp 1825 48
imp 1826 48
all 1827
imp 1828 48
imp 1829 48
all 1830
imp 1831 48
* 1703 1628
* 1833 5
+ 17 1834
* 1833 1
+ 247 1836
= 1835 1837
imp 1838 48
all 1839
imp 1840 48
imp 1841 48
all 1842
imp 1843 48
imp 1844 48
imp 1832 1845
imp 1846 48
imp 1847 48
all 1848
imp 1849 48
imp 1850 48
all 1851
imp 1852 48
= 53 176
imp 1854 48
all 1855
imp 1856 48
imp 1857 1719
all 1858
all 1859
s 279
* 1861 5
s 1862
= 147 1863
imp 1864 48
all 1865
imp 1866 48
* 1 1863
+ 1868 46
= 17 1869
imp 1870 48
all 1871
imp 1872 48
imp 1873 48
imp 1867 1874
imp 1875 48
imp 1876 48
imp 1860 1877
imp 1878 48
imp 1879 48
imp 101 1880
imp 1881 48
imp 1882 48
all 1883
imp 1884 48
imp 1885 48
all 1886
imp 1887 48
+ 176 1737
= 1736 1889
imp 1890 48
all 1891
imp 1892 48
imp 1893 48
all 1894
imp 1895 48
imp 1896 48
imp 1888 1897
imp 1898 48
imp 1899 48
all 1900
imp 1901 48
spec 1851 5 1260
spec 1900 1 1260
mp 1658 1260 1260
mp 1767 1905 1260
intro 1906
mp 1770 1904 1907
intro 1908
mp 1902 1903 1909
intro 1910
mp 1853 1260 1911
intro 1912
intro 1913
mp 1769 1260 1914
imp 1733 1845
imp 1916 48
imp 1917 48
all 1918
imp 1919 48
imp 1920 48
all 1921
imp 1922 48
imp 1857 1644
all 1924
all 1925
imp 1926 1877
imp 1927 48
imp 1928 48
imp 101 1929
imp 1930 48
imp 1931 48
all 1932
imp 1933 48
imp 1934 48
all 1935
imp 1936 48
imp 1937 1897
imp 1938 48
imp 1939 48
all 1940
imp 1941 48
spec 1921 5 1260
spec 1940 1 1260
mp 1605 1260 1260
mp 1767 1945 1260
intro 1946
mp 1779 1944 1947
intro 1948
mp 1942 1943 1949
intro 1950
mp 1923 1260 1951
intro 1952
intro 1953
mp 1778 1915 1954
intro 1955
gen 1956
gen 1957
mp 1790 1801 1958
intro 1959
mp 1793 1794 1960
intro 1961
mp 1759 1260 1962
intro 1963
+ 279 1662
= 1661 1965
imp 1966 48
all 1967
imp 1968 48
imp 1969 48
all 1970
imp 1971 48
imp 1972 48
imp 1605 1973
imp 1974 48
imp 1975 48
all 1976
imp 1977 48
imp 1978 48
all 1979
imp 1980 48
imp 1981 48
imp 1674 48
all 1983
imp 1984 48
imp 1985 48
all 1986
imp 1987 48
imp 1988 48
imp 1658 1973
imp 1990 48
imp 1991 48
all 1992
imp 1993 48
imp 1994 48
all 1995
imp 1996 48
imp 1997 48
imp 1990 1975
imp 1999 48
all 2000
all 2001
imp 2002 48
imp 897 2003
imp 2004 48
spec 1757 5 1260
mp 897 1260 1260
intro 2007
intro 2008
mp 908 1260 2009
intro 2010
dne 2011
mp 897 1260 2012
+ 176 1836
= 1835 2014
imp 2015 48
all 2016
imp 2017 48
imp 2018 48
all 2019
imp 2020 48
imp 2021 48
imp 1832 2022
imp 2023 48
imp 2024 48
all 2025
imp 2026 48
imp 2027 48
all 2028
imp 2029 48
+ 102 1737
= 1736 2031
imp 2032 48
all 2033
imp 2034 48
imp 2035 48
all 2036
imp 2037 48
imp 2038 48
imp 1888 2039
imp 2040 48
imp 2041 48
all 2042
imp 2043 48
spec 2028 5 1260
spec 2042 1 1260
mp 1972 1905 1260
intro 2047
mp 1991 2046 2048
intro 2049
mp 2044 2045 2050
intro 2051
mp 2030 1260 2052
intro 2053
intro 2054
mp 1990 1260 2055
imp 1733 2022
imp 2057 48
imp 2058 48
all 2059
imp 2060 48
imp 2061 48
all 2062
imp 2063 48
imp 1937 2039
imp 2065 48
imp 2066 48
all 2067
imp 2068 48
spec 2062 5 1260
spec 2067 1 1260
mp 1972 1945 1260
intro 2072
mp 1975 2071 2073
intro 2074
mp 2069 2070 2075
intro 2076
mp 2064 1260 2077
intro 2078
intro 2079
mp 1974 2056 2080
intro 2081
gen 2082
gen 2083
mp 2002 2013 2084
intro 2085
mp 2005 2006 2086
intro 2087
mp 1759 1260 2088
intro 2089
imp 1672 48
imp 2091 48
all 2092
imp 2093 48
imp 2094 48
all 2095
imp 2096 48
imp 2097 48
spec 1757 1 1260
mp 927 1260 1260
intro 2100
intro 2101
mp 938 1260 2102
intro 2103
dne 2104
mp 927 1260 2105
+ 102 1836
= 1835 2107
imp 2108 48
all 2109
imp 2110 48
imp 2111 48
all 2112
imp 2113 48
imp 2114 48
imp 1832 2115
imp 2116 48
imp 2117 48
all 2118
imp 2119 48
imp 2120 48
all 2121
imp 2122 48
+ 279 1737
= 1736 2124
imp 2125 48
all 2126
imp 2127 48
imp 2128 48
all 2129
imp 2130 48
imp 2131 48
imp 1888 2132
imp 2133 48
imp 2134 48
all 2135
imp 2136 48
spec 2121 5 1260
spec 2135 1 1260
mp 1670 1905 1260
intro 2140
mp 2091 2139 2141
intro 2142
mp 2137 2138 2143
intro 2144
mp 2123 1260 2145
intro 2146
intro 2147
mp 1672 1260 2148
imp 1733 2115
imp 2150 48
imp 2151 48
all 2152
imp 2153 48
imp 2154 48
all 2155
imp 2156 48
imp 1937 2132
imp 2158 48
imp 2159 48
all 2160
imp 2161 48
spec 2155 5 1260
spec 2160 1 1260
mp 1670 1945 1260
intro 2165
mp 1674 2164 2166
intro 2167
mp 2162 2163 2168
intro 2169
mp 2157 1260 2170
intro 2171
intro 2172
mp 1673 2149 2173
intro 2174
gen 2175
gen 2176
mp 1678 2106 2177
intro 2178
mp 1681 2099 2179
intro 2180
intro 2181
= 45 279
imp 2183 48
all 2184
imp 2185 48
+ 44 1662
= 1661 2187
imp 2188 48
all 2189
imp 2190 48
imp 2191 48
all 2192
imp 2193 48
imp 2194 48
imp 1658 2195
imp 2196 48
imp 2197 48
all 2198
imp 2199 48
* 102 1
= 2201 5
imp 2202 48
all 2203
imp 2204 48
imp 2200 2205
imp 2205 2200
imp 2207 48
imp 2206 2208
imp 2209 48
all 2210
imp 2211 48
imp 2186 2212
imp 2213 48
= 45 102
imp 2215 48
all 2216
imp 2217 48
+ 44 1737
= 1736 2219
imp 2220 48
all 2221
imp 2222 48
imp 2223 48
all 2224
imp 2225 48
imp 2226 48
imp 1733 2227
imp 2228 48
imp 2229 48
all 2230
imp 2231 48
= 179 5
imp 2233 48
all 2234
imp 2235 48
imp 2232 2236
imp 2236 2232
imp 2238 48
imp 2237 2239
imp 2240 48
all 2241
imp 2242 48
imp 2218 2243
imp 2244 48
= 147 850
imp 2246 48
all 2247
imp 2248 48
+ 422 1440
= 2250 1443
imp 2251 48
all 2252
imp 2253 48
imp 2254 48
all 2255
imp 2256 48
imp 2257 48
imp 2249 2258
imp 2259 48
imp 2260 48
imp 2249 2261
imp 2262 48
+ 63 1440
= 2264 1443
imp 2265 48
all 2266
imp 2267 48
imp 2268 48
all 2269
imp 2270 48
imp 2271 48
imp 2272 48
imp 2263 2273
imp 2274 48
imp 1451 48
imp 1702 2276
imp 2277 48
imp 1733 2039
imp 2279 48
imp 2280 48
all 2281
imp 2282 48
imp 2283 48
all 2284
imp 2285 48
imp 1747 48
imp 2287 48
all 2288
imp 2289 48
imp 2290 48
all 2291
imp 2292 48
+ 17 1442
= 2264 2294
imp 2295 48
all 2296
imp 2297 48
imp 2298 48
all 2299
imp 2300 48
imp 2293 2301
imp 2286 2302
imp 2278 2303
imp 2275 2304
imp 2245 2305
imp 399 2306
imp 215 2307
= 45 176
imp 2309 48
all 2310
imp 2311 48
+ 44 1836
= 1835 2313
imp 2314 48
all 2315
imp 2316 48
imp 2317 48
all 2318
imp 2319 48
imp 2320 48
imp 1832 2321
imp 2322 48
imp 2323 48
all 2324
imp 2325 48
* 247 1
= 2327 5
imp 2328 48
all 2329
imp 2330 48
imp 2326 2331
imp 2331 2326
imp 2333 48
imp 2332 2334
imp 2335 48
all 2336
imp 2337 48
imp 2312 2338
imp 2339 48
= 53 1439
imp 2341 48
all 2342
imp 2343 48
+ 285 1660
= 2345 2187
imp 2346 48
all 2347
imp 2348 48
imp 2349 48
all 2350
imp 2351 48
imp 2352 48
imp 2344 2353
imp 2354 48
imp 2355 48
imp 2344 2356
imp 2357 48
+ 46 1660
= 2359 2187
imp 2360 48
all 2361
imp 2362 48
imp 2363 48
all 2364
imp 2365 48
imp 2366 48
imp 2367 48
imp 2358 2368
imp 2369 48
= 7 1439
imp 2371 48
all 2372
imp 2373 48
+ 320 1660
= 2375 2187
imp 2376 48
all 2377
imp 2378 48
imp 2379 48
all 2380
imp 2381 48
imp 2382 48
imp 2374 2383
imp 2384 48
imp 2385 48
imp 2374 2386
imp 2387 48
imp 2195 48
imp 2388 2389
imp 2390 48
+ 279 1836
= 1835 2392
imp 2393 48
all 2394
imp 2395 48
imp 2396 48
all 2397
imp 2398 48
imp 2399 48
imp 1832 2400
imp 2401 48
imp 2402 48
all 2403
imp 2404 48
imp 2405 48
all 2406
imp 2407 48
+ 63 1836
= 1835 2409
imp 2410 48
all 2411
imp 2412 48
imp 2413 48
all 2414
imp 2415 48
imp 2416 48
imp 1832 2417
imp 2418 48
imp 2419 48
all 2420
imp 2421 48
imp 2422 48
all 2423
imp 2424 48
+ 17 1662
= 2359 2426
imp 2427 48
all 2428
imp 2429 48
imp 2430 48
all 2431
imp 2432 48
imp 2425 2433
imp 2408 2434
imp 2391 2435
imp 2370 2436
imp 2340 2437
imp 399 2438
imp 215 2439
all 2440
v n16
* 5 2442
s 2443
+ 2444 1
= 2445 128
imp 2446 48
all 2447
imp 2448 48
+ 133 2443
= 63 2450
imp 2451 48
all 2452
imp 2453 48
imp 2454 48
imp 2449 2455
imp 2456 48
imp 121 2457
imp 106 2458
all 2459
all 2460
imp 2461 164
imp 2462 48
imp 2463 48
imp 101 2464
imp 2465 48
imp 2466 48
all 2467
imp 2468 48
imp 2469 48
all 2470
imp 2471 48
* 1802 1703
* 2473 5
+ 17 2474
* 2473 1
+ 44 2476
= 2475 2477
imp 2478 48
all 2479
imp 2480 48
imp 2481 48
all 2482
imp 2483 48
imp 2484 48
imp 2472 2485
imp 2486 48
imp 2487 48
all 2488
imp 2489 48
imp 2490 269
imp 269 2490
imp 2492 48
imp 2491 2493
imp 2494 48
all 2495
imp 2496 48
imp 51 2497
imp 2498 48
= 53 1659
imp 2500 48
all 2501
imp 2502 48
+ 285 1735
= 2504 2219
imp 2505 48
all 2506
imp 2507 48
imp 2508 48
all 2509
imp 2510 48
imp 2511 48
imp 2503 2512
imp 2513 48
imp 2514 48
imp 2503 2515
imp 2516 48
+ 46 1735
= 2518 2219
imp 2519 48
all 2520
imp 2521 48
imp 2522 48
all 2523
imp 2524 48
imp 2525 48
imp 2526 48
imp 2517 2527
imp 2528 48
= 7 1659
imp 2530 48
all 2531
imp 2532 48
+ 320 1735
= 2534 2219
imp 2535 48
all 2536
imp 2537 48
imp 2538 48
all 2539
imp 2540 48
imp 2541 48
imp 2533 2542
imp 2543 48
imp 2544 48
imp 2533 2545
imp 2546 48
imp 2227 48
imp 2547 2548
imp 2549 48
+ 279 2476
= 2475 2551
imp 2552 48
all 2553
imp 2554 48
imp 2555 48
all 2556
imp 2557 48
imp 2558 48
imp 2472 2559
imp 2560 48
imp 2561 48
all 2562
imp 2563 48
imp 2564 48
all 2565
imp 2566 48
+ 63 2476
= 2475 2568
imp 2569 48
all 2570
imp 2571 48
imp 2572 48
all 2573
imp 2574 48
imp 2575 48
imp 2472 2576
imp 2577 48
imp 2578 48
all 2579
imp 2580 48
imp 2581 48
all 2582
imp 2583 48
+ 17 1737
= 2518 2585
imp 2586 48
all 2587
imp 2588 48
imp 2589 48
all 2590
imp 2591 48
imp 2584 2592
imp 2567 2593
imp 2550 2594
imp 2529 2595
imp 2499 2596
imp 399 2597
imp 215 2598
all 2599
all 2600
* 2442 1802
* 2602 5
+ 17 2603
* 2602 1
+ 44 2605
= 2604 2606
imp 2607 48
all 2608
imp 2609 48
imp 2610 48
all 2611
imp 2612 48
imp 2613 48
imp 246 2614
imp 2615 48
imp 2616 48
all 2617
imp 2618 48
imp 2619 269
imp 269 2619
imp 2621 48
imp 2620 2622
imp 2623 48
all 2624
imp 2625 48
imp 51 2626
imp 2627 48
= 53 1734
imp 2629 48
all 2630
imp 2631 48
+ 285 1834
= 2633 2313
imp 2634 48
all 2635
imp 2636 48
imp 2637 48
all 2638
imp 2639 48
imp 2640 48
imp 2632 2641
imp 2642 48
imp 2643 48
imp 2632 2644
imp 2645 48
+ 46 1834
= 2647 2313
imp 2648 48
all 2649
imp 2650 48
imp 2651 48
all 2652
imp 2653 48
imp 2654 48
imp 2655 48
imp 2646 2656
imp 2657 48
= 7 1734
imp 2659 48
all 2660
imp 2661 48
+ 320 1834
= 2663 2313
imp 2664 48
all 2665
imp 2666 48
imp 2667 48
all 2668
imp 2669 48
imp 2670 48
imp 2662 2671
imp 2672 48
imp 2673 48
imp 2662 2674
imp 2675 48
imp 2321 48
imp 2676 2677
imp 2678 48
+ 279 2605
= 2604 2680
imp 2681 48
all 2682
imp 2683 48
imp 2684 48
all 2685
imp 2686 48
imp 2687 48
imp 246 2688
imp 2689 48
imp 2690 48
all 2691
imp 2692 48
imp 2693 48
all 2694
imp 2695 48
+ 63 2605
= 2604 2697
imp 2698 48
all 2699
imp 2700 48
imp 2701 48
all 2702
imp 2703 48
imp 2704 48
imp 246 2705
imp 2706 48
imp 2707 48
all 2708
imp 2709 48
imp 2710 48
all 2711
imp 2712 48
+ 17 1836
= 2647 2714
imp 2715 48
all 2716
imp 2717 48
imp 2718 48
all 2719
imp 2720 48
imp 2713 2721
imp 2696 2722
imp 2679 2723
imp 2658 2724
imp 2628 2725
imp 399 2726
imp 215 2727
all 2728
all 2729
all 2730
v n17
* 2732 247
* 2733 5
+ 17 2734
* 2733 1
+ 44 2736
= 2735 2737
imp 2738 48
all 2739
imp 2740 48
imp 2741 48
all 2742
imp 2743 48
imp 2744 48
imp 246 2745
imp 2746 48
imp 2747 48
all 2748
imp 2749 48
imp 2750 269
imp 269 2750
imp 2752 48
imp 2751 2753
imp 2754 48
all 2755
imp 2756 48
imp 51 2757
imp 2758 48
* 1703 279
= 53 2760
imp 2761 48
all 2762
imp 2763 48
* 1802 102
* 2765 5
+ 285 2766
* 2765 1
+ 44 2768
= 2767 2769
imp 2770 48
all 2771
imp 2772 48
imp 2773 48
all 2774
imp 2775 48
imp 2776 48
imp 2764 2777
imp 2778 48
imp 2779 48
imp 2764 2780
imp 2781 48
+ 46 2766
= 2783 2769
imp 2784 48
all 2785
imp 2786 48
imp 2787 48
all 2788
imp 2789 48
imp 2790 48
imp 2791 48
imp 2782 2792
imp 2793 48
= 7 2760
imp 2795 48
all 2796
imp 2797 48
+ 320 2766
= 2799 2769
imp 2800 48
all 2801
imp 2802 48
imp 2803 48
all 2804
imp 2805 48
imp 2806 48
imp 2798 2807
imp 2808 48
imp 2809 48
imp 2798 2810
imp 2811 48
+ 17 2766
= 2813 2769
imp 2814 48
all 2815
imp 2816 48
imp 2817 48
all 2818
imp 2819 48
imp 2820 48
imp 2821 48
imp 2812 2822
imp 2823 48
+ 279 2736
= 2735 2825
imp 2826 48
all 2827
imp 2828 48
imp 2829 48
all 2830
imp 2831 48
imp 2832 48
imp 246 2833
imp 2834 48
imp 2835 48
all 2836
imp 2837 48
imp 2838 48
all 2839
imp 2840 48
+ 63 2736
= 2735 2842
imp 2843 48
all 2844
imp 2845 48
imp 2846 48
all 2847
imp 2848 48
imp 2849 48
imp 246 2850
imp 2851 48
imp 2852 48
all 2853
imp 2854 48
imp 2855 48
all 2856
imp 2857 48
+ 17 2768
= 2783 2859
imp 2860 48
all 2861
imp 2862 48
imp 2863 48
all 2864
imp 2865 48
imp 2858 2866
imp 2841 2867
imp 2824 2868
imp 2794 2869
imp 2759 2870
imp 399 2871
imp 215 2872
all 2873
all 2874
all 2875
all 2876
spec 411 247 1260
spec 2877 176 2878
spec 2731 102 2879
spec 2601 63 2880
spec 2441 5 2881
spec 2308 1 2882
mp 215 2883 1260
mp 399 2884 1260
mp 2214 2885 1260
mp 909 2886 1260
mp 939 2887 1260
mp 1997 2888 1260
mp 2097 2889 1260
mp 964 1260 2890
intro 2891
mp 2098 2182 2892
mp 1759 1260 2893
intro 2894
mp 1998 2090 2895
intro 2896
dne 2897
intro 2898
= 45 63
imp 2900 48
all 2901
imp 2902 48
imp 1605 2195
imp 2904 48
imp 2905 48
all 2906
imp 2907 48
* 279 1
= 2909 5
imp 2910 48
all 2911
imp 2912 48
imp 2908 2913
imp 2913 2908
imp 2915 48
imp 2914 2916
imp 2917 48
all 2918
imp 2919 48
imp 2903 2920
imp 2921 48
imp 1658 2227
imp 2923 48
imp 2924 48
all 2925
imp 2926 48
imp 2927 2205
imp 2205 2927
imp 2929 48
imp 2928 2930
imp 2931 48
all 2932
imp 2933 48
imp 2186 2934
imp 2935 48
+ 148 1
= 2937 850
imp 2938 48
all 2939
imp 2940 48
* 279 279
+ 2942 1440
= 2943 1443
imp 2944 48
all 2945
imp 2946 48
imp 2947 48
all 2948
imp 2949 48
imp 2950 48
imp 2941 2951
imp 2952 48
imp 2953 48
imp 2941 2954
imp 2955 48
+ 279 1440
= 2957 1443
imp 2958 48
all 2959
imp 2960 48
imp 2961 48
all 2962
imp 2963 48
imp 2964 48
imp 2965 48
imp 2956 2966
imp 2967 48
imp 1658 1897
imp 2969 48
imp 2970 48
all 2971
imp 2972 48
imp 2973 48
all 2974
imp 2975 48
imp 1749 48
all 2977
imp 2978 48
imp 2979 48
all 2980
imp 2981 48
= 2957 2294
imp 2983 48
all 2984
imp 2985 48
imp 2986 48
all 2987
imp 2988 48
imp 2982 2989
imp 2976 2990
imp 2278 2991
imp 2968 2992
imp 2936 2993
imp 399 2994
imp 215 2995
imp 1733 2321
imp 2997 48
imp 2998 48
all 2999
imp 3000 48
imp 3001 2236
imp 2236 3001
imp 3003 48
imp 3002 3004
imp 3005 48
all 3006
imp 3007 48
imp 2218 3008
imp 3009 48
imp 1733 2400
imp 3011 48
imp 3012 48
all 3013
imp 3014 48
imp 3015 48
all 3016
imp 3017 48
imp 1733 2417
imp 3019 48
imp 3020 48
all 3021
imp 3022 48
imp 3023 48
all 3024
imp 3025 48
imp 3026 2433
imp 3018 3027
imp 2391 3028
imp 2370 3029
imp 3010 3030
imp 399 3031
imp 215 3032
all 3033
imp 1832 2485
imp 3035 48
imp 3036 48
all 3037
imp 3038 48
imp 3039 269
imp 269 3039
imp 3041 48
imp 3040 3042
imp 3043 48
all 3044
imp 3045 48
imp 51 3046
imp 3047 48
imp 1832 2559
imp 3049 48
imp 3050 48
all 3051
imp 3052 48
imp 3053 48
all 3054
imp 3055 48
imp 1832 2576
imp 3057 48
imp 3058 48
all 3059
imp 3060 48
imp 3061 48
all 3062
imp 3063 48
imp 3064 2592
imp 3056 3065
imp 2550 3066
imp 2529 3067
imp 3048 3068
imp 399 3069
imp 215 3070
all 3071
all 3072
spec 2731 279 2879
spec 3073 46 3074
spec 3034 17 3075
spec 2996 1 3076
mp 215 3077 1260
mp 399 3078 1260
mp 2922 3079 1260
mp 879 3080 1260
mp 939 3081 1260
mp 1785 3082 1260
mp 1988 3083 1260
mp 956 1260 3084
intro 3085
mp 1989 2899 3086
intro 3087
spec 2996 5 3076
mp 215 3089 1260
mp 399 3090 1260
mp 2922 3091 1260
mp 879 3092 1260
mp 909 3093 1260
mp 1785 3094 1260
mp 1981 3095 1260
mp 947 1260 3096
intro 3097
mp 1982 3088 3098
mp 1759 1260 3099
intro 3100
mp 1786 1964 3101
intro 3102
dne 3103
mp 1759 1260 3104
intro 3105
imp 1658 2039
imp 3107 48
imp 3108 48
all 3109
imp 3110 48
imp 3111 48
all 3112
imp 3113 48
imp 2982 2301
imp 3114 3115
imp 2278 3116
imp 2275 3117
imp 2936 3118
imp 399 3119
imp 215 3120
spec 3034 5 3075
spec 3121 1 3122
mp 215 3123 1260
mp 399 3124 1260
mp 2922 3125 1260
mp 909 3126 1260
mp 939 3127 1260
mp 1981 3128 1260
mp 1988 3129 1260
mp 964 1260 3130
intro 3131
mp 1989 2182 3132
mp 1759 1260 3133
intro 3134
mp 1982 2090 3135
intro 3136
dne 3137
intro 3138
imp 1733 1897
imp 3140 48
imp 3141 48
all 3142
imp 3143 48
imp 3144 48
all 3145
imp 3146 48
imp 2293 2989
imp 3147 3148
imp 2278 3149
imp 2968 3150
imp 2245 3151
imp 399 3152
imp 215 3153
spec 2441 17 2881
spec 3154 1 3155
mp 215 3156 1260
mp 399 3157 1260
mp 2214 3158 1260
mp 879 3159 1260
mp 939 3160 1260
mp 1776 3161 1260
mp 2097 3162 1260
mp 956 1260 3163
intro 3164
mp 2098 3139 3165
intro 3166
spec 3154 5 3155
mp 215 3168 1260
mp 399 3169 1260
mp 2214 3170 1260
mp 879 3171 1260
mp 909 3172 1260
mp 1776 3173 1260
mp 1997 3174 1260
mp 947 1260 3175
intro 3176
mp 1998 3167 3177
mp 1759 1260 3178
intro 3179
mp 1777 3106 3180
intro 3181
dne 3182
intro 3183
mp 965 1260 1260
intro 3185
intro 3186
mp 967 1260 3187
intro 3188
dne 3189
mp 965 3184 3190
intro 3191
mp 957 1260 1260
intro 3193
intro 3194
mp 967 1260 3195
intro 3196
dne 3197
mp 957 3192 3198
intro 3199
mp 968 1260 1260
intro 3201
intro 3202
mp 970 1260 3203
intro 3204
dne 3205
mp 968 3200 3206
intro 3207
mp 948 1260 1260
intro 3209
intro 3210
mp 970 1260 3211
intro 3212
dne 3213
mp 948 3208 3214
intro 3215
mp 971 1260 1260
intro 3217
intro 3218
mp 973 1260 3219
intro 3220
dne 3221
mp 971 3216 3222
intro 3223
mp 939 1260 1260
intro 3225
intro 3226
mp 973 1260 3227
intro 3228
dne 3229
mp 939 3224 3230
intro 3231
mp 974 1260 1260
intro 3233
intro 3234
mp 976 1260 3235
intro 3236
dne 3237
mp 974 3232 3238
intro 3239
mp 909 1260 1260
intro 3241
intro 3242
mp 976 1260 3243
intro 3244
dne 3245
mp 909 3240 3246
intro 3247
mp 977 1260 1260
intro 3249
intro 3250
mp 979 1260 3251
intro 3252
dne 3253
mp 977 3248 3254
intro 3255
mp 879 1260 1260
intro 3257
intro 3258
mp 979 1260 3259
intro 3260
dne 3261
mp 879 3256 3262
intro 3263
mp 980 3264 1260
mp 1759 1260 3265
intro 3266
gen 3267
mp 982 1260 3268
intro 3269
dne 3270
mp 1684 1260 3271
intro 3272
gen 3273
mp 985 1260 3274
intro 3275
dne 3276
mp 1627 1260 3277
intro 3278
gen 3279
mp 988 1260 3280
intro 3281
dne 3282
mp 1574 1260 3283
intro 3284
gen 3285
mp 1362 1531 3286
intro 3287
dne 3288
mp 1346 1260 3289
intro 3290
gen 3291
mp 1289 1334 3292
intro 3293
dne 3294
intro 3295
intro 3296
intro 3297
intro 3298
intro 3299
gen 3300
gen 3301
gen 3302
gen 3303
mp 670 1273 3304
intro 3305
imp 1561 936
imp 3307 48
imp 3308 48
all 3309
imp 3310 48
imp 3311 2913
imp 2913 3311
imp 3313 48
imp 3312 3314
imp 3315 48
all 3316
imp 3317 48
imp 2903 3318
imp 3319 48
+ 102 853
= 928 3321
imp 3322 48
all 3323
imp 3324 48
imp 3325 48
all 3326
imp 3327 48
imp 3328 48
imp 1561 3329
imp 3330 48
imp 3331 48
all 3332
imp 3333 48
imp 3334 48
all 3335
imp 3336 48
imp 1562 48
imp 3338 48
all 3339
imp 3340 48
imp 3341 48
all 3342
imp 3343 48
imp 3344 529
imp 3337 3345
imp 512 3346
imp 452 3347
imp 3320 3348
imp 1605 1451
imp 3350 48
imp 3351 48
all 3352
imp 3353 48
imp 3354 2205
imp 2205 3354
imp 3356 48
imp 3355 3357
imp 3358 48
all 3359
imp 3360 48
imp 2186 3361
imp 3362 48
+ 279 1442
= 1441 3364
imp 3365 48
all 3366
imp 3367 48
imp 3368 48
all 3369
imp 3370 48
imp 3371 48
imp 1605 3372
imp 3373 48
imp 3374 48
all 3375
imp 3376 48
imp 3377 48
all 3378
imp 3379 48
imp 1615 48
imp 3381 48
all 3382
imp 3383 48
imp 3384 48
all 3385
imp 3386 48
imp 3387 780
imp 3380 3388
imp 755 3389
imp 734 3390
imp 3363 3391
all 3392
imp 2200 269
imp 269 2200
imp 3395 48
imp 3394 3396
imp 3397 48
all 3398
imp 3399 48
imp 51 3400
imp 3401 48
imp 2097 964
imp 1997 3403
imp 939 3404
imp 909 3405
imp 3402 3406
all 3407
all 3408
imp 246 2227
imp 3410 48
imp 3411 48
all 3412
imp 3413 48
imp 3414 269
imp 269 3414
imp 3416 48
imp 3415 3417
imp 3418 48
all 3419
imp 3420 48
imp 51 3421
imp 3422 48
= 53 850
imp 3424 48
all 3425
imp 3426 48
+ 285 1440
= 3428 1443
imp 3429 48
all 3430
imp 3431 48
imp 3432 48
all 3433
imp 3434 48
imp 3435 48
imp 3427 3436
imp 3437 48
imp 3438 48
imp 3427 3439
imp 3440 48
+ 46 1440
= 3442 1443
imp 3443 48
all 3444
imp 3445 48
imp 3446 48
all 3447
imp 3448 48
imp 3449 48
imp 3450 48
imp 3441 3451
imp 3452 48
imp 246 2132
imp 3454 48
imp 3455 48
all 3456
imp 3457 48
imp 3458 48
all 3459
imp 3460 48
imp 246 1746
imp 3462 48
imp 3463 48
all 3464
imp 3465 48
imp 3466 48
all 3467
imp 3468 48
= 3442 2294
imp 3470 48
all 3471
imp 3472 48
imp 3473 48
all 3474
imp 3475 48
imp 3469 3476
imp 3461 3477
imp 2278 3478
imp 3453 3479
imp 3423 3480
all 3481
all 3482
all 3483
* 1703 247
* 3485 5
+ 17 3486
* 3485 1
+ 44 3488
= 3487 3489
imp 3490 48
all 3491
imp 3492 48
imp 3493 48
all 3494
imp 3495 48
imp 3496 48
imp 246 3497
imp 3498 48
imp 3499 48
all 3500
imp 3501 48
imp 3502 269
imp 269 3502
imp 3504 48
imp 3503 3505
imp 3506 48
all 3507
imp 3508 48
imp 51 3509
imp 3510 48
* 1042 279
= 53 3512
imp 3513 48
all 3514
imp 3515 48
* 1575 102
* 3517 5
+ 285 3518
* 3517 1
+ 44 3520
= 3519 3521
imp 3522 48
all 3523
imp 3524 48
imp 3525 48
all 3526
imp 3527 48
imp 3528 48
imp 3516 3529
imp 3530 48
imp 3531 48
imp 3516 3532
imp 3533 48
+ 46 3518
= 3535 3521
imp 3536 48
all 3537
imp 3538 48
imp 3539 48
all 3540
imp 3541 48
imp 3542 48
imp 3543 48
imp 3534 3544
imp 3545 48
= 7 3512
imp 3547 48
all 3548
imp 3549 48
+ 320 3518
= 3551 3521
imp 3552 48
all 3553
imp 3554 48
imp 3555 48
all 3556
imp 3557 48
imp 3558 48
imp 3550 3559
imp 3560 48
imp 3561 48
imp 3550 3562
imp 3563 48
+ 17 3518
= 3565 3521
imp 3566 48
all 3567
imp 3568 48
imp 3569 48
all 3570
imp 3571 48
imp 3572 48
imp 3573 48
imp 3564 3574
imp 3575 48
+ 279 3488
= 3487 3577
imp 3578 48
all 3579
imp 3580 48
imp 3581 48
all 3582
imp 3583 48
imp 3584 48
imp 246 3585
imp 3586 48
imp 3587 48
all 3588
imp 3589 48
imp 3590 48
all 3591
imp 3592 48
+ 63 3488
= 3487 3594
imp 3595 48
all 3596
imp 3597 48
imp 3598 48
all 3599
imp 3600 48
imp 3601 48
imp 246 3602
imp 3603 48
imp 3604 48
all 3605
imp 3606 48
imp 3607 48
all 3608
imp 3609 48
+ 17 3520
= 3535 3611
imp 3612 48
all 3613
imp 3614 48
imp 3615 48
all 3616
imp 3617 48
imp 3610 3618
imp 3593 3619
imp 3576 3620
imp 3546 3621
imp 3511 3622
all 3623
all 3624
all 3625
all 3626
spec 398 279 1260
spec 3627 63 3628
spec 3484 46 3629
spec 3409 17 3630
spec 3393 5 3631
spec 3349 1 3632
intro 3633
intro 3634
gen 3635
gen 3636
gen 3637
gen 3638
gen 3639
gen 3640
mp 412 3306 3641
intro 3642
= 147 63
imp 3644 48
all 3645
imp 3646 48
= 7 63
imp 3648 48
all 3649
imp 3650 48
* 279 5
+ 810 3652
+ 44 2909
= 3653 3654
imp 3655 48
all 3656
imp 3657 48
imp 3658 48
all 3659
imp 3660 48
imp 3661 48
imp 3651 3662
imp 3663 48
imp 3664 48
imp 3647 3665
imp 3666 48
* 247 5
+ 17 3668
+ 44 2327
= 3669 3670
imp 3671 48
all 3672
imp 3673 48
imp 3674 48
all 3675
imp 3676 48
imp 3677 48
imp 246 3678
imp 3679 48
imp 3680 48
all 3681
imp 3682 48
imp 3683 198
imp 198 3683
imp 3685 48
imp 3684 3686
imp 3687 48
all 3688
imp 3689 48
imp 84 3690
imp 3691 48
imp 3692 48
all 3693
imp 3694 48
imp 3667 3695
imp 2903 3696
= 53 279
imp 3698 48
all 3699
imp 3700 48
= 7 279
imp 3702 48
all 3703
imp 3704 48
* 102 5
+ 62 3706
+ 44 2201
= 3707 3708
imp 3709 48
all 3710
imp 3711 48
imp 3712 48
all 3713
imp 3714 48
imp 3715 48
imp 3705 3716
imp 3717 48
imp 3718 48
imp 3701 3719
imp 3720 48
* 122 5
+ 17 3722
* 122 1
+ 44 3724
= 3723 3725
imp 3726 48
all 3727
imp 3728 48
imp 3729 48
all 3730
imp 3731 48
imp 3732 48
imp 175 3733
imp 3734 48
imp 3735 48
all 3736
imp 3737 48
imp 3738 198
imp 198 3738
imp 3740 48
imp 3739 3741
imp 3742 48
all 3743
imp 3744 48
imp 84 3745
imp 3746 48
imp 3747 48
all 3748
imp 3749 48
imp 3721 3750
imp 2186 3751
all 3752
spec 214 17 1260
spec 3753 5 3754
spec 3697 1 3755
intro 3756
intro 3757
gen 3758
gen 3759
gen 3760
mp 404 3643 3761
intro 3762
s 1
* 5 3764
* 3764 5
= 3765 3766
imp 41 3767
all 3768
* 1 0
= 3770 31
ind 41
* 5 0
= 3773 1
* 0 5
= 1 3775
spec 32 1 1260
refl 31
law 3778
subst 3776 31 0 3777 3779
mul0 1
law 3781
subst 3774 0 31 3780 3782
mp 3771 3772 3783
* 17 6
= 3785 1
+ 35 5
+ 1513 17
= 3788 1
+ 40 5
* 6 17
= 1 3791
spec 38 1 1260
spec 37 5 3793
refl 3766
law 3795
subst 3792 3766 3790 3794 3796
+ 1 17
= 3788 3798
refl 3787
law 3800
subst 3799 35 40 1260 3801
subst 3789 3790 3766 3797 3802
mulS 5 1
law 3804
subst 3786 3787 3766 3803 3805
intro 3806
gen 3807
mp 3769 3784 3808
gen 3809
mp 43 3763 3810
intro 3811
* 6 3764
+ 3765 3764
= 3813 3814
imp 37 3815
all 3816
* 3764 0
+ 3770 0
= 3818 3819
ind 37
* 6 0
= 3822 1
= 0 1
+ 3773 0
= 1 3825
add0 3770
law 3827
refl 3819
law 3829
subst 3826 3819 3770 3828 3830
= 1 3773
refl 3770
law 3833
subst 3832 3770 0 3782 3834
subst 3824 3770 3819 3831 3835
mul0 3764
law 3837
subst 3823 0 3819 3836 3838
mp 3820 3821 3839
* 52 6
= 3841 1
+ 34 6
* 52 5
+ 3844 52
= 3845 1
+ 36 6
+ 1513 5
+ 3848 52
= 3849 1
+ 36 5
s 3851
+ 3848 17
s 3853
= 3854 1
+ 3787 1
s 3856
+ 3788 5
s 3858
= 3859 1
+ 3787 3764
+ 3788 6
+ 1 6
= 3862 3863
= 1 3785
refl 3765
law 3866
subst 3865 3765 3787 3805 3867
refl 3861
law 3869
subst 3864 3787 3765 3868 3870
= 1 3862
addS 3787 1
law 3873
subst 3872 3861 3857 3874 3870
subst 3860 3861 3814 3871 3875
= 3854 3764
+ 3848 1
+ 1513 1
+ 3879 5
= 3878 3880
+ 62 5
+ 3882 1
+ 62 1
+ 3884 5
= 3883 3885
all 3886
spec 29 35 1260
spec 3887 1 3888
spec 3881 5 3889
refl 3852
law 3891
subst 3877 3851 3856 3890 3892
subst 3855 3857 3814 3876 3893
addS 36 5
law 3895
subst 3850 3852 3814 3894 3896
+ 1 52
= 3845 3898
refl 3843
law 3900
subst 3899 34 36 1260 3901
subst 3846 3847 3814 3897 3902
mulS 6 1
law 3904
subst 3842 3843 3814 3903 3905
intro 3906
gen 3907
mp 3817 3840 3908
gen 3909
mp 39 3812 3910
intro 3911
* 0 3764
= 3913 0
imp 32 3914
all 3915
* 0 0
= 3917 0
ind 32
mul0 0
law 3920
mp 3918 3919 3921
* 0 6
= 3923 1
+ 31 0
+ 3775 0
= 3926 1
add0 31
law 3928
subst 3927 31 0 1260 3929
mulS 0 1
law 3931
subst 3924 3925 0 3930 3932
intro 3933
gen 3934
mp 3916 3922 3935
mp 33 3912 3936
intro 3937
+ 46 17
+ 3939 5
= 3940 1
+ 46 18
= 3942 1
+ 17 13
+ 46 5
+ 3945 17
= 1 3946
+ 3945 1
+ 46 8
= 3948 3949
+ 63 5
+ 3951 1
+ 63 8
= 3952 3953
all 3954
spec 23 17 1260
spec 3955 1 3956
spec 3950 5 3957
refl 26
law 3959
subst 3947 26 3944 3958 3960
+ 46 1
= 3942 3962
= 25 3798
spec 15 5 1260
spec 3964 1 3965
refl 20
law 3967
subst 3963 8 13 3966 3968
subst 3943 3944 26 3961 3969
+ 3939 1
+ 46 25
= 3971 3972
spec 3955 5 3956
spec 3973 1 3974
subst 3941 20 26 3970 3975
gen 3976
gen 3977
gen 3978
mp 30 3938 3979
intro 3980
+ 18 3764
+ 5 3764
+ 17 3983
= 3982 3984
imp 21 3985
all 3986
+ 8 0
+ 1 0
+ 5 3989
= 3988 3990
ind 21
+ 18 0
= 3993 1
= 18 25
+ 5 0
= 1 3996
add0 1
law 3998
refl 3989
law 4000
subst 3997 3989 1 3999 4001
refl 8
law 4003
subst 3995 1 3989 4002 4004
add0 8
law 4006
subst 3994 8 3990 4005 4007
mp 3991 3992 4008
+ 3939 6
= 4010 1
s 19
s 3940
= 4013 1
s 20
s 3942
= 4016 1
+ 17 9
s 18
+ 46 4019
= 4020 3962
+ 17 6
= 1 4022
addS 5 1
law 4024
refl 3983
law 4026
subst 4023 3983 9 4025 4027
refl 4018
law 4029
subst 4021 9 3983 4028 4030
= 1 4020
addS 17 8
law 4033
subst 4032 4018 4015 4034 4030
subst 4017 4018 3984 4031 4035
= 4013 3764
refl 4012
law 4038
subst 4037 19 20 1260 4039
subst 4014 4015 3984 4036 4040
addS 18 1
law 4042
subst 4011 4012 3984 4041 4043
intro 4044
gen 4045
mp 3987 4009 4046
gen 4047
gen 4048
mp 24 3981 4049
intro 4050
+ 3764 5
= 3983 4052
imp 14 4053
all 4054
= 3989 2
ind 14
= 3996 1
+ 0 5
= 1 4059
spec 3 1 1260
refl 2
law 4062
subst 4060 2 1 4061 4063
subst 4058 1 2 4064 3999
mp 4056 4057 4065
= 4022 1
= 4019 1
s 13
+ 6 17
= 1 4070
spec 11 1 1260
spec 10 5 4072
refl 4052
law 4074
subst 4071 4052 4069 4073 4075
= 4019 3764
refl 9
law 4078
subst 4077 8 13 1260 4079
subst 4068 4069 4052 4076 4080
subst 4067 9 4052 4081 4025
intro 4082
gen 4083
mp 4055 4066 4084
gen 4085
mp 16 4051 4086
intro 4087
+ 6 3764
s 3983
= 4089 4090
imp 10 4091
all 4092
+ 3764 0
s 3989
= 4094 4095
ind 10
+ 6 0
= 4098 1
= 6 3764
refl 3764
law 4101
subst 4100 1 3989 4002 4102
add0 3764
law 4104
subst 4099 3764 4095 4103 4105
mp 4096 4097 4106
+ 52 6
= 4108 1
s 7
+ 52 5
s 4111
= 4112 1
s 9
s 4019
= 4115 3764
refl 4114
law 4117
subst 4116 9 3983 4028 4118
= 4112 3764
refl 4110
law 4121
subst 4120 7 9 1260 4122
subst 4113 4114 4090 4119 4123
addS 6 1
law 4125
subst 4109 4110 4090 4124 4126
intro 4127
gen 4128
mp 4093 4107 4129
gen 4130
mp 12 4088 4131
intro 4132
+ 0 3764
= 4134 3764
imp 3 4135
all 4136
+ 0 0
= 4138 0
ind 3
add0 0
law 4141
mp 4139 4140 4142
+ 0 6
= 4144 1
s 2
s 4059
= 4147 3764
refl 4146
law 4149
subst 4148 2 1 1260 4150
addS 0 1
law 4152
subst 4145 4146 3764 4151 4153
intro 4154
gen 4155
mp 4137 4143 4156
mp 4 4133 4157"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, ((((n1 * n2) + (n0 * n3)) = ((Nat.succ 0) + (n0 * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n3 * n5) = n4) → False)) → False)) → ((((∀ n5 : Nat, (((n3 * n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)) → False)) → False) → False)) → False)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n3) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n2)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((n7 + ((n0 * n1) * n8)) = ((Nat.succ 0) + ((n0 * n1) * n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((n3 * n7) = n6) → False)) → False)) → ((((∀ n7 : Nat, (((n3 * n7) = n6) → False)) → False) → ((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n2)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((n7 + ((n0 * n1) * n8)) = ((Nat.succ 0) + ((n0 * n1) * n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (n0 * n1)) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (n0 * n1)) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, ((((n4 * n4) + ((n0 * n1) * n6)) = ((Nat.succ 0) + ((n0 * n1) * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n4 + ((n0 * n1) * n6)) = ((Nat.succ 0) + ((n0 * n1) * n7))) → False)) → False) → False)) → False) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (n0 * n1)) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (n0 * n1)) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, ((((n5 * n5) + ((n0 * n1) * n6)) = ((Nat.succ 0) + ((n0 * n1) * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + ((n0 * n1) * n6)) = ((Nat.succ 0) + ((n0 * n1) * n7))) → False)) → False) → False)) → False) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n2)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((n7 + ((n0 * n1) * n8)) = (n4 + ((n0 * n1) * n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n2)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((n7 + ((n0 * n1) * n8)) = (n5 + ((n0 * n1) * n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n4 + ((n0 * n1) * n6)) = (n5 + ((n0 * n1) * n7))) → False)) → False) → False)) → False)))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (n0 * n1)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (n0 * n1)) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (n0 * n1)) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, ((((n4 * n4) + ((n0 * n1) * n7)) = ((Nat.succ 0) + ((n0 * n1) * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((n4 + ((n0 * n1) * n7)) = ((Nat.succ 0) + ((n0 * n1) * n8))) → False)) → False) → False)) → False) → False) → False)) → False) → (((((((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (n0 * n1)) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (n0 * n1)) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, ((((n5 * n5) + ((n0 * n1) * n7)) = ((Nat.succ 0) + ((n0 * n1) * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((n5 + ((n0 * n1) * n7)) = ((Nat.succ 0) + ((n0 * n1) * n8))) → False)) → False) → False)) → False) → False) → False)) → False) → (((((((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (n0 * n1)) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (n0 * n1)) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, ((((n6 * n6) + ((n0 * n1) * n7)) = ((Nat.succ 0) + ((n0 * n1) * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + ((n0 * n1) * n7)) = ((Nat.succ 0) + ((n0 * n1) * n8))) → False)) → False) → False)) → False) → False) → False)) → False) → ((((((∀ n7 : Nat, (((∀ n8 : Nat, (((n4 + ((n0 * n1) * n7)) = (n5 + ((n0 * n1) * n8))) → False)) → False) → False)) → False) → False) → ((((((∀ n7 : Nat, (((∀ n8 : Nat, (((n4 + ((n0 * n1) * n7)) = (n6 + ((n0 * n1) * n8))) → False)) → False) → False)) → False) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((n5 + ((n0 * n1) * n7)) = (n6 + ((n0 * n1) * n8))) → False)) → False) → False)) → False) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = (n0 * n1)) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (n0 * n1)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, ((((n2 * n3) + ((n0 * n1) * n4)) = ((Nat.succ 0) + ((n0 * n1) * n5))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (n0 * n1)) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (n0 * n1)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + ((n0 * n1) * n5)) = ((Nat.succ 0) + ((n0 * n1) * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + ((n0 * n1) * n7)) = (n4 + ((n0 * n1) * n8))) → False)) → False) → False)) → False) → False)) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n3)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + ((n0 * n1) * n7)) = (n4 + ((n0 * n1) * n8))) → False)) → False) → False)) → False) → False)) → False)) → False))) → False)) → False) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((n1 * n2) + (n0 * n3)) = ((Nat.succ 0) + (n0 * n4))))))) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n3)) ∧ (∀ n4 : Nat, (((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))))))) → (∃ n5 : Nat, ((n3 * n5) = n4))) ∧ ((∃ n5 : Nat, ((n3 * n5) = n4)) → (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = n3)) ∧ (∀ n6 : Nat, (((∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n2)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n2))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)))))))) ∧ (∃ n8 : Nat, (∃ n9 : Nat, ((n7 + ((n0 * n1) * n8)) = ((Nat.succ 0) + ((n0 * n1) * n9))))))) → (∃ n7 : Nat, ((n3 * n7) = n6))) ∧ ((∃ n7 : Nat, ((n3 * n7) = n6)) → (∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n2)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n2))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)))))))) ∧ (∃ n8 : Nat, (∃ n9 : Nat, ((n7 + ((n0 * n1) * n8)) = ((Nat.succ 0) + ((n0 * n1) * n9))))))))))) → ((((∃ n6 : Nat, (((Nat.succ n4) + n6) = (n0 * n1))) ∧ ((∃ n6 : Nat, (((Nat.succ n4) + n6) = (n0 * n1))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, (((n4 * n4) + ((n0 * n1) * n6)) = ((Nat.succ 0) + ((n0 * n1) * n7))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, ((n4 + ((n0 * n1) * n6)) = ((Nat.succ 0) + ((n0 * n1) * n7))))) → False)) → ((((∃ n6 : Nat, (((Nat.succ n5) + n6) = (n0 * n1))) ∧ ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (n0 * n1))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, (((n5 * n5) + ((n0 * n1) * n6)) = ((Nat.succ 0) + ((n0 * n1) * n7))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, ((n5 + ((n0 * n1) * n6)) = ((Nat.succ 0) + ((n0 * n1) * n7))))) → False)) → ((∃ n6 : Nat, (∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n2)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n2))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)))))))) ∧ (∃ n8 : Nat, (∃ n9 : Nat, ((n7 + ((n0 * n1) * n8)) = (n4 + ((n0 * n1) * n9)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n2)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n2))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)))))))) ∧ (∃ n8 : Nat, (∃ n9 : Nat, ((n7 + ((n0 * n1) * n8)) = (n5 + ((n0 * n1) * n9)))))))) → (∃ n6 : Nat, (∃ n7 : Nat, ((n4 + ((n0 * n1) * n6)) = (n5 + ((n0 * n1) * n7)))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (n0 * n1))) → ((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, ((((∃ n7 : Nat, (((Nat.succ n4) + n7) = (n0 * n1))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (n0 * n1))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, (((n4 * n4) + ((n0 * n1) * n7)) = ((Nat.succ 0) + ((n0 * n1) * n8))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, ((n4 + ((n0 * n1) * n7)) = ((Nat.succ 0) + ((n0 * n1) * n8))))) → False)) ∧ ((((∃ n7 : Nat, (((Nat.succ n5) + n7) = (n0 * n1))) ∧ ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (n0 * n1))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, (((n5 * n5) + ((n0 * n1) * n7)) = ((Nat.succ 0) + ((n0 * n1) * n8))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, ((n5 + ((n0 * n1) * n7)) = ((Nat.succ 0) + ((n0 * n1) * n8))))) → False)) ∧ ((((∃ n7 : Nat, (((Nat.succ n6) + n7) = (n0 * n1))) ∧ ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (n0 * n1))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, (((n6 * n6) + ((n0 * n1) * n7)) = ((Nat.succ 0) + ((n0 * n1) * n8))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, ((n6 + ((n0 * n1) * n7)) = ((Nat.succ 0) + ((n0 * n1) * n8))))) → False)) ∧ (((∃ n7 : Nat, (∃ n8 : Nat, ((n4 + ((n0 * n1) * n7)) = (n5 + ((n0 * n1) * n8))))) → False) ∧ (((∃ n7 : Nat, (∃ n8 : Nat, ((n4 + ((n0 * n1) * n7)) = (n6 + ((n0 * n1) * n8))))) → False) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, ((n5 + ((n0 * n1) * n7)) = (n6 + ((n0 * n1) * n8))))) → False))))))))) → (((∃ n4 : Nat, (((Nat.succ n2) + n4) = (n0 * n1))) ∧ ((∃ n4 : Nat, (((Nat.succ n3) + n4) = (n0 * n1))) ∧ (∃ n4 : Nat, (∃ n5 : Nat, (((n2 * n3) + ((n0 * n1) * n4)) = ((Nat.succ 0) + ((n0 * n1) * n5))))))) → (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (n0 * n1))) ∧ ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (n0 * n1))) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + ((n0 * n1) * n5)) = ((Nat.succ 0) + ((n0 * n1) * n6))))))) ∧ (∀ n5 : Nat, (∀ n6 : Nat, ((((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, ((n6 + ((n0 * n1) * n7)) = (n4 + ((n0 * n1) * n8))))) → False)) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n3)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n3))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + ((n0 * n1) * n7)) = (n4 + ((n0 * n1) * n8))))))) → False)))))))))))))) :=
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
