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
* 0 0
v n3
* 2 2
+ 1 3
v n2
* 5 5
+ 4 6
v n1
* 8 8
+ 7 9
z
s 11
s 12
v n0
* 13 14
= 10 15
+ 3 6
+ 17 9
* 14 14
+ 18 19
= 20 0
bot
imp 21 22
all 23
imp 24 22
imp 25 22
all 26
imp 27 22
imp 28 22
all 29
imp 30 22
imp 31 22
all 32
imp 33 22
imp 16 34
all 35
all 36
all 37
all 38
all 39"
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
= 8 0
imp 221 196
all 222
all 223
* 17 198
* 5 198
= 225 226
imp 227 37
imp 122 228
all 229
all 230
all 231
all 228
all 233
all 234
+ 1 1
= 5 236
imp 237 89
all 238
imp 239 89
s 51
* 241 1
= 242 5
imp 243 89
all 244
imp 245 89
imp 240 246
imp 246 240
imp 248 89
imp 247 249
imp 250 89
all 251
imp 221 89
all 253
imp 254 89
imp 255 196
all 256
* 117 1
= 258 17
imp 259 89
all 260
imp 261 89
= 258 18
imp 263 89
all 264
imp 265 89
= 258 5
imp 267 89
all 268
imp 269 89
imp 266 270
imp 262 271
all 272
all 273
all 274
imp 266 262
imp 270 276
all 277
all 278
all 279
+ 17 153
+ 0 258
= 281 282
imp 283 89
all 284
imp 285 89
imp 286 89
all 287
imp 288 89
= 70 5
imp 290 89
all 291
imp 292 89
imp 289 293
all 294
all 295
v n5
* 297 5
+ 132 298
* 297 1
+ 117 300
= 299 301
imp 302 89
all 303
imp 304 89
imp 305 89
all 306
imp 307 89
+ 117 298
+ 17 300
= 309 310
imp 311 89
all 312
imp 313 89
imp 314 89
all 315
imp 316 89
= 299 310
imp 318 89
all 319
imp 320 89
imp 321 89
all 322
imp 323 89
imp 317 324
imp 308 325
all 326
all 327
all 328
all 329
* 132 5
+ 117 331
* 132 1
+ 17 333
= 332 334
imp 335 89
all 336
imp 337 89
imp 338 89
all 339
imp 340 89
+ 17 331
+ 117 333
= 342 343
imp 344 89
all 345
imp 346 89
imp 347 89
all 348
imp 349 89
imp 341 350
all 351
all 352
all 353
imp 293 289
all 355
all 356
+ 51 1
= 358 5
imp 359 89
all 360
imp 361 89
imp 362 202
all 363
= 358 6
imp 365 89
all 366
imp 367 89
all 368
s 117
= 7 370
imp 371 89
all 372
imp 373 89
* 370 1
+ 375 5
= 376 17
imp 377 89
all 378
imp 379 89
imp 380 89
imp 374 381
imp 382 89
imp 383 89
all 384
imp 385 89
all 386
all 387
= 7 117
imp 389 89
all 390
imp 391 89
+ 69 1
= 393 117
imp 394 89
imp 392 395
imp 396 89
imp 397 89
all 398
imp 399 89
imp 400 89
all 401
imp 402 89
imp 362 403
all 404
all 405
= 17 0
= 1 117
imp 407 408
= 358 117
imp 410 89
all 411
imp 412 89
+ 258 5
= 414 132
imp 415 89
all 416
imp 417 89
imp 418 89
imp 392 419
imp 420 89
imp 413 421
imp 422 89
imp 409 423
imp 424 89
imp 397 425
all 426
all 427
all 428
all 429
= 5 0
= 1 17
imp 431 432
= 358 17
imp 434 89
all 435
imp 436 89
= 7 17
imp 438 89
all 439
imp 440 89
+ 70 5
= 442 117
imp 443 89
all 444
imp 445 89
imp 446 89
imp 441 447
imp 448 89
imp 437 449
imp 450 89
imp 433 451
imp 452 89
imp 453 89
all 454
imp 455 89
all 456
all 457
imp 178 113
all 459
all 460
= 241 0
= 1 5
imp 462 463
= 358 241
imp 465 89
all 466
imp 467 89
= 7 241
imp 469 89
all 470
imp 471 89
+ 242 5
= 473 17
imp 474 89
all 475
imp 476 89
imp 477 89
imp 472 478
imp 479 89
imp 468 480
imp 481 89
imp 464 482
imp 483 89
= 1 51
imp 197 485
imp 484 486
all 487
all 488
imp 407 431
= 7 132
imp 491 89
all 492
imp 493 89
* 117 17
+ 495 1
= 496 132
imp 497 89
imp 494 498
imp 499 89
imp 500 89
all 501
imp 502 89
imp 413 503
imp 504 89
imp 490 505
imp 506 89
imp 397 507
all 508
all 509
all 510
all 511
imp 431 196
imp 437 400
imp 514 89
imp 513 515
imp 516 89
imp 517 89
all 518
imp 519 89
all 520
all 521
imp 205 441
all 523
all 524
s 132
+ 526 1
s 297
= 527 528
imp 529 89
all 530
imp 531 89
* 526 5
+ 533 117
= 534 297
* 526 1
+ 536 17
= 537 297
imp 538 209
imp 535 539
imp 532 540
all 541
all 542
all 543
all 544
all 545
all 546
+ 370 1
= 548 297
imp 549 89
all 550
imp 551 89
* 132 117
+ 553 17
= 554 297
imp 555 89
imp 552 556
imp 557 89
= 7 297
imp 559 89
all 560
imp 561 89
+ 331 1
= 563 297
imp 564 89
imp 562 565
imp 566 89
= 117 5
= 17 1
imp 569 89
imp 568 570
imp 571 89
imp 567 572
imp 558 573
all 574
all 575
all 576
all 577
all 578
all 579
imp 425 397
imp 507 581
imp 413 582
all 583
all 584
all 585
all 586
imp 425 394
imp 507 588
all 589
all 590
all 591
all 592
+ 132 258
= 281 594
imp 595 89
all 596
imp 597 89
imp 598 89
all 599
imp 600 89
imp 453 601
all 602
all 603
all 604
= 25 69
imp 606 89
all 607
imp 608 89
imp 362 609
all 610
all 611
imp 197 113
imp 293 613
all 614
all 615
+ 17 132
+ 617 298
+ 17 117
+ 619 300
= 618 620
imp 621 89
all 622
imp 623 89
imp 624 89
all 625
imp 626 89
imp 627 308
all 628
all 629
all 630
all 631
imp 308 627
all 633
all 634
all 635
all 636
+ 117 17
+ 638 333
= 332 639
imp 640 89
all 641
imp 642 89
imp 643 89
all 644
imp 645 89
imp 646 270
imp 270 646
imp 648 89
imp 647 649
imp 650 89
all 651
all 652
all 653
+ 619 1
= 655 5
imp 656 89
all 657
imp 658 89
imp 191 659
imp 341 660
all 661
all 662
all 663
+ 5 117
= 174 665
imp 666 89
all 667
imp 668 89
imp 669 113
imp 341 670
all 671
all 672
all 673
= 174 117
imp 675 89
all 676
imp 677 89
imp 392 109
imp 678 679
imp 341 680
all 681
all 682
all 683
+ 17 258
= 281 685
imp 686 89
all 687
imp 688 89
imp 689 89
all 690
imp 691 89
all 692
all 693
* 0 5
+ 117 695
+ 17 48
= 696 697
imp 698 89
all 699
imp 700 89
imp 701 89
all 702
imp 703 89
imp 704 109
imp 109 704
imp 706 89
imp 705 707
imp 708 89
all 709
all 710
= 132 0
= 5 117
imp 712 713
= 358 297
imp 715 89
all 716
imp 717 89
= 174 297
imp 719 89
all 720
imp 721 89
+ 300 17
= 723 132
imp 724 89
all 725
imp 726 89
imp 727 89
imp 722 728
imp 729 89
imp 718 730
imp 731 89
imp 714 732
imp 733 89
imp 712 432
+ 300 5
= 736 117
imp 737 89
all 738
imp 739 89
imp 740 89
imp 562 741
imp 742 89
imp 718 743
imp 744 89
imp 735 745
imp 746 89
v n6
* 748 5
+ 297 749
* 748 1
+ 132 751
= 750 752
imp 753 89
all 754
imp 755 89
imp 756 89
all 757
imp 758 89
imp 759 109
imp 109 759
imp 761 89
imp 760 762
imp 763 89
imp 747 764
imp 734 765
all 766
all 767
all 768
all 769
all 770
imp 407 713
+ 258 17
= 773 132
imp 774 89
all 775
imp 776 89
imp 777 89
imp 678 778
imp 779 89
imp 413 780
imp 781 89
imp 772 782
imp 783 89
imp 425 109
imp 784 785
all 786
all 787
all 788
all 789
= 442 0
imp 791 89
all 792
imp 793 89
imp 794 89
imp 441 795
imp 796 89
imp 437 797
imp 798 89
imp 513 799
imp 800 89
imp 801 196
all 802
all 803
= 70 117
imp 805 89
all 806
imp 807 89
imp 196 808
imp 808 196
imp 810 89
imp 809 811
imp 812 89
imp 453 813
all 814
all 815
all 816
+ 132 69
+ 117 70
= 818 819
imp 820 89
all 821
imp 822 89
imp 823 89
all 824
imp 825 89
imp 431 408
= 442 132
imp 828 89
all 829
imp 830 89
imp 831 89
imp 441 832
imp 833 89
imp 437 834
imp 835 89
imp 827 836
imp 837 89
imp 838 432
all 839
imp 191 840
imp 826 841
all 842
all 843
all 844
imp 484 196
all 846
imp 240 847
imp 847 240
imp 849 89
imp 848 850
imp 851 89
all 852
imp 240 89
imp 484 485
all 855
imp 854 856
imp 856 854
imp 858 89
imp 857 859
imp 860 89
all 861
* 241 5
+ 117 863
+ 17 242
= 864 865
imp 866 89
all 867
imp 868 89
imp 869 89
all 870
imp 871 89
= 17 236
imp 873 89
all 874
imp 875 89
imp 876 240
imp 240 876
imp 878 89
imp 877 879
imp 880 89
imp 872 881
imp 881 872
imp 883 89
imp 882 884
imp 885 89
all 886
all 887
+ 138 298
+ 638 300
= 889 890
imp 891 89
all 892
imp 893 89
imp 894 89
all 895
imp 896 89
imp 897 308
all 898
all 899
all 900
all 901
imp 308 897
all 903
all 904
all 905
all 906
= 18 236
imp 908 89
all 909
imp 910 89
imp 911 881
imp 881 911
imp 913 89
imp 912 914
imp 915 89
all 916
all 917
imp 111 206
imp 919 89
all 920
imp 921 89
all 922
all 923
+ 132 863
+ 117 242
= 925 926
imp 927 89
all 928
imp 929 89
imp 930 89
all 931
imp 932 89
imp 919 240
imp 933 934
all 935
all 936
all 937
+ 151 298
+ 495 300
= 939 940
imp 941 89
all 942
imp 943 89
imp 944 89
all 945
imp 946 89
imp 308 947
all 948
all 949
all 950
all 951
* 17 132
+ 953 298
* 17 117
+ 955 300
= 954 956
imp 957 89
all 958
imp 959 89
imp 960 89
all 961
imp 962 89
imp 308 963
all 964
all 965
all 966
all 967
+ 117 749
+ 17 751
= 969 970
imp 971 89
all 972
imp 973 89
imp 974 89
all 975
imp 976 89
* 297 117
+ 978 749
+ 151 751
= 979 980
imp 981 89
all 982
imp 983 89
imp 984 89
all 985
imp 986 89
imp 977 987
imp 759 988
all 989
all 990
all 991
all 992
all 993
imp 462 432
= 473 117
imp 996 89
all 997
imp 998 89
imp 999 89
imp 472 1000
imp 1001 89
imp 468 1002
imp 1003 89
imp 995 1004
imp 1005 89
imp 1006 485
all 1007
= 1 69
imp 462 1009
= 473 495
imp 1011 89
all 1012
imp 1013 89
imp 1014 89
imp 472 1015
imp 1016 89
imp 468 1017
imp 1018 89
imp 1010 1019
imp 1020 89
imp 1021 485
all 1022
imp 856 1023
imp 1008 1024
all 1025
all 1026
= 69 236
imp 1028 89
all 1029
imp 1030 89
imp 876 89
imp 1032 240
imp 1031 1033
imp 1033 1031
imp 1035 89
imp 1034 1036
imp 1037 89
all 1038
all 1039
* 5 5
= 1041 236
imp 1042 89
all 1043
imp 1044 89
imp 1045 240
imp 240 1045
imp 1047 89
imp 1046 1048
imp 1049 89
all 1050
* 17 17
+ 1052 1041
= 1053 236
imp 1054 89
all 1055
imp 1056 89
imp 872 89
imp 911 1058
imp 1059 89
imp 1057 1060
all 1061
all 1062
* 241 1053
* 18 18
* 1 1
+ 1065 1066
= 1064 1067
imp 919 1068
all 1069
all 1070
all 1071
* 117 117
+ 1073 1052
+ 1041 1066
* 241 1075
= 1074 1076
imp 1077 89
all 1078
imp 1079 89
imp 1080 89
all 1081
imp 1082 89
imp 1057 1083
all 1084
all 1085
* 297 297
* 132 132
+ 1087 1088
= 1089 236
imp 1090 89
all 1091
imp 1092 89
imp 1093 89
+ 1074 1041
+ 1095 1066
= 1096 132
imp 1097 89
all 1098
imp 1099 89
imp 1100 89
all 1101
imp 1102 89
imp 1103 89
all 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
hyp
+ 1087 1073
= 1111 236
imp 1112 89
all 1113
imp 1114 89
imp 1115 89
+ 1088 1073
= 1117 236
imp 1118 89
all 1119
imp 1120 89
= 1089 1076
imp 1122 89
all 1123
imp 1124 89
imp 1125 89
all 1126
+ 1087 1041
= 1128 236
imp 1129 89
all 1130
imp 1131 89
* 748 748
+ 1133 1052
= 1134 1076
imp 1135 89
all 1136
imp 1137 89
imp 1138 89
all 1139
imp 1140 89
imp 1132 1141
spec 1085 117 1110
spec 1142 17 1143
mp 1121 1144 1110
= 1096 297
imp 1146 89
all 1147
imp 1148 89
imp 1149 89
all 1150
imp 1151 89
imp 1152 89
all 1153
imp 1154 89
imp 1155 89
all 1156
imp 1157 89
= 1096 748
imp 1159 89
all 1160
imp 1161 89
imp 1162 89
all 1163
imp 1164 89
imp 1165 89
all 1166
imp 1167 89
imp 1168 89
all 1169
imp 1170 89
v n8
* 1172 1172
+ 1173 1087
= 1174 1076
imp 1175 89
all 1176
imp 1177 89
imp 1178 89
all 1179
v n7
* 1181 1181
+ 1182 1088
= 1183 236
imp 1184 89
all 1185
imp 1186 89
+ 1173 1041
= 1188 236
imp 1189 89
all 1190
imp 1191 89
v n9
* 1193 1193
+ 1194 1052
= 1195 1076
imp 1196 89
all 1197
imp 1198 89
imp 1199 89
all 1200
imp 1201 89
imp 1192 1202
spec 1085 748 1110
spec 1203 117 1204
+ 1133 1087
= 1206 236
imp 1207 89
all 1208
imp 1209 89
imp 1210 1187
imp 1187 1210
imp 1212 89
imp 1211 1213
+ 1206 1183
= 1215 236
imp 1216 89
all 1217
imp 1218 89
imp 1214 89
imp 1219 1220
imp 1220 1219
imp 1222 89
imp 1221 1223
+ 1182 1133
+ 1225 5
= 1226 236
imp 1227 89
all 1228
imp 1229 89
= 1225 236
imp 1231 89
all 1232
imp 1233 89
imp 1234 240
imp 240 1234
imp 1236 89
imp 1235 1237
imp 1238 89
imp 1230 1239
imp 1239 1230
imp 1241 89
imp 1240 1242
imp 1243 89
+ 1133 1073
spec 917 1089 1110
spec 1244 1245 1246
mp 1221 1110 1110
intro 1248
intro 1249
mp 1224 1247 1250
intro 1251
dne 1252
+ 1206 1088
+ 1254 1073
+ 1089 1245
+ 1225 1087
+ 1257 1088
= 1258 1
+ 1087 1133
+ 1088 1260
+ 1073 1261
= 1 1215
= 1215 1
+ 1088 1087
+ 1073 1133
+ 1265 1266
+ 1088 1182
+ 1260 1268
= 1269 1
+ 1073 1260
+ 1088 1271
+ 1088 1
+ 1087 1273
+ 1087 1
+ 1088 1275
= 1274 1276
+ 1133 8
+ 1133 1
+ 5 1279
= 1278 1280
all 1281
spec 34 1088 1110
spec 1282 1073 1283
spec 1277 1260 1284
+ 1087 1266
+ 1088 1286
+ 1133 1268
+ 1087 1288
= 1289 1275
+ 1133 1273
+ 1088 1279
= 1291 1292
+ 1182 8
+ 1182 1
+ 5 1295
= 1294 1296
all 1297
spec 34 1087 1110
spec 1298 1073 1299
spec 1293 1133 1300
refl 1287
law 1302
subst 1290 1286 1271 1301 1303
+ 1260 1
+ 1087 1279
= 1305 1306
+ 1133 5
+ 1308 1
= 1309 1278
all 1310
spec 23 1088 1110
spec 1311 1087 1312
spec 1307 1266 1313
subst 1270 1287 1272 1304 1314
subst 1270 1272 1262 1285 1315
+ 1265 1245
+ 1260 1183
= 1318 1305
+ 1 1182
= 1295 1320
spec 15 1133 1110
spec 1321 1073 1322
refl 1317
law 1324
subst 1319 1245 1266 1323 1325
+ 1 1183
= 1215 1327
+ 1 1133
= 1279 1329
spec 15 1087 1110
spec 1330 1088 1331
refl 1256
law 1333
subst 1328 1089 1265 1332 1334
subst 1264 1317 1267 1326 1335
subst 1264 1267 1262 1316 1336
subst 1263 1256 1262 1337 1334
+ 1261 1073
+ 1133 1182
+ 1087 1340
+ 1341 1088
= 1342 1
+ 1260 1073
+ 1088 1344
+ 1340 1088
+ 1087 1346
= 1347 1275
= 1346 1
+ 1087 1245
+ 1133 1183
= 1351 1279
refl 1350
law 1353
subst 1352 1245 1266 1323 1354
+ 1340 1
+ 1133 1295
= 1356 1357
+ 1182 5
+ 1359 1
= 1360 1294
all 1361
spec 23 1087 1110
spec 1362 1133 1363
spec 1358 1073 1364
subst 1349 1350 1286 1355 1365
subst 1349 1286 1271 1301 1366
refl 1345
law 1368
subst 1348 1344 1271 1367 1369
+ 1341 1
+ 1087 1356
= 1371 1372
spec 1311 1260 1312
spec 1373 1073 1374
subst 1343 1345 1272 1370 1375
subst 1343 1272 1262 1285 1376
+ 1 1088
= 1258 1378
= 1257 1
+ 1260 1088
+ 1340 1087
= 1382 1
+ 1088 1133
+ 1087 1384
+ 1133 1275
= 1386 1306
spec 1298 1088 1299
spec 1387 1133 1388
+ 1133 1088
+ 1087 1390
+ 1182 1087
+ 1133 1392
= 1393 1279
spec 1321 1088 1322
refl 1391
law 1396
subst 1394 1390 1384 1395 1397
spec 1358 1088 1364
subst 1383 1391 1385 1398 1399
subst 1383 1385 1261 1389 1400
+ 1 1087
= 1257 1402
spec 1321 1087 1322
refl 1254
law 1405
subst 1403 1206 1260 1404 1406
subst 1380 1381 1261 1401 1407
refl 1255
law 1409
subst 1379 1254 1261 1408 1410
subst 1259 1339 1262 1377 1411
subst 1259 1262 1256 1338 1412
+ 17 17
= 1255 1414
= 1258 236
imp 1416 89
spec 1417 17 1110
* 241 17
* 241 117
= 1420 1
+ 51 51
* 1422 17
* 1422 117
= 1424 1
* 51 17
+ 1426 1426
* 51 117
+ 1428 1428
= 1429 1
+ 17 1426
+ 117 1428
= 1432 118
spec 56 17 1110
refl 1431
law 1435
subst 1433 1426 17 1434 1436
+ 1 1428
= 1429 1438
refl 1427
law 1440
subst 1439 1426 17 1434 1441
subst 1430 1431 1414 1437 1442
* 1422 1
+ 55 55
= 1444 1445
+ 51 5
* 1447 1
+ 55 59
= 1448 1449
all 1450
spec 80 51 1110
spec 1451 51 1452
spec 1446 17 1453
subst 1425 1427 1414 1443 1454
* 1 117
= 1420 1456
= 1 1422
= 1422 1
+ 51 0
s 1460
= 1461 198
add0 51
law 1463
refl 1461
law 1465
subst 1462 1460 51 1464 1466
addS 51 0
law 1468
subst 1459 1461 241 1467 1469
refl 1422
law 1471
subst 1458 1422 241 1470 1472
refl 1419
law 1474
subst 1457 241 1422 1473 1475
subst 1421 1423 1414 1455 1476
subst 1259 1419 1414 1477 1110
mp 1415 1418 1478
intro 1479
subst 240 1255 1256 1413 1480
mp 1219 1253 1481
mp 1211 1110 1110
intro 1483
intro 1484
mp 1214 1482 1485
intro 1486
dne 1487
mp 1210 1488 1110
mp 1187 1205 1489
= 1096 1181
imp 1491 89
all 1492
imp 1493 89
imp 1494 89
all 1495
imp 1496 89
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
= 1096 1172
imp 1504 89
all 1505
imp 1506 89
imp 1507 89
all 1508
imp 1509 89
imp 1510 89
all 1511
imp 1512 89
imp 1513 89
all 1514
imp 1515 89
+ 1134 1041
+ 1517 1066
= 1518 1181
imp 1519 89
all 1520
imp 1521 89
imp 1522 89
all 1523
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
spec 1514 117 1110
+ 1089 1041
+ 1530 1066
= 1531 748
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
spec 1526 17 1110
+ 1117 1052
+ 1540 1066
= 1541 297
imp 1542 89
all 1543
imp 1544 89
spec 1536 5 1110
spec 1543 1 1110
= 241 198
imp 1548 89
all 1549
imp 462 89
spec 203 241 1110
= 0 241
= 0 1
imp 1554 89
imp 362 1555
spec 194 0 1110
spec 1556 241 1557
= 1422 241
spec 466 51 1110
= 1 241
refl 241
law 1562
subst 1561 241 1422 1473 1563
mp 1559 1560 1564
intro 1565
mp 468 1558 1566
subst 1561 241 0 1110 1563
mp 1553 1567 1568
intro 1569
mp 1551 1552 1570
+ 1540 1041
= 1572 297
* 1572 198
* 297 198
= 1574 1575
+ 1089 1073
+ 1577 1052
* 1578 198
* 748 198
= 1579 1580
= 1578 748
imp 1581 1582
* 1255 198
= 1584 226
= 1255 5
imp 1585 1586
all 1587
spec 234 1572 1110
spec 1588 297 1589
spec 1583 1 1590
* 1578 1
= 1592 751
* 1578 241
= 1594 1
* 241 1117
+ 1596 1064
* 297 241
* 241 1089
* 241 1074
+ 1599 1600
= 1601 1
+ 1173 1182
+ 1194 1133
+ 1603 1604
+ 1194 1173
v n10
* 1607 1607
+ 1608 1182
+ 1606 1609
= 1610 1
+ 1606 1182
+ 1612 1133
+ 1608 1194
+ 1614 1173
+ 1615 1182
= 1616 1
* 241 297
* 241 748
= 1619 1
+ 297 297
* 748 241
= 1 1622
= 1622 1
* 297 1422
* 748 1422
= 1626 1
* 297 51
+ 1628 1628
* 748 51
+ 1630 1630
= 1631 1
+ 297 1628
+ 748 1630
+ 748 1
= 1634 1635
spec 53 297 1110
refl 1633
law 1638
subst 1636 1628 297 1637 1639
+ 1 1630
= 1631 1641
refl 1629
law 1643
subst 1642 1628 297 1637 1644
subst 1632 1633 1621 1640 1645
* 748 358
+ 1630 751
= 1647 1648
* 1181 8
* 1181 5
* 1181 1
+ 1651 1652
= 1650 1653
all 1654
spec 74 297 1110
spec 1655 51 1656
spec 1649 51 1657
subst 1627 1629 1621 1646 1658
= 1622 751
refl 1598
law 1661
subst 1660 241 1422 1473 1662
subst 1624 1625 1621 1659 1663
subst 1623 1598 1621 1664 1662
* 1422 297
* 1422 748
= 1667 1
* 51 297
+ 1669 1669
* 51 748
+ 1671 1671
= 1672 1
+ 297 1669
+ 748 1671
= 1675 1635
spec 56 297 1110
refl 1674
law 1678
subst 1676 1669 297 1677 1679
+ 1 1671
= 1672 1681
refl 1670
law 1683
subst 1682 1669 297 1677 1684
subst 1673 1674 1621 1680 1685
spec 1446 297 1453
subst 1668 1670 1621 1686 1687
* 1 748
= 1619 1689
refl 1618
law 1691
subst 1690 241 1422 1473 1692
subst 1620 1666 1621 1688 1693
subst 1620 1621 1598 1665 1694
subst 1617 1618 1598 1695 1110
+ 1173 1194
+ 1182 1697
+ 1133 1698
= 1 1616
+ 1698 1133
+ 1194 1608
+ 1173 1702
+ 1703 1182
= 1704 1
+ 1133 1697
+ 1182 1706
+ 1173 1295
+ 1173 1
+ 1182 1709
= 1708 1710
+ 1194 8
+ 1194 1
+ 5 1713
= 1712 1714
all 1715
spec 34 1182 1110
spec 1716 1133 1717
spec 1711 1697 1718
+ 1697 1133
+ 1182 1720
+ 1702 1182
+ 1173 1722
= 1723 1709
= 1722 1
+ 1133 1194
+ 1173 1726
+ 1194 1295
+ 1182 1713
= 1728 1729
+ 1608 8
+ 1608 1
+ 5 1732
= 1731 1733
all 1734
spec 34 1173 1110
spec 1735 1133 1736
spec 1730 1194 1737
+ 1173 1604
+ 1194 1609
= 1740 1713
+ 1 1608
= 1732 1742
spec 15 1194 1110
spec 1743 1133 1744
refl 1739
law 1746
subst 1741 1604 1726 1745 1747
+ 1702 1
+ 1194 1732
= 1749 1750
+ 1608 5
+ 1752 1
= 1753 1731
all 1754
spec 23 1173 1110
spec 1755 1194 1756
spec 1751 1133 1757
subst 1725 1739 1727 1748 1758
subst 1725 1727 1706 1738 1759
refl 1721
law 1761
subst 1724 1720 1706 1760 1762
+ 1703 1
+ 1173 1749
= 1764 1765
+ 1194 5
+ 1767 1
= 1768 1712
all 1769
spec 23 1182 1110
spec 1770 1697 1771
spec 1766 1133 1772
subst 1705 1721 1707 1763 1773
subst 1705 1707 1699 1719 1774
= 1616 1320
= 1615 1
+ 1697 1182
+ 1702 1173
= 1779 1
+ 1182 1194
+ 1173 1781
+ 1194 1709
+ 1173 1713
= 1783 1784
spec 1735 1182 1736
spec 1785 1194 1786
+ 1194 1182
+ 1173 1788
+ 1608 1173
+ 1194 1790
= 1791 1713
spec 1743 1182 1744
refl 1789
law 1794
subst 1792 1788 1781 1793 1795
spec 1751 1182 1757
subst 1780 1789 1782 1796 1797
subst 1780 1782 1698 1787 1798
+ 1 1173
= 1615 1800
spec 1743 1173 1744
refl 1612
law 1803
subst 1801 1606 1697 1802 1804
subst 1777 1778 1698 1799 1805
refl 1613
law 1807
subst 1776 1612 1698 1806 1808
subst 1617 1701 1699 1775 1809
subst 1700 1613 1699 1810 1808
+ 1182 1173
+ 1812 1726
+ 1182 1608
+ 1697 1814
= 1815 1
+ 1182 1727
+ 1194 1814
+ 1173 1818
= 1819 1709
refl 1817
law 1821
subst 1820 1727 1706 1738 1822
+ 1697 1
= 1824 1784
spec 1770 1173 1771
spec 1825 1726 1826
subst 1816 1817 1707 1823 1827
subst 1816 1707 1699 1719 1828
+ 1812 1604
+ 1697 1609
= 1831 1824
refl 1830
law 1833
subst 1832 1604 1726 1745 1834
+ 1 1609
= 1610 1836
+ 1 1194
= 1713 1838
spec 15 1173 1110
spec 1839 1182 1840
refl 1605
law 1842
subst 1837 1603 1812 1841 1843
subst 1611 1830 1813 1835 1844
subst 1611 1813 1699 1829 1845
subst 1611 1699 1613 1811 1846
subst 1611 1613 1598 1696 1847
+ 1 1600
= 1849 1610
= 1 1599
= 1 1606
refl 1603
law 1853
subst 1852 1603 1596 1110 1854
refl 1596
law 1856
subst 1851 1596 1603 1855 1857
+ 1606 1
= 1859 1610
= 1 1600
= 1 1609
refl 1604
law 1863
subst 1862 1604 1064 1110 1864
refl 1064
law 1866
subst 1861 1064 1604 1865 1867
subst 1860 1604 1064 1868 1843
subst 1850 1603 1596 1858 1869
subst 1602 1605 1598 1848 1870
+ 1088 1088
+ 1073 1872
+ 1073 1873
+ 1052 1874
+ 1052 1875
+ 1041 1876
+ 1041 1877
= 1 1601
+ 1052 1052
+ 1041 1880
+ 1041 1881
+ 1874 1882
+ 1087 1087
+ 1088 1884
+ 1088 1885
+ 1073 1073
+ 1052 1887
+ 1052 1888
+ 1886 1889
= 1890 1
+ 1052 1873
+ 1052 1892
+ 1041 1893
+ 1041 1894
+ 1073 1895
+ 1073 1885
+ 1073 1897
+ 1052 1898
+ 1052 1899
+ 1088 1900
= 1901 1
+ 1073 1894
+ 1041 1903
+ 1088 1899
+ 1052 1905
+ 1052 1
= 1906 1907
= 1905 1
+ 1073 1893
+ 1041 1910
+ 1088 1898
+ 1052 1912
= 1913 1907
= 1912 1
+ 1073 1892
+ 1052 1916
+ 1088 1897
+ 1073 1918
+ 1073 1
= 1919 1920
+ 1088 1920
+ 1073 1273
= 1922 1923
+ 1087 8
+ 5 1275
= 1925 1926
all 1927
spec 34 1073 1110
spec 1928 1052 1929
spec 1924 1873 1930
refl 1917
law 1932
subst 1921 1916 1875 1931 1933
spec 1924 1892 1930
subst 1915 1917 1876 1934 1935
refl 1911
law 1937
subst 1914 1910 1876 1936 1938
+ 1088 1907
+ 1052 1273
= 1940 1941
spec 1928 1041 1929
spec 1942 1893 1943
subst 1909 1911 1877 1939 1944
refl 1904
law 1946
subst 1908 1903 1877 1945 1947
spec 1942 1894 1943
subst 1902 1904 1878 1948 1949
+ 1873 1882
+ 1073 1951
+ 1885 1889
+ 1088 1953
= 1954 1273
= 1953 1
+ 1052 1872
+ 1052 1957
+ 1041 1958
+ 1041 1959
+ 1073 1960
+ 1073 1884
+ 1073 1962
+ 1052 1963
+ 1052 1964
+ 1088 1965
= 1966 1
+ 1073 1959
+ 1041 1968
+ 1088 1964
+ 1052 1970
= 1971 1907
= 1970 1
+ 1073 1958
+ 1041 1974
+ 1088 1963
+ 1052 1976
= 1977 1907
= 1976 1
+ 1073 1957
+ 1052 1980
+ 1088 1962
+ 1073 1982
= 1983 1920
spec 1924 1872 1930
refl 1981
law 1986
subst 1984 1980 1892 1985 1987
spec 1924 1957 1930
subst 1979 1981 1893 1988 1989
refl 1975
law 1991
subst 1978 1974 1893 1990 1992
spec 1942 1958 1943
subst 1973 1975 1894 1993 1994
refl 1969
law 1996
subst 1972 1968 1894 1995 1997
spec 1942 1959 1943
subst 1967 1969 1895 1998 1999
+ 1872 1882
+ 1073 2001
+ 1884 1889
+ 1088 2003
= 2004 1273
= 2003 1
+ 1052 1088
+ 1052 2007
+ 1041 2008
+ 1041 2009
+ 1088 2010
+ 1073 1087
+ 1073 2012
+ 1052 2013
+ 1052 2014
+ 1087 2015
= 2016 1
+ 1088 2009
+ 1041 2018
+ 1087 2014
+ 1052 2020
= 2021 1907
= 2020 1
+ 1088 2008
+ 1041 2024
+ 1087 2013
+ 1052 2026
= 2027 1907
= 2026 1
+ 1088 2007
+ 1052 2030
+ 1087 2012
+ 1073 2032
= 2033 1920
+ 1087 1920
+ 1073 1275
= 2035 2036
spec 1282 1052 1283
spec 2037 1088 2038
refl 2031
law 2040
subst 2034 2030 1957 2039 2041
spec 2037 2007 2038
subst 2029 2031 1958 2042 2043
refl 2025
law 2045
subst 2028 2024 1958 2044 2046
+ 1087 1907
+ 1052 1275
= 2048 2049
spec 1282 1041 1283
spec 2050 2008 2051
subst 2023 2025 1959 2047 2052
refl 2019
law 2054
subst 2022 2018 1959 2053 2055
spec 2050 2009 2051
subst 2017 2019 1960 2056 2057
+ 1088 1882
+ 1088 2059
+ 1087 1889
+ 1087 2061
= 2062 1275
= 2061 1
+ 1088 1881
+ 1041 2065
+ 1087 1888
+ 1052 2067
= 2068 1907
= 2067 1
+ 1088 1880
+ 1041 2071
+ 1087 1887
+ 1052 2073
= 2074 1907
= 2073 1
+ 1088 1052
+ 1052 2077
+ 1073 1111
= 2079 1920
= 1275 1402
spec 15 1088 1110
spec 2081 1052 2082
refl 2078
law 2084
subst 2080 2077 2007 2083 2085
spec 2037 1052 2038
subst 2076 2078 2008 2086 2087
refl 2072
law 2089
subst 2075 2071 2008 2088 2090
spec 2050 1880 2051
subst 2070 2072 2009 2091 2092
refl 2066
law 2094
subst 2069 2065 2009 2093 2095
spec 2050 1881 2051
subst 2064 2066 2010 2096 2097
refl 2060
law 2099
subst 2063 2059 2010 2098 2100
+ 1884 1
+ 1087 1275
= 2102 2103
spec 1311 1088 1312
spec 2104 1882 2105
subst 2006 2060 2011 2101 2106
subst 2006 2011 1960 2058 2107
refl 2002
law 2109
subst 2005 2001 1960 2108 2110
+ 1885 1
+ 1088 2102
= 2112 2113
+ 1087 5
+ 2115 1
= 2116 1925
all 2117
spec 23 1073 1110
spec 2118 1872 2119
spec 2114 1882 2120
subst 1956 2002 1961 2111 2121
subst 1956 1961 1895 2000 2122
refl 1952
law 2124
subst 1955 1951 1895 2123 2125
+ 1886 1
+ 1088 2112
= 2127 2128
spec 2118 1873 2119
spec 2129 1882 2130
subst 1891 1952 1896 2126 2131
subst 1891 1896 1878 1950 2132
+ 1874 1064
+ 1886 1600
= 2135 2127
= 1600 1
+ 1041 1052
* 1422 2138
+ 1052 1073
* 1422 2140
= 2141 1
+ 2138 2138
+ 2140 2140
= 2144 1
+ 1052 2138
+ 1041 2146
+ 1073 2140
+ 1052 2148
= 2149 1907
+ 1073 1907
+ 1052 1920
= 2151 2152
+ 1088 8
+ 5 1273
= 2154 2155
all 2156
spec 34 1052 1110
spec 2157 1041 2158
spec 2153 1052 2159
refl 2147
law 2161
subst 2150 2146 1881 2160 2162
+ 2140 1
= 2164 2152
+ 1073 5
+ 2166 1
+ 1073 8
= 2167 2168
all 2169
spec 23 1041 1110
spec 2170 1052 2171
spec 2165 2138 2172
subst 2145 2147 1882 2163 2173
* 51 2138
+ 2175 2175
* 51 2140
+ 2177 2177
= 2178 1
+ 2138 2175
+ 2140 2177
= 2181 2164
= 2177 1
* 51 1041
* 51 1052
+ 2184 2185
* 51 1073
+ 2185 2187
= 2188 1
+ 1041 2185
+ 1052 2187
= 2191 1907
spec 56 1052 1110
refl 2190
law 2194
subst 2192 2185 1052 2193 2195
+ 1 2187
= 2188 2197
spec 56 1041 1110
refl 2186
law 2200
subst 2198 2184 1041 2199 2201
subst 2189 2190 2138 2196 2202
* 51 1907
+ 2185 55
= 2204 2205
* 51 8
* 51 5
+ 2208 55
= 2207 2209
all 2210
spec 74 51 1110
spec 2211 1041 2212
spec 2206 1052 2213
subst 2183 2186 2138 2203 2214
refl 2180
law 2216
subst 2182 2175 2138 2215 2217
+ 1 2177
= 2178 2219
refl 2176
law 2221
subst 2220 2175 2138 2215 2222
subst 2179 2180 2143 2218 2223
spec 1446 2138 1453
subst 2142 2176 2143 2224 2225
subst 2142 2143 1882 2174 2226
* 1422 1053
* 1422 1074
= 2229 1444
+ 1 1073
= 1920 2231
spec 15 1052 1110
spec 2232 1041 2233
refl 2228
law 2235
subst 2230 1053 2138 2234 2236
* 1 1074
= 1600 2238
subst 2239 241 1422 1473 1867
subst 2137 2228 2139 2237 2240
subst 2137 2139 1882 2227 2241
refl 2134
law 2243
subst 2136 1064 1882 2242 2244
= 1601 1849
= 1599 1
+ 1073 1088
* 1422 2248
* 1422 1265
= 2250 1
+ 2248 2248
+ 1265 1265
= 2253 1
+ 1088 2248
+ 1073 2255
+ 1087 1265
+ 1088 2257
= 2258 1273
spec 1277 1088 1284
refl 2256
law 2261
subst 2259 2255 1873 2260 2262
+ 1265 1
= 2264 1276
spec 2118 1088 2119
spec 2265 2248 2266
subst 2254 2256 1874 2263 2267
* 51 2248
+ 2269 2269
* 51 1265
+ 2271 2271
= 2272 1
+ 2248 2269
+ 1265 2271
= 2275 2264
= 2271 1
* 51 1088
+ 2187 2278
* 51 1087
+ 2278 2280
= 2281 1
+ 1073 2278
+ 1088 2280
= 2284 1273
spec 56 1088 1110
refl 2283
law 2287
subst 2285 2278 1088 2286 2288
+ 1 2280
= 2281 2290
spec 56 1073 1110
refl 2279
law 2293
subst 2291 2187 1073 2292 2294
subst 2282 2283 2248 2289 2295
* 51 1273
+ 2278 55
= 2297 2298
spec 2211 1073 2212
spec 2299 1088 2300
subst 2277 2279 2248 2296 2301
refl 2274
law 2303
subst 2276 2269 2248 2302 2304
+ 1 2271
= 2272 2306
refl 2270
law 2308
subst 2307 2269 2248 2302 2309
subst 2273 2274 2252 2305 2310
spec 1446 2248 1453
subst 2251 2270 2252 2311 2312
subst 2251 2252 1874 2268 2313
* 1422 1117
* 1422 1089
= 2316 1444
spec 2081 1073 2082
refl 2315
law 2319
subst 2317 1117 2248 2318 2320
* 1 1089
= 1599 2322
subst 2323 241 1422 1473 1857
subst 2247 2315 2249 2321 2324
subst 2247 2249 1874 2314 2325
refl 1597
law 2327
subst 2246 1596 1874 2326 2328
subst 1602 2134 1883 2245 2329
subst 1602 1883 1878 2133 2330
subst 1879 1597 1878 2331 2328
+ 1052 2248
+ 1041 2333
* 2334 1422
+ 1073 1265
+ 1052 2336
* 2337 1422
= 2338 1
+ 1041 1041
+ 2340 1876
+ 1880 1
+ 1052 1907
= 2342 2343
spec 2170 1041 2171
spec 2344 1876 2345
* 1041 1422
* 2333 1422
+ 2347 2348
* 1052 1422
* 2336 1422
+ 2350 2351
= 2352 1
+ 2340 2348
+ 1880 2351
= 2355 2342
= 2351 1
+ 1880 1874
+ 1887 1
+ 1073 1920
= 2359 2360
+ 1088 5
+ 2362 1
= 2363 2154
all 2364
spec 23 1052 1110
spec 2365 1052 2366
spec 2361 1874 2367
* 2248 1422
+ 2350 2369
* 1073 1422
* 1265 1422
+ 2371 2372
= 2373 1
+ 1880 2369
+ 1887 2372
= 2376 2359
= 2372 1
+ 1887 1872
+ 1872 1
+ 1088 1273
= 2380 2381
spec 2118 1073 2119
spec 2382 1872 2383
* 1088 1422
+ 2371 2385
* 1087 1422
+ 2385 2387
= 2388 1
+ 1887 2385
+ 1872 2387
= 2391 2380
= 2387 1
* 1088 51
+ 2394 2394
* 1087 51
+ 2396 2396
= 2397 1
+ 1088 2394
+ 1087 2396
= 2400 1275
spec 53 1088 1110
refl 2399
law 2403
subst 2401 2394 1088 2402 2404
+ 1 2396
= 2397 2406
refl 2395
law 2408
subst 2407 2394 1088 2402 2409
subst 2398 2399 1872 2405 2410
* 1087 358
* 1087 1
+ 2396 2413
= 2412 2414
* 1133 8
* 1133 5
* 1133 1
+ 2417 2418
= 2416 2419
all 2420
spec 74 1088 1110
spec 2421 51 2422
spec 2415 51 2423
subst 2393 2395 1872 2411 2424
refl 2390
law 2426
subst 2392 2385 1872 2425 2427
+ 1 2387
= 2388 2429
= 2385 1
* 1073 51
+ 2432 2432
= 2395 1
+ 1073 2432
= 2399 1273
spec 53 1073 1110
refl 2435
law 2438
subst 2436 2432 1073 2437 2439
+ 1 2394
= 2395 2441
refl 2433
law 2443
subst 2442 2432 1073 2437 2444
subst 2434 2435 1887 2440 2445
* 1088 358
* 1088 1
+ 2394 2448
= 2447 2449
* 1087 8
* 1087 5
+ 2452 2413
= 2451 2453
all 2454
spec 74 1073 1110
spec 2455 51 2456
spec 2450 51 2457
subst 2431 2433 1887 2446 2458
refl 2386
law 2460
subst 2430 2371 1887 2459 2461
subst 2389 2390 2379 2428 2462
* 1265 1
+ 2448 2413
= 2464 2465
* 2115 1
+ 2413 59
= 2467 2468
all 2469
spec 80 1073 1110
spec 2470 1088 2471
spec 2466 1422 2472
subst 2378 2386 2379 2463 2473
subst 2378 2379 1874 2384 2474
refl 2375
law 2476
subst 2377 2369 1874 2475 2477
+ 1 2372
= 2373 2479
= 2371 1
* 1052 51
+ 2482 2482
= 2433 1
+ 1052 2482
= 2435 1920
spec 53 1052 1110
refl 2485
law 2488
subst 2486 2482 1052 2487 2489
+ 1 2432
= 2433 2491
refl 2483
law 2493
subst 2492 2482 1052 2487 2494
subst 2484 2485 1880 2490 2495
* 1073 358
* 1073 1
+ 2432 2498
= 2497 2499
* 1088 8
* 1088 5
+ 2502 2448
= 2501 2503
all 2504
spec 74 1052 1110
spec 2505 51 2506
spec 2500 51 2507
subst 2481 2483 1880 2496 2508
refl 2370
law 2510
subst 2480 2350 1880 2509 2511
subst 2374 2375 2358 2478 2512
* 2336 1
+ 2498 2464
= 2514 2515
* 2362 1
+ 2448 59
= 2517 2518
all 2519
spec 80 1052 1110
spec 2520 2248 2521
spec 2516 1422 2522
subst 2357 2370 2358 2513 2523
subst 2357 2358 1876 2368 2524
refl 2354
law 2526
subst 2356 2348 1876 2525 2527
+ 1 2351
= 2352 2529
= 2350 1
* 1041 51
+ 2532 2532
= 2483 1
+ 1041 2532
= 2485 1907
spec 53 1041 1110
refl 2535
law 2538
subst 2536 2532 1041 2537 2539
+ 1 2482
= 2483 2541
refl 2533
law 2543
subst 2542 2532 1041 2537 2544
subst 2534 2535 2340 2540 2545
* 1052 358
* 1052 1
+ 2482 2548
= 2547 2549
* 1073 8
* 1073 5
+ 2552 2498
= 2551 2553
all 2554
spec 74 1041 1110
spec 2555 51 2556
spec 2550 51 2557
subst 2531 2533 2340 2546 2558
refl 2349
law 2560
subst 2530 2347 2340 2559 2561
subst 2353 2354 2341 2528 2562
* 2337 1
+ 2548 2514
= 2564 2565
* 2166 1
+ 2498 59
= 2567 2568
all 2569
spec 80 1041 1110
spec 2570 2333 2571
spec 2566 1422 2572
subst 2339 2349 2341 2563 2573
subst 2339 2341 1878 2346 2574
* 2334 241
* 2337 241
= 2577 2564
refl 2576
law 2579
subst 2578 241 1422 1473 2580
* 1 241
= 1594 2582
= 1578 1
+ 2333 1041
+ 2336 1052
= 2586 1
+ 1041 2248
+ 1052 2588
spec 2153 2248 2159
+ 2248 1041
+ 1052 2591
+ 1265 1052
+ 1073 2593
= 2594 1920
= 2593 1
+ 1041 1088
+ 1073 2597
spec 1942 1088 1943
+ 1088 1041
+ 1073 2600
+ 1087 1052
+ 1088 2602
= 2603 1273
spec 2081 1041 2082
refl 2601
law 2606
subst 2604 2600 2597 2605 2607
spec 2265 1041 2266
subst 2596 2601 2598 2608 2609
subst 2596 2598 2588 2599 2610
refl 2592
law 2612
subst 2595 2591 2588 2611 2613
+ 2336 1
+ 1073 2264
= 2615 2616
spec 2365 2248 2366
spec 2617 1041 2618
subst 2587 2592 2589 2614 2619
subst 2587 2589 2334 2590 2620
+ 1 1052
= 1578 2622
= 1577 1
+ 2248 1052
+ 1265 1073
= 2626 1
+ 1073 2007
spec 1924 1088 1930
+ 1073 2077
+ 1088 1111
= 2631 1273
refl 2630
law 2633
subst 2632 2077 2007 2083 2634
spec 2265 1052 2266
subst 2627 2630 2628 2635 2636
subst 2627 2628 2333 2629 2637
= 1577 2231
refl 1540
law 2640
subst 2639 1117 2248 2318 2641
subst 2624 2625 2333 2638 2642
refl 1572
law 2644
subst 2623 1540 2333 2643 2645
subst 2584 2585 2334 2621 2646
* 1572 241
refl 2648
law 2649
subst 2583 1572 2334 2647 2650
subst 1595 2576 2335 2581 2651
subst 1595 2335 1878 2575 2652
subst 1595 1878 1597 2332 2653
subst 1595 1597 1598 1871 2654
subst 1593 241 198 1110 2655
mp 1576 1591 2656
mp 1573 1110 2657
intro 2658
gen 2659
mp 1550 1571 2660
intro 2661
dne 2662
mp 1097 1547 2663
intro 2664
mp 1545 1546 2665
intro 2666
mp 1538 1539 2667
intro 2668
mp 1528 1529 2669
intro 2670
mp 1516 1110 2671
intro 2672
gen 2673
mp 1177 1110 2674
intro 2675
dne 2676
mp 1503 1110 2677
intro 2678
gen 2679
mp 1180 1490 2680
intro 2681
dne 2682
mp 1171 1110 2683
intro 2684
gen 2685
mp 1124 1110 2686
intro 2687
dne 2688
mp 1158 1110 2689
intro 2690
gen 2691
mp 1127 1145 2692
intro 2693
dne 2694
intro 2695
= 1088 236
imp 2697 89
all 2698
imp 2699 89
= 1073 236
imp 2701 89
all 2702
imp 2703 89
imp 2700 2704
imp 2704 2700
imp 2706 89
imp 2705 2707
imp 2708 89
imp 1121 2709
imp 2709 1121
imp 2711 89
imp 2710 2712
= 2115 236
imp 2714 89
all 2715
imp 2716 89
= 1087 236
imp 2718 89
all 2719
imp 2720 89
imp 2721 240
imp 240 2721
imp 2723 89
imp 2722 2724
imp 2725 89
imp 2717 2726
imp 2726 2717
imp 2728 89
imp 2727 2729
imp 2730 89
spec 917 1073 1110
spec 2731 1052 2732
mp 2711 1110 1110
intro 2734
intro 2735
mp 2713 2733 2736
intro 2737
dne 2738
+ 1087 863
+ 1088 242
= 2740 2741
imp 2742 89
all 2743
imp 2744 89
imp 2745 89
all 2746
imp 2747 89
imp 2748 2709
imp 2709 2748
imp 2750 89
imp 2749 2751
+ 1133 863
= 2753 865
imp 2754 89
all 2755
imp 2756 89
imp 2757 89
all 2758
imp 2759 89
imp 2760 2726
imp 2726 2760
imp 2762 89
imp 2761 2763
imp 2764 89
spec 887 1073 1110
spec 2765 1052 2766
mp 2749 1110 1110
intro 2768
intro 2769
mp 2752 2767 2770
intro 2771
dne 2772
+ 1206 863
+ 1390 242
= 2774 2775
imp 2776 89
all 2777
imp 2778 89
imp 2779 89
all 2780
imp 2781 89
+ 17 1133
+ 2783 863
+ 17 1087
+ 2785 242
= 2784 2786
imp 2787 89
all 2788
imp 2789 89
imp 2790 89
all 2791
imp 2792 89
+ 1087 242
= 2753 2794
imp 2795 89
all 2796
imp 2797 89
imp 2798 89
all 2799
imp 2800 89
imp 2793 2801
+ 17 1182
+ 2803 863
+ 619 242
= 2804 2805
imp 2806 89
all 2807
imp 2808 89
imp 2809 89
all 2810
imp 2811 89
+ 1182 863
= 2813 926
imp 2814 89
all 2815
imp 2816 89
imp 2817 89
all 2818
imp 2819 89
imp 2812 2820
all 2821
+ 617 863
= 2823 2805
imp 2824 89
all 2825
imp 2826 89
imp 2827 89
all 2828
imp 2829 89
imp 2830 933
all 2831
all 2832
spec 631 241 1110
spec 2833 1073 2834
spec 2822 1052 2835
spec 2802 1088 2836
+ 51 863
= 2838 2775
imp 2839 89
all 2840
imp 2841 89
imp 2842 89
all 2843
imp 2844 89
+ 51 242
= 2774 2846
imp 2847 89
all 2848
imp 2849 89
imp 2850 89
all 2851
imp 2852 89
+ 1225 863
= 2854 2846
imp 2855 89
all 2856
imp 2857 89
imp 2858 89
all 2859
imp 2860 89
= 2838 865
imp 2862 89
all 2863
imp 2864 89
imp 2865 89
all 2866
imp 2867 89
= 2854 865
imp 2869 89
all 2870
imp 2871 89
imp 2872 89
all 2873
imp 2874 89
imp 2868 2875
imp 2861 2876
+ 1603 863
= 2878 926
imp 2879 89
all 2880
imp 2881 89
imp 2882 89
all 2883
imp 2884 89
= 2878 865
imp 2886 89
all 2887
imp 2888 89
imp 2889 89
all 2890
imp 2891 89
imp 872 2892
imp 2885 2893
all 2894
= 925 865
imp 2896 89
all 2897
imp 2898 89
imp 2899 89
all 2900
imp 2901 89
imp 872 2902
imp 933 2903
all 2904
all 2905
spec 329 241 1110
spec 2906 1117 2907
spec 2895 51 2908
spec 2877 2077 2909
= 1 1089
imp 462 2911
= 473 1206
imp 2913 89
all 2914
imp 2915 89
imp 2916 89
imp 472 2917
imp 2918 89
imp 468 2919
imp 2920 89
imp 2912 2921
imp 2922 89
imp 2923 89
all 2924
= 1 1206
imp 431 2926
= 442 1225
imp 2928 89
all 2929
imp 2930 89
imp 2931 89
imp 441 2932
imp 2933 89
imp 437 2934
imp 2935 89
imp 2927 2936
imp 2937 89
imp 2938 89
all 2939
imp 2940 89
spec 457 1117 1110
spec 2941 241 2942
imp 462 2926
= 473 1225
imp 2945 89
all 2946
imp 2947 89
imp 2948 89
imp 472 2949
imp 2950 89
imp 468 2951
imp 2952 89
imp 2944 2953
imp 2954 89
imp 2955 485
imp 1210 89
all 2956
imp 2957 2958
imp 2958 2957
imp 2960 89
imp 2959 2961
spec 861 1089 1110
mp 2959 1110 1110
intro 2964
intro 2965
mp 2962 2963 2966
intro 2967
dne 2968
mp 2957 2969 1110
spec 2956 1 2970
mp 2923 2971 1110
+ 17 863
+ 1225 242
= 2973 2974
imp 2975 89
all 2976
imp 2977 89
imp 2978 89
all 2979
imp 2980 89
= 2973 926
imp 2982 89
all 2983
imp 2984 89
imp 2985 89
all 2986
imp 2987 89
imp 872 2988
all 2989
spec 353 241 1110
spec 2990 1 2991
spec 2989 1089 2992
+ 1603 242
= 2973 2994
imp 2995 89
all 2996
imp 2997 89
imp 2998 89
all 2999
imp 3000 89
imp 2955 3001
= 1 1225
imp 431 3003
= 442 1603
imp 3005 89
all 3006
imp 3007 89
imp 3008 89
imp 441 3009
imp 3010 89
imp 437 3011
imp 3012 89
imp 3004 3013
imp 3014 89
+ 1606 258
= 281 3016
imp 3017 89
all 3018
imp 3019 89
imp 3020 89
all 3021
imp 3022 89
imp 3015 3023
all 3024
spec 604 1089 1110
spec 3025 241 3026
spec 3002 1 3027
mp 2923 3028 1110
mp 2981 2993 3029
subst 2892 1 51 2972 3030
mp 2861 1110 3031
intro 3032
gen 3033
mp 2925 2943 3034
intro 3035
dne 3036
mp 2853 2910 3037
+ 1390 863
= 3039 2846
imp 3040 89
all 3041
imp 3042 89
imp 3043 89
all 3044
imp 3045 89
+ 1392 863
= 3047 865
imp 3048 89
all 3049
imp 3050 89
imp 3051 89
all 3052
imp 3053 89
+ 1392 242
= 2973 3055
imp 3056 89
all 3057
imp 3058 89
imp 3059 89
all 3060
imp 3061 89
imp 3054 3062
spec 2990 2077 2991
spec 3063 51 3064
= 1 1111
imp 462 3066
= 473 1390
imp 3068 89
all 3069
imp 3070 89
imp 3071 89
imp 472 3072
imp 3073 89
imp 468 3074
imp 3075 89
imp 3067 3076
imp 3077 89
imp 3078 89
all 3079
= 1 1390
imp 431 3081
= 442 1392
imp 3083 89
all 3084
imp 3085 89
imp 3086 89
imp 441 3087
imp 3088 89
imp 437 3089
imp 3090 89
imp 3082 3091
imp 3092 89
imp 3093 89
all 3094
imp 3095 89
spec 457 2077 1110
spec 3096 241 3097
= 3047 2846
imp 3099 89
all 3100
imp 3101 89
imp 3102 89
all 3103
imp 3104 89
+ 1173 1133
+ 3106 863
= 3107 865
imp 3108 89
all 3109
imp 3110 89
imp 3111 89
all 3112
imp 3113 89
imp 462 3081
= 473 1392
imp 3116 89
all 3117
imp 3118 89
imp 3119 89
imp 472 3120
imp 3121 89
imp 468 3122
imp 3123 89
imp 3115 3124
imp 3125 89
imp 3126 485
= 1390 236
imp 3128 89
all 3129
imp 3130 89
imp 3131 89
all 3127
imp 3132 3133
imp 3133 3132
imp 3135 89
imp 3134 3136
spec 861 1111 1110
mp 3134 1110 1110
intro 3139
intro 3140
mp 3137 3138 3141
intro 3142
dne 3143
mp 3132 3144 1110
spec 3127 1 3145
mp 3078 3146 1110
spec 2989 1111 2992
+ 3106 242
= 2973 3149
imp 3150 89
all 3151
imp 3152 89
imp 3153 89
all 3154
imp 3155 89
imp 3126 3156
= 1 1392
imp 431 3158
= 442 3106
imp 3160 89
all 3161
imp 3162 89
imp 3163 89
imp 441 3164
imp 3165 89
imp 437 3166
imp 3167 89
imp 3159 3168
imp 3169 89
+ 1788 258
= 281 3171
imp 3172 89
all 3173
imp 3174 89
imp 3175 89
all 3176
imp 3177 89
imp 3170 3178
all 3179
spec 604 1111 1110
spec 3180 241 3181
spec 3157 1 3182
mp 3078 3183 1110
mp 3062 3148 3184
subst 3114 1 51 3147 3185
mp 3105 1110 3186
intro 3187
gen 3188
mp 3080 3098 3189
intro 3190
dne 3191
mp 3046 3065 3192
mp 2845 3038 3193
mp 2782 2837 3194
mp 2748 2773 3195
mp 2709 2739 3196
mp 1121 2696 3197
mp 1109 1110 3198
intro 3199
= 1390 1076
imp 3201 89
all 3202
imp 3203 89
imp 3204 89
all 3205
+ 1133 1041
= 3207 236
imp 3208 89
all 3209
imp 3210 89
+ 1182 1052
= 3212 1076
imp 3213 89
all 3214
imp 3215 89
imp 3216 89
all 3217
imp 3218 89
imp 3211 3219
spec 1085 132 1110
spec 3220 17 3221
mp 1115 3222 1110
= 1392 1076
imp 3224 89
all 3225
imp 3226 89
imp 3227 89
all 3228
+ 1182 1041
= 3230 236
imp 3231 89
all 3232
imp 3233 89
+ 1173 1052
= 3235 1076
imp 3236 89
all 3237
imp 3238 89
imp 3239 89
all 3240
imp 3241 89
imp 3234 3242
spec 1085 297 1110
spec 3243 117 3244
= 1392 236
imp 3246 89
all 3247
imp 3248 89
imp 3249 3131
imp 3131 3249
imp 3251 89
imp 3250 3252
+ 1392 1390
= 3254 236
imp 3255 89
all 3256
imp 3257 89
imp 3253 89
imp 3258 3259
imp 3259 3258
imp 3261 89
imp 3260 3262
+ 3106 5
= 3264 236
imp 3265 89
all 3266
imp 3267 89
= 3106 236
imp 3269 89
all 3270
imp 3271 89
imp 3272 240
imp 240 3272
imp 3274 89
imp 3273 3275
imp 3276 89
imp 3268 3277
imp 3277 3268
imp 3279 89
imp 3278 3280
imp 3281 89
spec 917 1390 1110
spec 3282 1111 3283
mp 3260 1110 1110
intro 3285
intro 3286
mp 3263 3284 3287
intro 3288
dne 3289
+ 1390 1111
= 1 3254
= 3254 1
+ 1384 2012
+ 1087 1182
+ 3295 1384
= 3296 1
+ 1133 2012
+ 1088 3298
+ 1182 1384
+ 1087 3300
= 3301 1275
= 3300 1
+ 1073 1206
+ 1088 1225
= 3305 1273
refl 3304
law 3307
subst 3306 1206 1260 1404 3308
+ 1182 1273
+ 1088 1295
= 3310 3311
+ 1173 8
+ 5 1709
= 3313 3314
all 3315
spec 34 1133 1110
spec 3316 1073 3317
spec 3312 1087 3318
subst 3303 3304 1271 3309 3319
refl 3299
law 3321
subst 3302 3298 1271 3320 3322
+ 3295 1
+ 1087 1295
= 3324 3325
spec 1311 1133 1312
spec 3326 2012 3327
subst 3297 3299 1272 3323 3328
subst 3297 1272 1262 1285 3329
+ 1384 1111
+ 3295 1390
= 3332 3324
spec 1330 1073 1331
refl 3331
law 3335
subst 3333 1111 2012 3334 3336
+ 1 1390
= 3254 3338
refl 3291
law 3340
subst 3339 1390 1384 1395 3341
subst 3293 3331 3294 3337 3342
subst 3293 3294 1262 3330 3343
subst 3292 3291 1262 3344 3341
subst 1259 1262 3291 3345 1412
subst 240 1255 3291 3346 1480
mp 3258 3290 3347
mp 3250 1110 1110
intro 3349
intro 3350
mp 3253 3348 3351
intro 3352
dne 3353
mp 3249 3354 1110
mp 3131 3245 3355
+ 1788 3106
+ 1790 1788
= 3358 1
+ 1133 1173
+ 1781 3360
+ 1173 1608
+ 3362 1781
= 3363 1
+ 1194 3360
+ 1182 3365
+ 1608 1781
+ 1173 3367
= 3368 1709
= 3367 1
+ 1133 1606
+ 1182 1614
= 3372 1295
refl 3371
law 3374
subst 3373 1606 1697 1802 3375
+ 1608 1295
+ 1182 1732
= 3377 3378
v n11
* 3380 3380
+ 3381 8
+ 3381 1
+ 5 3383
= 3382 3384
all 3385
spec 34 1194 1110
spec 3386 1133 3387
spec 3379 1173 3388
subst 3370 3371 1706 3376 3389
refl 3366
law 3391
subst 3369 3365 1706 3390 3392
+ 3362 1
+ 1173 1732
= 3394 3395
spec 1770 1194 1771
spec 3396 3360 3397
subst 3364 3366 1707 3393 3398
subst 3364 1707 1699 1719 3399
+ 1781 3106
+ 3362 1788
= 3402 3394
spec 1839 1133 1840
refl 3401
law 3405
subst 3403 3106 3360 3404 3406
+ 1 1788
= 3358 3408
refl 3357
law 3410
subst 3409 1788 1781 1793 3411
subst 3359 3401 3361 3407 3412
subst 3359 3361 1699 3400 3413
subst 3359 1699 1613 1811 3414
subst 3359 1613 1598 1696 3415
= 1849 3358
= 1 1790
refl 1788
law 3419
subst 3418 1788 1596 1110 3420
subst 1851 1596 1788 3421 1857
+ 1790 1
= 3423 3358
= 1 1788
refl 3106
law 3426
subst 3425 3106 1064 1110 3427
subst 1861 1064 3106 3428 1867
subst 3424 3106 1064 3429 3411
subst 3417 1788 1596 3422 3430
subst 1602 3357 1598 3416 3431
subst 1595 1597 1598 3432 2654
subst 1593 241 198 1110 3433
mp 1576 1591 3434
mp 1573 1110 3435
intro 3436
gen 3437
mp 1550 1571 3438
intro 3439
dne 3440
mp 1097 1547 3441
intro 3442
mp 1545 1546 3443
intro 3444
mp 1538 1539 3445
intro 3446
mp 1528 1529 3447
intro 3448
mp 1516 1110 3449
intro 3450
gen 3451
mp 3226 1110 3452
intro 3453
dne 3454
mp 1503 1110 3455
intro 3456
gen 3457
mp 3229 3356 3458
intro 3459
dne 3460
mp 1171 1110 3461
intro 3462
gen 3463
mp 3203 1110 3464
intro 3465
dne 3466
mp 1158 1110 3467
intro 3468
gen 3469
mp 3206 3223 3470
intro 3471
dne 3472
mp 1109 1110 3473
intro 3474
mp 1116 3200 3475
intro 3476
dne 3477
mp 1109 1110 3478
intro 3479
= 1206 1076
imp 3481 89
all 3482
imp 3483 89
imp 3484 89
all 3485
spec 3220 117 3221
mp 1093 3487 1110
imp 1234 1093
imp 1093 1234
imp 3490 89
imp 3489 3491
+ 1225 1089
= 3493 236
imp 3494 89
all 3495
imp 3496 89
imp 3492 89
imp 3497 3498
imp 3498 3497
imp 3500 89
imp 3499 3501
+ 1603 5
= 3503 236
imp 3504 89
all 3505
imp 3506 89
= 1603 236
imp 3508 89
all 3509
imp 3510 89
imp 3511 240
imp 240 3511
imp 3513 89
imp 3512 3514
imp 3515 89
imp 3507 3516
imp 3516 3507
imp 3518 89
imp 3517 3519
imp 3520 89
spec 917 1206 1110
spec 3521 1117 3522
mp 3499 1110 1110
intro 3524
intro 3525
mp 3502 3523 3526
intro 3527
dne 3528
+ 1206 1117
= 1 3493
= 3493 1
+ 1260 2248
+ 1340 1265
= 3534 1
+ 1073 1384
+ 1087 3536
+ 1088 3295
+ 1133 3538
= 3539 1
+ 1073 1385
+ 1133 3295
+ 1088 3542
= 3543 1273
refl 3541
law 3545
subst 3544 1385 1261 1389 3546
spec 1293 1384 1300
subst 3540 3541 1262 3547 3548
+ 1133 2248
+ 1087 3550
+ 1182 1265
+ 1133 3552
= 3553 1279
= 3552 1
+ 1073 1390
+ 1088 1392
= 3557 1273
refl 3556
law 3559
subst 3558 1390 1384 1395 3560
spec 3312 1088 3318
subst 3555 3556 3536 3561 3562
refl 3551
law 3564
subst 3554 3550 3536 3563 3565
spec 1358 2248 1364
subst 3535 3551 3537 3566 3567
subst 3535 3537 1262 3549 3568
+ 1260 1117
+ 1340 1089
= 3571 1356
refl 3570
law 3573
subst 3572 1117 2248 2318 3574
+ 1 1089
= 3493 3576
refl 3530
law 3578
subst 3577 1206 1260 1404 3579
subst 3532 3570 3533 3575 3580
subst 3532 3533 1262 3569 3581
subst 3531 3530 1262 3582 3579
subst 1259 1262 3530 3583 1412
subst 240 1255 3530 3584 1480
mp 3497 3529 3585
mp 3489 1110 1110
intro 3587
intro 3588
mp 3492 3586 3589
intro 3590
dne 3591
mp 1234 3592 1110
mp 1093 3487 3593
+ 1606 1225
+ 1614 1603
= 3596 1
+ 1697 1340
+ 1702 1812
= 3599 1
+ 1133 1781
+ 1173 3601
+ 1182 3362
+ 1194 3603
= 3604 1
+ 1133 1782
+ 1194 3362
+ 1182 3607
= 3608 1295
refl 3606
law 3610
subst 3609 1782 1698 1787 3611
spec 1730 1781 1737
subst 3605 3606 1699 3612 3613
+ 1194 1340
+ 1173 3615
+ 1608 1812
+ 1194 3617
= 3618 1713
= 3617 1
+ 1133 1788
+ 1182 1790
= 3622 1295
refl 3621
law 3624
subst 3623 1788 1781 1793 3625
spec 3379 1182 3388
subst 3620 3621 3601 3626 3627
refl 3616
law 3629
subst 3619 3615 3601 3628 3630
spec 1751 1340 1757
subst 3600 3616 3602 3631 3632
subst 3600 3602 1699 3614 3633
+ 1697 1225
+ 1702 1603
= 3636 1749
= 1709 1800
spec 15 1182 1110
spec 3638 1133 3639
refl 3635
law 3641
subst 3637 1225 1340 3640 3642
+ 1 1603
= 3596 3644
refl 3595
law 3646
subst 3645 1606 1697 1802 3647
subst 3597 3635 3598 3643 3648
subst 3597 3598 1699 3634 3649
subst 3597 1699 1613 1811 3650
subst 3597 1613 1598 1696 3651
= 1849 3596
= 1 1614
refl 1606
law 3655
subst 3654 1606 1596 1110 3656
subst 1851 1596 1606 3657 1857
+ 1614 1
= 3659 3596
= 1 1603
refl 1225
law 3662
subst 3661 1225 1064 1110 3663
subst 1861 1064 1225 3664 1867
subst 3660 1225 1064 3665 3647
subst 3653 1606 1596 3658 3666
subst 1602 3595 1598 3652 3667
subst 1595 1597 1598 3668 2654
subst 1593 241 198 1110 3669
mp 1576 1591 3670
mp 1573 1110 3671
intro 3672
gen 3673
mp 1550 1571 3674
intro 3675
dne 3676
mp 1097 1547 3677
intro 3678
mp 1545 1546 3679
intro 3680
mp 1538 1539 3681
intro 3682
mp 1528 1529 3683
intro 3684
mp 1516 1110 3685
intro 3686
gen 3687
mp 3483 1110 3688
intro 3689
dne 3690
mp 1503 1110 3691
intro 3692
gen 3693
mp 3486 3594 3694
intro 3695
dne 3696
mp 1171 1110 3697
intro 3698
gen 3699
mp 3483 1110 3700
intro 3701
dne 3702
mp 1158 1110 3703
intro 3704
gen 3705
mp 3486 3488 3706
intro 3707
dne 3708
mp 1109 1110 3709
intro 3710
mp 1094 3480 3711
intro 3712
dne 3713
intro 3714
gen 3715
gen 3716
gen 3717
gen 3718
gen 3719
intro 3720
= 8 117
imp 124 3722
imp 3723 89
all 3724
imp 3725 89
spec 923 5 1110
spec 3726 1 3727
= 1117 1076
imp 3729 89
all 3730
imp 3731 89
imp 3732 89
all 3733
imp 3734 89
+ 297 863
+ 132 242
= 3736 3737
imp 3738 89
all 3739
imp 3740 89
imp 3741 89
all 3742
imp 3743 89
= 25 117
imp 120 3745
imp 3746 240
imp 3744 3747
+ 748 863
= 3749 926
imp 3750 89
all 3751
imp 3752 89
imp 3753 89
all 3754
imp 3755 89
= 133 5
imp 3757 89
= 8 132
imp 3758 3759
imp 3760 240
imp 3756 3761
all 3762
spec 937 17 1110
spec 3763 5 3764
spec 3748 1 3765
= 638 236
imp 3767 89
all 3768
imp 3769 89
imp 933 89
imp 3770 3771
= 1074 236
imp 3773 89
all 3774
imp 3775 89
= 2600 236
imp 3777 89
all 3778
imp 3779 89
+ 132 5
= 3781 236
imp 3782 89
all 3783
imp 3784 89
= 3736 865
imp 3786 89
all 3787
imp 3788 89
imp 3789 89
all 3790
imp 3791 89
imp 3792 89
imp 3785 3793
imp 3794 89
imp 3780 3795
spec 1062 17 1110
spec 3796 5 3797
mp 3776 3798 1110
mp 933 1110 1110
intro 3800
intro 3801
mp 3772 3799 3802
intro 3803
dne 3804
mp 933 3766 3805
mp 919 3806 1110
imp 1127 89
+ 132 117
= 3809 236
imp 3810 89
all 3811
imp 3812 89
imp 3744 89
imp 3813 3814
+ 297 5
= 3816 236
imp 3817 89
all 3818
imp 3819 89
= 3749 865
imp 3821 89
all 3822
imp 3823 89
imp 3824 89
all 3825
imp 3826 89
imp 3827 89
imp 3820 3828
imp 3829 89
imp 1132 3830
spec 1062 117 1110
spec 3831 17 3832
mp 1121 3833 1110
mp 3813 1110 1110
intro 3835
intro 3836
mp 3815 3834 3837
intro 3838
dne 3839
imp 3486 89
+ 1052 1066
* 241 3842
= 1089 3843
imp 3844 89
all 3845
imp 3846 89
spec 3485 5 1110
spec 3845 1 1110
= 1089 1064
* 1089 198
* 1064 198
= 3851 3852
* 1206 198
* 1600 198
= 3854 3855
= 1206 1600
imp 3856 3857
* 1225 198
= 3859 226
= 1225 5
imp 3860 3861
all 3862
spec 234 1089 1110
spec 3863 1064 3864
spec 3858 1 3865
* 1206 1
* 1600 1
= 3867 3868
* 1206 241
= 3870 1
* 1064 241
* 241 1206
= 3873 1
+ 297 132
* 3875 3875
+ 3876 1073
+ 748 297
* 3878 3878
+ 3879 1088
= 3880 1
+ 5 5
* 3882 3882
* 1414 1414
+ 3883 3884
+ 117 117
* 3886 3886
+ 3884 3887
= 3888 1
+ 1052 1880
+ 1052 3890
+ 1041 3891
+ 1041 3892
+ 1041 3893
+ 1041 3894
* 1600 241
= 1 3896
= 3896 1
* 1882 1422
* 1889 1422
= 3900 1
+ 2340 3893
spec 2344 3893 2345
* 1881 1422
+ 2347 3904
* 1888 1422
+ 2350 3906
= 3907 1
+ 2340 3904
+ 1880 3906
= 3910 2342
= 3906 1
+ 2340 3891
spec 2344 3891 2345
* 1880 1422
+ 2347 3915
* 1887 1422
+ 2350 3917
= 3918 1
+ 2340 3915
+ 1880 3917
= 3921 2342
= 3917 1
+ 1880 1880
spec 2361 1880 2367
+ 2350 2350
+ 2371 2371
= 3927 1
+ 1880 2350
+ 1887 2371
= 3930 2359
refl 3929
law 3932
subst 3931 2350 1880 2509 3933
+ 1 2371
= 3927 3935
refl 3926
law 3937
subst 3936 2350 1880 2509 3938
subst 3928 3929 3924 3934 3939
* 1887 1
+ 2498 2498
= 3941 3942
spec 2520 1052 2521
spec 3943 1422 3944
subst 3923 3926 3924 3940 3945
subst 3923 3924 3891 3925 3946
refl 3920
law 3948
subst 3922 3915 3891 3947 3949
+ 1 3917
= 3918 3951
refl 3916
law 3953
subst 3952 2347 2340 2559 3954
subst 3919 3920 3913 3950 3955
* 1888 1
+ 2548 3941
= 3957 3958
spec 2570 1880 2571
spec 3959 1422 3960
subst 3912 3916 3913 3956 3961
subst 3912 3913 3893 3914 3962
refl 3909
law 3964
subst 3911 3904 3893 3963 3965
+ 1 3906
= 3907 3967
refl 3905
law 3969
subst 3968 2347 2340 2559 3970
subst 3908 3909 3902 3966 3971
* 1889 1
+ 2548 3957
= 3973 3974
spec 2570 1881 2571
spec 3975 1422 3976
subst 3901 3905 3902 3972 3977
subst 3901 3902 3895 3903 3978
* 1882 241
* 1889 241
= 3981 3973
refl 3980
law 3983
subst 3982 241 1422 1473 3984
= 3896 2582
refl 3872
law 3987
subst 3986 1064 1882 2242 3988
subst 3898 3980 3899 3985 3989
subst 3898 3899 3895 3979 3990
subst 3897 3872 3895 3991 3988
+ 1041 2340
+ 1041 3993
+ 3994 3891
+ 1073 1887
+ 1073 3996
+ 3891 3997
= 3998 1
+ 3993 3891
+ 1041 4000
+ 3890 3997
+ 1052 4002
= 4003 1907
= 4002 1
+ 1041 3913
+ 1880 3997
+ 1052 4007
= 4008 1907
refl 4006
law 4010
subst 4009 3913 3893 3914 4011
+ 3890 1
+ 1052 2342
= 4013 4014
spec 2170 2340 2171
spec 4015 3891 4016
subst 4005 4006 3894 4012 4017
refl 4001
law 4019
subst 4004 4000 3894 4018 4020
+ 3891 1
+ 1052 4013
= 4022 4023
spec 2170 3993 2171
spec 4024 3891 4025
subst 3999 4001 3895 4021 4026
+ 3994 3884
+ 3891 3887
= 4029 4022
= 3887 1
* 17 1414
+ 4032 4032
* 117 3886
+ 4034 4034
= 4035 1
+ 1880 4032
+ 1887 4034
= 4038 2359
* 117 118
+ 1073 258
= 4040 4041
* 132 8
+ 331 333
= 4043 4044
all 4045
spec 74 17 1110
spec 4046 17 4047
spec 4042 17 4048
refl 4037
law 4050
subst 4039 4032 1880 4049 4051
+ 1 4034
= 4035 4053
refl 4033
law 4055
subst 4054 4032 1880 4049 4056
subst 4036 4037 3924 4052 4057
* 3886 1
+ 258 258
= 4059 4060
* 3781 1
+ 333 59
= 4062 4063
all 4064
spec 80 17 1110
spec 4065 17 4066
spec 4061 1414 4067
subst 4031 4033 3924 4058 4068
subst 4031 3924 3891 3925 4069
refl 4028
law 4071
subst 4030 3884 3891 4070 4072
+ 1 3887
= 3888 4074
= 3884 1
+ 2340 2340
spec 2344 2340 2345
* 5 3882
+ 4079 4079
= 4033 1
+ 2340 4079
= 4037 2342
* 17 25
+ 1052 70
= 4084 4085
* 117 8
+ 153 258
= 4087 4088
all 4089
spec 74 5 1110
spec 4090 5 4091
spec 4086 5 4092
refl 4082
law 4094
subst 4083 4079 2340 4093 4095
+ 1 4032
= 4033 4097
refl 4080
law 4099
subst 4098 4079 2340 4093 4100
subst 4081 4082 4077 4096 4101
* 1414 1
+ 70 70
= 4103 4104
* 140 1
+ 258 59
= 4106 4107
all 4108
spec 80 5 1110
spec 4109 5 4110
spec 4105 3882 4111
subst 4076 4080 4077 4102 4112
subst 4076 4077 3994 4078 4113
refl 3885
law 4115
subst 4075 3883 3994 4114 4116
subst 3889 4028 3995 4073 4117
subst 3889 3995 3895 4027 4118
subst 3889 3895 3872 3992 4119
+ 1066 1088
= 4121 3888
= 1 3878
refl 3875
law 4124
subst 4123 3875 3882 1110 4125
+ 3884 1066
= 4127 3888
= 1 132
refl 117
law 4130
subst 4129 117 1414 1110 4131
subst 4128 1414 117 4132 4116
subst 4122 3882 3875 4126 4133
subst 3881 3885 3872 4120 4134
+ 297 117
= 4136 132
imp 4137 89
= 3809 297
imp 4138 4139
= 1635 297
imp 4141 89
+ 297 1
= 4143 748
imp 4142 4144
+ 3879 1066
= 3873 4146
imp 4145 4147
+ 1181 1
= 4149 5
imp 4150 89
= 8 1181
imp 4151 4152
* 241 3230
+ 1181 5
* 4155 4155
+ 4156 1066
= 4154 4157
imp 4153 4158
all 4159
spec 1071 297 1110
spec 4160 132 4161
spec 4148 117 4162
mp 4140 4163 1110
subst 3874 3877 3872 4135 4164
= 1 3873
* 1422 1260
= 4167 1
+ 1260 1260
= 4169 1
+ 1133 1260
+ 1087 4171
= 4172 1275
spec 1387 1087 1388
refl 2258
law 4175
subst 4173 2257 1885 4174 4176
spec 1307 1265 1313
subst 4170 2258 1886 4177 4178
* 51 1260
+ 4180 4180
= 4181 1
+ 1260 4180
= 4183 1305
= 4180 1
* 51 1133
+ 2280 4186
= 4187 1
+ 1087 4186
= 4189 1275
spec 56 1087 1110
refl 2284
law 4192
subst 4190 2280 1087 4191 4193
+ 1 4186
= 4187 4195
refl 2281
law 4197
subst 4196 2278 1088 2286 4198
subst 4188 2284 1265 4194 4199
* 51 1275
+ 2280 55
= 4201 4202
spec 2211 1088 2212
spec 4203 1087 4204
subst 4185 2281 1265 4200 4205
refl 2275
law 4207
subst 4184 2271 1265 4206 4208
+ 1 4180
= 4181 4210
refl 2272
law 4212
subst 4211 2271 1265 4206 4213
subst 4182 2275 2253 4209 4214
spec 1446 1265 1453
subst 4168 2272 2253 4215 4216
subst 4168 2253 1886 4179 4217
* 1422 1206
= 4219 1444
refl 2316
law 4221
subst 4220 1089 1265 1332 4222
* 1 1206
= 3873 4224
refl 1599
law 4226
subst 4225 241 1422 1473 4227
subst 3874 2316 2250 4223 4228
subst 3874 2250 1886 4218 4229
subst 4166 1599 1886 4230 4227
* 1260 1422
= 4232 1
+ 1872 1884
spec 2104 1884 2105
* 1133 1422
+ 2387 4236
= 4237 1
+ 1884 4236
= 4239 2102
= 4236 1
* 1133 51
+ 4242 4242
= 4243 1
+ 1133 4242
= 4245 1279
spec 53 1087 1110
refl 2400
law 4248
subst 4246 2396 1087 4247 4249
+ 1 4242
= 4243 4251
refl 2397
law 4253
subst 4252 2396 1087 4247 4254
subst 4244 2400 1884 4250 4255
* 1133 358
+ 4242 2418
= 4257 4258
* 1182 8
* 1182 5
* 1182 1
+ 4261 4262
= 4260 4263
all 4264
spec 74 1087 1110
spec 4265 51 4266
spec 4259 51 4267
subst 4241 2397 1884 4256 4268
refl 2391
law 4270
subst 4240 2387 1884 4269 4271
+ 1 4236
= 4237 4273
refl 2388
law 4275
subst 4274 2385 1872 2425 4276
subst 4238 2391 4234 4272 4277
* 1260 1
+ 2413 2418
= 4279 4280
* 1308 1
+ 2418 59
= 4282 4283
all 4284
spec 80 1088 1110
spec 4285 1087 4286
spec 4281 1422 4287
subst 4233 2388 4234 4278 4288
subst 4233 4234 1886 4235 4289
* 1265 241
* 1260 241
= 4292 4279
refl 4291
law 4294
subst 4293 241 1422 1473 4295
= 3870 2582
* 1089 241
refl 4298
law 4299
subst 4297 1089 1265 1332 4300
subst 3871 4291 2372 4296 4301
subst 3871 2372 1886 4290 4302
subst 3871 1886 1599 4231 4303
subst 3871 1599 3872 4165 4304
subst 3869 241 198 1110 4305
mp 3853 3866 4306
mp 3850 1110 4307
intro 4308
gen 4309
mp 1550 1571 4310
intro 4311
dne 4312
mp 3729 3849 4313
intro 4314
mp 3847 3848 4315
intro 4316
mp 3841 1110 4317
intro 4318
gen 4319
mp 3812 3840 4320
intro 4321
dne 4322
mp 3808 1110 4323
intro 4324
gen 4325
mp 239 3807 4326
intro 4327
dne 4328
mp 3735 1110 4329
intro 4330
gen 4331
mp 921 3728 4332
intro 4333
dne 4334
intro 4335
gen 4336
gen 4337
mp 1086 3721 4338
intro 4339
+ 1066 1052
* 241 4341
* 42 42
+ 4343 1041
= 4342 4344
= 1 18
mp 111 1110 1110
refl 8
law 4348
subst 4346 8 17 4347 4349
refl 17
law 4351
subst 408 17 8 4350 4352
+ 1065 1052
* 241 4354
= 4355 1
+ 64 3994
+ 64 4357
+ 64 4358
+ 64 4359
+ 1066 4360
+ 1066 4361
+ 8 5
* 4363 4363
+ 4364 1066
+ 18 17
* 4366 4366
+ 4367 1041
= 1 4368
= 4368 1
+ 4361 1066
* 5 17
+ 4372 3891
+ 4372 4373
+ 4372 4374
+ 4372 4375
+ 1041 4376
+ 4377 1041
= 4378 1
+ 4360 1066
+ 1066 4380
+ 4376 1041
+ 1041 4382
+ 1041 1
= 4383 4384
= 4382 1
+ 1066 4359
+ 64 4387
+ 4372 4384
+ 4372 1
+ 1041 4390
= 4389 4391
+ 955 8
+ 955 1
+ 5 4394
= 4393 4395
all 4396
spec 34 64 1110
spec 4397 1066 4398
spec 4392 4359 4399
+ 4359 1066
+ 64 4401
+ 4375 1041
+ 4372 4403
= 4404 4390
= 4403 1
+ 1066 4358
+ 64 4407
spec 4392 4358 4399
+ 4358 1066
+ 64 4410
+ 4374 1041
+ 4372 4412
= 4413 4390
= 4412 1
+ 1066 4357
+ 64 4416
spec 4392 4357 4399
+ 4357 1066
+ 64 4419
+ 4373 1041
+ 4372 4421
= 4422 4390
= 4421 1
+ 1066 3994
+ 64 4425
spec 4392 3994 4399
+ 3994 1066
+ 64 4428
+ 3891 1041
+ 4372 4430
= 4431 4390
= 4430 1
+ 1066 3993
+ 1041 4434
+ 1052 4384
+ 1041 1907
= 4436 4437
+ 5 1920
= 2168 4439
all 4440
spec 34 1041 1110
spec 4441 1066 4442
spec 4438 3993 4443
+ 3993 1066
+ 1041 4445
+ 3890 1041
+ 1052 4447
= 4448 1907
= 4447 1
+ 1066 2340
+ 1041 4451
spec 4438 2340 4443
+ 2340 1066
+ 1041 4454
+ 1880 1041
+ 1052 4456
= 4457 1907
= 4456 1
+ 1066 1041
+ 1041 4460
spec 4438 1041 4443
+ 1041 1075
+ 1052 1053
= 4464 1907
= 1907 2622
spec 15 1041 1110
spec 4466 1066 4467
refl 4463
law 4469
subst 4465 1075 4460 4468 4470
spec 2344 1066 2345
subst 4459 4463 4461 4471 4472
subst 4459 4461 4451 4462 4473
refl 4455
law 4475
subst 4458 4454 4451 4474 4476
spec 4015 1066 4016
subst 4450 4455 4452 4477 4478
subst 4450 4452 4434 4453 4479
refl 4446
law 4481
subst 4449 4445 4434 4480 4482
spec 4024 1066 4025
subst 4433 4446 4435 4483 4484
subst 4433 4435 4425 4444 4485
refl 4429
law 4487
subst 4432 4428 4425 4486 4488
+ 4373 1
+ 4372 4022
= 4490 4491
+ 955 5
+ 4493 1
= 4494 4393
all 4495
spec 23 64 1110
spec 4496 3994 4497
spec 4492 1066 4498
subst 4424 4429 4426 4489 4499
subst 4424 4426 4416 4427 4500
refl 4420
law 4502
subst 4423 4419 4416 4501 4503
+ 4374 1
+ 4372 4490
= 4505 4506
spec 4496 4357 4497
spec 4507 1066 4508
subst 4415 4420 4417 4504 4509
subst 4415 4417 4407 4418 4510
refl 4411
law 4512
subst 4414 4410 4407 4511 4513
+ 4375 1
+ 4372 4505
= 4515 4516
spec 4496 4358 4497
spec 4517 1066 4518
subst 4406 4411 4408 4514 4519
subst 4406 4408 4387 4409 4520
refl 4402
law 4522
subst 4405 4401 4387 4521 4523
+ 4376 1
+ 4372 4515
= 4525 4526
spec 4496 4359 4497
spec 4527 1066 4528
subst 4386 4402 4388 4524 4529
subst 4386 4388 4361 4400 4530
refl 4381
law 4532
subst 4385 4380 4361 4531 4533
+ 4377 1
+ 1041 4525
= 4535 4536
+ 1052 5
+ 4538 1
+ 1052 8
= 4539 4540
all 4541
spec 23 1066 1110
spec 4542 4360 4543
spec 4537 1066 4544
subst 4379 4381 4362 4534 4545
+ 1 1041
= 4368 4547
= 4367 1
+ 1 3882
* 4550 4550
+ 5 1414
* 4552 4552
= 4553 1
+ 64 64
+ 1066 4555
+ 4556 4358
+ 4372 4372
+ 1041 4558
+ 4559 4374
= 4560 1
+ 4555 4358
+ 1066 4562
+ 4558 4374
+ 1041 4564
= 4565 4384
+ 4558 1
+ 4372 4390
= 4567 4568
spec 4496 64 4497
spec 4569 4358 4570
refl 4563
law 4572
subst 4566 4562 4360 4571 4573
+ 4559 1
+ 1041 4567
= 4575 4576
spec 4542 4555 4543
spec 4577 4358 4578
subst 4561 4563 4361 4574 4579
* 1 4550
* 3882 4550
+ 4581 4582
* 5 4552
* 1414 4552
+ 4584 4585
= 4586 1
+ 4556 4582
+ 4559 4585
= 4589 4575
= 4585 1
+ 64 2340
+ 4592 4592
+ 4372 1880
+ 4594 4594
= 4595 1
+ 2340 4592
+ 64 4597
+ 1880 4594
+ 4372 4599
= 4600 4390
= 4599 1
+ 64 3993
+ 1041 4603
+ 1052 4390
+ 4372 1907
= 4605 4606
spec 4441 64 4442
spec 4607 3993 4608
+ 1041 4592
+ 1041 4610
+ 1052 4594
+ 1052 4612
= 4613 1907
spec 4607 2340 4608
refl 4611
law 4616
subst 4614 4610 4603 4615 4617
spec 2344 4592 2345
subst 4602 4611 4604 4618 4619
subst 4602 4604 4357 4609 4620
refl 4598
law 4622
subst 4601 4597 4357 4621 4623
+ 4594 1
+ 4372 2342
= 4625 4626
spec 4496 2340 4497
spec 4627 4592 4628
subst 4596 4598 4358 4624 4629
* 5 4550
+ 4631 4631
* 17 4552
+ 4633 4633
= 4634 1
+ 4592 4631
+ 4594 4633
= 4637 4625
= 4633 1
+ 59 4079
+ 69 4032
= 4641 1
+ 64 4079
+ 4372 4032
= 4644 4390
refl 4643
law 4646
subst 4645 4079 2340 4093 4647
= 4641 4097
* 1 17
= 70 4650
spec 66 5 1110
spec 4651 1 4652
refl 4640
law 4654
subst 4649 59 64 4653 4655
subst 4642 4643 4592 4648 4656
spec 4090 1 4091
spec 72 3882 4658
subst 4639 4640 4592 4657 4659
refl 4636
law 4661
subst 4638 4631 4592 4660 4662
+ 1 4633
= 4634 4664
refl 4632
law 4666
subst 4665 4631 4592 4660 4667
subst 4635 4636 4593 4663 4668
spec 4105 4550 4111
subst 4591 4632 4593 4669 4670
subst 4591 4593 4358 4630 4671
refl 4588
law 4673
subst 4590 4582 4358 4672 4674
+ 1 4585
= 4586 4676
= 4584 1
* 1 3882
+ 1066 4679
* 5 1414
+ 1041 4681
= 4682 4384
* 5 25
+ 4372 59
= 4684 4685
spec 74 1 1110
spec 73 5 4687
spec 4686 5 4688
refl 4680
law 4690
subst 4683 4679 4555 4689 4691
* 5 8
+ 1041 59
= 4693 4694
spec 73 1 4687
spec 4695 3882 4696
subst 4678 4680 4556 4692 4697
refl 4583
law 4699
subst 4677 4581 4556 4698 4700
subst 4587 4588 4557 4675 4701
* 4552 1
+ 59 4103
= 4703 4704
spec 80 1 1110
spec 79 3882 4706
spec 4705 4550 4707
subst 4554 4583 4557 4702 4708
subst 4554 4557 4361 4580 4709
* 4550 4363
* 4552 4366
= 4712 4703
= 4366 1
+ 13 5
+ 5 17
+ 4716 1
= 4717 31
spec 23 1 1110
spec 22 5 4719
spec 4718 5 4720
= 4366 42
= 25 42
spec 15 5 1110
spec 4723 1 4724
refl 4363
law 4726
subst 4722 8 13 4725 4727
subst 4714 4715 4550 4721 4728
refl 4711
law 4730
subst 4713 4363 4550 4729 4731
* 1 4366
= 4367 4733
refl 4364
law 4735
subst 4734 4363 4550 4729 4736
subst 4549 4711 4551 4732 4737
subst 4549 4551 4361 4710 4738
refl 4365
law 4740
subst 4548 4364 4361 4739 4741
subst 4370 4371 4362 4546 4742
subst 4369 4365 4362 4743 4741
+ 64 4592
+ 1066 4745
* 1422 4746
+ 4372 4594
+ 1041 4748
* 1422 4749
= 4750 1
+ 4746 4746
+ 4749 4749
= 4753 1
+ 4745 4746
+ 1066 4755
+ 4748 4749
+ 1041 4757
= 4758 4384
= 4757 1
+ 4592 4746
+ 64 4761
+ 4594 4749
+ 4372 4763
= 4764 4390
= 4763 1
+ 2340 4746
+ 64 4767
+ 1880 4749
+ 4372 4769
= 4770 4390
= 4769 1
+ 64 4603
+ 1066 4773
+ 1041 4774
+ 4372 3890
+ 4372 4776
+ 1041 4777
+ 1052 4778
= 4779 1
+ 1041 4773
+ 1066 4781
+ 1052 4777
+ 1041 4783
= 4784 4384
= 4783 1
+ 64 4604
+ 1052 4776
+ 4372 4788
= 4789 4390
refl 4787
law 4791
subst 4790 4604 4357 4609 4792
spec 4607 4603 4608
subst 4786 4787 4358 4793 4794
refl 4782
law 4796
subst 4785 4781 4358 4795 4797
spec 4438 4773 4443
subst 4780 4782 4407 4798 4799
+ 1041 4746
+ 1041 4801
+ 1052 4749
+ 1052 4803
= 4804 1907
= 4803 1
+ 1041 4745
+ 1066 4807
+ 1052 4748
+ 1041 4809
= 4810 4384
= 4809 1
+ 64 4610
+ 4372 4612
= 4814 4390
refl 4813
law 4816
subst 4815 4610 4603 4615 4817
spec 4607 4592 4608
subst 4812 4813 4773 4818 4819
refl 4808
law 4821
subst 4811 4807 4773 4820 4822
spec 4438 4745 4443
subst 4806 4808 4774 4823 4824
refl 4802
law 4826
subst 4805 4801 4774 4825 4827
spec 2344 4746 2345
subst 4772 4802 4775 4828 4829
subst 4772 4775 4407 4800 4830
refl 4768
law 4832
subst 4771 4767 4407 4831 4833
spec 4627 4746 4628
subst 4766 4768 4408 4834 4835
subst 4766 4408 4387 4409 4836
refl 4762
law 4838
subst 4765 4761 4387 4837 4839
+ 4748 1
+ 4372 4625
= 4841 4842
spec 4496 4592 4497
spec 4843 4746 4844
subst 4760 4762 4388 4840 4845
subst 4760 4388 4361 4400 4846
refl 4756
law 4848
subst 4759 4755 4361 4847 4849
+ 4749 1
+ 1041 4841
= 4851 4852
spec 4542 4745 4543
spec 4853 4746 4854
subst 4754 4756 4362 4850 4855
* 51 4746
+ 4857 4857
* 51 4749
+ 4859 4859
= 4860 1
+ 4746 4857
+ 4749 4859
= 4863 4851
= 4859 1
* 51 1066
* 51 4745
+ 4866 4867
* 51 4748
+ 2184 4869
= 4870 1
+ 1066 4867
+ 1041 4869
= 4873 4384
= 4869 1
* 51 64
* 51 4592
+ 4876 4877
* 51 4372
* 51 4594
+ 4879 4880
= 4881 1
+ 64 4877
+ 4372 4880
= 4884 4390
= 4880 1
* 51 2340
+ 4876 4887
* 51 1880
+ 4879 4889
= 4890 1
+ 64 4887
+ 4372 4889
= 4893 4390
= 4889 1
+ 2184 2184
+ 2185 2185
= 4897 1
+ 1041 2184
+ 1052 2185
= 4900 1907
refl 4899
law 4902
subst 4901 2184 1041 2199 4903
+ 1 2185
= 4897 4905
refl 4896
law 4907
subst 4906 2184 1041 2199 4908
subst 4898 4899 2340 4904 4909
spec 2206 1041 2213
subst 4895 4896 2340 4910 4911
refl 4892
law 4913
subst 4894 4887 2340 4912 4914
+ 1 4889
= 4890 4916
spec 56 64 1110
refl 4888
law 4919
subst 4917 4876 64 4918 4920
subst 4891 4892 4592 4915 4921
* 51 4390
+ 4879 55
= 4923 4924
spec 2211 64 2212
spec 4925 2340 4926
subst 4886 4888 4592 4922 4927
refl 4883
law 4929
subst 4885 4877 4592 4928 4930
+ 1 4880
= 4881 4932
refl 4878
law 4934
subst 4933 4876 64 4918 4935
subst 4882 4883 4745 4931 4936
spec 4925 4592 4926
subst 4875 4878 4745 4937 4938
refl 4872
law 4940
subst 4874 4867 4745 4939 4941
+ 1 4869
= 4870 4943
spec 56 1066 1110
refl 4868
law 4946
subst 4944 4866 1066 4945 4947
subst 4871 4872 4746 4942 4948
* 51 4384
+ 2184 55
= 4950 4951
spec 2211 1066 2212
spec 4952 4745 4953
subst 4865 4868 4746 4949 4954
refl 4862
law 4956
subst 4864 4857 4746 4955 4957
+ 1 4859
= 4860 4959
refl 4858
law 4961
subst 4960 4857 4746 4955 4962
subst 4861 4862 4752 4958 4963
spec 1446 4746 1453
subst 4751 4858 4752 4964 4965
subst 4751 4752 4362 4856 4966
* 8 8
+ 4968 1041
* 1422 4969
* 1422 4354
= 4971 1444
= 4354 1
+ 64 1041
+ 64 4974
+ 1066 4975
+ 4976 1041
+ 4372 1052
+ 4372 4978
+ 1041 4979
+ 4980 1052
= 4981 1
+ 4975 1041
+ 1066 4983
+ 4979 1052
+ 1041 4985
= 4986 4384
= 4985 1
+ 4974 1041
+ 64 4989
+ 4978 1052
+ 4372 4991
= 4992 4390
+ 4978 1
= 4994 4606
spec 4496 1041 4497
spec 4995 1041 4996
refl 4990
law 4998
subst 4993 4989 4592 4997 4999
+ 4979 1
+ 4372 4994
= 5001 5002
spec 4496 4974 4497
spec 5003 1041 5004
subst 4988 4990 4745 5000 5005
refl 4984
law 5007
subst 4987 4983 4745 5006 5008
+ 4980 1
+ 1041 5001
= 5010 5011
spec 4542 4975 4543
spec 5012 1041 5013
subst 4982 4984 4746 5009 5014
= 4354 2622
= 1065 1
* 13 13
* 4716 4716
= 5019 1
+ 1066 64
+ 5021 4974
+ 1041 4372
+ 5023 1
= 5024 4391
spec 4542 64 4543
spec 5025 4974 5026
* 1 13
* 5 13
+ 5028 5029
* 5 4716
* 17 4716
+ 5031 5032
= 5033 1
+ 5021 5029
+ 5023 5032
= 5036 5024
= 5032 1
+ 59 1041
+ 69 1052
= 5040 2622
refl 5039
law 5042
subst 5041 59 64 4653 5043
spec 72 5 4658
subst 5038 5039 4974 5044 5045
refl 5035
law 5047
subst 5037 5029 4974 5046 5048
+ 1 5032
= 5033 5050
spec 4695 5 4696
refl 5030
law 5053
subst 5051 5028 5021 5052 5054
subst 5034 5035 5022 5049 5055
* 4716 1
+ 59 70
= 5057 5058
spec 79 5 4706
spec 5059 13 5060
subst 5020 5030 5022 5056 5061
subst 5020 5022 4976 5027 5062
* 13 8
* 4716 18
= 5065 5057
refl 5064
law 5067
subst 5066 8 13 4725 5068
* 1 18
= 1065 5070
refl 4968
law 5072
subst 5071 8 13 4725 5073
subst 5017 5064 5018 5069 5074
subst 5017 5018 4976 5063 5075
refl 4969
law 5077
subst 5016 4968 4976 5076 5078
subst 4973 4977 4746 5015 5079
refl 4970
law 5081
subst 4972 4969 4746 5080 5082
* 1 4354
= 4355 5084
* 241 4969
refl 5086
law 5087
subst 5085 241 1422 1473 5088
subst 4356 4970 4747 5083 5089
subst 4356 4747 4362 4967 5090
subst 4356 4362 4365 4744 5091
subst 4345 8 17 4353 5092
mp 1068 1110 5093
intro 5094
+ 1073 1066
* 241 5096
* 118 118
+ 5098 1041
= 5097 5099
= 1 140
refl 25
law 5102
subst 5101 25 5 1110 5103
refl 5
law 5105
subst 432 5 25 5104 5106
* 140 140
+ 1073 5108
* 241 5109
= 5110 1
+ 4650 3891
+ 4650 5112
+ 4650 5113
+ 4650 5114
+ 1066 5115
+ 1066 5116
+ 17 25
* 5118 5118
+ 5119 1066
+ 117 140
* 5121 5121
+ 5122 1041
= 1 5123
= 5123 1
+ 5116 1066
* 5 117
+ 5127 3997
+ 5127 5128
+ 5127 5129
+ 5127 5130
+ 1041 5131
+ 5132 1041
= 5133 1
+ 5115 1066
+ 1066 5135
+ 5131 1041
+ 1041 5137
= 5138 4384
= 5137 1
+ 1066 5114
+ 4650 5141
+ 5127 4384
+ 5127 1
+ 1041 5144
= 5143 5145
+ 953 8
+ 953 1
+ 5 5148
= 5147 5149
all 5150
spec 34 4650 1110
spec 5151 1066 5152
spec 5146 5114 5153
+ 5114 1066
+ 4650 5155
+ 5130 1041
+ 5127 5157
= 5158 5144
= 5157 1
+ 1066 5113
+ 4650 5161
spec 5146 5113 5153
+ 5113 1066
+ 4650 5164
+ 5129 1041
+ 5127 5166
= 5167 5144
= 5166 1
+ 1066 5112
+ 4650 5170
spec 5146 5112 5153
+ 5112 1066
+ 4650 5173
+ 5128 1041
+ 5127 5175
= 5176 5144
= 5175 1
+ 1066 3891
+ 4650 5179
spec 5146 3891 5153
+ 3891 1066
+ 4650 5182
+ 3997 1041
+ 5127 5184
= 5185 5144
= 5184 1
+ 1066 3890
+ 1052 5188
+ 1073 4384
+ 1041 1920
= 5190 5191
spec 2157 1066 2158
spec 5192 3890 5193
+ 3890 1066
+ 1052 5195
+ 3996 1041
+ 1073 5197
= 5198 1920
= 5197 1
+ 1066 1880
+ 1052 5201
spec 5192 1880 5193
+ 1880 1066
+ 1052 5204
+ 1887 1041
+ 1073 5206
= 5207 1920
= 5206 1
+ 1052 4341
spec 5192 1052 5193
+ 1052 3842
+ 1073 1041
+ 1073 5213
= 5214 1920
spec 2232 1066 2233
refl 5212
law 5217
subst 5215 3842 4341 5216 5218
spec 2361 1066 2367
subst 5209 5212 5210 5219 5220
subst 5209 5210 5201 5211 5221
refl 5205
law 5223
subst 5208 5204 5201 5222 5224
+ 3996 1
+ 1073 2359
= 5226 5227
spec 2365 1880 2366
spec 5228 1066 5229
subst 5200 5205 5202 5225 5230
subst 5200 5202 5188 5203 5231
refl 5196
law 5233
subst 5199 5195 5188 5232 5234
+ 3997 1
+ 1073 5226
= 5236 5237
spec 2365 3890 2366
spec 5238 1066 5239
subst 5187 5196 5189 5235 5240
subst 5187 5189 5179 5194 5241
refl 5183
law 5243
subst 5186 5182 5179 5242 5244
+ 5128 1
+ 5127 5236
= 5246 5247
+ 953 5
+ 5249 1
= 5250 5147
all 5251
spec 23 4650 1110
spec 5252 3891 5253
spec 5248 1066 5254
subst 5178 5183 5180 5245 5255
subst 5178 5180 5170 5181 5256
refl 5174
law 5258
subst 5177 5173 5170 5257 5259
+ 5129 1
+ 5127 5246
= 5261 5262
spec 5252 5112 5253
spec 5263 1066 5264
subst 5169 5174 5171 5260 5265
subst 5169 5171 5161 5172 5266
refl 5165
law 5268
subst 5168 5164 5161 5267 5269
+ 5130 1
+ 5127 5261
= 5271 5272
spec 5252 5113 5253
spec 5273 1066 5274
subst 5160 5165 5162 5270 5275
subst 5160 5162 5141 5163 5276
refl 5156
law 5278
subst 5159 5155 5141 5277 5279
+ 5131 1
+ 5127 5271
= 5281 5282
spec 5252 5114 5253
spec 5283 1066 5284
subst 5140 5156 5142 5280 5285
subst 5140 5142 5116 5154 5286
refl 5136
law 5288
subst 5139 5135 5116 5287 5289
+ 5132 1
+ 1041 5281
= 5291 5292
spec 4542 5115 4543
spec 5293 1066 5294
subst 5134 5136 5117 5290 5295
= 5123 4547
= 5122 1
+ 1 1414
* 5299 5299
+ 5 3886
* 5301 5301
= 5302 1
+ 4650 4650
+ 1066 5304
+ 5305 5113
+ 5127 5127
+ 1041 5307
+ 5308 5129
= 5309 1
+ 5304 5113
+ 1066 5311
+ 5307 5129
+ 1041 5313
= 5314 4384
+ 5307 1
+ 5127 5144
= 5316 5317
spec 5252 4650 5253
spec 5318 5113 5319
refl 5312
law 5321
subst 5315 5311 5115 5320 5322
+ 5308 1
+ 1041 5316
= 5324 5325
spec 4542 5304 4543
spec 5326 5113 5327
subst 5310 5312 5116 5323 5328
* 1 5299
* 1414 5299
+ 5330 5331
* 5 5301
* 3886 5301
+ 5333 5334
= 5335 1
+ 5305 5331
+ 5308 5334
= 5338 5324
= 5334 1
+ 4650 1880
+ 5341 5341
+ 5127 1887
+ 5343 5343
= 5344 1
+ 1880 5341
+ 4650 5346
+ 1887 5343
+ 5127 5348
= 5349 5144
= 5348 1
+ 4650 3890
+ 1052 5352
+ 1073 5144
+ 5127 1920
= 5354 5355
spec 2157 4650 2158
spec 5356 3890 5357
+ 1052 5341
+ 1052 5359
+ 1073 5343
+ 1073 5361
= 5362 1920
spec 5356 1880 5357
refl 5360
law 5365
subst 5363 5359 5352 5364 5366
spec 2361 5341 2367
subst 5351 5360 5353 5367 5368
subst 5351 5353 5112 5358 5369
refl 5347
law 5371
subst 5350 5346 5112 5370 5372
+ 5343 1
+ 5127 2359
= 5374 5375
spec 5252 1880 5253
spec 5376 5341 5377
subst 5345 5347 5113 5373 5378
* 17 5299
+ 5380 5380
* 117 5301
+ 5382 5382
= 5383 1
+ 5341 5380
+ 5343 5382
= 5386 5374
= 5382 1
+ 70 4032
+ 153 4034
= 5390 1
+ 4650 4032
+ 5127 4034
= 5393 5144
refl 5392
law 5395
subst 5394 4032 1880 4049 5396
= 5390 4053
= 258 1456
spec 66 17 1110
spec 5399 1 5400
refl 5389
law 5402
subst 5398 70 4650 5401 5403
subst 5391 5392 5341 5397 5404
spec 4046 1 4047
spec 4089 1414 5406
subst 5388 5389 5341 5405 5407
refl 5385
law 5409
subst 5387 5380 5341 5408 5410
+ 1 5382
= 5383 5412
refl 5381
law 5414
subst 5413 5380 5341 5408 5415
subst 5384 5385 5342 5411 5416
spec 4061 5299 4067
subst 5340 5381 5342 5417 5418
subst 5340 5342 5113 5379 5419
refl 5337
law 5421
subst 5339 5331 5113 5420 5422
+ 1 5334
= 5335 5424
= 5333 1
* 1 1414
+ 1066 5427
* 5 3886
+ 1041 5429
= 5430 4384
* 5 118
+ 5127 59
= 5432 5433
spec 73 17 4687
spec 5434 17 5435
refl 5428
law 5437
subst 5431 5427 5304 5436 5438
spec 4695 1414 4696
subst 5426 5428 5305 5439 5440
refl 5332
law 5442
subst 5425 5330 5305 5441 5443
subst 5336 5337 5306 5423 5444
* 5301 1
+ 59 4059
= 5446 5447
spec 79 1414 4706
spec 5448 5299 5449
subst 5303 5332 5306 5445 5450
subst 5303 5306 5116 5329 5451
* 5299 5118
* 5301 5121
= 5454 5446
= 5121 1
+ 17 42
+ 117 8
+ 5 118
= 5458 5459
+ 132 8
+ 5 133
= 5461 5462
all 5463
spec 34 17 1110
spec 5464 1 5465
spec 5460 17 5466
= 5121 118
+ 1 117
= 118 5469
spec 15 17 1110
spec 5470 1 5471
refl 5118
law 5473
subst 5468 25 42 5472 5474
subst 5456 5457 5299 5467 5475
refl 5453
law 5477
subst 5455 5118 5299 5476 5478
* 1 5121
= 5122 5480
refl 5119
law 5482
subst 5481 5118 5299 5476 5483
subst 5298 5453 5300 5479 5484
subst 5298 5300 5116 5452 5485
refl 5120
law 5487
subst 5297 5119 5116 5486 5488
subst 5125 5126 5117 5296 5489
subst 5124 5120 5117 5490 5488
+ 4650 5341
+ 1066 5492
* 1422 5493
+ 5127 5343
+ 1041 5495
* 1422 5496
= 5497 1
+ 5493 5493
+ 5496 5496
= 5500 1
+ 5492 5493
+ 1066 5502
+ 5495 5496
+ 1041 5504
= 5505 4384
= 5504 1
+ 5341 5493
+ 4650 5508
+ 5343 5496
+ 5127 5510
= 5511 5144
= 5510 1
+ 1880 5493
+ 4650 5514
+ 1887 5496
+ 5127 5516
= 5517 5144
= 5516 1
+ 4650 5352
+ 1066 5520
+ 1052 5521
+ 5127 3996
+ 5127 5523
+ 1041 5524
+ 1073 5525
= 5526 1
+ 1052 5520
+ 1066 5528
+ 1073 5524
+ 1041 5530
= 5531 4384
= 5530 1
+ 4650 5353
+ 1073 5523
+ 5127 5535
= 5536 5144
refl 5534
law 5538
subst 5537 5353 5112 5358 5539
spec 5356 5352 5357
subst 5533 5534 5113 5540 5541
refl 5529
law 5543
subst 5532 5528 5113 5542 5544
spec 5192 5520 5193
subst 5527 5529 5161 5545 5546
+ 1052 5493
+ 1052 5548
+ 1073 5496
+ 1073 5550
= 5551 1920
= 5550 1
+ 1052 5492
+ 1066 5554
+ 1073 5495
+ 1041 5556
= 5557 4384
= 5556 1
+ 4650 5359
+ 5127 5361
= 5561 5144
refl 5560
law 5563
subst 5562 5359 5352 5364 5564
spec 5356 5341 5357
subst 5559 5560 5520 5565 5566
refl 5555
law 5568
subst 5558 5554 5520 5567 5569
spec 5192 5492 5193
subst 5553 5555 5521 5570 5571
refl 5549
law 5573
subst 5552 5548 5521 5572 5574
spec 2361 5493 2367
subst 5519 5549 5522 5575 5576
subst 5519 5522 5161 5547 5577
refl 5515
law 5579
subst 5518 5514 5161 5578 5580
spec 5376 5493 5377
subst 5513 5515 5162 5581 5582
subst 5513 5162 5141 5163 5583
refl 5509
law 5585
subst 5512 5508 5141 5584 5586
+ 5495 1
+ 5127 5374
= 5588 5589
spec 5252 5341 5253
spec 5590 5493 5591
subst 5507 5509 5142 5587 5592
subst 5507 5142 5116 5154 5593
refl 5503
law 5595
subst 5506 5502 5116 5594 5596
+ 5496 1
+ 1041 5588
= 5598 5599
spec 4542 5492 4543
spec 5600 5493 5601
subst 5501 5503 5117 5597 5602
* 51 5493
+ 5604 5604
* 51 5496
+ 5606 5606
= 5607 1
+ 5493 5604
+ 5496 5606
= 5610 5598
= 5606 1
* 51 5492
+ 4866 5613
* 51 5495
+ 2184 5615
= 5616 1
+ 1066 5613
+ 1041 5615
= 5619 4384
= 5615 1
* 51 4650
* 51 5341
+ 5622 5623
* 51 5127
* 51 5343
+ 5625 5626
= 5627 1
+ 4650 5623
+ 5127 5626
= 5630 5144
= 5626 1
+ 5622 4889
* 51 1887
+ 5625 5634
= 5635 1
+ 4650 4889
+ 5127 5634
= 5638 5144
= 5634 1
+ 2187 2187
= 5641 1
+ 1073 2187
= 5643 1920
refl 4900
law 5645
subst 5644 2185 1052 2193 5646
= 5641 2197
refl 4897
law 5649
subst 5648 2185 1052 2193 5650
subst 5642 4900 1880 5647 5651
* 51 1920
+ 2187 55
= 5653 5654
spec 2211 1052 2212
spec 5655 1052 5656
subst 5640 4897 1880 5652 5657
refl 5637
law 5659
subst 5639 4889 1880 5658 5660
+ 1 5634
= 5635 5662
spec 56 4650 1110
refl 5633
law 5665
subst 5663 5622 4650 5664 5666
subst 5636 5637 5341 5661 5667
* 51 5144
+ 5625 55
= 5669 5670
spec 2211 4650 2212
spec 5671 1880 5672
subst 5632 5633 5341 5668 5673
refl 5629
law 5675
subst 5631 5623 5341 5674 5676
+ 1 5626
= 5627 5678
refl 5624
law 5680
subst 5679 5622 4650 5664 5681
subst 5628 5629 5492 5677 5682
spec 5671 5341 5672
subst 5621 5624 5492 5683 5684
refl 5618
law 5686
subst 5620 5613 5492 5685 5687
+ 1 5615
= 5616 5689
refl 5614
law 5691
subst 5690 4866 1066 4945 5692
subst 5617 5618 5493 5688 5693
spec 4952 5492 4953
subst 5612 5614 5493 5694 5695
refl 5609
law 5697
subst 5611 5604 5493 5696 5698
+ 1 5606
= 5607 5700
refl 5605
law 5702
subst 5701 5604 5493 5696 5703
subst 5608 5609 5499 5699 5704
spec 1446 5493 1453
subst 5498 5605 5499 5705 5706
subst 5498 5499 5117 5603 5707
* 25 25
+ 1052 5709
* 1422 5710
* 1422 5109
= 5712 1444
= 5109 1
+ 4650 1052
+ 4650 5715
+ 1066 5716
+ 1052 5717
+ 5127 1073
+ 5127 5719
+ 1041 5720
+ 1073 5721
= 5722 1
+ 1052 5716
+ 1066 5724
+ 1073 5720
+ 1041 5726
= 5727 4384
= 5726 1
+ 1052 5715
+ 4650 5730
+ 1073 5719
+ 5127 5732
= 5733 5144
spec 5356 1052 5357
refl 5731
law 5736
subst 5734 5730 5341 5735 5737
spec 5356 5715 5357
subst 5729 5731 5492 5738 5739
refl 5725
law 5741
subst 5728 5724 5492 5740 5742
spec 5192 5716 5193
subst 5723 5725 5493 5743 5744
= 5109 1920
= 5108 1
* 665 665
= 5748 1
+ 1066 4650
+ 5750 5715
+ 1041 5127
+ 5752 1
= 5753 5145
spec 4542 4650 4543
spec 5754 5715 5755
* 1 42
* 17 42
+ 5757 5758
* 5 665
* 117 665
+ 5760 5761
= 5762 1
+ 5750 5758
+ 5752 5761
= 5765 5753
= 5761 1
+ 70 1052
+ 153 1073
= 5769 2231
refl 5768
law 5771
subst 5770 70 4650 5401 5772
spec 4089 17 5406
subst 5767 5768 5715 5773 5774
refl 5764
law 5776
subst 5766 5758 5715 5775 5777
+ 1 5761
= 5762 5779
spec 4695 17 4696
refl 5759
law 5782
subst 5780 5757 5750 5781 5783
subst 5763 5764 5751 5778 5784
* 665 1
+ 59 258
= 5786 5787
spec 79 17 4706
spec 5788 42 5789
subst 5749 5759 5751 5785 5790
subst 5749 5751 5717 5756 5791
* 42 25
* 665 140
= 5794 5786
refl 5793
law 5796
subst 5795 25 42 5472 5797
* 1 140
= 5108 5799
refl 5709
law 5801
subst 5800 25 42 5472 5802
subst 5747 5793 4343 5798 5803
subst 5747 4343 5717 5792 5804
refl 5710
law 5806
subst 5746 5709 5717 5805 5807
subst 5714 5718 5493 5745 5808
refl 5711
law 5810
subst 5713 5710 5493 5809 5811
* 1 5109
= 5110 5813
* 241 5710
refl 5815
law 5816
subst 5814 241 1422 1473 5817
subst 5111 5711 5494 5812 5818
subst 5111 5494 5117 5708 5819
subst 5111 5117 5120 5491 5820
subst 5100 25 5 5107 5821
mp 1068 1110 5822
intro 5823
mp 111 5095 5824
intro 5825
dne 5826
intro 5827
gen 5828
gen 5829
gen 5830
mp 1072 4340 5831
intro 5832
= 140 236
imp 5834 89
all 5835
imp 5836 89
= 117 236
imp 5838 89
all 5839
imp 5840 89
imp 5841 240
imp 240 5841
imp 5843 89
imp 5842 5844
imp 5845 89
imp 5837 5846
imp 5846 5837
imp 5848 89
imp 5847 5849
imp 5850 89
spec 917 5 1110
spec 5851 1 5852
mp 913 1110 1110
intro 5854
intro 5855
mp 915 5853 5856
intro 5857
dne 5858
spec 1050 1 1110
mp 1046 1110 1110
intro 5861
intro 5862
mp 1049 5860 5863
intro 5864
dne 5865
= 1052 236
imp 5867 89
all 5868
imp 5869 89
imp 5870 1045
imp 1045 5870
imp 5872 89
imp 5871 5873
imp 5874 89
imp 1057 5875
imp 5875 1057
imp 5877 89
imp 5876 5878
= 2166 236
imp 5880 89
all 5881
imp 5882 89
imp 2704 240
imp 240 2704
imp 5885 89
imp 5884 5886
imp 5887 89
imp 5883 5888
imp 5888 5883
imp 5890 89
imp 5889 5891
imp 5892 89
spec 917 1041 1110
spec 5893 1066 5894
mp 5876 1110 1110
intro 5896
intro 5897
mp 5879 5895 5898
intro 5899
dne 5900
mp 1057 5901 1110
mp 5871 1110 1110
intro 5903
intro 5904
mp 5874 5902 5905
intro 5906
dne 5907
imp 5870 876
imp 876 5870
imp 5910 89
imp 5909 5911
spec 1050 5 1110
mp 5910 1110 1110
intro 5914
intro 5915
mp 5912 5913 5916
intro 5917
dne 5918
mp 876 5919 1110
mp 5870 5908 5920
mp 1045 5866 5921
intro 5922
mp 877 1110 5923
mp 5909 1110 1110
intro 5925
intro 5926
mp 5912 5913 5927
intro 5928
dne 5929
mp 5872 1110 1110
intro 5931
intro 5932
mp 5874 5902 5933
intro 5934
dne 5935
mp 1047 1110 1110
intro 5937
intro 5938
mp 1049 5860 5939
intro 5940
dne 5941
mp 240 5942 1110
mp 1045 5936 5943
mp 5870 5930 5944
intro 5945
mp 878 5924 5946
intro 5947
mp 881 5859 5948
mp 911 1110 5949
imp 2902 5846
imp 5846 2902
imp 5952 89
imp 5951 5953
imp 5954 89
spec 887 5 1110
spec 5955 1 5956
mp 883 1110 1110
intro 5958
intro 5959
mp 885 5957 5960
intro 5961
dne 5962
mp 881 5963 5948
mp 872 5950 5964
intro 5965
intro 5966
gen 5967
gen 5968
mp 1063 5833 5969
intro 5970
imp 854 240
imp 1045 5972
imp 5972 1045
imp 5974 89
imp 5973 5975
spec 1039 1 1110
spec 1038 1 5977
mp 5973 1110 1110
intro 5979
intro 5980
mp 5976 5978 5981
intro 5982
dne 5983
mp 1045 5984 1110
mp 854 5985 1110
mp 240 1110 5986
intro 5987
dne 5988
intro 5989
mp 1046 1110 5990
mp 5974 1110 1110
intro 5992
intro 5993
mp 5976 5978 5994
intro 5995
dne 5996
intro 1110
mp 5972 5997 5998
intro 5999
mp 1047 5991 6000
intro 6001
gen 6002
mp 1051 5971 6003
intro 6004
imp 1031 89
imp 6006 1023
imp 1023 6006
imp 6008 89
imp 6007 6009
spec 861 59 1110
mp 6008 1110 1110
intro 6012
intro 6013
mp 6010 6011 6014
intro 6015
dne 6016
imp 462 408
= 473 132
imp 6019 89
all 6020
imp 6021 89
imp 6022 89
imp 472 6023
imp 6024 89
imp 468 6025
imp 6026 89
imp 6018 6027
imp 6028 89
imp 6029 485
all 6030
= 1 153
imp 462 6032
= 473 151
imp 6034 89
all 6035
imp 6036 89
imp 6037 89
imp 472 6038
imp 6039 89
imp 468 6040
imp 6041 89
imp 6033 6042
imp 6043 89
imp 6044 485
all 6045
imp 856 6046
imp 6031 6047
spec 1026 5 1110
spec 6048 1 6049
imp 1032 1008
imp 1008 1032
imp 6052 89
imp 6051 6053
spec 861 5 1110
mp 6051 1110 1110
intro 6056
intro 6057
mp 6054 6055 6058
intro 6059
dne 6060
mp 1032 6061 1110
mp 1008 6050 6062
spec 861 1 1110
mp 857 1110 1110
intro 6065
intro 6066
mp 860 6064 6067
intro 6068
dne 6069
mp 854 6070 1110
mp 856 6063 6071
mp 1023 6017 6072
mp 1031 6073 1110
intro 6074
dne 6075
intro 6076
intro 6077
mp 1034 1110 6078
spec 251 1 1110
mp 247 1110 1110
intro 6081
intro 6082
mp 250 6080 6083
intro 6084
dne 6085
mp 240 6086 1110
= 495 236
imp 6088 89
all 6089
imp 6090 89
= 242 495
imp 6092 89
all 6093
imp 6094 89
imp 6091 6095
imp 6095 6091
imp 6097 89
imp 6096 6098
spec 251 69 1110
mp 6097 1110 1110
intro 6101
intro 6102
mp 6099 6100 6103
intro 6104
dne 6105
* 241 4650
= 6107 69
spec 6093 4650 1110
* 241 5127
= 6110 1
* 17 242
* 117 863
= 6113 258
refl 6112
law 6115
subst 6114 242 5 1110 6116
= 1 6113
= 6113 1
* 17 236
* 117 3882
= 6121 1
+ 153 153
= 6123 1
+ 4650 70
+ 5127 153
= 6126 5144
refl 6125
law 6128
subst 6127 70 4650 5401 6129
+ 1 153
= 6123 6131
refl 4104
law 6133
subst 6132 70 4650 5401 6134
subst 6124 6125 5304 6130 6135
spec 4089 1 5406
subst 6122 4104 5304 6136 6137
= 863 1
* 1422 5
= 6140 1
+ 2208 2208
= 6142 1
+ 1 55
+ 5 2208
= 6145 8
spec 56 1 1110
refl 6144
law 6148
subst 6146 55 1 6147 6149
+ 1 2208
= 6142 6151
refl 1445
law 6153
subst 6152 55 1 6147 6154
subst 6143 6144 236 6150 6155
spec 1446 1 1453
subst 6141 1445 236 6156 6157
= 863 64
refl 242
law 6160
subst 6159 241 1422 1473 6161
subst 6139 1444 236 6158 6162
subst 6114 242 236 6163 6116
subst 6119 6120 5304 6138 6164
subst 6118 6112 5304 6165 6116
* 1422 4650
* 1422 5127
= 6168 1
+ 5622 5622
+ 5625 5625
= 6171 1
+ 4650 5622
+ 5127 5625
= 6174 5144
refl 6173
law 6176
subst 6175 5622 4650 5664 6177
+ 1 5625
= 6171 6179
refl 6170
law 6181
subst 6180 5622 4650 5664 6182
subst 6172 6173 5304 6178 6183
spec 1446 4650 1453
subst 6169 6170 5304 6184 6185
* 1 5127
= 6110 6187
refl 6107
law 6189
subst 6188 241 1422 1473 6190
subst 6111 6167 5304 6186 6191
subst 6111 5304 6112 6166 6192
subst 6111 6112 69 6117 6193
mp 6108 6109 6194
intro 6195
mp 6095 6106 6196
mp 6091 1110 6197
intro 6198
gen 6199
mp 245 6087 6200
intro 6201
dne 6202
intro 6203
mp 1032 1110 1110
mp 240 6204 6205
mp 1031 1110 6206
intro 6207
= 242 17
imp 6209 89
all 6210
imp 6211 89
imp 876 6212
imp 6212 876
imp 6214 89
imp 6213 6215
spec 251 5 1110
mp 6213 1110 1110
intro 6218
intro 6219
mp 6216 6217 6220
intro 6221
dne 6222
mp 876 6223 1110
* 241 64
= 6225 69
spec 6093 64 1110
* 241 4372
= 6228 1
* 242 5
* 863 17
= 6231 4650
refl 6230
law 6233
subst 6232 242 17 1110 6234
= 1 6231
= 6231 1
* 236 5
* 3882 1
+ 59 59
= 6239 6240
spec 79 1 4706
spec 6241 5 6242
subst 6232 242 236 6163 6234
subst 6237 6238 4555 6243 6244
subst 6236 6230 4555 6245 6234
* 1422 64
* 1422 4372
= 6248 1
+ 4876 4876
+ 4879 4879
= 6251 1
+ 64 4876
+ 4372 4879
= 6254 4390
refl 6253
law 6256
subst 6255 4876 64 4918 6257
+ 1 4879
= 6251 6259
refl 6250
law 6261
subst 6260 4876 64 4918 6262
subst 6252 6253 4555 6258 6263
spec 1446 64 1453
subst 6249 6250 4555 6264 6265
* 1 4372
= 6228 6267
refl 6225
law 6269
subst 6268 241 1422 1473 6270
subst 6229 6247 4555 6266 6271
subst 6229 4555 6230 6246 6272
subst 6229 6230 69 6235 6273
mp 6226 6227 6274
intro 6275
mp 6095 6106 6276
mp 6091 1110 6277
intro 6278
gen 6279
mp 6211 6224 6280
intro 6281
dne 6282
mp 1031 1110 6283
intro 6284
mp 1032 6208 6285
intro 6286
dne 6287
intro 6288
mp 1035 6079 6289
intro 6290
gen 6291
gen 6292
mp 1040 6005 6293
intro 6294
+ 241 1
= 6296 241
imp 6297 89
all 6298
imp 6299 89
+ 495 863
= 6301 2846
imp 6302 89
all 6303
imp 6304 89
imp 6305 89
all 6306
imp 6307 89
+ 553 69
+ 51 70
= 6309 6310
imp 6311 89
all 6312
imp 6313 89
imp 6314 89
all 6315
imp 6316 89
= 6296 5
imp 6318 89
all 6319
imp 6320 89
= 1 495
imp 431 6322
= 442 553
imp 6324 89
all 6325
imp 6326 89
imp 6327 89
imp 441 6328
imp 6329 89
imp 437 6330
imp 6331 89
imp 6323 6332
imp 6333 89
imp 6334 485
all 6335
imp 6321 6336
imp 6317 6337
* 297 132
+ 6339 69
= 6340 819
imp 6341 89
all 6342
imp 6343 89
imp 6344 89
all 6345
imp 6346 89
= 1 553
imp 431 6348
= 442 6339
imp 6350 89
all 6351
imp 6352 89
imp 6353 89
imp 441 6354
imp 6355 89
imp 437 6356
imp 6357 89
imp 6349 6358
imp 6359 89
imp 6360 432
all 6361
imp 191 6362
imp 6347 6363
all 6364
spec 844 59 1110
spec 6365 51 6366
spec 6338 241 6367
+ 553 863
= 6369 865
imp 6370 89
all 6371
imp 6372 89
imp 6373 89
all 6374
imp 6375 89
* 51 51
spec 56 51 1110
+ 6377 242
= 2973 6379
imp 6380 89
all 6381
imp 6382 89
imp 6383 89
all 6384
imp 6385 89
refl 59
law 6387
= 2973 2846
imp 6389 89
all 6390
imp 6391 89
imp 6392 89
all 6393
imp 6394 89
= 864 2846
imp 6396 89
all 6397
imp 6398 89
imp 6399 89
all 6400
imp 6401 89
= 925 2846
imp 6403 89
all 6404
imp 6405 89
imp 6406 89
all 6407
imp 6408 89
+ 1426 242
= 6369 6410
imp 6411 89
all 6412
imp 6413 89
imp 6414 89
all 6415
imp 6416 89
imp 872 6417
imp 6409 6418
= 3736 2846
imp 6420 89
all 6421
imp 6422 89
imp 6423 89
all 6424
imp 6425 89
+ 978 863
= 6427 6410
imp 6428 89
all 6429
imp 6430 89
imp 6431 89
all 6432
imp 6433 89
imp 872 6434
imp 6426 6435
all 6436
= 3749 3737
imp 6438 89
all 6439
imp 6440 89
imp 6441 89
all 6442
imp 6443 89
* 748 117
+ 6445 863
+ 151 242
= 6446 6447
imp 6448 89
all 6449
imp 6450 89
imp 6451 89
all 6452
imp 6453 89
imp 872 6454
imp 6444 6455
all 6456
all 6457
= 6427 6447
imp 6459 89
all 6460
imp 6461 89
imp 6462 89
all 6463
imp 6464 89
imp 872 6465
imp 3744 6466
all 6467
all 6468
all 6469
spec 993 241 1110
spec 6470 5 6471
spec 6458 51 6472
spec 6437 1 6473
spec 6419 51 6474
imp 1006 89
all 6476
imp 838 89
all 6478
imp 6479 89
spec 457 5 1110
spec 6480 241 6481
spec 6030 1 1110
mp 1006 6483 1110
= 2973 3737
imp 6485 89
all 6486
imp 6487 89
imp 6488 89
all 6489
imp 6490 89
spec 2989 17 2992
+ 297 242
= 2973 6493
imp 6494 89
all 6495
imp 6496 89
imp 6497 89
all 6498
imp 6499 89
imp 6029 6500
imp 431 4129
= 442 297
imp 6503 89
all 6504
imp 6505 89
imp 6506 89
imp 441 6507
imp 6508 89
imp 437 6509
imp 6510 89
imp 6502 6511
imp 6512 89
+ 748 258
= 281 6514
imp 6515 89
all 6516
imp 6517 89
imp 6518 89
all 6519
imp 6520 89
imp 6513 6521
all 6522
spec 604 17 1110
spec 6523 241 6524
spec 6501 1 6525
mp 1006 6526 1110
mp 6491 6492 6527
subst 3792 1 51 6484 6528
mp 6409 1110 6529
intro 6530
gen 6531
mp 6477 6482 6532
intro 6533
dne 6534
mp 6402 6475 6535
imp 484 89
all 6537
spec 457 1 1110
spec 456 241 6539
spec 1007 1 1110
mp 484 6541 1110
spec 2989 5 2992
imp 1006 6491
+ 297 258
= 281 6545
imp 6546 89
all 6547
imp 6548 89
imp 6549 89
all 6550
imp 6551 89
imp 838 6552
all 6553
spec 604 5 1110
spec 6554 241 6555
spec 6544 1 6556
mp 484 6557 1110
mp 2988 6543 6558
subst 2902 1 51 6542 6559
mp 6402 1110 6560
intro 6561
gen 6562
mp 6538 6540 6563
intro 6564
dne 6565
mp 6395 6536 6566
subst 6386 59 59 6388 6567
subst 6376 6377 51 6378 6568
mp 6308 6368 6569
+ 241 0
= 6571 241
spec 6298 0 1110
= 6571 1
+ 1422 0
add0 1422
law 6576
+ 1 0
= 6571 6578
refl 6571
law 6580
subst 6579 241 1422 1473 6581
subst 6574 6575 1422 6577 6582
subst 6574 1422 241 1564 6583
mp 6572 6573 6584
intro 6585
mp 6300 6570 6586
intro 6587
intro 6588
gen 6589
gen 6590
mp 1027 6295 6591
intro 6592
+ 553 749
= 6594 980
imp 6595 89
all 6596
imp 6597 89
imp 6598 89
all 6599
imp 6600 89
+ 553 751
= 979 6602
imp 6603 89
all 6604
imp 6605 89
imp 6606 89
all 6607
imp 6608 89
* 748 132
+ 6610 1651
+ 6339 1652
= 6611 6612
imp 6613 89
all 6614
imp 6615 89
imp 6616 89
all 6617
imp 6618 89
+ 6339 1651
+ 17 1652
= 6620 6621
imp 6622 89
all 6623
imp 6624 89
imp 6625 89
all 6626
imp 6627 89
= 6611 6621
imp 6629 89
all 6630
imp 6631 89
imp 6632 89
all 6633
imp 6634 89
imp 6628 6635
imp 6619 6636
* 1181 297
* 1172 5
+ 6638 6639
* 1172 1
+ 117 6641
= 6640 6642
imp 6643 89
all 6644
imp 6645 89
imp 6646 89
all 6647
imp 6648 89
+ 117 6639
+ 17 6641
= 6650 6651
imp 6652 89
all 6653
imp 6654 89
imp 6655 89
all 6656
imp 6657 89
= 6640 6651
imp 6659 89
all 6660
imp 6661 89
imp 6662 89
all 6663
imp 6664 89
imp 6658 6665
imp 6649 6666
all 6667
* 1193 5
+ 132 6669
* 1193 1
+ 117 6671
= 6670 6672
imp 6673 89
all 6674
imp 6675 89
imp 6676 89
all 6677
imp 6678 89
+ 117 6669
+ 17 6671
= 6680 6681
imp 6682 89
all 6683
imp 6684 89
imp 6685 89
all 6686
imp 6687 89
= 6670 6681
imp 6689 89
all 6690
imp 6691 89
imp 6692 89
all 6693
imp 6694 89
imp 6688 6695
imp 6679 6696
all 6697
all 6698
spec 329 132 1110
spec 6699 153 6700
spec 6668 69 6701
spec 6637 70 6702
+ 748 1651
+ 297 1652
= 6704 6705
imp 6706 89
all 6707
imp 6708 89
imp 6709 89
all 6710
imp 6711 89
* 748 17
+ 6713 1651
* 297 17
+ 6715 1652
= 6714 6716
imp 6717 89
all 6718
imp 6719 89
imp 6720 89
all 6721
imp 6722 89
imp 6712 6723
+ 1181 6639
= 6725 6642
imp 6726 89
all 6727
imp 6728 89
imp 6729 89
all 6730
imp 6731 89
* 1181 17
+ 6733 6639
+ 495 6641
= 6734 6735
imp 6736 89
all 6737
imp 6738 89
imp 6739 89
all 6740
imp 6741 89
imp 6732 6742
all 6743
+ 151 6669
+ 495 6671
= 6745 6746
imp 6747 89
all 6748
imp 6749 89
imp 6750 89
all 6751
imp 6752 89
imp 6679 6753
all 6754
all 6755
spec 951 132 1110
spec 6756 117 6757
spec 6744 17 6758
spec 6724 5 6759
mp 759 6760 1110
mp 6609 6703 6761
+ 132 1651
+ 117 1652
= 6763 6764
imp 6765 89
all 6766
imp 6767 89
imp 6768 89
all 6769
imp 6770 89
+ 953 1651
+ 955 1652
= 6772 6773
imp 6774 89
all 6775
imp 6776 89
imp 6777 89
all 6778
imp 6779 89
imp 6771 6780
+ 297 6639
= 6782 6642
imp 6783 89
all 6784
imp 6785 89
imp 6786 89
all 6787
imp 6788 89
* 17 297
+ 6790 6639
+ 955 6641
= 6791 6792
imp 6793 89
all 6794
imp 6795 89
imp 6796 89
all 6797
imp 6798 89
imp 6789 6799
all 6800
+ 953 6669
+ 955 6671
= 6802 6803
imp 6804 89
all 6805
imp 6806 89
imp 6807 89
all 6808
imp 6809 89
imp 6679 6810
all 6811
all 6812
spec 967 132 1110
spec 6813 5 6814
spec 6801 1 6815
spec 6781 17 6816
mp 977 6817 1110
mp 6601 6762 6818
intro 6819
intro 6820
gen 6821
gen 6822
gen 6823
gen 6824
gen 6825
mp 994 6593 6826
intro 6827
* 117 297
+ 6829 749
* 117 132
+ 6831 751
= 6830 6832
imp 6833 89
all 6834
imp 6835 89
imp 6836 89
all 6837
imp 6838 89
* 132 748
+ 6840 1651
* 132 297
+ 6842 1652
= 6841 6843
imp 6844 89
all 6845
imp 6846 89
imp 6847 89
all 6848
imp 6849 89
* 748 495
+ 6829 6851
= 6852 6832
imp 6853 89
all 6854
imp 6855 89
spec 6848 69 1110
* 297 69
+ 953 6858
* 297 70
+ 955 6860
= 6859 6861
spec 6854 70 1110
= 6852 1
* 17 299
+ 297 6713
* 117 6866
= 6867 1
* 17 301
+ 132 749
* 117 6870
= 6871 1
* 1 6790
+ 6873 955
* 748 153
+ 6831 6875
= 1 6876
= 6876 1
+ 955 6873
+ 6831 1
+ 1 6831
= 6880 6881
spec 15 955 1110
spec 6882 6873 6883
= 6876 6880
= 6875 1
* 297 4650
* 748 5127
= 6888 1
* 1 6715
* 5 6445
= 6891 59
= 751 1689
spec 66 297 1110
spec 6893 17 6894
refl 6890
law 6896
subst 6892 6715 6790 6895 6897
* 1 297
* 6899 17
* 5 748
* 6901 1
* 5 751
= 6902 6903
spec 86 1 1110
spec 85 297 6905
spec 6904 17 6906
* 300 17
* 749 117
= 6909 1456
spec 6893 1 6894
refl 6908
law 6912
subst 6910 300 6899 6911 6913
= 1 6909
* 749 1
* 748 59
= 6916 6917
* 1651 1
* 1181 59
= 6919 6920
all 6921
spec 86 297 1110
spec 6922 1 6923
spec 6918 17 6924
subst 6915 6908 6887 6925 6913
subst 6889 6908 6900 6914 6926
subst 6889 6900 6890 6907 6927
subst 6889 6890 6873 6898 6928
= 6875 751
refl 6860
law 6931
subst 6930 70 4650 5401 6932
subst 6886 6887 6873 6929 6933
refl 6861
law 6935
subst 6885 6860 6873 6934 6936
subst 6878 6879 6874 6884 6937
subst 6877 6861 6874 6938 6936
+ 6899 117
* 17 6940
+ 6901 132
* 117 6942
= 6943 1
* 17 6899
+ 6945 955
* 117 6901
+ 6947 6831
= 6948 6881
= 6947 1
* 4650 297
* 5127 1
* 5 258
= 6952 6953
spec 85 17 6905
spec 6954 297 6955
* 70 297
* 153 748
= 6958 1689
refl 6957
law 6960
subst 6959 70 4650 5401 6961
= 1 6958
* 153 1
* 117 59
= 6964 6965
* 331 1
* 132 59
= 6967 6968
all 6969
spec 86 17 1110
spec 6970 1 6971
spec 6966 297 6972
subst 6963 6957 6945 6973 6961
subst 6950 6957 6951 6962 6974
subst 6950 6951 6873 6956 6975
refl 6946
law 6977
subst 6949 6945 6873 6976 6978
+ 6901 1
* 117 6980
+ 6947 258
= 6981 6982
spec 4046 6899 4047
spec 6983 117 6984
subst 6944 6946 6874 6979 6985
= 6871 258
= 6870 1
+ 117 6899
+ 1 132
= 133 6990
spec 15 117 1110
spec 6991 6899 6992
= 6870 133
refl 301
law 6995
subst 6994 300 6899 6911 6996
subst 6988 6989 6940 6993 6997
refl 6869
law 6999
subst 6987 301 6940 6998 7000
subst 6872 6941 6874 6986 7001
subst 6872 6874 6861 6939 7002
= 6867 258
refl 6865
law 7005
subst 7004 299 301 1110 7006
subst 6868 6869 6861 7003 7007
* 5 6790
+ 7009 953
= 1 6867
* 5 297
+ 7012 132
* 17 7013
* 17 748
+ 7015 297
* 117 7016
= 7017 1
* 17 7012
+ 7019 953
* 117 7015
+ 7021 6829
+ 1 6829
= 7022 7023
= 7021 1
* 4372 297
* 955 1
* 17 258
= 7027 7028
all 6966
spec 86 5 1110
spec 7030 17 7031
spec 7029 297 7032
* 69 297
* 495 748
= 7035 1689
spec 5399 5 5400
refl 7034
law 7038
subst 7036 69 4372 7037 7039
= 1 7035
* 495 1
* 117 70
= 7042 7043
spec 6970 5 6971
spec 7044 297 7045
subst 7041 7034 7019 7046 7039
subst 7025 7034 7026 7040 7047
subst 7025 7026 7009 7033 7048
refl 7020
law 7050
subst 7024 7019 7009 7049 7051
+ 7015 1
* 117 7053
+ 7021 258
= 7054 7055
spec 4046 7012 4047
spec 7056 132 7057
subst 7018 7020 7010 7052 7058
= 6866 1
+ 132 7012
+ 1 297
= 4143 7062
spec 15 132 1110
spec 7063 7012 7064
= 6866 4143
spec 6893 5 6894
refl 299
law 7068
subst 7066 298 7012 7067 7069
subst 7060 7061 7013 7065 7070
subst 7004 299 7013 7071 7006
subst 6868 7014 7010 7059 7072
subst 7011 6865 7010 7073 7006
+ 953 7009
+ 6829 1
= 7076 7023
spec 15 953 1110
spec 7077 7009 7078
= 6852 7076
= 6851 1
* 297 4372
* 748 955
= 7083 1
* 5 6715
* 17 6445
= 7086 70
refl 7085
law 7088
subst 7087 6715 6790 6895 7089
* 7012 17
* 7015 1
* 17 751
= 7092 7093
spec 7030 297 7031
spec 7094 17 7095
* 298 17
* 6713 117
= 7098 1456
refl 7097
law 7100
subst 7099 298 7012 7067 7101
= 1 7098
* 6713 1
* 748 70
= 7104 7105
spec 6922 5 6923
spec 7106 17 7107
subst 7103 7097 7082 7108 7101
subst 7084 7097 7091 7102 7109
subst 7084 7091 7085 7096 7110
subst 7084 7085 7009 7090 7111
= 6851 751
refl 6858
law 7114
subst 7113 69 4372 7037 7115
subst 7081 7082 7009 7112 7116
refl 6859
law 7118
subst 7080 6858 7009 7117 7119
subst 6864 7075 7010 7079 7120
subst 6864 7010 6865 7074 7121
subst 6864 6865 6861 7008 7122
mp 6862 6863 7123
intro 7124
mp 6856 6857 7125
intro 7126
mp 6850 1110 7127
intro 7128
gen 7129
mp 304 1110 7130
intro 7131
dne 7132
mp 6839 1110 7133
intro 7134
gen 7135
mp 307 1110 7136
intro 7137
dne 7138
intro 7139
gen 7140
gen 7141
gen 7142
gen 7143
mp 968 6828 7144
intro 7145
+ 978 6851
= 7147 6602
imp 7148 89
all 7149
imp 7150 89
spec 6617 69 1110
+ 151 6858
+ 495 6860
= 7153 7154
spec 7149 70 1110
= 7147 1
* 299 17
* 6866 117
= 7159 1
* 301 17
* 6870 117
= 7162 1
+ 553 6875
= 1 7164
= 7164 1
+ 1 6875
= 7164 7167
* 1 132
= 333 7169
spec 66 117 1110
spec 7170 17 7171
refl 7154
law 7173
subst 7168 495 955 7172 7174
subst 7166 6861 6879 6937 7175
subst 7166 6879 6874 6884 7176
subst 7165 7154 6874 7177 7174
* 6940 17
* 6942 117
= 7180 1
+ 6900 495
* 6901 117
+ 7183 553
= 7184 1
+ 6873 495
* 117 748
* 5 7187
+ 7188 553
+ 7188 1
= 7189 7190
refl 7186
law 7192
subst 7191 495 955 7172 7193
+ 1 553
= 7184 7195
= 7183 1
subst 7197 6890 6873 6898 6907
refl 7182
law 7199
subst 7196 6900 6873 7198 7200
subst 7185 7186 6874 7194 7201
* 6942 1
+ 6902 333
= 7203 7204
* 17 1181
+ 7206 5
* 7207 1
* 7206 1
+ 7209 59
= 7208 7210
all 7211
spec 80 6899 1110
spec 7212 117 7213
spec 7205 17 7214
subst 7181 7182 6874 7202 7215
= 7162 1456
refl 7161
law 7218
subst 7217 301 6940 6998 7219
subst 7163 7179 6874 7216 7220
subst 7163 6874 7154 7178 7221
= 7159 1456
refl 7158
law 7224
subst 7223 299 301 1110 7225
subst 7160 7161 7154 7222 7226
= 1 7159
* 7013 17
* 7016 117
= 7230 1
+ 7091 151
* 7015 117
+ 7233 978
= 7234 1
+ 7009 151
* 17 7187
+ 7237 978
+ 7237 1
= 7238 7239
= 300 6899
spec 66 132 1110
spec 7241 17 7242
refl 7236
law 7244
subst 7240 151 953 7243 7245
+ 1 978
= 7234 7247
= 7233 1
subst 7249 7085 7009 7090 7096
refl 7232
law 7251
subst 7248 7091 7009 7250 7252
subst 7235 7236 7010 7246 7253
* 7016 1
+ 7092 300
= 7255 7256
* 117 1181
+ 7258 5
* 7259 1
* 7258 1
+ 7261 59
= 7260 7262
all 7263
spec 80 7012 1110
spec 7264 132 7265
spec 7257 17 7266
subst 7231 7232 7010 7254 7267
subst 7223 299 7013 7071 7225
subst 7160 7229 7010 7268 7269
subst 7228 7158 7010 7270 7225
+ 1 6851
= 7147 7272
refl 7153
law 7274
subst 7273 151 953 7243 7275
subst 7157 6859 7075 7120 7276
subst 7157 7075 7010 7079 7277
subst 7157 7010 7158 7271 7278
subst 7157 7158 7154 7227 7279
mp 7155 7156 7280
intro 7281
mp 7151 7152 7282
intro 7283
mp 6619 1110 7284
intro 7285
gen 7286
mp 304 1110 7287
intro 7288
dne 7289
mp 6609 1110 7290
intro 7291
gen 7292
mp 307 1110 7293
intro 7294
dne 7295
intro 7296
gen 7297
gen 7298
gen 7299
gen 7300
mp 952 7146 7301
intro 7302
mp 248 1110 1110
intro 7304
intro 7305
mp 250 6080 7306
intro 7307
dne 7308
+ 0 242
= 2973 7310
imp 7311 89
all 7312
imp 7313 89
imp 7314 89
all 7315
imp 7316 89
imp 7317 246
spec 295 241 1110
spec 7318 1 7319
+ 0 863
= 7321 865
imp 7322 89
all 7323
imp 7324 89
imp 7325 89
all 7326
imp 7327 89
imp 7328 7317
spec 2990 0 2991
spec 7329 1 7330
+ 117 0
+ 7332 863
+ 638 242
= 7333 7334
imp 7335 89
all 7336
imp 7337 89
imp 7338 89
all 7339
imp 7340 89
+ 17 0
+ 7342 863
= 7343 2805
imp 7344 89
all 7345
imp 7346 89
imp 7347 89
all 7348
imp 7349 89
= 7321 926
imp 7351 89
all 7352
imp 7353 89
imp 7354 89
all 7355
imp 7356 89
imp 7350 7357
all 7358
spec 2833 0 2834
spec 7359 1 7360
spec 7358 5 7361
+ 132 0
+ 7363 863
= 7364 865
imp 7365 89
all 7366
imp 7367 89
imp 7368 89
all 7369
imp 7370 89
+ 5 0
= 1 7342
add0 5
law 7374
refl 7372
law 7376
subst 7373 7372 5 7375 7377
imp 3792 6500
spec 2990 17 2991
spec 7379 5 7380
mp 933 7381 1110
subst 6500 5 7372 7378 7382
subst 7371 17 8 4350 7383
mp 7341 7362 7384
mp 7328 7331 7385
mp 7317 7320 7386
mp 246 7309 7387
mp 240 1110 7388
intro 7389
+ 138 242
= 7364 7391
imp 7392 89
all 7393
imp 7394 89
imp 7395 89
all 7396
imp 7397 89
spec 7358 17 7361
+ 297 0
+ 7400 863
= 7401 865
imp 7402 89
all 7403
imp 7404 89
imp 7405 89
all 7406
imp 7407 89
= 1 7332
add0 17
law 7410
refl 7342
law 7412
subst 7409 7342 17 7411 7413
subst 6491 17 7342 7414 1110
subst 7408 5 25 5104 7415
mp 7398 7399 7416
mp 7328 7331 7417
mp 7317 7320 7418
mp 246 7309 7419
mp 240 1110 7420
intro 7421
mp 111 7390 7422
intro 7423
dne 7424
intro 7425
intro 7426
gen 7427
gen 7428
gen 7429
mp 938 7303 7430
intro 7431
imp 126 89
imp 3722 89
all 7434
imp 7435 89
imp 7433 7436
spec 211 5 1110
spec 7437 1 7438
mp 205 7439 1110
imp 3746 89
all 7441
imp 7442 89
spec 7441 1 1110
mp 919 7444 5998
intro 7445
mp 7443 1110 7446
intro 7447
gen 7448
mp 208 7440 7449
intro 7450
dne 7451
mp 922 1110 7452
intro 7453
mp 110 1110 1110
intro 7455
dne 7456
intro 7457
mp 919 7444 7458
intro 7459
mp 7443 1110 7460
intro 7461
gen 7462
mp 112 1110 7463
intro 7464
dne 7465
mp 922 1110 7466
intro 7467
mp 205 7454 7468
intro 7469
dne 7470
gen 7471
gen 7472
mp 924 7432 7473
intro 7474
mp 882 1110 1110
intro 7476
intro 7477
mp 885 5957 7478
intro 7479
dne 7480
+ 638 863
+ 1414 242
= 7482 7483
imp 7484 89
all 7485
imp 7486 89
imp 7487 89
all 7488
imp 7489 89
+ 138 863
= 7491 7334
imp 7492 89
all 7493
imp 7494 89
imp 7495 89
all 7496
imp 7497 89
imp 7498 933
+ 297 17
+ 7500 863
= 7501 7334
imp 7502 89
all 7503
imp 7504 89
imp 7505 89
all 7506
imp 7507 89
= 3736 926
imp 7509 89
all 7510
imp 7511 89
imp 7512 89
all 7513
imp 7514 89
imp 7508 7515
all 7516
all 7499
all 7518
spec 901 241 1110
spec 7519 5 7520
spec 7517 1 7521
spec 7499 1 7522
= 7321 7483
imp 7524 89
all 7525
imp 7526 89
imp 7527 89
all 7528
imp 7529 89
= 7482 7310
imp 7531 89
all 7532
imp 7533 89
imp 7534 89
all 7535
imp 7536 89
+ 3809 863
= 7538 7310
imp 7539 89
all 7540
imp 7541 89
imp 7542 89
all 7543
imp 7544 89
= 7538 865
imp 7546 89
all 7547
imp 7548 89
imp 7549 89
all 7550
imp 7551 89
imp 7328 7552
imp 7545 7553
+ 3875 863
= 7555 926
imp 7556 89
all 7557
imp 7558 89
imp 7559 89
all 7560
imp 7561 89
= 7555 865
imp 7563 89
all 7564
imp 7565 89
imp 7566 89
all 7567
imp 7568 89
imp 872 7569
imp 7562 7570
all 7571
spec 2906 8 2907
spec 7572 0 7573
spec 7554 236 7574
= 242 18
imp 7576 89
all 7577
imp 7578 89
imp 246 7317
spec 356 241 1110
spec 7580 8 7581
imp 911 7579
imp 7579 911
imp 7584 89
imp 7583 7585
spec 251 8 1110
mp 7583 1110 1110
intro 7588
intro 7589
mp 7586 7587 7590
intro 7591
dne 7592
mp 911 7593 1110
mp 7579 7582 7594
mp 7537 7575 7595
+ 1414 863
= 7597 7310
imp 7598 89
all 7599
imp 7600 89
imp 7601 89
all 7602
imp 7603 89
+ 3886 863
= 7605 865
imp 7606 89
all 7607
imp 7608 89
imp 7609 89
all 7610
imp 7611 89
+ 3886 242
= 2973 7613
imp 7614 89
all 7615
imp 7616 89
imp 7617 89
all 7618
imp 7619 89
imp 7612 7620
spec 2990 236 2991
spec 7621 0 7622
= 242 3882
imp 7624 89
all 7625
imp 7626 89
spec 7580 236 7581
= 3882 236
imp 7629 89
all 7630
imp 7631 89
imp 7632 7627
imp 7627 7632
imp 7634 89
imp 7633 7635
spec 251 236 1110
mp 7633 1110 1110
intro 7638
intro 7639
mp 7636 7637 7640
intro 7641
dne 7642
= 236 236
spec 7630 1 1110
refl 236
law 7646
mp 7644 7645 7647
intro 7648
mp 7632 7643 7649
mp 7627 7628 7650
mp 7604 7623 7651
mp 7530 7596 7652
mp 7490 7523 7653
mp 872 7481 7654
intro 7655
mp 912 1110 7656
mp 7584 1110 1110
intro 7658
intro 7659
mp 7586 7587 7660
intro 7661
dne 7662
spec 7318 8 7319
= 7538 7613
imp 7665 89
all 7666
imp 7667 89
imp 7668 89
all 7669
imp 7670 89
imp 7612 7552
imp 7671 7672
spec 7572 236 7573
spec 7673 0 7674
imp 933 7498
imp 7515 7508
all 7677
all 7676
all 7679
spec 906 241 1110
spec 7680 5 7681
spec 7678 1 7682
spec 7676 1 7683
mp 881 5963 1110
mp 872 7684 7685
mp 7490 7675 7686
mp 7604 7687 7651
mp 7537 7664 7688
mp 7579 7663 7689
intro 7690
mp 913 7657 7691
intro 7692
gen 7693
gen 7694
mp 918 7475 7695
intro 7696
+ 4136 749
+ 3809 751
= 7698 7699
imp 7700 89
all 7701
imp 7702 89
imp 7703 89
all 7704
imp 7705 89
+ 748 132
+ 7707 1651
+ 3875 1652
= 7708 7709
imp 7710 89
all 7711
imp 7712 89
imp 7713 89
all 7714
imp 7715 89
+ 4136 6713
= 7717 7699
imp 7718 89
all 7719
imp 7720 89
spec 7714 5 1110
spec 7719 1 1110
= 7717 1
+ 299 17
+ 6866 117
= 7726 1
+ 301 17
+ 6870 117
= 7729 1
+ 6899 619
+ 3809 749
= 1 7732
= 7732 1
+ 619 6899
+ 117 132
+ 7736 6901
= 7737 1
+ 17 6940
+ 117 6980
+ 6901 118
= 7740 7741
spec 5464 6899 5465
spec 7742 117 7743
+ 17 6989
+ 132 6901
+ 117 7746
= 7747 118
refl 7745
law 7749
subst 7748 6989 6940 6993 7750
+ 7736 1
+ 117 133
= 7752 7753
+ 3781 1
= 7755 5461
all 7756
spec 23 17 1110
spec 7757 117 7758
spec 7754 6899 7759
subst 7738 7745 7739 7751 7760
subst 7738 7739 7731 7744 7761
+ 7736 749
= 7763 7752
refl 620
law 7765
subst 7764 300 6899 6911 7766
+ 1 749
= 7732 7768
spec 6991 17 6992
refl 890
law 7771
subst 7769 638 619 7770 7772
subst 7734 620 7735 7767 7773
subst 7734 7735 7731 7762 7774
subst 7733 890 7731 7775 7772
+ 6940 17
+ 6942 117
= 7778 1
+ 6899 638
+ 6901 3809
= 7781 6980
refl 7780
law 7783
subst 7782 638 619 7770 7784
+ 6942 1
+ 6901 133
= 7786 7787
+ 7207 1
+ 7206 8
= 7789 7790
all 7791
spec 23 6899 1110
spec 7792 117 7793
spec 7788 17 7794
subst 7779 7780 7731 7785 7795
= 7729 5469
refl 7728
law 7798
subst 7797 301 6940 6998 7799
subst 7730 7777 7731 7796 7800
subst 7730 7731 890 7776 7801
= 7726 5469
refl 7725
law 7804
subst 7803 299 301 1110 7805
subst 7727 7728 890 7802 7806
+ 7012 617
= 1 7726
+ 7013 17
+ 7016 117
= 7811 1
+ 7012 138
+ 7015 4136
= 7814 7053
spec 7063 17 7064
refl 7813
law 7817
subst 7815 138 617 7816 7818
+ 7016 1
+ 7015 4143
= 7820 7821
+ 7259 1
+ 7258 8
= 7823 7824
all 7825
spec 23 7012 1110
spec 7826 132 7827
spec 7822 17 7828
subst 7812 7813 7808 7819 7829
subst 7803 299 7013 7071 7805
subst 7727 7810 7808 7830 7831
subst 7809 7725 7808 7832 7805
+ 617 7012
+ 117 297
+ 7835 7015
= 7836 1
+ 17 7013
+ 117 7053
+ 7015 118
= 7839 7840
spec 5464 7012 5465
spec 7841 132 7842
+ 17 7061
+ 297 7015
+ 117 7845
= 7846 118
refl 7844
law 7848
subst 7847 7061 7013 7065 7849
+ 7835 1
+ 117 4143
= 7851 7852
spec 7757 132 7758
spec 7853 7012 7854
subst 7837 7844 7838 7850 7855
subst 7837 7838 7808 7843 7856
+ 7835 6713
= 7858 7851
refl 618
law 7860
subst 7859 298 7012 7067 7861
+ 1 6713
= 7717 7863
refl 889
law 7865
subst 7864 138 617 7816 7866
subst 7724 618 7834 7862 7867
subst 7724 7834 7808 7857 7868
subst 7724 7808 7725 7833 7869
subst 7724 7725 890 7807 7870
mp 891 7723 7871
intro 7872
mp 7721 7722 7873
intro 7874
mp 7716 1110 7875
intro 7876
gen 7877
mp 304 1110 7878
intro 7879
dne 7880
mp 7706 1110 7881
intro 7882
gen 7883
mp 307 1110 7884
intro 7885
dne 7886
intro 7887
gen 7888
gen 7889
gen 7890
gen 7891
mp 907 7697 7892
intro 7893
= 6866 752
imp 7895 89
all 7896
imp 7897 89
spec 6710 5 1110
spec 7896 1 1110
+ 17 299
+ 17 301
= 7901 7902
+ 1 6866
+ 1 6870
= 7904 7905
= 6866 6870
imp 7906 7907
* 1181 117
+ 748 7909
+ 1 7910
= 7911 13
= 7910 5
imp 7912 7913
all 7914
spec 46 299 1110
spec 7915 301 7916
spec 7908 17 7917
+ 117 6866
= 7919 1
+ 117 6870
= 1 7921
= 7921 1
= 7921 118
refl 7902
law 7925
subst 7924 301 6940 6998 7926
subst 7923 7739 7731 7744 7927
subst 7922 7902 7731 7928 7926
subst 7734 7731 7902 7929 7775
subst 7724 890 7902 7930 1110
= 1 7717
subst 7932 889 7808 7869 7866
= 7919 118
refl 7901
law 7935
subst 7934 299 7013 7071 7936
subst 7920 7838 7808 7843 7937
subst 7920 7808 889 7933 7938
subst 7920 889 7902 7931 7939
mp 7903 7918 7940
mp 302 7900 7941
intro 7942
mp 7898 7899 7943
intro 7944
mp 6712 1110 7945
intro 7946
gen 7947
mp 893 1110 7948
intro 7949
dne 7950
mp 759 1110 7951
intro 7952
gen 7953
mp 896 1110 7954
intro 7955
dne 7956
intro 7957
gen 7958
gen 7959
gen 7960
gen 7961
mp 902 7894 7962
intro 7963
= 864 7310
imp 7965 89
all 7966
imp 7967 89
imp 7968 89
all 7969
imp 7970 89
= 864 3737
imp 7972 89
all 7973
imp 7974 89
imp 7975 89
all 7976
imp 7977 89
imp 2902 872
imp 7978 7979
spec 2906 1 2907
spec 2905 5 7981
spec 7980 0 7982
imp 2902 6491
spec 2990 5 2991
spec 7984 1 7985
mp 872 7986 1110
mp 2988 7983 7987
spec 7580 5 7581
mp 6212 7989 6224
mp 7971 7988 7990
mp 7317 7320 7991
mp 246 7309 7992
intro 7993
mp 877 1110 7994
mp 6214 1110 1110
intro 7996
intro 7997
mp 6216 6217 7998
intro 7999
dne 8000
spec 7318 5 7319
imp 872 3792
imp 7515 8003
all 8004
spec 2906 5 2907
spec 8005 1 8006
spec 2904 0 8007
mp 2988 6543 7987
mp 872 8008 8009
spec 7580 1 7581
mp 246 8011 6087
mp 7317 8010 8012
mp 7971 8002 8013
mp 6212 8001 8014
intro 8015
mp 878 7995 8016
intro 8017
intro 8018
mp 882 1110 8019
imp 2868 2902
imp 6409 8021
spec 8005 51 8006
spec 8022 1 8023
imp 5841 89
imp 8025 6031
imp 6031 8025
imp 8027 89
imp 8026 8028
spec 861 17 1110
mp 8026 1110 1110
intro 8031
intro 8032
mp 8029 8030 8033
intro 8034
dne 8035
mp 8025 8036 1110
spec 6030 1 8037
mp 1006 8038 1110
subst 3792 1 51 8039 6528
mp 6409 1110 8040
intro 8041
gen 8042
mp 6477 6482 8043
intro 8044
dne 8045
mp 6402 8024 8046
spec 2989 51 2992
imp 5841 876
imp 876 5841
imp 8050 89
imp 8049 8051
mp 8050 1110 1110
intro 8053
intro 8054
mp 8052 1110 8055
intro 8056
dne 8057
mp 876 8058 1110
mp 5841 1110 8059
intro 8060
mp 1032 6061 8061
spec 1007 1 8062
mp 484 8063 1110
subst 2902 1 51 8064 6559
mp 6402 1110 8065
intro 8066
gen 8067
mp 6538 6540 8068
intro 8069
dne 8070
mp 6395 8048 8071
mp 2868 8047 8072
mp 872 1110 8073
intro 8074
= 925 7310
imp 8076 89
all 8077
imp 8078 89
imp 8079 89
all 8080
imp 8081 89
imp 7328 2902
imp 8082 8083
spec 8005 0 8006
spec 8084 1 8085
mp 7971 8086 7990
spec 2989 0 2992
mp 877 1110 1110
intro 8089
intro 8090
mp 880 1110 8091
intro 8092
dne 8093
mp 876 8094 1110
mp 240 6086 8095
mp 246 8011 8096
mp 7317 8088 8097
mp 7328 8087 8098
mp 872 1110 8099
intro 8100
mp 1032 8075 8101
intro 8102
dne 8103
intro 8104
mp 883 8020 8105
intro 8106
gen 8107
gen 8108
mp 888 7964 8109
intro 8110
imp 1006 486
spec 488 5 1110
spec 8112 1 8113
mp 484 8114 1110
imp 196 6212
imp 6212 196
imp 8117 89
imp 8116 8118
= 242 117
imp 8120 89
all 8121
imp 8122 89
imp 196 8123
imp 8123 196
imp 8125 89
imp 8124 8126
imp 8127 89
imp 1006 8128
= 70 132
imp 8130 89
all 8131
imp 8132 89
imp 196 8133
imp 8133 196
imp 8135 89
imp 8134 8136
imp 8137 89
imp 838 8138
all 8139
spec 816 5 1110
spec 8140 241 8141
spec 8129 1 8142
mp 484 8143 1110
mp 8116 1110 1110
intro 8145
intro 8146
mp 8119 8144 8147
intro 8148
dne 8149
mp 196 8150 1110
mp 6212 8001 8151
mp 876 1110 8152
intro 8153
mp 197 8115 8154
intro 8155
gen 8156
intro 8157
mp 857 1110 8158
= 0 51
= 358 51
imp 8161 89
all 8162
imp 8163 89
spec 1556 51 1557
spec 368 0 1110
mp 8164 8165 8166
imp 1006 196
all 8168
imp 876 8169
imp 8169 876
imp 8171 89
imp 8170 8172
spec 852 5 1110
mp 8170 1110 1110
intro 8175
intro 8176
mp 8173 8174 8177
intro 8178
dne 8179
mp 876 8180 1110
spec 8168 1 8181
mp 484 8182 1110
refl 1
law 8184
subst 463 1 0 8183 8185
subst 1554 1 51 6542 8186
mp 8160 8167 8187
mp 89 1110 8188
intro 8189
gen 8190
mp 6538 6540 8191
intro 8192
dne 8193
intro 8194
intro 8195
mp 858 8159 8196
intro 8197
gen 8198
mp 862 8111 8199
intro 8200
+ 117 69
+ 0 70
= 8202 8203
imp 8204 89
all 8205
imp 8206 89
imp 8207 89
all 8208
imp 8209 89
imp 453 196
all 8211
imp 362 8212
imp 8210 8213
spec 844 1 1110
spec 843 0 8215
spec 8214 241 8216
mp 7317 8217 8012
mp 468 8218 1566
intro 8219
mp 848 1110 8220
spec 8168 1 1110
mp 484 8222 1110
subst 2902 1 0 8223 6559
mp 7971 1110 8224
intro 8225
gen 8226
mp 6538 6540 8227
intro 8228
dne 8229
mp 7317 7320 8230
mp 246 7309 8231
intro 8232
mp 849 8221 8233
intro 8234
gen 8235
mp 853 8201 8236
intro 8237
= 548 17
imp 8239 89
all 8240
imp 8241 89
= 174 132
imp 8243 89
all 8244
imp 8245 89
imp 494 109
imp 8246 8247
imp 317 8248
all 8249
spec 683 5 1110
spec 8250 1 8251
spec 681 17 8252
+ 297 153
= 8254 594
imp 8255 89
all 8256
imp 8257 89
imp 8258 89
all 8259
imp 8260 89
+ 748 333
= 332 8262
imp 8263 89
all 8264
imp 8265 89
imp 8266 89
all 8267
imp 8268 89
+ 748 331
= 8270 334
imp 8271 89
all 8272
imp 8273 89
imp 8274 89
all 8275
imp 8276 89
imp 8277 341
imp 8269 8278
+ 117 751
= 6870 8280
imp 8281 89
all 8282
imp 8283 89
imp 8284 89
all 8285
imp 8286 89
= 6870 970
imp 8288 89
all 8289
imp 8290 89
imp 8291 89
all 8292
imp 8293 89
imp 977 8294
imp 8287 8295
all 8296
all 8297
spec 329 5 1110
spec 8298 1 8299
spec 327 117 8300
spec 8279 17 8301
imp 407 4129
= 414 297
imp 8304 89
all 8305
imp 8306 89
imp 8307 89
imp 392 8308
imp 8309 89
imp 413 8310
imp 8311 89
imp 8303 8312
imp 8313 89
= 342 8262
imp 8315 89
all 8316
imp 8317 89
imp 8318 89
all 8319
imp 8320 89
imp 8314 8321
= 1 297
imp 431 8323
= 442 748
imp 8325 89
all 8326
imp 8327 89
imp 8328 89
imp 441 8329
imp 8330 89
imp 437 8331
imp 8332 89
imp 8324 8333
imp 8334 89
+ 1181 258
= 281 8336
imp 8337 89
all 8338
imp 8339 89
imp 8340 89
all 8341
imp 8342 89
imp 8335 8343
all 8344
spec 604 117 1110
spec 8345 5 8346
spec 8322 1 8347
mp 838 8348 1110
mp 6552 8302 8349
mp 8261 8350 1110
mp 601 8253 8351
mp 835 1110 1110
intro 8353
intro 8354
mp 837 1110 8355
intro 8356
dne 8357
= 358 370
imp 8359 89
all 8360
imp 8361 89
= 358 526
imp 8363 89
all 8364
imp 8365 89
= 527 5
imp 8367 89
all 8368
imp 8369 89
imp 8370 362
imp 8366 8371
imp 113 362
imp 437 8373
all 8374
spec 130 51 1110
spec 8375 173 8376
spec 8372 5 8377
= 2 117
imp 8379 89
all 8380
imp 8381 89
imp 102 368
spec 180 0 1110
spec 8383 17 8384
spec 102 17 1110
mp 8382 8385 8386
mp 8362 8378 8387
mp 8242 8388 1110
mp 437 8358 8389
mp 441 1110 1110
intro 8391
intro 8392
mp 833 8390 8393
intro 8394
dne 8395
mp 441 8352 8396
mp 8242 8397 1110
intro 8398
gen 8399
intro 8400
intro 8401
gen 8402
gen 8403
gen 8404
mp 845 8238 8405
intro 8406
+ 132 153
= 8408 282
imp 8409 89
all 8410
imp 8411 89
imp 8412 89
all 8413
imp 8414 89
+ 0 333
= 342 8416
imp 8417 89
all 8418
imp 8419 89
imp 8420 89
all 8421
imp 8422 89
imp 8423 270
spec 295 5 1110
spec 8424 17 8425
+ 297 331
= 8427 334
imp 8428 89
all 8429
imp 8430 89
imp 8431 89
all 8432
imp 8433 89
+ 17 298
= 8435 301
imp 8436 89
all 8437
imp 8438 89
imp 8439 89
all 8440
imp 8441 89
imp 317 8442
all 8443
spec 353 5 1110
spec 8444 1 8445
spec 351 17 8446
+ 297 333
= 342 8448
imp 8449 89
all 8450
imp 8451 89
imp 8452 89
all 8453
imp 8454 89
imp 425 8455
spec 6523 5 6524
spec 8456 1 8457
mp 453 8458 1110
mp 601 8447 8459
subst 8434 1 0 1110 8460
mp 8415 8426 8461
intro 8462
mp 809 1110 8463
imp 407 196
= 414 0
imp 8466 89
all 8467
imp 8468 89
imp 8469 89
imp 392 8470
imp 8471 89
imp 413 8472
imp 8473 89
imp 8465 8474
imp 8475 89
imp 8476 89
all 8477
imp 801 89
all 8479
imp 8480 89
spec 457 0 1110
spec 8481 5 8482
= 117 0
imp 8484 196
= 358 132
imp 8486 89
all 8487
imp 8488 89
+ 333 5
= 8490 0
imp 8491 89
all 8492
imp 8493 89
imp 8494 89
imp 494 8495
imp 8496 89
imp 8489 8497
imp 8498 89
imp 8485 8499
imp 8500 89
imp 8501 196
spec 803 17 1110
spec 8502 1 8503
mp 8476 8504 1110
= 8427 8416
imp 8506 89
all 8507
imp 8508 89
imp 8509 89
all 8510
imp 8511 89
imp 8512 109
imp 109 8512
imp 8514 89
imp 8513 8515
= 17 132
imp 8484 8517
= 548 132
imp 8519 89
all 8520
imp 8521 89
+ 333 117
= 8523 297
imp 8524 89
all 8525
imp 8526 89
imp 8527 89
imp 8522 8528
imp 8529 89
imp 8489 8530
imp 8531 89
imp 8518 8532
imp 8533 89
+ 748 298
+ 0 300
= 8535 8536
imp 8537 89
all 8538
imp 8539 89
imp 8540 89
all 8541
imp 8542 89
imp 8543 569
imp 569 8543
imp 8545 89
imp 8544 8546
imp 8547 89
imp 8501 8548
imp 8534 8549
= 5 297
imp 712 8551
= 723 748
imp 8553 89
all 8554
imp 8555 89
imp 8556 89
imp 722 8557
imp 8558 89
imp 718 8559
imp 8560 89
imp 8552 8561
imp 8562 89
imp 712 196
= 736 0
imp 8565 89
all 8566
imp 8567 89
imp 8568 89
imp 562 8569
imp 8570 89
imp 718 8571
imp 8572 89
imp 8564 8573
imp 8574 89
+ 1181 749
+ 0 751
= 8576 8577
imp 8578 89
all 8579
imp 8580 89
imp 8581 89
all 8582
imp 8583 89
imp 8584 109
imp 109 8584
imp 8586 89
imp 8585 8587
imp 8588 89
imp 8575 8589
imp 8563 8590
all 8591
= 297 0
= 5 748
imp 8593 8594
= 358 748
imp 8596 89
all 8597
imp 8598 89
= 174 748
imp 8600 89
all 8601
imp 8602 89
+ 751 17
= 8604 1181
imp 8605 89
all 8606
imp 8607 89
imp 8608 89
imp 8603 8609
imp 8610 89
imp 8599 8611
imp 8612 89
imp 8595 8613
imp 8614 89
imp 8593 432
= 7 748
imp 8617 89
all 8618
imp 8619 89
+ 751 5
= 8621 117
imp 8622 89
all 8623
imp 8624 89
imp 8625 89
imp 8620 8626
imp 8627 89
imp 8599 8628
imp 8629 89
imp 8616 8630
imp 8631 89
+ 1172 1651
+ 132 1652
= 8633 8634
imp 8635 89
all 8636
imp 8637 89
imp 8638 89
all 8639
imp 8640 89
imp 8641 109
imp 109 8641
imp 8643 89
imp 8642 8644
imp 8645 89
imp 8632 8646
imp 8615 8647
all 8648
all 8649
= 748 0
imp 8651 713
= 358 1181
imp 8653 89
all 8654
imp 8655 89
= 174 1181
imp 8657 89
all 8658
imp 8659 89
+ 1652 17
= 8661 132
imp 8662 89
all 8663
imp 8664 89
imp 8665 89
imp 8660 8666
imp 8667 89
imp 8656 8668
imp 8669 89
imp 8652 8670
imp 8671 89
imp 8651 432
= 7 1181
imp 8674 89
all 8675
imp 8676 89
+ 1652 5
= 8678 117
imp 8679 89
all 8680
imp 8681 89
imp 8682 89
imp 8677 8683
imp 8684 89
imp 8656 8685
imp 8686 89
imp 8673 8687
imp 8688 89
+ 132 6641
= 6782 8690
imp 8691 89
all 8692
imp 8693 89
imp 8694 89
all 8695
imp 8696 89
imp 8697 109
imp 109 8697
imp 8699 89
imp 8698 8700
imp 8701 89
imp 8689 8702
imp 8672 8703
all 8704
all 8705
all 8706
spec 770 17 1110
spec 8707 117 8708
spec 8650 0 8709
spec 8592 5 8710
spec 8550 1 8711
mp 784 8712 1110
mp 8476 8713 1110
mp 8513 1110 1110
intro 8715
intro 8716
mp 8516 8714 8717
intro 8718
dne 8719
= 258 132
imp 8721 89
all 8722
imp 8723 89
= 333 5
imp 8725 89
all 8726
imp 8727 89
= 8435 8536
imp 8729 89
all 8730
imp 8731 89
imp 8732 89
all 8733
imp 8734 89
imp 8728 8735
spec 356 17 1110
spec 8736 117 8737
mp 8724 8738 1110
mp 8512 8720 8739
subst 569 1 0 8505 8740
mp 431 1110 8741
intro 8742
gen 8743
mp 8478 8483 8744
intro 8745
dne 8746
intro 8747
mp 810 8464 8748
intro 8749
intro 8750
gen 8751
gen 8752
gen 8753
mp 817 8407 8754
intro 8755
= 0 0
imp 431 8757
+ 70 0
= 8759 0
imp 8760 89
all 8761
imp 8762 89
imp 8763 89
imp 437 8764
imp 8765 89
imp 437 8766
imp 8767 89
imp 8758 8768
imp 8769 89
= 773 0
imp 8771 89
all 8772
imp 8773 89
imp 8774 89
imp 678 8775
imp 8776 89
imp 413 8777
imp 8778 89
imp 490 8779
imp 8780 89
imp 8476 109
imp 8781 8782
imp 8484 431
+ 333 17
= 8785 0
imp 8786 89
all 8787
imp 8788 89
imp 8789 89
imp 8246 8790
imp 8791 89
imp 8489 8792
imp 8793 89
imp 8784 8794
imp 8795 89
imp 8501 109
imp 8796 8797
all 8798
all 8783
all 8800
spec 789 0 1110
spec 8801 5 8802
spec 8799 1 8803
spec 8783 0 8804
mp 801 8805 1110
refl 0
law 8807
intro 8808
mp 8758 1110 8809
mp 437 1110 1110
* 5 0
+ 8812 0
= 8813 0
spec 8761 0 1110
* 17 0
+ 8816 0
= 8817 1
+ 0 0
add0 0
law 8820
= 8817 6578
mul0 5
law 8823
refl 8813
law 8825
subst 8822 8812 0 8824 8826
subst 8818 8819 0 8821 8827
mp 8814 8815 8828
intro 8829
mp 8763 8811 8830
intro 8831
intro 8832
mp 8767 8810 8833
intro 8834
mp 8770 8806 8835
intro 8836
gen 8837
gen 8838
mp 804 8756 8839
intro 8840
imp 407 89
imp 8522 775
imp 8843 89
= 8785 297
imp 8845 89
all 8846
imp 8847 89
imp 8848 89
imp 8246 8849
imp 8850 89
= 117 17
imp 552 8846
imp 8853 89
imp 8852 89
imp 109 8855
= 527 297
imp 8857 89
all 8858
imp 8859 89
+ 331 117
= 8861 297
imp 8862 89
imp 8860 8863
imp 8864 89
+ 528 1
= 8866 748
imp 8867 89
all 8868
imp 8869 89
+ 6715 132
= 8871 748
imp 8872 89
imp 8870 8873
imp 8874 89
+ 298 1
= 8876 748
imp 8877 89
imp 8620 8878
imp 8879 89
= 132 1
imp 8881 89
imp 37 8882
imp 8883 89
imp 8880 8884
imp 8875 8885
s 748
+ 8887 1
= 8888 1181
imp 8889 89
all 8890
imp 8891 89
+ 6445 297
= 8893 1181
imp 8894 89
imp 8892 8895
imp 8896 89
+ 749 1
= 8898 1181
imp 8899 89
imp 8677 8900
imp 8901 89
= 297 1
imp 8903 89
imp 568 8904
imp 8905 89
imp 8902 8906
imp 8897 8907
all 8908
= 548 1172
imp 8910 89
all 8911
imp 8912 89
* 1181 132
+ 8914 17
= 8915 1172
imp 8916 89
imp 8913 8917
imp 8918 89
= 7 1172
imp 8920 89
all 8921
imp 8922 89
+ 1651 1
= 8924 1172
imp 8925 89
imp 8923 8926
imp 8927 89
= 132 5
imp 8929 570
imp 8930 89
imp 8928 8931
imp 8919 8932
all 8933
all 8934
= 548 1193
imp 8936 89
all 8937
imp 8938 89
* 1172 117
+ 8940 17
= 8941 1193
imp 8942 89
imp 8939 8943
imp 8944 89
= 7 1193
imp 8946 89
all 8947
imp 8948 89
+ 6639 1
= 8950 1193
imp 8951 89
imp 8949 8952
imp 8953 89
imp 8954 572
imp 8945 8955
all 8956
all 8957
all 8958
= 554 1607
imp 8960 89
imp 552 8961
imp 8962 89
= 563 1607
imp 8964 89
imp 562 8965
imp 8966 89
imp 8967 572
imp 8963 8968
all 8969
all 8970
all 8971
all 8972
spec 579 297 1110
spec 8973 132 8974
spec 8959 5 8975
spec 8935 117 8976
spec 8909 1 8977
spec 8886 17 8978
mp 8865 8979 1110
mp 8854 8980 1110
mp 8852 1110 1110
intro 8982
intro 8983
mp 8856 8981 8984
intro 8985
dne 8986
intro 8987
mp 552 1110 1110
mp 8845 8989 1110
intro 8990
mp 8854 8988 8991
mp 8852 1110 8992
intro 8993
gen 8994
mp 8847 1110 8995
intro 8996
dne 8997
intro 8998
mp 8848 1110 1110
intro 9000
intro 9001
mp 8850 1110 9002
intro 9003
dne 9004
mp 8848 8999 9005
intro 9006
mp 8246 1110 1110
intro 9008
intro 9009
mp 8850 1110 9010
intro 9011
dne 9012
mp 8246 9007 9013
intro 9014
= 5 132
imp 8484 9016
imp 8489 8851
imp 9018 89
imp 9017 9019
mp 9018 1110 1110
intro 9021
intro 9022
mp 9020 1110 9023
intro 9024
dne 9025
= 0 117
imp 9027 89
= 2 132
imp 9029 89
all 9030
imp 9031 89
imp 1555 362
imp 102 9033
spec 215 0 1110
spec 9034 117 9035
spec 102 117 1110
mp 9032 9036 9037
subst 196 0 117 1110 8808
mp 8484 1110 9039
intro 9040
mp 9028 9038 9041
mp 8489 9026 9042
mp 8851 9015 9043
intro 9044
mp 8522 1110 1110
mp 774 9046 1110
intro 9047
mp 8844 9045 9048
mp 37 1110 9049
intro 9050
gen 9051
mp 776 1110 9052
intro 9053
dne 9054
intro 9055
mp 777 1110 1110
intro 9057
intro 9058
mp 779 1110 9059
intro 9060
dne 9061
mp 777 9056 9062
intro 9063
mp 678 1110 1110
intro 9065
intro 9066
mp 779 1110 9067
intro 9068
dne 9069
mp 678 9064 9070
intro 9071
mp 781 1110 1110
intro 9073
intro 9074
mp 783 1110 9075
intro 9076
dne 9077
= 0 17
imp 9079 89
spec 9034 17 9035
mp 8382 9081 8386
subst 196 0 17 1110 8808
mp 407 1110 9083
intro 9084
mp 9080 9082 9085
mp 413 9078 9086
mp 780 9072 9087
mp 109 1110 9088
intro 9089
mp 409 1110 1110
intro 9091
intro 9092
mp 424 1110 9093
intro 9094
dne 9095
mp 407 9096 1110
subst 463 1 117 9097 8185
mp 772 1110 1110
intro 9099
intro 9100
mp 783 1110 9101
intro 9102
dne 9103
mp 407 9104 1110
subst 569 117 1 9098 9105
mp 109 1110 9106
intro 9107
mp 8842 9090 9108
intro 9109
dne 9110
intro 9111
intro 9112
gen 9113
gen 9114
gen 9115
gen 9116
mp 790 8841 9117
intro 9118
imp 712 89
= 6763 6621
imp 9121 89
all 9122
imp 9123 89
imp 9124 89
all 9125
imp 9126 89
= 548 748
imp 9128 89
all 9129
imp 9130 89
imp 8620 569
imp 9131 9132
imp 9127 9133
imp 8677 109
imp 8660 9135
imp 6658 9136
all 9137
spec 683 132 1110
spec 9138 5 9139
spec 9134 1 9140
= 750 970
imp 9142 89
all 9143
imp 9144 89
imp 9145 89
all 9146
imp 9147 89
+ 297 751
= 969 9149
imp 9150 89
all 9151
imp 9152 89
imp 9153 89
all 9154
imp 9155 89
+ 748 1652
= 6763 9157
imp 9158 89
all 9159
imp 9160 89
imp 9161 89
all 9162
imp 9163 89
= 6704 6621
imp 9165 89
all 9166
imp 9167 89
imp 9168 89
all 9169
imp 9170 89
imp 9171 9127
imp 9164 9172
= 6782 6651
imp 9174 89
all 9175
imp 9176 89
imp 9177 89
all 9178
imp 9179 89
imp 6658 9180
imp 6789 9181
all 9182
spec 6699 5 6700
spec 9183 117 9184
spec 9173 1 9185
imp 8593 4129
= 8621 297
imp 9188 89
all 9189
imp 9190 89
imp 9191 89
imp 8620 9192
imp 9193 89
imp 8599 9194
imp 9195 89
imp 9187 9196
imp 9197 89
+ 17 1651
= 9199 9157
imp 9200 89
all 9201
imp 9202 89
imp 9203 89
all 9204
imp 9205 89
imp 9198 9206
spec 8345 132 8346
spec 9207 5 9208
mp 734 9209 1110
mp 9156 9186 9210
+ 297 1651
= 9212 6621
imp 9213 89
all 9214
imp 9215 89
imp 9216 89
all 9217
imp 9218 89
imp 9219 9171
imp 6712 9220
= 6725 6651
imp 9222 89
all 9223
imp 9224 89
imp 9225 89
all 9226
imp 9227 89
imp 6658 9228
imp 6732 9229
all 9230
spec 6699 117 6700
spec 9231 17 9232
spec 9221 1 9233
mp 759 9234 1110
+ 17 749
= 9236 752
imp 9237 89
all 9238
imp 9239 89
imp 9240 89
all 9241
imp 9242 89
+ 117 1651
= 9244 6621
imp 9245 89
all 9246
imp 9247 89
imp 9248 89
all 9249
imp 9250 89
= 9199 6764
imp 9252 89
all 9253
imp 9254 89
imp 9255 89
all 9256
imp 9257 89
imp 9251 9258
+ 17 6639
= 9260 6642
imp 9261 89
all 9262
imp 9263 89
imp 9264 89
all 9265
imp 9266 89
imp 6658 9267
all 9268
spec 353 132 1110
spec 9269 1 9270
spec 9259 17 9271
imp 8593 408
= 8621 132
imp 9274 89
all 9275
imp 9276 89
imp 9277 89
imp 8620 9278
imp 9279 89
imp 8599 9280
imp 9281 89
imp 9273 9282
imp 9283 89
= 9199 6705
imp 9285 89
all 9286
imp 9287 89
imp 9288 89
all 9289
imp 9290 89
imp 9284 9291
spec 6523 132 6524
spec 9292 1 9293
mp 747 9294 1110
mp 9243 9272 9295
mp 8294 9235 9296
mp 9148 9211 9297
mp 977 9141 9298
mp 731 1110 1110
intro 9300
intro 9301
mp 733 1110 9302
intro 9303
dne 9304
= 0 132
imp 9306 89
= 2 297
imp 9308 89
all 9309
imp 9310 89
spec 9034 132 9035
spec 102 132 1110
mp 9311 9312 9313
subst 196 0 132 1110 8808
mp 712 1110 9315
intro 9316
mp 9307 9314 9317
mp 718 9305 9318
mp 722 1110 1110
intro 9320
intro 9321
mp 729 9319 9322
intro 9323
dne 9324
mp 722 9299 9325
mp 744 1110 1110
intro 9327
intro 9328
mp 746 1110 9329
intro 9330
dne 9331
mp 718 9332 9318
mp 562 1110 1110
intro 9334
intro 9335
mp 742 9333 9336
intro 9337
dne 9338
mp 562 9326 9339
mp 109 1110 9340
intro 9341
mp 735 1110 1110
intro 9343
intro 9344
mp 746 1110 9345
intro 9346
dne 9347
mp 712 9348 1110
subst 463 1 17 9349 8185
+ 297 695
+ 132 48
= 9351 9352
imp 9353 89
all 9354
imp 9355 89
imp 9356 89
all 9357
imp 9358 89
imp 9359 8852
imp 8852 9359
imp 9361 89
imp 9360 9362
+ 748 695
= 9364 697
imp 9365 89
all 9366
imp 9367 89
imp 9368 89
all 9369
imp 9370 89
imp 9371 8881
imp 8881 9371
imp 9373 89
imp 9372 9374
imp 9375 89
spec 710 117 1110
spec 9376 17 9377
mp 9360 1110 1110
intro 9379
intro 9380
mp 9363 9378 9381
intro 9382
dne 9383
+ 748 69
+ 297 70
= 9385 9386
imp 9387 89
all 9388
imp 9389 89
imp 9390 89
all 9391
imp 9392 89
subst 9393 132 0 1110 1110
mp 9359 9384 9394
subst 8881 17 1 9350 9395
mp 714 1110 1110
intro 9397
intro 9398
mp 733 1110 9399
intro 9400
dne 9401
mp 712 9402 1110
subst 569 117 1 9396 9403
mp 109 1110 9404
intro 9405
mp 9120 9342 9406
intro 9407
dne 9408
intro 9409
mp 760 1110 9410
= 969 752
imp 9412 89
all 9413
imp 9414 89
imp 9415 89
all 9416
imp 9417 89
= 750 8280
imp 9419 89
all 9420
imp 9421 89
imp 9422 89
all 9423
imp 9424 89
= 6704 8634
imp 9426 89
all 9427
imp 9428 89
imp 9429 89
all 9430
imp 9431 89
imp 9127 9171
imp 9432 9433
spec 9231 5 9232
spec 9434 17 9435
= 9199 8634
imp 9437 89
all 9438
imp 9439 89
imp 9440 89
all 9441
imp 9442 89
imp 9127 9443
spec 9269 5 9270
spec 9444 117 9445
mp 9156 9446 9210
mp 9425 9436 9447
subst 432 5 1 1110 5106
subst 9291 1 5 9449 9295
mp 9418 9448 9450
intro 9451
mp 761 9411 9452
intro 9453
intro 9454
intro 9455
gen 9456
gen 9457
gen 9458
gen 9459
gen 9460
mp 771 9119 9461
intro 9462
* 0 17
+ 132 9464
= 9465 1
= 696 1
= 696 118
spec 49 1 1110
refl 697
law 9470
subst 9468 48 0 9469 9471
subst 9467 7342 17 7411 9472
subst 9466 697 17 9473 1110
= 1 9465
add0 117
law 9476
= 9465 133
spec 49 5 1110
refl 696
law 9480
subst 9478 695 0 9479 9481
subst 9466 7332 117 9477 9482
subst 9475 696 117 9483 9481
subst 8881 696 17 9474 9484
mp 8852 1110 9485
intro 9486
gen 9487
mp 700 1110 9488
intro 9489
dne 9490
mp 37 1110 9491
intro 9492
gen 9493
mp 703 1110 9494
intro 9495
dne 9496
intro 9497
mp 705 1110 9498
+ 132 695
= 9500 697
imp 9501 89
all 9502
imp 9503 89
imp 9504 89
all 9505
imp 9506 89
+ 17 695
= 9508 697
imp 9509 89
all 9510
imp 9511 89
imp 9512 89
all 9513
imp 9514 89
spec 693 0 1110
spec 9515 5 9516
subst 9507 5 1 1110 9517
intro 9518
mp 706 9499 9519
intro 9520
gen 9521
gen 9522
mp 711 9463 9523
intro 9524
+ 5 8816
+ 5 70
= 9526 9527
imp 9528 89
all 9529
imp 9530 89
spec 690 0 1110
+ 1 8812
= 9533 9533
spec 9529 0 1110
refl 9533
law 9536
mp 9534 9535 9537
intro 9538
mp 9531 9532 9539
intro 9540
gen 9541
gen 9542
mp 694 9525 9543
intro 9544
imp 7436 569
imp 126 9546
spec 219 5 1110
spec 9547 1 9548
+ 5 132
= 548 9550
imp 9551 89
all 9552
imp 9553 89
imp 9554 126
imp 324 9555
+ 5 297
= 174 9557
imp 9558 89
all 9559
imp 9560 89
imp 9561 113
imp 977 9562
all 9563
spec 673 17 1110
spec 9564 5 9565
spec 9556 1 9566
mp 341 9567 1110
= 118 665
imp 9569 89
all 9570
imp 9571 89
all 3758
imp 9573 89
= 548 5
imp 9575 89
all 9576
imp 9577 89
imp 9574 9578
imp 8522 9579
= 527 17
imp 9581 89
all 9582
imp 9583 89
imp 113 8370
imp 9584 9585
all 9586
spec 130 6 1110
spec 9587 17 9588
spec 9580 42 9589
mp 678 9590 1110
spec 9570 1 1110
mp 4723 9592 5472
intro 9593
mp 9572 9591 9594
mp 669 9568 9595
mp 113 9549 9596
= 7 619
imp 9598 89
all 9599
imp 9600 89
= 174 9550
imp 9602 89
all 9603
imp 9604 89
imp 9605 113
imp 317 9606
spec 9564 1 9565
spec 9607 5 9608
+ 132 300
= 8435 9610
imp 9611 89
all 9612
imp 9613 89
imp 9614 89
all 9615
imp 9616 89
imp 324 9617
= 9236 8280
imp 9619 89
all 9620
imp 9621 89
imp 9622 89
all 9623
imp 9624 89
imp 977 9625
all 9626
spec 353 17 1110
spec 9627 5 9628
spec 9618 1 9629
mp 341 9630 1110
mp 350 9609 9631
= 118 619
imp 9633 89
all 9634
imp 9635 89
imp 9574 191
imp 8246 9637
imp 113 9578
imp 8242 9639
all 9640
spec 130 198 1110
spec 9641 17 9642
spec 9638 4716 9643
mp 392 9644 1110
= 18 4716
spec 9634 5 1110
spec 5470 5 5471
mp 9646 9647 9648
intro 9649
mp 9636 9645 9650
mp 9601 9632 9651
mp 209 9597 9652
intro 9653
intro 9654
intro 9655
gen 9656
gen 9657
gen 9658
mp 684 9545 9659
intro 9660
= 174 17
imp 9662 89
all 9663
imp 9664 89
spec 186 5 1110
+ 665 1
= 9667 17
imp 9668 89
all 9669
imp 9670 89
= 548 617
imp 9672 89
all 9673
imp 9674 89
+ 617 1
= 9676 5
imp 9677 89
all 9678
imp 9679 89
imp 9680 9578
imp 9675 9681
spec 9587 42 9588
spec 9682 5 9683
mp 669 9684 1110
imp 191 9680
imp 317 9686
+ 17 297
+ 9688 1
= 9689 5
imp 9690 89
all 9691
imp 9692 89
imp 191 9693
imp 977 9694
all 9695
spec 663 17 1110
spec 9696 1 9697
spec 9687 5 9698
mp 350 9699 9631
imp 7433 392
spec 524 5 1110
spec 9701 1 9702
mp 205 9703 1110
mp 441 9700 9704
mp 9671 9685 9705
mp 9665 9666 9706
intro 9707
dne 9708
intro 9709
intro 9710
gen 9711
gen 9712
gen 9713
mp 674 9661 9714
intro 9715
= 25 173
imp 9717 89
all 9718
imp 9719 89
= 118 370
imp 9721 89
all 9722
imp 9723 89
imp 9578 126
imp 9724 9725
= 133 17
imp 9727 89
all 9728
imp 9729 89
imp 113 9574
imp 9730 9731
all 9732
spec 130 5 1110
spec 9733 6 9734
spec 9726 1 9735
spec 107 5 1110
mp 9720 9736 9737
mp 191 9738 1110
= 7752 17
imp 9740 89
all 9741
imp 9742 89
= 164 17
imp 9744 89
all 9745
imp 9746 89
= 7752 140
imp 9748 89
all 9749
imp 9750 89
+ 132 297
+ 9752 1
= 9753 138
imp 9754 89
all 9755
imp 9756 89
= 139 5
imp 9758 89
all 9759
imp 9760 89
= 9753 5
imp 9762 89
all 9763
imp 9764 89
imp 9761 9765
imp 9757 9766
+ 297 748
+ 9768 1
= 9769 17
imp 9770 89
all 9771
imp 9772 89
= 9769 5
imp 9774 89
all 9775
imp 9776 89
imp 113 9777
imp 9773 9778
all 9779
spec 130 619 1110
spec 9780 25 9781
spec 9767 5 9782
= 118 117
imp 9784 89
all 9785
imp 9786 89
= 133 132
imp 9788 89
all 9789
imp 9790 89
= 4143 5
imp 9792 89
all 9793
imp 9794 89
= 9753 3781
imp 9796 89
all 9797
imp 9798 89
imp 9795 9799
imp 9791 9800
= 4143 297
imp 9802 89
all 9803
imp 9804 89
+ 7500 1
= 9806 3816
imp 9807 89
all 9808
imp 9809 89
imp 113 9810
imp 9805 9811
all 9812
= 1635 117
imp 9814 89
all 9815
imp 9816 89
+ 748 17
+ 9818 1
= 9819 140
imp 9820 89
all 9821
imp 9822 89
imp 113 9823
imp 9817 9824
all 9825
all 9826
spec 149 17 1110
spec 9827 17 9828
spec 9813 117 9829
spec 9801 1 9830
spec 97 17 1110
mp 9787 9831 9832
= 300 5
imp 9834 89
all 9835
imp 9836 89
imp 197 9795
imp 9837 9838
spec 615 117 1110
spec 9839 1 9840
+ 138 300
= 299 9842
imp 9843 89
all 9844
imp 9845 89
imp 9846 89
all 9847
imp 9848 89
imp 9849 8728
imp 8728 9849
imp 9851 89
imp 9850 9852
+ 7500 751
= 750 9854
imp 9855 89
all 9856
imp 9857 89
imp 9858 89
all 9859
imp 9860 89
imp 9861 9837
imp 9837 9861
imp 9863 89
imp 9862 9864
imp 9865 89
+ 638 1652
= 9244 9867
imp 9868 89
all 9869
imp 9870 89
imp 9871 89
all 9872
imp 9873 89
= 751 5
imp 9875 89
all 9876
imp 9877 89
imp 9874 9878
imp 9878 9874
imp 9880 89
imp 9879 9881
imp 9882 89
all 9883
spec 653 117 1110
spec 9884 17 9885
spec 9866 1 9886
mp 9850 1110 1110
intro 9888
intro 9889
mp 9853 9887 9890
intro 9891
dne 9892
subst 9148 5 25 5104 1110
mp 9849 9893 9894
mp 8728 9841 9895
mp 197 9896 1110
mp 9574 9833 9897
mp 9751 9783 9898
= 140 1
imp 9900 9761
spec 115 25 1110
spec 9901 5 9902
mp 110 9903 1110
mp 9747 9899 9904
intro 9905
= 117 1
imp 9907 89
imp 8370 9908
spec 194 17 1110
spec 9909 5 9910
mp 8242 9911 1110
= 7332 1
= 7332 118
subst 463 1 0 1110 8185
subst 9914 0 1 9915 7413
subst 9913 25 5 1110 9916
subst 9907 7342 5 9917 7414
mp 37 9912 9918
intro 9919
mp 197 9906 9920
mp 9743 1110 9921
intro 9922
gen 9923
mp 112 9739 9924
intro 9925
dne 9926
intro 9927
intro 9928
gen 9929
gen 9930
gen 9931
mp 664 9716 9932
intro 9933
imp 8735 8728
spec 295 17 1110
spec 9935 1 9936
+ 638 331
+ 7332 333
= 9938 9939
imp 9940 89
all 9941
imp 9942 89
imp 9943 89
all 9944
imp 9945 89
+ 619 298
+ 7342 300
= 9947 9948
imp 9949 89
all 9950
imp 9951 89
imp 9952 89
all 9953
imp 9954 89
= 309 8536
imp 9956 89
all 9957
imp 9958 89
imp 9959 89
all 9960
imp 9961 89
imp 9955 9962
+ 617 749
+ 619 751
= 9964 9965
imp 9966 89
all 9967
imp 9968 89
imp 9969 89
all 9970
imp 9971 89
imp 9972 8287
all 9973
+ 617 1651
+ 619 1652
= 9975 9976
imp 9977 89
all 9978
imp 9979 89
imp 9980 89
all 9981
imp 9982 89
imp 9983 6771
all 9984
all 9985
spec 631 17 1110
spec 9986 1 9987
spec 9974 0 9988
spec 9963 5 9989
+ 3809 298
= 9991 310
imp 9992 89
all 9993
imp 9994 89
imp 9995 89
all 9996
imp 9997 89
spec 9618 8 9629
mp 646 9999 1110
subst 9617 8 8 4349 10000
subst 9998 5 7372 7378 10001
mp 9946 9990 10002
mp 8423 9937 10003
intro 10004
mp 647 1110 10005
= 9938 343
imp 10007 89
all 10008
imp 10009 89
imp 10010 89
all 10011
imp 10012 89
+ 3809 300
= 8435 10014
imp 10015 89
all 10016
imp 10017 89
imp 10018 89
all 10019
imp 10020 89
imp 9998 10021
spec 9627 8 9628
spec 10022 5 10023
+ 7363 300
= 8435 10025
imp 10026 89
all 10027
imp 10028 89
imp 10029 89
all 10030
imp 10031 89
imp 9962 9955
imp 8287 9972
all 10034
imp 6771 9983
all 10036
all 10037
spec 636 17 1110
spec 10038 1 10039
spec 10035 0 10040
spec 10033 5 10041
spec 8736 1 8737
mp 270 10043 1110
mp 8423 10042 10044
subst 10032 8 8 4349 10045
subst 9998 7372 5 7375 10046
mp 10013 10024 10047
intro 10048
mp 648 10006 10049
intro 10050
gen 10051
gen 10052
gen 10053
mp 654 9934 10054
intro 10055
+ 7835 749
+ 7736 751
= 10057 10058
imp 10059 89
all 10060
imp 10061 89
imp 10062 89
all 10063
imp 10064 89
+ 132 748
+ 10066 1651
+ 9752 1652
= 10067 10068
imp 10069 89
all 10070
imp 10071 89
imp 10072 89
all 10073
imp 10074 89
= 7858 10058
imp 10076 89
all 10077
imp 10078 89
spec 10073 5 1110
spec 10077 1 1110
= 7858 1
= 1 7763
= 7763 1
subst 10084 7735 7731 7762 7767
subst 10083 620 7731 10085 7766
subst 7923 7731 620 10086 7928
subst 7934 299 301 1110 7936
subst 7920 7902 620 10087 10088
= 1 7919
subst 10090 7901 7808 7938 7936
subst 10082 7834 7808 7857 7862
subst 10082 7808 7901 10091 10092
subst 10082 7901 620 10089 10093
mp 621 10081 10094
intro 10095
mp 10079 10080 10096
intro 10097
mp 10075 1110 10098
intro 10099
gen 10100
mp 304 1110 10101
intro 10102
dne 10103
mp 10065 1110 10104
intro 10105
gen 10106
mp 307 1110 10107
intro 10108
dne 10109
intro 10110
gen 10111
gen 10112
gen 10113
gen 10114
mp 637 10056 10115
intro 10116
subst 10084 7731 7902 7929 10085
subst 10082 620 7902 10118 1110
= 1 7858
subst 10120 618 7808 10092 7861
subst 7920 7808 618 10121 7938
subst 7920 618 7902 10119 10122
mp 7903 7918 10123
mp 302 7900 10124
intro 10125
mp 7898 7899 10126
intro 10127
mp 6712 1110 10128
intro 10129
gen 10130
mp 623 1110 10131
intro 10132
dne 10133
mp 759 1110 10134
intro 10135
gen 10136
mp 626 1110 10137
intro 10138
dne 10139
intro 10140
gen 10141
gen 10142
gen 10143
gen 10144
mp 632 10117 10145
intro 10146
+ 153 1
= 10148 17
imp 10149 89
all 10150
imp 10151 89
= 118 153
imp 10153 89
all 10154
imp 10155 89
= 133 151
imp 10157 89
all 10158
imp 10159 89
= 152 5
imp 10161 89
all 10162
imp 10163 89
imp 10164 9574
imp 10160 10165
= 4143 17
imp 10167 89
all 10168
imp 10169 89
imp 113 9795
imp 10170 10171
all 10172
spec 130 17 1110
spec 10173 70 10174
spec 10166 5 10175
= 133 331
imp 10177 89
all 10178
imp 10179 89
imp 362 10180
spec 611 17 1110
spec 10181 1 10182
spec 9034 1 9035
spec 102 1 1110
mp 102 10184 10185
subst 196 0 1 1110 8808
mp 196 1110 10187
intro 10188
mp 1555 10186 10189
mp 362 10183 10190
mp 10156 10176 10191
= 153 1
imp 10193 10164
spec 115 70 1110
spec 10194 5 10195
mp 290 10196 1110
mp 10152 10192 10197
intro 10198
mul0 17
law 10200
= 153 258
refl 70
law 10203
subst 10202 1 0 1110 10204
subst 10193 8816 0 10201 10205
subst 6032 70 5 1110 10204
subst 569 70 0 10206 10207
mp 431 1110 10208
intro 10209
mp 197 10199 10210
mp 122 1110 10211
intro 10212
gen 10213
mp 292 1110 10214
intro 10215
dne 10216
intro 10217
intro 10218
gen 10219
gen 10220
mp 616 10147 10221
intro 10222
* 17 51
+ 10224 1
= 10225 69
imp 10226 89
all 10227
imp 10228 89
= 25 10224
imp 10230 89
all 10231
imp 10232 89
* 117 51
= 118 10234
imp 10235 89
all 10236
imp 10237 89
+ 10234 1
= 10239 5
imp 10240 89
all 10241
imp 10242 89
imp 10243 126
imp 10238 10244
* 5 51
spec 9733 10246 9734
spec 10245 59 10247
= 5 10246
imp 569 126
spec 115 5 1110
spec 10250 10246 10251
= 1 10224
spec 53 5 1110
refl 10246
law 10255
subst 10253 10246 5 10254 10256
mp 10249 10252 10257
mp 10233 10248 10258
= 25 17
imp 10260 89
all 10261
imp 10262 89
= 10239 153
imp 10264 89
all 10265
imp 10266 89
imp 362 10267
imp 9787 10268
= 152 331
imp 10270 89
all 10271
imp 10272 89
imp 113 10273
imp 9791 10274
all 10275
= 4143 117
imp 10277 89
all 10278
imp 10279 89
+ 6715 1
= 10281 153
imp 10282 89
all 10283
imp 10284 89
imp 113 10285
imp 10280 10286
all 10287
all 10288
spec 162 5 1110
spec 10289 5 10290
spec 10276 51 10291
spec 10269 1 10292
spec 97 5 1110
mp 10263 10293 10294
mp 362 10295 1110
mp 10229 10259 10296
intro 10297
gen 10298
gen 10299
mp 612 10223 10300
intro 10301
= 10148 132
imp 10303 89
imp 494 10304
imp 10305 89
imp 10306 89
all 10307
imp 10308 89
imp 413 10309
imp 10310 89
imp 8465 10311
imp 10312 89
imp 10313 89
all 10314
= 393 297
imp 10316 89
imp 392 10317
imp 10318 89
imp 10319 89
all 10320
imp 10321 89
imp 437 10322
imp 10323 89
imp 513 10324
imp 10325 89
imp 10326 89
all 10327
imp 10328 89
spec 521 17 1110
spec 10329 5 10330
= 332 8448
imp 10332 89
all 10333
imp 10334 89
imp 10335 89
all 10336
imp 10337 89
spec 10336 1 1110
+ 117 8816
= 9527 10340
spec 596 0 1110
= 281 1
+ 153 17
= 10344 1
* 117 0
+ 132 10346
= 1 10347
= 10347 1
= 10347 133
refl 10340
law 10351
subst 10350 8816 0 10201 10352
subst 10349 7332 117 9477 10353
subst 10348 10340 117 10354 10352
= 152 297
imp 10356 89
imp 562 10357
imp 10358 89
imp 10359 89
all 10360
imp 10361 89
imp 8489 10362
imp 10363 89
imp 8784 10364
imp 10365 89
imp 8484 4129
= 8490 297
imp 10368 89
all 10369
imp 10370 89
imp 10371 89
imp 494 10372
imp 10373 89
imp 8489 10374
imp 10375 89
imp 10367 10376
imp 10377 89
imp 10378 10303
imp 10366 10379
imp 712 431
= 10281 748
imp 10382 89
imp 8620 10383
imp 10384 89
imp 10385 89
all 10386
imp 10387 89
imp 718 10388
imp 10389 89
imp 10381 10390
imp 10391 89
imp 712 8323
= 736 748
imp 10394 89
all 10395
imp 10396 89
imp 10397 89
imp 562 10398
imp 10399 89
imp 718 10400
imp 10401 89
imp 10393 10402
imp 10403 89
imp 10404 564
imp 10392 10405
all 10406
= 496 1181
imp 10408 89
imp 494 10409
imp 10410 89
imp 10411 89
all 10412
imp 10413 89
imp 413 10414
imp 10415 89
imp 490 10416
imp 10417 89
= 1 748
imp 407 10419
= 414 1181
imp 10421 89
all 10422
imp 10423 89
imp 10424 89
imp 392 10425
imp 10426 89
imp 413 10427
imp 10428 89
imp 10420 10429
imp 10430 89
= 393 748
imp 10431 10432
imp 10418 10433
all 10434
all 10435
spec 592 117 1110
spec 10436 17 10437
spec 10407 1 10438
spec 10380 5 10439
mp 10313 10440 1110
mp 784 10441 1110
subst 10345 117 10340 10355 10442
+ 4650 5
= 1 10344
= 10344 42
refl 442
law 10447
subst 10446 70 4650 5401 10448
subst 10445 442 10444 10449 10448
+ 5 4650
spec 4723 4650 4724
= 281 25
refl 9527
law 10454
subst 10453 70 4650 5401 10455
subst 10343 10451 10444 10452 10456
subst 10343 10444 442 10450 10457
subst 10343 442 10340 10443 10458
mp 10341 10342 10459
intro 10460
mp 598 10339 10461
intro 10462
mp 10338 1110 10463
intro 10464
gen 10465
mp 10315 10331 10466
intro 10467
dne 10468
intro 10469
gen 10470
gen 10471
gen 10472
mp 605 10302 10473
intro 10474
imp 8484 407
+ 553 1
= 10477 297
imp 10478 89
imp 562 10479
imp 10480 89
imp 10481 89
all 10482
imp 10483 89
imp 8489 10484
imp 10485 89
imp 10476 10486
imp 10487 89
imp 10378 500
imp 10488 10489
imp 8489 10490
imp 10404 567
imp 10392 10492
imp 718 10493
all 10494
imp 10432 89
imp 392 10496
imp 10497 89
imp 10431 10498
imp 10418 10499
imp 413 10500
all 10501
all 10502
spec 586 117 1110
spec 10503 17 10504
spec 10495 5 10505
spec 10491 1 10506
mp 413 10507 9086
mp 507 10508 1110
mp 425 10509 1110
mp 394 1110 1110
intro 10511
intro 10512
mp 396 10510 10513
intro 10514
dne 10515
mp 394 1110 10516
intro 10517
+ 495 5
= 10519 1
spec 3 1 1110
= 10519 13
= 495 1
= 495 4650
refl 69
law 10525
subst 10524 17 0 1110 10526
subst 10523 695 0 9479 10527
refl 393
law 10529
subst 10522 69 0 10528 10530
subst 10520 2 1 10521 10531
subst 10520 1 117 9097 10532
mp 394 1110 10533
intro 10534
mp 8842 10518 10535
intro 10536
dne 10537
intro 10538
intro 10539
gen 10540
gen 10541
gen 10542
gen 10543
mp 593 10475 10544
intro 10545
mp 504 1110 1110
intro 10547
intro 10548
mp 506 1110 10549
intro 10550
dne 10551
mp 413 10552 1110
= 10519 132
imp 10554 89
imp 8246 10555
imp 10556 89
+ 6339 1
= 10558 748
imp 10559 89
imp 8620 10560
imp 10561 89
= 5 17
imp 10563 89
imp 9907 10564
+ 553 5
= 10566 297
imp 10567 89
imp 722 10568
imp 10569 89
+ 6339 17
= 10571 748
imp 10572 89
imp 9131 10573
imp 10574 89
imp 8880 8931
imp 10575 10576
= 527 1181
imp 10578 89
all 10579
imp 10580 89
* 748 297
+ 10582 117
= 10583 1181
imp 10584 89
imp 10581 10585
imp 10586 89
= 297 5
imp 10588 9908
imp 10589 89
imp 8902 10590
imp 10587 10591
all 10592
* 1181 748
+ 10594 17
= 10595 1172
imp 10596 89
imp 8913 10597
imp 10598 89
= 748 5
imp 10600 570
imp 10601 89
imp 8928 10602
imp 10599 10603
all 10604
all 10605
spec 8959 117 8975
spec 10606 5 10607
spec 10593 1 10608
spec 10577 17 10609
mp 10570 10610 1110
mp 8854 10611 1110
mp 10563 1110 1110
intro 10613
intro 10614
mp 10565 10612 10615
intro 10616
dne 10617
subst 10562 5 17 10618 1110
intro 10619
mp 8854 10620 8991
mp 558 1110 10621
intro 10622
gen 10623
mp 8847 1110 10624
intro 10625
dne 10626
intro 10627
mp 8848 10628 9005
intro 10629
mp 8246 10630 9013
intro 10631
mp 8489 9026 1110
mp 8851 10632 10633
intro 10634
mp 497 1110 1110
intro 10636
intro 10637
mp 499 1110 10638
intro 10639
dne 10640
mp 497 10635 10641
intro 10642
mp 494 1110 1110
intro 10644
intro 10645
mp 499 1110 10646
intro 10647
dne 10648
mp 494 10643 10649
intro 10650
mp 500 10651 1110
mp 10557 1110 10652
intro 10653
gen 10654
mp 502 10553 10655
intro 10656
dne 10657
intro 10658
intro 10659
intro 10660
gen 10661
gen 10662
gen 10663
gen 10664
mp 587 10546 10665
intro 10666
= 297 198
imp 10668 89
all 10669
spec 363 132 1110
spec 8372 132 8377
mp 8362 10672 8387
intro 8989
intro 10674
mp 557 1110 10675
intro 10676
dne 10677
mp 552 10673 10678
mp 718 10671 10679
= 132 17
imp 568 89
imp 10681 10682
imp 10683 89
= 527 6
imp 10685 89
all 10686
imp 10687 89
* 198 132
+ 10689 117
= 10690 748
imp 10691 89
imp 10688 10692
imp 10693 89
* 198 17
+ 10695 5
= 10696 748
imp 10697 89
imp 178 10698
imp 10699 89
= 118 297
imp 10701 89
all 10702
imp 10703 89
= 1635 5
imp 10705 89
all 10706
imp 10707 89
= 8 748
imp 10709 89
all 10710
imp 10711 89
imp 10712 8903
imp 10708 10713
spec 219 132 1110
spec 10714 17 10715
= 548 173
imp 10717 89
all 10718
imp 10719 89
* 6 117
+ 10721 17
= 10722 1181
+ 58 132
= 10724 1181
imp 3759 89
all 10726
imp 10727 89
imp 10725 10728
imp 10723 10729
imp 10720 10730
= 527 370
imp 10732 89
all 10733
imp 10734 89
* 173 5
+ 10736 117
= 10737 1172
* 173 1
+ 10739 297
= 10740 1172
imp 10741 209
imp 10738 10742
imp 10735 10743
all 10744
= 8866 526
imp 10746 89
all 10747
imp 10748 89
* 370 5
+ 10750 132
= 10751 1193
+ 375 17
= 10753 1193
imp 10754 209
imp 10752 10755
imp 10749 10756
all 10757
all 10758
= 534 1607
= 537 1607
imp 10761 209
imp 10760 10762
imp 532 10763
all 10764
all 10765
all 10766
= 534 3380
= 537 3380
imp 10769 209
imp 10768 10770
imp 532 10771
all 10772
all 10773
all 10774
all 10775
spec 546 748 1110
spec 10776 1 10777
spec 10767 5 10778
spec 10759 117 10779
spec 10745 17 10780
spec 10731 132 10781
mp 178 10782 1110
mp 10697 10783 1110
mp 10691 10784 1110
mp 10280 10716 10785
= 8866 173
imp 10787 89
all 10788
imp 10789 89
* 6 297
+ 10791 132
= 10792 1181
+ 58 17
= 10794 1181
imp 10795 10712
imp 10793 10796
imp 10790 10797
= 8888 370
imp 10799 89
all 10800
imp 10801 89
+ 10736 297
= 10803 1172
+ 10739 117
= 10805 1172
imp 10806 209
imp 10804 10807
imp 10802 10808
all 10809
s 1181
+ 10811 1
= 10812 526
imp 10813 89
all 10814
imp 10815 89
+ 10750 748
= 10817 1193
imp 10818 10755
imp 10816 10819
all 10820
all 10821
spec 10767 117 10778
spec 10822 5 10823
spec 10810 132 10824
spec 10798 17 10825
mp 10688 10826 1110
mp 10691 10827 1110
mp 10697 10828 1110
mp 10704 10786 10829
mp 10681 1110 10830
+ 10689 5
= 10690 10832
= 6990 42
imp 10834 10681
= 7062 13
imp 10836 10588
all 10837
spec 46 117 1110
spec 10838 5 10839
spec 10835 10689 10840
= 10792 1
= 1181 1
= 10722 10794
refl 132
law 10845
subst 8323 132 17 10830 10846
refl 10696
law 10848
subst 10844 17 132 10847 10849
= 1 10722
subst 10851 10696 748 1110 10849
subst 10843 10696 10832 10850 10852
subst 10842 748 10832 10853 1110
mp 10833 10841 10854
mp 568 10831 10855
intro 10856
intro 10857
mp 10697 1110 1110
intro 10859
intro 10860
mp 10699 1110 10861
intro 10862
dne 10863
mp 10697 10858 10864
intro 10865
mp 178 1110 1110
intro 10867
intro 10868
mp 10699 1110 10869
intro 10870
dne 10871
mp 178 10866 10872
intro 10873
+ 1456 17
= 10875 1181
imp 10876 89
imp 9578 10877
imp 10878 89
subst 10879 297 198 1110 1110
mp 10700 10874 10880
intro 10881
mp 10691 1110 1110
intro 10883
intro 10884
mp 10693 1110 10885
intro 10886
dne 10887
mp 10691 10882 10888
intro 10889
mp 10688 1110 1110
intro 10891
intro 10892
mp 10693 1110 10893
intro 10894
dne 10895
mp 10688 10890 10896
intro 10897
= 8866 5
imp 10899 89
all 10900
imp 10901 89
+ 6899 132
= 10903 1181
imp 10904 89
imp 10902 10905
imp 10906 89
subst 10907 297 198 1110 1110
mp 10694 10898 10908
mp 10684 1110 10909
intro 10910
gen 10911
mp 10670 10680 10912
intro 10913
dne 10914
intro 10915
intro 10916
gen 10917
gen 10918
gen 10919
gen 10920
gen 10921
gen 10922
mp 580 10667 10923
intro 10924
* 528 17
+ 10926 132
s 10927
+ 10928 1
= 10929 10927
imp 10930 89
all 10931
imp 10932 89
spec 186 534 1110
* 528 5
+ 10935 117
+ 10936 1
= 10937 10927
imp 10938 89
all 10939
imp 10940 89
= 10929 10936
imp 10942 89
all 10943
imp 10944 89
* 8887 117
+ 10946 297
s 10947
+ 10948 1
* 8887 17
+ 10950 132
= 10949 10951
imp 10952 89
all 10953
imp 10954 89
+ 10951 1
= 10956 5
imp 10957 89
all 10958
imp 10959 89
= 10949 5
imp 10961 89
all 10962
imp 10963 89
imp 10960 10964
imp 10955 10965
* 10811 132
+ 10967 748
s 10968
+ 10969 1
= 10970 17
imp 10971 89
all 10972
imp 10973 89
= 10970 5
imp 10975 89
all 10976
imp 10977 89
imp 113 10978
imp 10974 10979
all 10980
s 534
spec 130 10982 1110
spec 10981 537 10983
spec 10966 534 10984
+ 10926 528
+ 10986 1
= 10987 10936
imp 10988 89
all 10989
imp 10990 89
= 10929 10986
imp 10992 89
all 10993
imp 10994 89
+ 10946 8887
= 10949 10996
imp 10997 89
all 10998
imp 10999 89
+ 10996 1
= 11001 5
imp 11002 89
all 11003
imp 11004 89
imp 11005 10964
imp 11000 11006
+ 533 526
spec 10981 11008 10983
spec 11007 537 11009
+ 10926 526
+ 11011 1
= 11012 10986
imp 11013 89
all 11014
imp 11015 89
= 10929 11011
imp 11017 89
all 11018
imp 11019 89
+ 10946 528
= 10949 11021
imp 11022 89
all 11023
imp 11024 89
+ 11021 1
= 11026 5
imp 11027 89
all 11028
imp 11029 89
imp 11030 10964
imp 11025 11031
+ 533 370
spec 10981 11033 10983
spec 11032 11008 11034
= 10982 11033
= 10928 1
imp 11037 10964
spec 115 10982 1110
spec 11038 11033 11039
= 1 11011
addS 533 117
law 11042
refl 11033
law 11044
subst 11041 11033 10982 11043 11045
mp 11036 11040 11046
mp 11020 11035 11047
+ 10926 1
= 11049 10926
imp 11050 89
all 11051
imp 11052 89
+ 10946 1
= 11054 10946
imp 11055 89
all 11056
imp 11057 89
+ 10946 5
= 11026 11059
imp 11060 89
all 11061
imp 11062 89
imp 10902 11063
imp 11058 11064
+ 10967 1
= 11066 10967
imp 11067 89
all 11068
imp 11069 89
+ 10967 17
+ 11071 1
+ 10967 5
= 11072 11073
imp 11074 89
all 11075
imp 11076 89
imp 113 11077
imp 11070 11078
all 11079
s 1172
* 11081 297
+ 11082 1
= 11083 117
imp 11084 89
all 11085
imp 11086 89
+ 11082 17
+ 11088 1
= 11089 140
imp 11090 89
all 11091
imp 11092 89
imp 113 11093
imp 11087 11094
all 11095
all 11096
spec 149 533 1110
spec 11097 533 11098
spec 11080 370 11099
spec 11065 526 11100
spec 97 533 1110
mp 11053 11101 11102
mp 532 11103 1110
mp 11016 11048 11104
mp 10995 11010 11105
+ 10935 1
= 11107 10936
imp 11108 89
all 11109
imp 11110 89
= 10987 10935
imp 11112 89
all 11113
imp 11114 89
= 11001 10950
imp 11116 89
all 11117
imp 11118 89
+ 10950 1
= 11120 5
imp 11121 89
all 11122
imp 11123 89
imp 11124 11005
imp 11119 11125
+ 10967 10811
+ 11127 1
= 11128 17
imp 11129 89
all 11130
imp 11131 89
= 11128 5
imp 11133 89
all 11134
imp 11135 89
imp 113 11136
imp 11132 11137
all 11138
spec 130 11008 1110
spec 11139 536 11140
spec 11126 537 11141
* 528 173
+ 11143 1
= 11144 10935
imp 11145 89
all 11146
imp 11147 89
= 10987 11143
imp 11149 89
all 11150
imp 11151 89
* 8887 370
= 11001 11153
imp 11154 89
all 11155
imp 11156 89
+ 11153 1
= 11158 5
imp 11159 89
all 11160
imp 11161 89
imp 11162 11005
imp 11157 11163
* 526 6
spec 11139 11165 11140
spec 11164 536 11166
= 11008 11165
= 10986 1
imp 11169 11005
spec 115 11008 1110
spec 11170 11165 11171
= 1 11143
mulS 526 5
law 11174
refl 11165
law 11176
subst 11173 11165 11008 11175 11177
mp 11168 11172 11178
mp 11152 11167 11179
= 8866 528
imp 11181 89
all 11182
imp 11183 89
= 8888 8887
imp 11185 89
all 11186
imp 11187 89
* 8887 5
= 11158 11189
imp 11190 89
all 11191
imp 11192 89
imp 9578 11193
imp 11188 11194
= 10812 10811
imp 11196 89
all 11197
imp 11198 89
* 10811 17
+ 11200 1
* 10811 5
= 11201 11202
imp 11203 89
all 11204
imp 11205 89
imp 113 11206
imp 11199 11207
all 11208
+ 11081 1
= 11210 117
imp 11211 89
all 11212
imp 11213 89
* 11081 17
+ 11215 1
= 11216 153
imp 11217 89
all 11218
imp 11219 89
imp 113 11220
imp 11214 11221
all 11222
all 11223
spec 162 526 1110
spec 11224 526 11225
spec 11209 6 11226
spec 11195 1 11227
spec 97 526 1110
mp 11184 11228 11229
mp 191 11230 1110
mp 11148 11180 11231
mp 11115 11142 11232
= 537 537
spec 11109 17 1110
refl 537
law 11236
mp 11234 11235 11237
intro 11238
mp 11111 11233 11239
mp 10991 11106 11240
mp 10945 10985 11241
= 537 534
= 10936 1
imp 11244 10960
spec 115 537 1110
spec 11245 534 11246
= 1 10927
refl 534
law 11249
subst 11248 534 297 1110 11250
subst 11244 297 534 11251 1110
mp 11243 11247 11252
mp 10941 11242 11253
mp 10933 10934 11254
intro 11255
imp 209 89
spec 524 1 1110
spec 523 5 11258
mp 11257 11259 1110
mp 191 11256 11260
intro 11261
dne 11262
intro 11263
intro 11264
intro 11265
gen 11266
gen 11267
gen 11268
gen 11269
gen 11270
gen 11271
mp 547 10925 11272
intro 11273
imp 463 89
spec 215 1 1110
spec 214 5 11276
mp 209 11277 7440
spec 10250 1 10251
subst 463 1 5 1110 8185
mp 109 11279 11280
mp 113 1110 11281
intro 11282
mp 11275 11278 11283
intro 11284
gen 11285
gen 11286
mp 525 11274 11287
intro 11288
= 393 132
imp 11290 89
imp 392 11291
imp 11292 89
imp 11293 89
all 11294
imp 11295 89
imp 11296 89
all 11297
imp 11298 89
imp 362 11299
spec 405 5 1110
spec 11300 1 11301
mp 362 11302 10190
imp 10315 89
imp 567 89
all 11305
imp 11306 89
imp 8489 11307
imp 11308 89
imp 8485 11309
imp 11310 89
imp 11311 89
all 11312
imp 11313 89
spec 11312 5 1110
imp 500 10488
imp 567 10392
all 11317
imp 10498 10418
all 11319
all 11320
spec 511 117 1110
spec 11321 17 11322
spec 11318 5 11323
spec 11316 1 11324
mp 397 11325 1110
mp 507 11315 11326
intro 11327
mp 11314 1110 11328
intro 11329
gen 11330
mp 399 1110 11331
intro 11332
dne 11333
mp 11304 1110 11334
intro 11335
gen 11336
mp 402 11303 11337
intro 11338
dne 11339
mp 520 1110 11340
intro 11341
imp 196 8757
+ 8812 1
= 11344 17
imp 11345 89
imp 441 11346
imp 11347 89
imp 11348 89
all 11349
imp 11350 89
imp 362 11351
imp 11352 89
imp 11343 11353
imp 11354 89
spec 518 0 1110
mp 11343 1110 8809
spec 1556 1 1557
mp 362 11358 1110
mp 1554 11359 9915
intro 11360
dne 11361
intro 11362
mp 11352 11357 11363
intro 11364
mp 11355 11356 11365
intro 11366
mp 520 1110 11367
intro 11368
mp 197 11342 11369
intro 11370
dne 11371
gen 11372
gen 11373
mp 522 11289 11374
intro 11375
spec 1556 17 1557
= 358 173
imp 11378 89
all 11379
imp 11380 89
imp 191 362
imp 11381 11382
spec 8375 198 8376
spec 11383 17 11384
spec 8383 1 8384
mp 102 11386 10185
mp 368 11385 11387
mp 392 1110 1110
intro 11389
intro 11390
mp 396 1110 11391
intro 11392
dne 11393
mp 392 11388 11394
mp 413 11377 11395
subst 408 17 0 1110 4352
mp 9079 11396 11397
intro 11398
dne 11399
intro 11400
mp 490 1110 11401
spec 501 1 1110
mp 397 11403 1110
intro 11404
intro 11405
mp 504 11402 11406
intro 11407
intro 11408
gen 11409
gen 11410
gen 11411
gen 11412
mp 512 11376 11413
intro 11414
= 8 51
imp 11416 89
all 11417
imp 11418 89
spec 219 1 1110
spec 218 51 11420
spec 460 1 1110
spec 459 51 11422
mp 481 1110 1110
intro 11424
intro 11425
mp 483 1110 11426
intro 11427
dne 11428
spec 368 51 1110
mp 468 11429 11430
mp 472 1110 1110
intro 11432
intro 11433
mp 479 11431 11434
intro 11435
dne 11436
mp 472 11423 11437
mp 11419 11421 11438
mp 362 11439 10190
intro 11440
intro 11441
gen 11442
gen 11443
mp 489 11415 11444
intro 11445
+ 17 51
+ 11447 1
+ 5 51
= 11448 11449
imp 11450 89
all 11451
imp 11452 89
= 7755 18
imp 11454 89
all 11455
imp 11456 89
imp 11457 9730
all 11458
spec 171 5 1110
spec 11459 1 11460
spec 169 51 11461
= 174 11449
imp 11463 89
all 11464
imp 11465 89
= 11448 173
imp 11467 89
all 11468
imp 11469 89
+ 117 51
+ 11471 1
= 11472 370
imp 11473 89
all 11474
imp 11475 89
= 11472 5
imp 11477 89
all 11478
imp 11479 89
imp 9578 11480
imp 11476 11481
+ 1 51
+ 132 51
+ 11484 1
= 11485 17
imp 11486 89
all 11487
imp 11488 89
= 11485 5
imp 11490 89
all 11491
imp 11492 89
imp 113 11493
imp 11489 11494
all 11495
spec 130 11449 1110
spec 11496 6 11497
spec 11482 11483 11498
= 11449 6
= 11447 1
imp 11501 11480
spec 115 11449 1110
spec 11502 6 11503
= 1 173
= 173 1
spec 4723 51 4724
= 1 11447
s 7372
s 7342
= 11510 198
refl 11509
law 11512
subst 11511 7372 5 7375 11513
addS 5 0
law 11515
subst 11501 11509 6 11514 11516
refl 11449
law 11518
subst 11508 11449 6 11517 11519
subst 11506 11449 1447 11507 11520
refl 6
law 11522
subst 11505 6 1447 11521 11523
subst 11501 1447 6 11524 11507
mp 11500 11504 11525
mp 11470 11499 11526
= 7 11449
imp 11528 89
all 11529
imp 11530 89
imp 191 9578
imp 10720 11532
spec 9587 198 9588
spec 11533 11483 11534
mp 178 11535 1110
= 198 11483
= 6 1
imp 11538 191
spec 115 198 1110
spec 11539 11483 11540
= 1 11449
spec 15 1 1110
spec 14 51 11543
refl 11483
law 11545
subst 11542 11483 358 11544 11546
= 11449 1
s 6578
= 11509 198
add0 1
law 11551
refl 11549
law 11553
subst 11550 6578 1 11552 11554
addS 1 0
law 11556
subst 11548 11549 198 11555 11557
subst 11542 11483 198 11558 11546
subst 11538 11483 358 11544 11559
subst 11538 358 11483 11547 11560
mp 11537 11541 11561
mp 11531 11536 11562
mp 11466 11527 11563
mp 11453 11462 11564
intro 11565
gen 11566
gen 11567
mp 461 11446 11568
intro 11569
imp 425 89
all 11571
imp 11572 89
imp 10378 89
all 11574
imp 11575 89
spec 11574 1 1110
imp 500 10378
imp 567 10404
all 11579
imp 10498 10431
all 11581
all 11582
spec 429 117 1110
spec 11583 17 11584
spec 11580 5 11585
spec 11578 1 11586
mp 397 11587 1110
mp 425 11577 11588
intro 11589
mp 11576 1110 11590
intro 11591
gen 11592
mp 399 1110 11593
intro 11594
dne 11595
mp 11573 1110 11596
intro 11597
gen 11598
mp 402 11303 11599
intro 11600
dne 11601
mp 456 1110 11602
intro 11603
= 5 5
imp 196 11605
+ 59 17
= 11607 17
imp 11608 89
all 11609
imp 11610 89
imp 11611 89
imp 191 11612
imp 11613 89
imp 362 11614
imp 11615 89
imp 11606 11616
imp 11617 89
spec 454 5 1110
intro 5106
mp 11606 1110 11620
mp 11615 11621 11363
intro 11622
mp 11618 11619 11623
intro 11624
mp 456 1110 11625
intro 11626
mp 197 11604 11627
intro 11628
dne 11629
gen 11630
gen 11631
mp 458 11570 11632
intro 11633
mp 409 1110 11401
mp 392 1110 11394
spec 416 5 1110
mp 396 1110 10513
intro 11638
dne 11639
mp 394 11637 11640
intro 11641
mp 418 11636 11642
intro 11643
intro 11644
mp 422 11635 11645
intro 11646
intro 11647
gen 11648
gen 11649
gen 11650
gen 11651
mp 430 11634 11652
intro 11653
spec 363 1 1110
mp 362 11655 1110
imp 10309 89
all 11657
imp 11658 89
imp 10322 89
all 11660
imp 11661 89
subst 432 5 198 1110 5106
= 7 173
imp 11664 89
all 11665
imp 11666 89
+ 10739 5
= 11668 132
imp 11669 89
all 11670
imp 11671 89
imp 11672 89
imp 11667 11673
imp 11674 89
imp 11675 89
all 11676
spec 387 1 1110
spec 386 17 11678
= 7 526
imp 11680 89
all 11681
imp 11682 89
+ 10750 1
= 11684 297
imp 11685 89
imp 11683 11686
imp 11687 89
imp 11688 89
all 11689
imp 11690 89
imp 11691 89
all 11692
imp 11693 89
= 7 528
imp 11695 89
all 11696
imp 11697 89
+ 533 1
= 11699 748
imp 11700 89
imp 11698 11701
imp 11702 89
imp 11703 89
all 11704
imp 11705 89
imp 11706 89
all 11707
imp 11708 89
spec 11707 1 1110
= 174 370
imp 11711 89
all 11712
imp 11713 89
imp 11714 11670
imp 11715 89
spec 11689 5 1110
mp 11714 1110 1110
mp 11669 11718 1110
intro 11719
mp 11716 11717 11720
intro 11721
mp 11691 11710 11722
intro 11723
mp 11709 1110 11724
intro 11725
gen 11726
mp 11671 1110 11727
intro 11728
dne 11729
intro 11730
mp 11672 1110 1110
intro 11732
intro 11733
mp 11674 1110 11734
intro 11735
dne 11736
mp 11672 11731 11737
intro 11738
mp 11667 1110 1110
intro 11740
intro 11741
mp 11674 1110 11742
intro 11743
dne 11744
mp 11667 11739 11745
intro 11746
mp 11675 11747 1110
mp 11694 1110 11748
intro 11749
gen 11750
mp 11677 11679 11751
intro 11752
dne 11753
subst 11662 198 5 11663 11754
mp 11659 1110 11755
intro 11756
gen 11757
mp 201 11656 11758
intro 11759
dne 11760
intro 11761
gen 11762
gen 11763
mp 406 11654 11764
intro 11765
= 376 173
imp 11767 89
all 11768
imp 11769 89
imp 11770 89
imp 374 11771
imp 11772 89
imp 11773 89
all 11774
imp 11775 89
imp 386 11776
all 11777
= 11668 0
imp 11779 89
all 11780
imp 11781 89
imp 11782 89
imp 11667 11783
imp 11784 89
imp 11785 89
all 11786
imp 11787 89
ind 386
+ 58 0
= 11790 0
imp 11791 89
all 11792
imp 11793 89
imp 11794 89
imp 368 11795
imp 11796 89
spec 11786 0 1110
spec 368 1 1110
mp 368 1110 11799
* 198 0
+ 11801 0
= 11802 0
spec 11792 0 1110
* 6 0
+ 11805 0
= 11806 1
mul0 198
law 11808
add0 11801
law 11810
subst 11807 11801 0 11809 11811
mp 11803 11804 11812
intro 11813
mp 11794 11800 11814
intro 11815
mp 11797 11798 11816
intro 11817
mp 11788 11789 11818
+ 536 5
= 11820 370
imp 11821 89
all 11822
imp 11823 89
imp 11824 89
imp 11683 11825
imp 11826 89
imp 11827 89
all 11828
imp 11829 89
mp 380 1110 1110
intro 11831
intro 11832
mp 382 1110 11833
intro 11834
dne 11835
* 528 1
+ 11837 5
= 11838 526
imp 11839 89
all 11840
imp 11841 89
imp 11842 89
imp 11698 11843
imp 11844 89
imp 11845 89
all 11846
imp 11847 89
= 6 370
imp 11849 89
s 173
+ 11851 1
= 11852 526
imp 11853 89
all 11854
imp 11855 89
+ 536 173
= 11857 370
imp 11858 89
all 11859
imp 11860 89
imp 11861 89
imp 11856 11862
imp 11863 89
spec 11846 6 1110
= 174 526
imp 11866 89
all 11867
imp 11868 89
imp 11506 89
s 370
+ 11871 1
= 11872 5
imp 11873 89
all 11874
imp 11875 89
imp 11870 11876
imp 9578 11877
spec 215 6 1110
spec 11878 370 11879
mp 11869 11880 1110
mp 11850 11881 1110
mp 11856 1110 11882
+ 375 6
= 11884 173
spec 11859 1 1110
+ 533 173
= 11887 1
s 376
+ 533 17
s 11890
= 11891 198
refl 11889
law 11893
subst 11892 376 17 1110 11894
addS 375 5
law 11896
subst 11888 11889 173 11895 11897
mp 11885 11886 11898
intro 11899
mp 11861 11883 11900
intro 11901
mp 11864 11865 11902
intro 11903
mp 11848 1110 11904
intro 11905
+ 536 0
= 11907 370
imp 11908 89
all 11909
imp 11910 89
imp 11911 89
imp 8366 11912
imp 11913 89
spec 11846 0 1110
spec 368 117 1110
mp 8366 1110 11916
* 370 198
+ 11918 0
= 11919 173
spec 11909 198 1110
+ 11165 0
= 11922 1
+ 375 370
= 11008 1
+ 64 1
+ 64 173
= 11926 11927
= 1 526
subst 11505 6 370 1110 11523
refl 370
law 11931
subst 11929 370 6 11930 11932
+ 58 6
refl 11934
law 11935
subst 11928 6 370 11933 11936
subst 11925 11884 173 11898 11937
mulS 370 1
law 11939
add0 11918
law 11941
subst 11923 11918 11924 11940 11942
subst 11923 11924 173 11938 11943
mp 11920 11921 11944
intro 11945
mp 11911 11917 11946
intro 11947
mp 11914 11915 11948
intro 11949
mp 11848 1110 11950
intro 11951
mp 11850 11906 11952
intro 11953
dne 11954
mp 11848 1110 11955
intro 11956
gen 11957
mp 379 11836 11958
intro 11959
dne 11960
intro 11961
mp 374 1110 1110
intro 11963
intro 11964
mp 382 1110 11965
intro 11966
dne 11967
mp 374 11962 11968
mp 11830 1110 11969
intro 11970
gen 11971
mp 385 1110 11972
intro 11973
dne 11974
intro 11975
gen 11976
mp 11778 11819 11977
gen 11978
mp 388 11766 11979
intro 11980
gen 11387
mp 369 11981 11982
intro 11983
spec 203 1 1110
mp 197 11985 11361
intro 11986
gen 11987
mp 364 11984 11988
intro 11989
= 332 8416
imp 11991 89
all 11992
imp 11993 89
imp 11994 89
all 11995
imp 11996 89
+ 17 10346
= 11998 282
imp 11999 89
all 12000
imp 12001 89
spec 11995 0 1110
= 9526 8203
spec 12000 1 1110
= 11998 1
+ 0 153
= 1 12007
= 12007 1
+ 0 4650
spec 3 4650 1110
= 12007 2
refl 8203
law 12013
subst 12012 70 4650 5401 12014
subst 12009 12010 4650 12011 12015
subst 12008 8203 4650 12016 12014
subst 10193 4650 8203 12017 5401
subst 569 70 8203 12018 10207
= 11998 25
refl 9526
law 12021
subst 12020 8816 0 10201 12022
subst 12006 7372 5 7375 12023
subst 12006 5 8203 12019 12024
mp 12004 12005 12025
intro 12026
mp 12002 12003 12027
intro 12028
mp 11997 1110 12029
intro 12030
gen 12031
mp 292 1110 12032
intro 12033
dne 12034
intro 12035
gen 12036
gen 12037
mp 357 11990 12038
intro 12039
= 309 9610
imp 12041 89
all 12042
imp 12043 89
imp 12044 89
all 12045
imp 12046 89
= 6870 9149
imp 12048 89
all 12049
imp 12050 89
imp 12051 89
all 12052
imp 12053 89
spec 12052 1 1110
= 334 332
spec 12042 5 1110
+ 132 6715
= 1 12058
refl 332
law 12060
subst 12059 332 334 1110 12061
mp 12056 12057 12062
intro 12063
mp 12044 12055 12064
intro 12065
mp 12054 1110 12066
intro 12067
gen 12068
mp 337 1110 12069
intro 12070
dne 12071
mp 12047 1110 12072
intro 12073
gen 12074
mp 340 1110 12075
intro 12076
dne 12077
intro 12078
gen 12079
gen 12080
gen 12081
mp 354 12040 12082
intro 12083
= 9212 8634
imp 12085 89
all 12086
imp 12087 89
imp 12088 89
all 12089
+ 297 6641
= 6725 12091
imp 12092 89
all 12093
imp 12094 89
imp 12095 89
all 12096
imp 12097 89
+ 1172 6669
+ 748 6671
= 12099 12100
imp 12101 89
all 12102
imp 12103 89
imp 12104 89
all 12105
imp 12106 89
* 1172 138
+ 1181 12108
= 12109 12091
imp 12110 89
all 12111
imp 12112 89
spec 12105 140 1110
* 1181 140
+ 748 12115
* 1181 25
+ 132 12117
= 12116 12118
spec 12111 25 1110
= 12109 1
+ 7910 1651
* 1172 132
+ 1181 12123
* 1172 17
+ 12124 12125
= 12126 1
+ 297 6733
+ 12128 1651
+ 748 8940
+ 12130 12125
= 12131 1
+ 9212 6733
+ 748 12125
+ 12134 8940
= 12135 1
+ 8634 6733
+ 6782 8940
= 12138 1
* 1 1181
+ 7206 132
+ 12140 12141
* 1172 140
+ 297 12143
= 1 12144
= 12144 1
+ 12140 7206
+ 132 12147
* 5 1172
* 117 1172
+ 12149 12150
+ 297 12151
= 12152 1
+ 132 7206
+ 12140 12154
+ 297 12150
+ 12149 12156
+ 12149 1
= 12157 12158
spec 7063 7206 7064
refl 12155
law 12161
subst 12159 12154 12141 12160 12162
+ 297 12158
+ 12149 4143
= 12164 12165
+ 748 8
+ 5 1635
= 12167 12168
all 12169
spec 34 132 1110
spec 12170 12140 12171
spec 12166 7206 12172
subst 12153 12155 12142 12163 12173
= 12144 4143
= 12143 1
* 1181 42
* 1172 665
= 12178 1
+ 1652 6733
+ 6639 8940
= 12181 1
+ 12140 6733
+ 12149 8940
= 12184 12158
* 1 1172
= 6641 12186
spec 66 1181 1110
spec 12187 17 12188
refl 12183
law 12190
subst 12185 6733 7206 12189 12191
+ 1 8940
= 12181 12193
spec 12187 1 12188
refl 12180
law 12196
subst 12194 1652 12140 12195 12197
subst 12182 12183 12147 12192 12198
* 1172 8
+ 6639 6641
= 12200 12201
* 1193 8
+ 6669 6671
= 12203 12204
all 12205
spec 74 1181 1110
spec 12206 1 12207
spec 12202 17 12208
subst 12179 12180 12147 12199 12209
= 12143 6641
refl 12117
law 12212
subst 12211 25 42 5472 12213
subst 12176 12177 12147 12210 12214
refl 12118
law 12216
subst 12175 12117 12147 12215 12217
subst 12146 12148 12142 12174 12218
subst 12145 12118 12142 12219 12217
+ 12140 132
+ 12221 7206
+ 12149 297
+ 12223 12150
= 12224 1
+ 12223 1
= 12226 12165
* 17 1193
+ 12228 5
+ 12229 1
+ 12228 8
= 12230 12231
all 12232
spec 23 12140 1110
spec 12233 132 12234
spec 12227 7206 12235
subst 12225 12155 12142 12163 12236
+ 12221 6733
+ 12223 8940
= 12239 12226
refl 12238
law 12241
subst 12240 6733 7206 12189 12242
= 12138 12193
= 6782 1
+ 132 12140
spec 7063 12140 7064
= 6782 4143
refl 8634
law 12249
subst 12248 1652 12140 12195 12250
subst 12245 12246 12221 12247 12251
refl 12137
law 12253
subst 12244 8634 12221 12252 12254
subst 12139 12238 12222 12243 12255
subst 12139 12222 12142 12237 12256
subst 12139 12142 12118 12220 12257
= 12135 12193
refl 12133
law 12260
subst 12259 9212 8634 1110 12261
subst 12136 12137 12118 12258 12262
* 5 1181
+ 7206 297
+ 12264 12265
= 1 12135
+ 12264 297
+ 12268 7206
* 17 1172
+ 12270 748
+ 12271 12150
= 12272 1
+ 297 7206
+ 12264 12274
+ 748 12150
+ 12270 12276
+ 12270 1
= 12277 12278
+ 1 748
= 1635 12280
spec 15 297 1110
spec 12281 7206 12282
refl 12275
law 12284
subst 12279 12274 12265 12283 12285
+ 12271 1
+ 12270 1635
= 12287 12288
* 117 1193
+ 12290 5
+ 12291 1
+ 12290 8
= 12292 12293
all 12294
spec 23 12264 1110
spec 12295 297 12296
spec 12289 7206 12297
subst 12273 12275 12266 12286 12298
+ 12268 6733
+ 12271 8940
= 12301 12287
refl 12300
law 12303
subst 12302 6733 7206 12189 12304
= 12134 1
+ 297 12264
spec 12281 12264 12282
= 12134 1635
spec 12187 5 12188
refl 9212
law 12311
subst 12309 1651 12264 12310 12312
subst 12306 12307 12268 12308 12313
subst 12259 9212 12268 12314 12261
subst 12136 12300 12269 12305 12315
subst 12136 12269 12266 12299 12316
subst 12267 12133 12266 12317 12261
+ 12265 12264
+ 12150 748
+ 12320 12270
= 12321 1
+ 7206 12268
+ 12150 12278
+ 12150 1
+ 12270 12325
= 12324 12326
* 132 1193
+ 12328 8
+ 12328 1
+ 5 12330
= 12329 12331
all 12332
spec 34 7206 1110
spec 12333 12264 12334
spec 12327 297 12335
+ 7206 12307
+ 748 12270
+ 12150 12338
= 12339 12325
refl 12337
law 12341
subst 12340 12307 12268 12308 12342
+ 12320 1
+ 12150 1635
= 12344 12345
+ 12328 5
+ 12347 1
= 12348 12329
all 12349
spec 23 7206 1110
spec 12350 297 12351
spec 12346 12264 12352
subst 12322 12337 12323 12343 12353
subst 12322 12323 12266 12336 12354
+ 12265 1651
+ 12320 12125
= 12357 12344
refl 12356
law 12359
subst 12358 1651 12264 12310 12360
+ 1 12125
= 12131 12362
= 12130 1
= 12130 1635
refl 12128
law 12366
subst 12365 6733 7206 12189 12367
subst 12364 12274 12265 12283 12368
refl 12129
law 12370
subst 12363 12128 12265 12369 12371
subst 12132 12356 12319 12361 12372
subst 12132 12319 12266 12355 12373
subst 12132 12266 12133 12318 12374
subst 12132 12133 12118 12263 12375
= 12126 12362
refl 12122
law 12378
subst 12377 7910 12128 1110 12379
subst 12127 12129 12118 12376 12380
+ 7258 748
+ 12264 12382
= 1 12126
+ 12382 12264
* 132 1172
+ 12386 1181
+ 12387 12270
= 12388 1
+ 12264 748
+ 7258 12390
+ 12386 12278
+ 12386 1
+ 12270 12393
= 12392 12394
* 297 1193
+ 12396 8
+ 12396 1
+ 5 12398
= 12397 12399
all 12400
spec 34 7258 1110
spec 12401 12264 12402
spec 12395 748 12403
+ 748 12264
+ 7258 12405
+ 1181 12270
+ 12386 12407
= 12408 12393
+ 1 1181
= 4149 12410
spec 15 748 1110
spec 12411 12264 12412
refl 12406
law 12414
subst 12409 12405 12390 12413 12415
+ 12387 1
+ 12386 4149
= 12417 12418
+ 12396 5
+ 12420 1
= 12421 12397
all 12422
spec 23 7258 1110
spec 12423 748 12424
spec 12419 12264 12425
subst 12389 12406 12391 12416 12426
subst 12389 12391 12383 12404 12427
+ 12382 1651
+ 12387 12125
= 12430 12417
refl 12429
law 12432
subst 12431 1651 12264 12310 12433
= 12124 1
+ 748 7258
spec 12411 7258 12412
= 12124 4149
spec 12187 117 12188
refl 7910
law 12440
subst 12438 7909 7258 12439 12441
subst 12435 12436 12382 12437 12442
subst 12377 7910 12382 12443 12379
subst 12127 12429 12385 12434 12444
subst 12127 12385 12383 12428 12445
subst 12384 12122 12383 12446 12379
+ 12264 7258
+ 748 12448
+ 12270 12386
+ 1181 12450
= 12451 1
+ 12264 12436
+ 1181 12386
+ 12270 12454
= 12455 12278
refl 12453
law 12457
subst 12456 12436 12382 12437 12458
+ 1181 12278
+ 12270 4149
= 12460 12461
+ 1172 8
+ 1172 1
+ 5 12464
= 12463 12465
all 12466
spec 34 748 1110
spec 12467 12264 12468
spec 12462 7258 12469
subst 12452 12453 12383 12459 12470
= 12109 4149
= 12108 1
* 1181 665
* 1172 617
= 12475 1
+ 1651 7909
+ 12125 12123
= 12478 1
+ 12264 7909
+ 12270 12123
= 12481 12278
refl 12480
law 12483
subst 12482 7909 7258 12439 12484
+ 1 12123
= 12478 12486
refl 12477
law 12488
subst 12487 1651 12264 12310 12489
subst 12479 12480 12448 12485 12490
* 1172 25
+ 12125 6641
= 12492 12493
spec 12206 5 12207
spec 12494 117 12495
subst 12476 12477 12448 12491 12496
= 12108 6641
spec 6991 5 6992
refl 12115
law 12500
subst 12498 140 665 12499 12501
subst 12473 12474 12448 12497 12502
refl 12116
law 12504
subst 12472 12115 12448 12503 12505
subst 12121 12449 12383 12471 12506
subst 12121 12383 12122 12447 12507
subst 12121 12122 12118 12381 12508
mp 12119 12120 12509
intro 12510
mp 12113 12114 12511
intro 12512
mp 12107 1110 12513
intro 12514
gen 12515
mp 12087 1110 12516
intro 12517
dne 12518
mp 12098 1110 12519
intro 12520
gen 12521
mp 12090 1110 12522
intro 12523
dne 12524
mp 9432 1110 12525
intro 12526
gen 12527
mp 304 1110 12528
intro 12529
dne 12530
mp 9425 1110 12531
intro 12532
gen 12533
mp 307 1110 12534
intro 12535
dne 12536
intro 12537
intro 12538
gen 12539
gen 12540
gen 12541
gen 12542
mp 330 12084 12543
intro 12544
= 333 117
imp 12546 89
all 12547
imp 12548 89
+ 117 151
= 333 12550
imp 12551 89
all 12552
imp 12553 89
= 333 151
imp 12555 89
all 12556
imp 12557 89
= 300 3781
imp 12559 89
all 12560
imp 12561 89
= 300 132
imp 12563 89
all 12564
imp 12565 89
imp 12562 12566
imp 9837 12567
= 751 18
imp 12569 89
all 12570
imp 12571 89
= 751 17
imp 12573 89
all 12574
imp 12575 89
imp 12572 12576
imp 9878 12577
all 12578
spec 279 117 1110
spec 12579 17 12580
spec 12568 153 12581
= 153 153
spec 12556 5 1110
refl 153
law 12585
mp 12583 12584 12586
intro 12587
mp 12558 12582 12588
= 258 281
spec 12552 1 1110
= 331 1
= 1 12550
refl 281
law 12594
subst 12593 281 282 1110 12595
+ 0 331
= 1 12597
= 12597 1
+ 0 1456
spec 3 1456 1110
= 12597 2
spec 7170 1 7171
refl 282
law 12604
subst 12602 258 1456 12603 12605
subst 12599 12600 1456 12601 12606
subst 12598 282 1456 12607 12605
subst 12592 1456 282 12608 12603
subst 12592 282 281 12596 12609
mp 12590 12591 12610
intro 12611
mp 12554 12589 12612
mp 12549 1110 12613
intro 12614
gen 12615
mp 285 1110 12616
intro 12617
dne 12618
mp 262 1110 12619
intro 12620
gen 12621
mp 288 1110 12622
intro 12623
dne 12624
intro 12625
gen 12626
gen 12627
mp 296 12545 12628
intro 12629
= 258 4716
imp 12631 89
all 12632
imp 12633 89
= 333 17
imp 12635 89
all 12636
imp 12637 89
= 333 18
imp 12639 89
all 12640
imp 12641 89
imp 12642 8728
imp 12638 12643
= 300 17
imp 12645 89
all 12646
imp 12647 89
= 300 18
imp 12649 89
all 12650
imp 12651 89
imp 12652 9837
imp 12648 12653
all 12654
spec 274 17 1110
spec 12655 1 12656
spec 12644 5 12657
mp 270 12658 1110
subst 8728 8 13 4725 1110
mp 12634 12659 12660
intro 12661
intro 12662
gen 12663
gen 12664
gen 12665
mp 280 12630 12666
intro 12667
= 333 638
imp 12669 89
all 12670
= 300 117
imp 12672 89
all 12673
imp 12674 89
+ 3809 1
= 12676 132
imp 12677 89
all 12678
imp 12679 89
spec 92 132 1110
subst 9878 0 17 11397 12681
intro 12682
= 118 0
imp 12684 89
all 12685
imp 12686 89
spec 256 17 1110
+ 0 132
= 7752 12689
imp 12690 89
all 12691
imp 12692 89
+ 0 5
= 7755 12694
imp 12695 89
all 12696
imp 12697 89
= 133 0
imp 12699 89
all 12700
imp 12701 89
imp 12698 12702
+ 3816 1
= 12704 18
imp 12705 89
all 12706
imp 12707 89
imp 12708 10170
all 12709
spec 171 17 1110
spec 12710 0 12711
spec 12703 117 12712
= 12676 12689
imp 12714 89
all 12715
imp 12716 89
= 7752 3809
imp 12718 89
all 12719
imp 12720 89
= 9753 3875
imp 12722 89
all 12723
imp 12724 89
+ 3875 1
= 12726 5
imp 12727 89
all 12728
imp 12729 89
imp 12730 9765
imp 12725 12731
+ 0 117
spec 9780 638 9781
spec 12732 12733 12734
= 619 638
= 7736 1
imp 12737 9765
spec 115 619 1110
spec 12738 638 12739
= 1 3809
refl 638
law 12742
subst 12741 638 619 7770 12743
mp 12736 12740 12744
mp 12721 12735 12745
= 133 12689
imp 12747 89
all 12748
imp 12749 89
= 12726 297
imp 12751 89
all 12752
imp 12753 89
imp 9795 12730
imp 12754 12755
+ 3878 1
= 12757 17
imp 12758 89
all 12759
imp 12760 89
= 12757 5
imp 12762 89
all 12763
imp 12764 89
imp 113 12765
imp 12761 12766
all 12767
spec 130 638 1110
spec 12768 117 12769
spec 12756 12733 12770
mp 12680 12771 1110
= 117 12733
imp 8881 9795
spec 115 117 1110
spec 12774 12733 12775
= 1 12689
spec 3 117 1110
refl 12733
law 12779
subst 12777 12733 117 12778 12780
mp 12773 12776 12781
mp 12750 12772 12782
mp 12717 12746 12783
mp 12693 12713 12784
mp 12687 12688 12785
mp 407 12683 12786
intro 12787
= 8876 132
imp 12789 89
all 12790
imp 12791 89
= 12676 298
imp 12793 89
all 12794
imp 12795 89
= 12726 6713
imp 12797 89
all 12798
imp 12799 89
+ 6713 1
= 12801 5
imp 12802 89
all 12803
imp 12804 89
imp 12805 12730
imp 12800 12806
spec 12768 333 12769
spec 12807 117 12808
= 638 333
= 3809 1
imp 12811 12730
spec 115 638 1110
spec 12812 333 12813
= 1 298
refl 333
law 12816
subst 12815 333 638 1110 12817
mp 12810 12814 12818
mp 12796 12809 12819
= 10281 132
imp 12821 89
all 12822
imp 12823 89
= 8876 6715
imp 12825 89
all 12826
imp 12827 89
= 12801 6445
imp 12829 89
all 12830
imp 12831 89
+ 6445 1
= 12833 5
imp 12834 89
all 12835
imp 12836 89
imp 12837 12805
imp 12832 12838
+ 7909 1
= 12840 17
imp 12841 89
all 12842
imp 12843 89
= 12840 5
imp 12845 89
all 12846
imp 12847 89
imp 113 12848
imp 12844 12849
all 12850
spec 130 333 1110
spec 12851 331 12852
spec 12839 117 12853
= 1635 748
imp 12855 89
all 12856
imp 12857 89
= 12801 749
imp 12859 89
all 12860
imp 12861 89
imp 113 12862
imp 12858 12863
= 4149 1181
imp 12865 89
all 12866
imp 12867 89
+ 6733 1
= 12869 1651
imp 12870 89
all 12871
imp 12872 89
imp 113 12873
imp 12868 12874
all 12875
= 12464 117
imp 12877 89
all 12878
imp 12879 89
+ 12125 1
= 12881 153
imp 12882 89
all 12883
imp 12884 89
imp 113 12885
imp 12880 12886
all 12887
all 12888
spec 162 132 1110
spec 12889 132 12890
spec 12876 1 12891
spec 12864 5 12892
spec 97 132 1110
mp 9805 12893 12894
mp 209 12895 7440
mp 12828 12854 12896
= 331 117
= 6715 1
imp 12899 12837
spec 115 331 1110
spec 12900 117 12901
mp 12898 12902 1110
mp 12824 12897 12903
mp 12792 12820 12904
mp 12680 12788 12905
mp 12675 1110 12906
intro 12907
= 751 132
imp 12909 89
all 12910
imp 12911 89
spec 12910 1 1110
= 9610 3809
= 7768 6990
= 749 132
imp 12915 12916
+ 1 6733
= 12918 13
= 6733 5
imp 12919 12920
all 12921
spec 46 300 1110
spec 12922 117 12923
spec 12917 132 12924
= 750 1
+ 6715 300
+ 6445 749
= 12928 1
* 297 25
* 748 140
= 12931 1
= 12931 751
refl 12930
law 12934
subst 12933 25 5 1110 12935
subst 12932 298 3809 1110 12936
= 1 12931
* 748 118
+ 6445 751
= 12939 12940
spec 1655 17 1656
spec 12941 1 12942
subst 12938 12930 12927 12943 12935
subst 12929 12930 3809 12937 12944
= 750 7768
= 1 6445
refl 6715
law 12948
subst 12947 6715 132 1110 12949
refl 9610
law 12951
subst 12946 132 6715 12950 12952
subst 12926 12927 3809 12945 12953
mp 12914 12925 12954
mp 12672 12913 12955
intro 12956
mp 12912 1110 12957
intro 12958
gen 12959
mp 112 1110 12960
intro 12961
dne 12962
mp 12675 1110 12963
intro 12964
mp 205 12908 12965
intro 12966
dne 12967
mp 12675 1110 12968
intro 12969
gen 12970
mp 12671 1110 12971
intro 12972
dne 12973
mp 12638 1110 12974
intro 12975
gen 12976
mp 261 1110 12977
intro 12978
dne 12979
intro 12980
intro 12981
gen 12982
gen 12983
gen 12984
mp 275 12668 12985
intro 12986
spec 218 0 11420
mp 255 12988 1110
mp 102 12989 10185
intro 12990
gen 12991
mp 257 12987 12992
intro 12993
spec 6210 1 1110
subst 432 5 236 1110 5106
subst 6139 236 5 12996 6163
mp 243 12995 12997
intro 12998
mp 6212 1110 12999
intro 13000
gen 13001
mp 239 1110 13002
intro 13003
dne 13004
intro 13005
mp 247 1110 13006
spec 874 1 1110
= 1 863
subst 13009 242 5 1110 6161
subst 569 242 236 6163 13010
mp 237 13008 13011
intro 13012
mp 876 1110 13013
intro 13014
gen 13015
mp 245 1110 13016
intro 13017
dne 13018
intro 13019
mp 248 13007 13020
intro 13021
gen 13022
mp 252 12994 13023
intro 13024
imp 122 89
= 226 225
imp 3745 89
all 13028
imp 13029 89
= 118 132
imp 13031 89
all 13032
imp 13033 89
* 117 198
= 225 13035
= 17 117
imp 13036 13037
imp 13034 13038
= 13035 226
imp 13040 568
imp 9730 13041
all 13042
spec 231 5 1110
spec 13043 17 13044
spec 13039 1 13045
imp 9574 89
imp 13047 10728
spec 211 17 1110
spec 13048 5 13049
mp 13026 13050 1110
mp 13030 13046 13051
* 117 6
= 1 13053
refl 225
law 13055
subst 13054 225 226 1110 13056
mp 13027 13052 13057
subst 432 5 17 13058 5106
mp 37 1110 13059
intro 13060
= 13035 225
imp 13062 8852
imp 137 13063
* 132 198
= 13065 226
imp 13066 8929
imp 10170 13067
all 13068
spec 231 17 1110
spec 13069 5 13070
spec 13064 1 13071
mp 122 13072 1110
mp 227 13073 1110
mp 37 1110 13074
intro 13075
mp 13026 13061 13076
intro 13077
dne 13078
intro 13079
gen 13080
gen 13081
gen 13082
mp 235 13025 13083
intro 13084
* 1 6
= 13086 0
= 132 133
= 1 7363
refl 7332
law 13090
subst 13089 7332 117 9477 13091
subst 13088 0 1 9915 13092
subst 8881 118 17 1110 13093
intro 13094
= 11926 0
= 4390 0
imp 13097 196
spec 223 64 1110
spec 13098 1 13099
+ 4372 5
= 13101 1
* 5 173
= 1 13103
mulS 1 5
law 13105
refl 13086
law 13107
subst 13104 13086 11926 13106 13108
subst 13102 13086 0 1110 13109
mp 13096 13100 13110
mp 196 13095 13111
intro 13112
+ 13053 13086
+ 13053 0
= 13114 13115
+ 1 13103
= 13117 6578
= 13103 0
imp 13118 13119
* 17 370
+ 1 13121
= 13122 13
= 13121 5
imp 13123 13124
all 13125
spec 46 13086 1110
spec 13126 0 13127
spec 13120 13053 13128
* 132 173
+ 13130 13103
= 13131 1
* 118 6
* 3781 173
= 13134 1
* 17 6
* 117 173
= 13137 1
+ 13130 0
= 1 13139
add0 13053
law 13141
refl 13115
law 13143
subst 13140 13115 13053 13142 13144
= 1 13130
refl 13053
law 13147
subst 13146 13053 13136 1110 13148
subst 13138 13053 13115 13145 13149
* 1 173
= 13134 13151
refl 13133
law 13153
subst 13152 118 17 1110 13154
subst 13135 13136 13115 13150 13155
+ 5127 117
+ 64 13157
+ 1 13158
= 1 13134
* 5469 1447
+ 51 17
* 9550 13162
= 13163 1
+ 1 64
+ 13165 13157
+ 5 4372
+ 13167 1
+ 5 4390
= 13168 13169
spec 22 64 4719
spec 13170 13157 13171
* 1 1447
* 117 1447
+ 13173 13174
* 5 13162
* 132 13162
+ 13176 13177
= 13178 1
+ 13165 13174
+ 13167 13177
= 13181 13168
= 13177 1
+ 117 5127
spec 6991 5127 6992
+ 10234 153
* 132 51
+ 13187 151
= 13188 1
+ 117 153
+ 132 151
= 13191 133
spec 7170 5 7171
refl 13190
law 13194
subst 13192 153 5127 13193 13195
+ 1 151
= 13188 13197
spec 53 117 1110
refl 13186
law 13200
subst 13198 10234 117 13199 13201
subst 13189 13190 13184 13196 13202
* 132 358
+ 13187 333
= 13204 13205
* 297 8
+ 298 300
= 13207 13208
all 13209
spec 74 117 1110
spec 13210 51 13211
spec 13206 5 13212
subst 13183 13186 13184 13203 13213
subst 13183 13184 13157 13185 13214
refl 13180
law 13216
subst 13182 13174 13157 13215 13217
+ 1 13177
= 13178 13219
= 13176 1
+ 52 64
+ 10246 4372
+ 1 4372
= 13223 13224
spec 53 1 1110
refl 13222
law 13227
subst 13225 52 1 13226 13228
* 5 358
+ 10246 59
= 13230 13231
spec 73 51 4687
spec 13232 5 13233
subst 13221 13222 13165 13229 13234
refl 13175
law 13236
subst 13220 13173 13165 13235 13237
subst 13179 13180 13166 13218 13238
* 9550 1
+ 59 333
= 13240 13241
spec 79 117 4706
spec 13242 1447 13243
subst 13164 13175 13166 13239 13244
subst 13164 13166 13159 13172 13245
* 5469 6
* 9550 173
= 13248 13240
refl 13247
law 13250
subst 13249 6 1447 11521 13251
spec 6991 1 6992
subst 13152 118 5469 13253 13154
subst 13135 13247 13161 13252 13254
subst 13135 13161 13159 13246 13255
subst 13160 13133 13159 13256 13154
+ 13157 13165
+ 953 132
+ 13259 13167
= 13260 1
+ 64 117
+ 1 13262
+ 5127 13263
+ 4372 132
+ 5 13265
+ 953 13266
= 13267 1
+ 5127 13262
+ 1 13269
+ 953 13265
+ 5 13271
= 13272 8
+ 953 4390
+ 4372 5148
= 13274 13275
+ 6829 8
+ 5 7076
= 13277 13278
all 13279
spec 34 5127 1110
spec 13280 64 13281
spec 13276 117 13282
refl 13270
law 13284
subst 13273 13269 13158 13283 13285
spec 13280 1 13281
spec 5150 13262 13287
subst 13268 13270 13159 13286 13288
+ 117 13165
+ 5127 13290
+ 132 13167
+ 953 13292
= 13293 5148
= 13292 1
+ 117 64
+ 1 13296
+ 132 4372
+ 5 13298
= 13299 8
spec 6991 64 6992
refl 13297
law 13302
subst 13300 13296 13262 13301 13303
+ 297 8
+ 5 4143
= 13305 13306
all 13307
spec 34 117 1110
spec 13308 1 13309
spec 5463 64 13310
subst 13295 13297 13263 13304 13311
refl 13291
law 13313
subst 13294 13290 13263 13312 13314
+ 13259 1
+ 953 133
= 13316 13317
+ 6829 5
+ 13319 1
= 13320 13277
all 13321
spec 23 5127 1110
spec 13322 117 13323
spec 13318 13165 13324
subst 13261 13291 13264 13315 13325
subst 13261 13264 13159 13289 13326
+ 13157 13086
+ 13259 13103
= 13329 13316
= 13103 1
= 13103 59
subst 13332 6 1447 11521 13108
subst 13331 13173 13165 13235 13333
refl 13328
law 13335
subst 13330 13086 13165 13334 13336
= 13131 13117
= 13130 1
= 13130 333
subst 13340 6 1447 11521 13148
subst 13339 13174 13157 13215 13341
refl 13114
law 13343
subst 13338 13053 13157 13342 13344
subst 13132 13328 13258 13337 13345
subst 13132 13258 13159 13327 13346
subst 13132 13159 13133 13257 13347
subst 13132 13133 13115 13156 13348
mp 13116 13129 13349
mp 13087 13113 13350
mp 8852 1110 13351
intro 13352
gen 13353
mp 121 1110 13354
intro 13355
dne 13356
intro 13357
intro 13358
gen 13359
gen 13360
gen 13361
mp 232 13085 13362
intro 13363
+ 5 198
= 13365 0
= 198 0
imp 13366 13367
imp 222 13368
all 13369
= 6578 0
imp 13371 8757
ind 222
mp 13372 13373 8809
= 9 0
nz 8
law 13376
s 18
= 13378 1
+ 17 6
= 1 13380
addS 5 1
law 13382
refl 13365
law 13384
subst 13381 13365 9 13383 13385
subst 13379 13365 0 1110 13386
mp 13375 13377 13387
intro 13388
dne 13389
intro 13390
intro 13391
gen 13392
mp 13370 13374 13393
gen 13394
mp 224 13364 13395
intro 13396
spec 9587 1 9588
spec 9640 5 13398
imp 570 9578
imp 126 13400
spec 215 5 1110
spec 13401 1 13402
mp 113 13403 1110
mp 192 13404 1110
mp 191 13399 13405
mp 209 13406 1110
mp 9665 9666 13407
intro 13408
dne 13409
intro 13410
intro 13411
gen 13412
gen 13413
mp 220 13397 13414
intro 13415
mp 197 11985 1110
= 527 117
imp 13418 89
all 13419
imp 13420 89
spec 13419 1 1110
+ 526 5
= 13423 1
= 1 138
refl 140
law 13426
subst 13425 140 17 1110 13427
subst 408 17 140 13428 4352
= 13423 133
+ 51 5469
+ 117 198
+ 132 6
= 1 13433
= 13433 1
+ 117 358
+ 132 1447
= 13437 1
+ 51 118
+ 51 3781
= 13440 358
refl 13439
law 13442
subst 13441 118 5469 13253 13443
+ 132 358
+ 51 133
= 13445 13446
spec 13308 51 13309
spec 13447 1 13448
subst 13438 13439 13431 13444 13449
= 13433 133
refl 13432
law 13452
subst 13451 198 358 11560 13453
subst 13435 13436 13431 13450 13454
subst 13434 13432 13431 13455 13453
+ 51 117
+ 13457 1
+ 51 132
+ 13459 5
= 13460 1
+ 13459 1
= 13462 13446
+ 1447 1
+ 51 8
= 13464 13465
all 13466
spec 23 51 1110
spec 13467 117 13468
spec 13463 1 13469
subst 13461 13439 13431 13444 13470
= 13423 13
= 526 1
spec 6991 51 6992
= 1 11484
= 11484 1
s 7332
s 7363
= 13478 198
refl 13477
law 13480
subst 13479 7332 117 9477 13481
addS 117 0
law 13483
subst 13476 13477 370 13482 13484
refl 11471
law 13486
subst 13475 11471 370 13485 13487
subst 13473 11471 13457 13474 13488
refl 548
law 13490
subst 13472 370 13457 13489 13491
subst 13424 13458 13431 13471 13492
subst 13424 13431 13432 13456 13493
subst 13430 198 5 11663 13494
subst 13424 140 17 13429 13495
mp 8239 13422 13496
intro 13497
mp 13421 1110 13498
intro 13499
gen 13500
mp 201 13417 13501
intro 13502
dne 13503
mp 8242 1110 13504
intro 13505
= 117 118
subst 13507 0 1 9915 7414
subst 9907 25 5 1110 13508
mp 37 1110 13509
intro 13510
dne 13511
mp 8242 1110 13512
intro 13513
mp 197 13506 13514
intro 13515
dne 13516
mp 8242 1110 13517
intro 13518
gen 13519
mp 112 1110 13520
intro 13521
dne 13522
intro 13523
intro 13524
gen 13525
gen 13526
mp 216 13416 13527
intro 13528
imp 191 89
= 8 173
imp 13531 89
all 13532
imp 13533 89
imp 13530 13534
all 13535
imp 211 13536
all 13537
imp 102 89
imp 13539 255
all 13540
ind 211
mp 102 1110 10185
intro 13543
dne 13544
intro 13545
gen 13546
mp 13541 13542 13547
= 25 370
imp 13549 89
all 13550
imp 13551 89
= 8 526
imp 13553 89
all 13554
imp 13555 89
spec 180 1 1110
spec 179 17 13557
spec 13048 1 1110
imp 9574 10688
spec 180 17 1110
spec 13560 1 13561
mp 126 13562 1110
subst 8370 198 5 11663 13563
mp 8242 1110 13564
intro 13565
mp 7433 13559 13566
mp 7436 13558 13567
subst 13556 198 5 11663 13568
mp 13552 1110 13569
intro 13570
gen 13571
mp 201 13417 13572
intro 13573
dne 13574
mp 13534 1110 13575
intro 13576
= 8 370
imp 13578 89
all 13579
imp 13580 89
spec 102 6 1110
subst 13581 0 1 9915 13582
mp 13534 1110 13583
intro 13584
mp 197 13577 13585
intro 13586
dne 13587
intro 13588
gen 13589
intro 13590
gen 13591
mp 13538 13548 13592
mp 212 13529 13593
intro 13594
imp 13367 89
= 6 198
imp 13597 89
all 13598
imp 13599 89
imp 13596 13600
imp 203 13601
all 13602
imp 8757 89
= 0 198
imp 13605 89
all 13606
imp 13607 89
imp 13604 13608
ind 203
mp 8757 1110 8808
intro 13611
dne 13612
intro 13613
mp 13609 13610 13614
= 198 198
spec 13598 1 1110
refl 198
law 13618
mp 13616 13617 13619
intro 13620
intro 13621
intro 13622
gen 13623
mp 13603 13615 13624
mp 204 13595 13625
intro 13626
mp 191 13399 1110
spec 115 1 1110
spec 114 5 13629
mp 463 13630 9449
mp 209 13628 13631
mp 9665 9666 13632
intro 13633
intro 13634
gen 13635
gen 13636
mp 195 13627 13637
intro 13638
nz 1
law 13640
= 13365 7372
+ 1 6
= 13643 6578
= 6 0
imp 13644 13645
+ 1 173
= 13647 13
= 173 5
imp 13648 13649
all 13650
spec 46 198 1110
spec 13651 0 13652
spec 13646 5 13653
= 13380 1
+ 173 5
= 13656 1
subst 13657 5 7372 7378 1110
+ 51 13
= 1 13656
+ 13162 5
= 13661 1
+ 51 18
= 13663 358
refl 13465
law 13665
subst 13664 8 13 4725 13666
+ 13162 1
+ 51 25
= 13668 13669
spec 13467 5 13468
spec 13670 1 13671
subst 13662 13465 13659 13667 13672
= 13656 13
refl 7
law 13675
subst 13674 6 1447 11521 13676
subst 13657 13464 13659 13673 13677
subst 13660 7 13659 13678 13676
+ 5 358
+ 17 1447
= 13681 1
+ 17 358
= 13683 13669
all 5460
spec 34 5 1110
spec 13685 51 13686
spec 13684 1 13687
subst 13682 13465 13659 13667 13688
= 13380 25
subst 13690 198 358 11560 13385
subst 13655 13680 13659 13689 13691
subst 13655 13659 7 13679 13692
subst 13655 7 7372 13658 13693
mp 13642 13654 13694
mp 13367 13641 13695
mp 89 1110 13696
intro 13697
gen 13698
mp 184 1110 13699
intro 13700
dne 13701
intro 13702
gen 13703
mp 187 13639 13704
intro 13705
spec 10718 1 1110
+ 370 5
= 13708 198
= 13708 1
+ 51 42
s 25
s 140
= 1 13713
= 13713 1
+ 42 51
+ 665 51
= 13717 1
+ 1 13162
= 13680 13465
spec 34 1 1110
spec 33 51 13721
spec 13720 17 13722
+ 1 11447
+ 5 11471
= 13725 8
spec 5470 51 5471
refl 13724
law 13728
subst 13726 11447 13162 13727 13729
= 9667 5459
spec 22 17 4719
spec 13731 51 13732
subst 13718 13724 13719 13730 13733
subst 13718 13719 13711 13723 13734
s 42
= 1 13717
+ 42 0
s 13738
+ 665 0
s 13740
= 13741 198
add0 42
law 13743
refl 13739
law 13745
subst 13742 13738 42 13744 13746
addS 42 0
law 13748
subst 13718 13739 13736 13747 13749
refl 13716
law 13751
subst 13737 13716 13736 13750 13752
= 13713 198
refl 13712
law 13755
subst 13754 25 42 5472 13756
subst 13715 13736 13716 13753 13757
subst 13715 13716 13711 13735 13758
subst 13714 13712 13711 13759 13756
+ 13457 5
= 13761 1
+ 51 140
= 13763 358
refl 13669
law 13765
subst 13764 25 42 5472 13766
= 13458 13439
spec 13467 17 13468
spec 13768 1 13769
subst 13762 13669 13711 13767 13770
= 13708 13
= 370 1
= 1 11471
= 11471 1
= 13477 198
refl 11510
law 13777
subst 13776 7342 17 7411 13778
addS 17 0
law 13780
subst 13775 11510 173 13779 13781
refl 11447
law 13783
subst 13774 11447 173 13782 13784
subst 13773 11447 13162 13727 13785
refl 174
law 13787
subst 13772 173 13162 13786 13788
subst 13710 13668 13711 13771 13789
subst 13710 13711 13712 13760 13790
subst 13709 25 5 5107 13791
mp 175 13707 13792
intro 13793
mp 10720 1110 13794
intro 13795
gen 13796
mp 112 1110 13797
intro 13798
dne 13799
intro 13800
gen 13801
gen 13802
mp 181 13706 13803
intro 13804
spec 135 1 1110
+ 118 5
= 13807 18
= 7755 118
= 3781 117
imp 13809 13810
= 9806 8
= 7500 5
imp 13812 13813
all 13814
spec 40 118 1110
spec 13815 17 13816
spec 13811 5 13817
+ 3781 17
= 13819 1
+ 1 665
+ 138 5
= 1 13822
= 13822 1
+ 617 5
= 13825 1
+ 5 5469
spec 13685 1 13686
spec 32 117 13828
+ 17 3781
= 13830 25
refl 5459
law 13832
subst 13831 118 5469 13253 13833
+ 17 133
= 9676 13835
= 164 5458
all 13837
spec 23 5 1110
spec 13838 117 13839
spec 13836 1 13840
subst 13826 5459 13827 13834 13841
subst 13826 13827 13821 13829 13842
= 13822 13
refl 164
law 13845
subst 13844 140 665 12499 13846
subst 13824 9667 13821 13843 13847
subst 13823 164 13821 13848 13846
+ 5469 5
+ 9550 17
= 13851 1
+ 1 140
+ 5 138
= 13854 8
refl 13853
law 13856
subst 13855 140 665 12499 13857
+ 9550 1
= 13859 5462
spec 22 117 4719
spec 13860 5 13861
subst 13852 13853 13821 13858 13862
= 13819 42
refl 13807
law 13865
subst 13864 118 5469 13253 13866
subst 13820 13850 13821 13863 13867
subst 13820 13821 164 13849 13868
subst 13820 164 18 1110 13869
mp 13808 13818 13870
mp 119 13806 13871
intro 13872
mp 137 1110 13873
intro 13874
gen 13875
mp 167 1110 13876
intro 13877
dne 13878
intro 13879
gen 13880
gen 13881
gen 13882
mp 172 13805 13883
intro 13884
+ 978 1
= 13886 151
imp 13887 89
all 13888
imp 13889 89
+ 6610 1
= 13891 978
imp 13892 89
all 13893
imp 13894 89
+ 5127 333
+ 978 13896
= 13897 151
spec 13893 13896 1110
+ 953 64
+ 6610 13900
= 13901 1456
= 1 9818
refl 3816
law 13904
subst 13903 3816 132 1110 13905
subst 8323 132 3816 13906 10846
* 9818 5
+ 953 13908
+ 6610 13909
* 9818 1
= 13910 13911
= 1 3781
refl 118
law 13914
subst 13913 118 17 1110 13915
subst 408 17 118 13916 4352
= 13910 1
+ 5127 6829
+ 6899 13919
+ 64 13920
* 3816 118
* 9818 3781
= 1 13923
= 13923 1
* 9557 5469
+ 17 748
* 13927 9550
= 13928 1
+ 64 5127
+ 6899 6829
+ 13930 13931
+ 4372 953
+ 6901 6840
+ 13933 13934
= 13935 1
+ 5127 13931
+ 64 13937
+ 953 13934
+ 4372 13939
= 13940 4390
+ 953 6980
+ 6901 5148
= 13942 13943
spec 13280 6899 13281
spec 13944 6829 13945
refl 13938
law 13947
subst 13941 13937 13920 13946 13948
+ 13933 1
= 13950 13275
spec 4496 5127 4497
spec 13951 13931 13952
subst 13936 13938 13921 13949 13953
* 5 5469
* 297 5469
+ 13955 13956
* 17 9550
* 748 9550
+ 13958 13959
= 13960 1
+ 13930 13956
+ 13933 13959
= 13963 13950
= 13959 1
+ 300 978
+ 749 6610
= 13967 1
+ 6899 978
+ 6901 6610
= 13970 6980
spec 6893 117 6894
refl 13969
law 13973
subst 13971 978 6829 13972 13974
+ 1 6610
= 13967 13976
refl 13966
law 13978
subst 13977 300 6899 6911 13979
subst 13968 13969 13931 13975 13980
* 748 8
+ 749 751
= 13982 13983
spec 1655 1 1656
spec 13984 117 13985
subst 13965 13966 13931 13981 13986
refl 13962
law 13988
subst 13964 13956 13931 13987 13989
+ 1 13959
= 13960 13991
= 13958 1
+ 59 5127
+ 69 953
+ 1 953
= 13995 13996
refl 13994
law 13998
subst 13997 59 64 4653 13999
spec 72 117 4658
subst 13993 13994 13930 14000 14001
refl 13957
law 14003
subst 13992 13955 13930 14002 14004
subst 13961 13962 13932 13990 14005
* 13927 1
+ 70 751
= 14007 14008
spec 4109 297 4110
spec 14009 5469 14010
subst 13929 13957 13932 14006 14011
subst 13929 13932 13921 13954 14012
* 9557 118
* 13927 3781
= 14015 14007
refl 14014
law 14017
subst 14016 118 5469 13253 14018
* 1 3781
= 13923 14020
spec 12281 5 12282
refl 13922
law 14023
subst 14021 3816 9557 14022 14024
subst 13925 14014 13926 14019 14025
subst 13925 13926 13921 14013 14026
subst 13924 13922 13921 14027 14024
+ 6899 5127
+ 64 14029
+ 6829 14030
+ 6901 953
+ 4372 14032
+ 6840 14033
= 14034 1
+ 6829 14029
+ 64 14036
+ 6840 14032
+ 4372 14038
= 14039 4390
= 14038 1
+ 6829 5127
+ 6899 14042
+ 6840 953
+ 6901 14044
= 14045 6980
+ 6840 1
+ 1 6840
= 14047 14048
spec 15 6829 1110
spec 14049 5127 14050
refl 14043
law 14052
subst 14046 14042 13919 14051 14053
+ 6840 6980
+ 6901 14047
= 14055 14056
* 297 1181
+ 14058 8
+ 14058 1
+ 5 14060
= 14059 14061
all 14062
spec 34 6829 1110
spec 14063 6899 14064
spec 14057 5127 14065
subst 14041 14043 13920 14054 14066
refl 14037
law 14068
subst 14040 14036 13920 14067 14069
+ 6840 4390
+ 4372 14047
= 14071 14072
spec 14063 64 14064
spec 14073 14029 14074
subst 14035 14037 13921 14070 14075
* 3816 1
+ 5127 14077
+ 6829 14078
+ 6840 13909
= 14080 14047
= 13909 1
+ 64 6899
+ 5127 14083
+ 4372 6901
+ 953 14085
= 14086 1
+ 5127 6899
+ 64 14088
+ 953 6901
+ 4372 14090
= 14091 4390
= 5148 13996
spec 15 5127 1110
spec 14093 6899 14094
refl 14089
law 14096
subst 14092 14088 14029 14095 14097
spec 13276 6899 13282
subst 14087 14089 14030 14098 14099
= 13909 5148
= 13908 1
* 9557 1
* 13927 5
= 14104 1
+ 59 300
+ 69 749
= 14107 1
+ 64 300
+ 4372 749
= 14110 4390
refl 14109
law 14112
subst 14111 300 6899 6911 14113
= 14107 7768
refl 14106
law 14116
subst 14115 59 64 4653 14117
subst 14108 14109 14083 14114 14118
spec 14009 1 14010
subst 14105 14106 14083 14119 14120
= 13908 64
refl 14077
law 14123
subst 14122 3816 9557 14022 14124
subst 14102 14103 14083 14121 14125
refl 14078
law 14127
subst 14101 14077 14083 14126 14128
subst 14082 14084 14030 14100 14129
refl 14079
law 14131
subst 14081 14078 14030 14130 14132
+ 1 13909
= 13910 14134
+ 978 14078
refl 14136
law 14137
subst 14135 978 6829 13972 14138
subst 13918 14079 14031 14133 14139
subst 13918 14031 13921 14076 14140
subst 13918 13921 13922 14028 14141
subst 13912 118 17 13917 14142
subst 13902 3816 132 13907 14143
mp 13898 13899 14144
intro 14145
mp 13895 1110 14146
intro 14147
gen 14148
mp 121 1110 14149
intro 14150
dne 14151
mp 13890 1110 14152
intro 14153
gen 14154
mp 136 1110 14155
intro 14156
dne 14157
intro 14158
intro 14159
gen 14160
gen 14161
gen 14162
gen 14163
mp 163 13885 14164
intro 14165
+ 4136 1
= 14167 138
imp 14168 89
all 14169
imp 14170 89
+ 7707 1
= 14172 4136
imp 14173 89
all 14174
imp 14175 89
+ 4136 8
= 14177 138
spec 14174 8 1110
+ 7707 18
= 14180 5469
= 14180 9819
= 14180 1
+ 5 7835
+ 1 14184
+ 3816 118
+ 9818 3781
= 1 14187
= 14187 1
+ 9557 5469
+ 13927 9550
= 14191 1
+ 1 7835
+ 5 14193
spec 32 7835 13828
+ 297 5469
+ 5 14196
+ 748 9550
+ 17 14198
= 14199 25
= 14198 1
+ 1 4136
+ 5 7707
= 14203 8
spec 12281 117 12282
refl 14202
law 14206
subst 14204 4136 7835 14205 14207
+ 1181 8
+ 5 4149
= 14209 14210
all 14211
spec 34 297 1110
spec 14212 1 14213
spec 12169 117 14214
subst 14201 14202 14193 14208 14215
refl 14197
law 14217
subst 14200 14196 14193 14216 14218
+ 13927 1
+ 17 1635
= 14220 14221
spec 13838 297 13839
spec 14222 5469 14223
subst 14192 14197 14194 14219 14224
subst 14192 14194 14185 14195 14225
+ 9557 118
+ 13927 3781
= 14228 14220
refl 14227
law 14230
subst 14229 118 5469 13253 14231
+ 1 3781
= 14187 14233
refl 14186
law 14235
subst 14234 3816 9557 14022 14236
subst 14189 14227 14190 14232 14237
subst 14189 14190 14185 14226 14238
subst 14188 14186 14185 14239 14236
+ 7835 13
+ 10066 4716
= 14242 1
+ 1 9557
+ 117 14244
+ 5 13927
+ 132 14246
= 14247 1
+ 117 9557
+ 1 14249
+ 132 13927
+ 5 14251
= 14252 8
+ 132 25
= 14254 13835
spec 13308 5 13309
spec 14255 297 14256
refl 14250
law 14258
subst 14253 14249 14184 14257 14259
spec 5463 9557 13310
subst 14248 14250 14185 14260 14261
+ 297 13
+ 117 14263
+ 748 4716
+ 132 14265
= 14266 133
= 14265 1
+ 1 3816
+ 5 9818
= 14270 8
refl 14269
law 14272
subst 14271 3816 9557 14022 14273
spec 12169 5 14214
subst 14268 14269 14244 14274 14275
refl 14264
law 14277
subst 14267 14263 14244 14276 14278
+ 10066 1
+ 132 1635
= 14280 14281
= 12704 13305
all 14283
spec 23 117 1110
spec 14284 297 14285
spec 14282 13 14286
subst 14243 14264 14245 14279 14287
subst 14243 14245 14185 14262 14288
+ 7835 8
+ 10066 18
= 14291 14280
refl 14290
law 14293
subst 14292 8 13 4725 14294
+ 1 18
= 14180 14296
refl 14177
law 14298
subst 14297 4136 7835 14205 14299
subst 14183 14290 14241 14295 14300
subst 14183 14241 14185 14289 14301
subst 14183 14185 14186 14240 14302
subst 14182 118 17 13917 14303
subst 14181 3816 132 13907 14304
mp 14178 14179 14305
intro 14306
mp 14176 1110 14307
intro 14308
gen 14309
mp 121 1110 14310
intro 14311
dne 14312
mp 14171 1110 14313
intro 14314
gen 14315
mp 136 1110 14316
intro 14317
dne 14318
intro 14319
intro 14320
gen 14321
gen 14322
gen 14323
gen 14324
mp 150 14166 14325
intro 14326
= 5461 17
spec 10278 8 1110
+ 297 18
= 14330 1
= 14330 13
= 1 7500
refl 3781
law 14334
subst 14333 3781 117 1110 14335
subst 4129 117 3781 14336 4131
+ 1 9550
+ 7500 5
= 1 14339
= 14339 1
+ 9688 5
= 14342 1
+ 5 6990
spec 32 132 13828
+ 17 3816
= 14346 25
spec 7063 1 7064
refl 5462
law 14349
subst 14347 133 6990 14348 14350
+ 17 4143
= 9689 14352
spec 13838 132 13839
spec 14353 1 14354
subst 14343 5462 14344 14351 14355
subst 14343 14344 14338 14345 14356
= 14339 13
spec 7063 5 7064
refl 7755
law 14360
subst 14358 3781 9550 14359 14361
subst 14341 13859 14338 14357 14362
subst 14340 7755 14338 14363 14361
+ 132 13
+ 297 4716
= 14366 1
+ 5 7500
= 14368 8
refl 14233
law 14370
subst 14369 3781 9550 14359 14371
spec 12170 1 12171
spec 13307 5 14373
subst 14367 14233 14338 14372 14374
= 14330 4143
refl 5461
law 14377
subst 14376 8 13 4725 14378
subst 14331 14365 14338 14375 14379
subst 14331 14338 7755 14364 14380
subst 14332 3781 117 14337 14381
subst 14331 118 17 13917 14382
mp 14328 14329 14383
intro 14384
mp 10280 1110 14385
intro 14386
gen 14387
mp 121 1110 14388
intro 14389
dne 14390
mp 9730 1110 14391
intro 14392
gen 14393
mp 121 1110 14394
intro 14395
dne 14396
intro 14397
intro 14398
gen 14399
gen 14400
gen 14401
mp 131 14327 14402
intro 14403
= 7372 1
spec 111 0 1110
= 7342 1
subst 14407 5 1 1110 7375
mp 14405 14406 14408
intro 14409
intro 14410
gen 14411
gen 14412
mp 116 14404 14413
intro 14414
= 11483 198
spec 105 51 1110
= 1 6
subst 14418 198 358 11560 13619
subst 11548 358 198 14419 11544
mp 14416 14417 14420
intro 14421
gen 14422
mp 108 14415 14423
intro 14424
spec 100 1 1110
mp 3 14426 10521
intro 14427
gen 14428
mp 103 14425 14429
intro 14430
= 6578 1
spec 95 0 1110
mp 14432 14433 11552
intro 14434
gen 14435
mp 98 14431 14436
intro 14437
* 1 0
= 14439 0
spec 90 0 1110
mul0 1
law 14442
mp 14440 14441 14443
intro 14444
gen 14445
mp 93 14438 14446
intro 14447
* 69 198
* 17 226
= 14449 14450
imp 84 14451
all 14452
* 59 0
* 5 14439
= 14454 14455
ind 84
* 69 0
= 14458 1
= 8816 70
= 1 8812
refl 14439
law 14462
subst 14461 14439 0 14443 14463
refl 8812
law 14465
subst 14460 0 14439 14464 14466
= 1 8816
subst 14468 8812 0 8824 14466
subst 1554 8812 14455 14467 14469
mul0 59
law 14471
subst 14459 0 14455 14470 14472
mp 14456 14457 14473
* 495 6
= 14475 1
+ 82 69
* 495 5
+ 14478 495
= 14479 1
+ 83 69
* 117 69
+ 14482 495
= 14483 1
+ 59 5
* 17 14485
+ 69 17
* 117 14487
= 14488 258
= 1 13136
mulS 5 1
law 14491
refl 226
law 14493
subst 14490 226 14485 14492 14494
refl 14486
law 14496
subst 14489 14485 226 14495 14497
= 1 14488
* 117 393
+ 14482 258
= 14500 14501
spec 4046 59 4047
spec 14502 5 14503
subst 14499 14486 14481 14504 14497
subst 14484 14486 14450 14498 14505
+ 1 495
= 14479 14507
refl 14477
law 14509
subst 14508 82 83 1110 14510
subst 14480 14481 14450 14506 14511
mulS 69 1
law 14513
subst 14476 14477 14450 14512 14514
intro 14515
gen 14516
mp 14453 14474 14517
gen 14518
gen 14519
mp 87 14448 14520
intro 14521
* 638 5
= 14523 1
* 5 638
= 14525 1
+ 4650 64
+ 5127 4372
= 14528 1
+ 70 64
+ 153 4372
= 14531 10148
spec 66 1 1110
spec 65 5 14533
refl 14530
law 14535
subst 14532 64 59 14534 14536
= 14528 13224
spec 65 17 14533
refl 14527
law 14540
subst 14538 4650 70 14539 14541
subst 14529 14530 77 14537 14542
spec 5434 5 5435
subst 14526 14527 77 14543 14544
* 638 1
* 1 638
= 14546 14547
spec 66 18 1110
spec 14548 1 14549
subst 14524 5070 77 14545 14550
gen 14551
gen 14552
gen 14553
mp 81 14522 14554
intro 14555
* 17 13365
+ 69 225
= 14557 14558
imp 72 14559
all 14560
* 5 6578
+ 59 8812
= 14562 14563
ind 72
* 17 7372
= 14566 1
= 69 1
+ 59 0
+ 69 0
= 14570 393
refl 14569
law 14572
subst 14571 0 8812 14469 14573
= 1 14570
add0 59
law 14576
subst 14575 14569 59 14577 14573
subst 14568 14569 14563 14574 14578
= 14566 70
refl 14562
law 14581
subst 14580 6578 1 11552 14582
subst 14567 59 14563 14579 14583
mp 14564 14565 14584
* 117 13380
= 14586 1
* 17 9
* 117 13378
= 14589 1
+ 68 17
* 117 18
+ 14592 117
= 14593 1
+ 71 17
+ 495 153
+ 14596 117
= 14597 1
+ 70 17
+ 69 14599
+ 153 117
+ 495 14601
= 14602 496
mulS 17 1
law 14604
subst 13054 225 14599 14605 13056
refl 14600
law 14607
subst 14603 14599 225 14606 14608
+ 14596 1
+ 495 10148
= 14610 14611
+ 10566 1
+ 553 8
= 14613 14614
all 14615
spec 23 69 1110
spec 14616 70 14617
spec 14612 17 14618
subst 14598 14600 14558 14609 14619
= 14593 5469
refl 14591
law 14622
subst 14621 68 71 1110 14623
subst 14594 14595 14558 14620 14624
mulS 17 8
law 14626
subst 14590 14591 14558 14625 14627
= 14586 258
refl 14557
law 14630
subst 14629 13365 9 13383 14631
subst 14587 14588 14558 14628 14632
intro 14633
gen 14634
mp 14561 14585 14635
gen 14636
gen 14637
mp 75 14556 14638
intro 14639
* 198 5
= 226 14641
imp 65 14642
all 14643
= 14439 48
ind 65
= 8812 1
= 1 695
refl 48
law 14649
subst 14648 48 0 9469 14650
subst 14647 0 48 14651 14443
mp 14645 14646 14652
= 13136 1
= 14487 1
+ 64 5
* 6 17
= 1 14657
spec 62 1 1110
spec 61 5 14659
refl 14641
law 14661
subst 14658 14641 14656 14660 14662
= 14487 42
refl 14485
law 14665
subst 14664 59 64 1110 14666
subst 14655 14656 14641 14663 14667
subst 14654 14485 14641 14668 14492
intro 14669
gen 14670
mp 14644 14653 14671
gen 14672
mp 67 14640 14673
intro 14674
* 6 198
+ 226 198
= 14676 14677
imp 61 14678
all 14679
+ 14439 0
= 11801 14681
ind 61
= 11805 1
= 1 8813
add0 14439
law 14686
refl 14681
law 14688
subst 14685 14681 14439 14687 14689
subst 1554 14439 14681 14690 14464
subst 14684 0 14681 14691 11809
mp 14682 14683 14692
* 173 6
= 14694 1
+ 10736 173
= 14696 1
+ 60 6
+ 69 5
+ 14699 173
= 14700 1
+ 60 5
s 14702
+ 14699 17
s 14704
= 14705 1
+ 14485 1
s 14707
+ 14487 5
s 14709
= 14710 1
+ 14485 198
+ 14487 6
= 14713 13643
refl 14712
law 14715
subst 14714 14485 226 14495 14716
= 1 14713
addS 14485 1
law 14719
subst 14718 14712 14708 14720 14716
subst 14711 14712 14677 14717 14721
= 14705 198
+ 14699 1
+ 393 5
= 14724 14725
+ 10519 1
+ 496 5
= 14727 14728
all 14729
spec 29 59 1110
spec 14730 1 14731
spec 14726 5 14732
refl 14703
law 14734
subst 14723 14702 14707 14733 14735
subst 14706 14708 14677 14722 14736
addS 60 5
law 14738
subst 14701 14703 14677 14737 14739
= 14696 13647
subst 14741 58 60 1110 11936
subst 14697 14698 14677 14740 14742
mulS 6 1
law 14744
subst 14695 11934 14677 14743 14745
intro 14746
gen 14747
mp 14680 14693 14748
gen 14749
mp 63 14675 14750
intro 14751
* 51 198
= 14753 198
imp 56 14754
all 14755
* 51 0
= 14757 0
ind 56
mul0 51
law 14760
mp 14758 14759 14761
* 51 6
= 14763 1
+ 55 51
+ 2208 51
= 14766 1
+ 55 0
s 14768
+ 2208 0
s 14770
= 14771 1
s 55
s 2208
= 14774 198
refl 14773
law 14776
subst 14775 55 1 1110 14777
= 14771 198
add0 55
law 14780
refl 14769
law 14782
subst 14779 14768 55 14781 14783
subst 14772 14773 198 14778 14784
addS 55 0
law 14786
subst 14767 14769 198 14785 14787
mulS 51 1
law 14789
subst 14764 14765 198 14788 14790
intro 14791
gen 14792
mp 14756 14762 14793
mp 57 14752 14794
intro 14795
= 10246 1
+ 14439 1
+ 8812 5
= 14799 1
= 14799 13
refl 14798
law 14802
subst 14801 14439 0 14443 14803
subst 14800 2 1 10521 14804
mulS 1 0
law 14806
subst 14797 14798 1 14805 14807
gen 14808
mp 54 14796 14809
intro 14810
* 0 198
= 14812 0
imp 49 14813
all 14814
* 0 0
= 14816 0
ind 49
mul0 0
law 14819
mp 14817 14818 14820
* 0 6
= 14822 1
+ 48 0
+ 695 0
= 14825 1
add0 48
law 14827
subst 14826 48 0 1110 14828
mulS 0 1
law 14830
subst 14823 14824 0 14829 14831
intro 14832
gen 14833
mp 14815 14821 14834
mp 50 14811 14835
intro 14836
= 118 25
imp 14838 8852
= 133 8
imp 14840 8929
all 14841
spec 40 17 1110
spec 14842 5 14843
spec 14839 1 14844
= 665 1
spec 14 5 11543
subst 14846 13 8 14847 1110
subst 9900 42 8 14848 5472
mp 36 14845 14849
intro 14850
gen 14851
gen 14852
gen 14853
mp 47 14837 14854
intro 14855
+ 17 198
= 14857 13365
imp 14858 37
imp 38 14859
all 14860
= 7372 6578
imp 14862 109
ind 38
subst 14407 6578 1 11552 1110
subst 569 7372 1 14865 7378
intro 14866
mp 14863 14864 14867
= 13712 9
inj 25 8
law 14870
+ 117 6
= 14872 1
subst 14873 13365 9 13383 1110
= 1 14872
addS 17 1
law 14876
refl 14857
law 14878
subst 14875 14857 13712 14877 14879
subst 13715 14857 9 14874 14880
mp 14869 14871 14881
mp 36 1110 14882
intro 14883
intro 14884
gen 14885
mp 14861 14868 14886
gen 14887
gen 14888
mp 41 14856 14889
intro 14890
+ 117 18
= 14892 1
+ 638 5
= 14894 1
+ 17 118
= 655 14896
spec 13838 17 13839
spec 14897 1 14898
= 14894 13
refl 19
law 14901
subst 14900 18 4716 9648 14902
subst 14895 4717 31 14899 14903
= 1 14894
+ 638 1
+ 117 25
= 14906 14907
spec 7757 5 7758
spec 14908 1 14909
subst 14905 19 20 14910 14902
subst 14893 19 31 14904 14911
gen 14912
gen 14913
gen 14914
mp 35 14891 14915
intro 14916
+ 17 13
+ 140 17
= 1 14919
spec 7757 1 7758
spec 13837 5 14921
refl 26
law 14923
subst 14920 26 14918 14922 14924
= 14892 118
refl 20
law 14927
subst 14926 8 13 4725 14928
subst 14893 14918 26 14925 14929
subst 14895 20 26 14930 14910
gen 14931
gen 14932
gen 14933
mp 30 14917 14934
intro 14935
+ 18 198
+ 17 13365
= 14937 14938
imp 21 14939
all 14940
+ 8 0
+ 5 6578
= 14942 14943
ind 21
+ 18 0
= 14946 1
= 18 25
= 1 7372
refl 6578
law 14950
subst 14949 6578 1 11552 14951
subst 14948 1 6578 14952 4349
add0 8
law 14954
subst 14947 8 14943 14953 14955
mp 14944 14945 14956
+ 638 6
= 14958 1
s 19
s 14894
= 14961 1
s 20
s 14892
= 14964 1
+ 17 9
+ 117 13378
= 14967 118
refl 14966
law 14969
subst 14968 9 13365 13386 14970
= 1 14967
addS 17 8
law 14973
subst 14972 14966 14963 14974 14970
subst 14965 14966 14938 14971 14975
= 14961 198
refl 14960
law 14978
subst 14977 19 20 1110 14979
subst 14962 14963 14938 14976 14980
addS 18 1
law 14982
subst 14959 14960 14938 14981 14983
intro 14984
gen 14985
mp 14941 14957 14986
gen 14987
gen 14988
mp 24 14936 14989
intro 14990
+ 198 5
= 13365 14992
imp 14 14993
all 14994
= 6578 2
ind 14
= 1 12694
refl 2
law 14999
subst 14998 2 1 10521 15000
subst 14405 1 2 15001 11552
mp 14996 14997 15002
s 13
+ 6 17
= 1 15005
spec 11 1 1110
spec 10 5 15007
refl 14992
law 15009
subst 15006 14992 15004 15008 15010
= 13378 198
refl 9
law 15013
subst 15012 8 13 1110 15014
subst 13379 15004 14992 15011 15015
subst 13655 9 14992 15016 13383
intro 15017
gen 15018
mp 14995 15003 15019
gen 15020
mp 16 14991 15021
intro 15022
+ 6 198
s 13365
= 15024 15025
imp 10 15026
all 15027
+ 198 0
= 15029 11549
ind 10
+ 6 0
= 15032 1
subst 13597 1 6578 14952 13619
add0 198
law 15035
subst 15033 198 11549 15034 15036
mp 15030 15031 15037
+ 173 6
= 15039 1
s 7
s 13656
= 15042 1
s 9
s 13378
= 15045 198
refl 15044
law 15047
subst 15046 9 13365 13386 15048
= 15042 198
refl 15041
law 15051
subst 15050 7 9 1110 15052
subst 15043 15044 15025 15049 15053
addS 6 1
law 15055
subst 15040 15041 15025 15054 15056
intro 15057
gen 15058
mp 15028 15038 15059
gen 15060
mp 12 15023 15061
intro 15062
+ 0 198
= 15064 198
imp 3 15065
all 15066
= 8819 0
ind 3
mp 15068 15069 8821
+ 0 6
= 15071 1
s 2
s 12694
= 15074 198
refl 15073
law 15076
subst 15075 2 1 1110 15077
addS 0 1
law 15079
subst 15072 15073 198 15078 15080
intro 15081
gen 15082
mp 15067 15070 15083
mp 4 15063 15084"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((n0 * n0) + (n1 * n1)) + (n2 * n2)) + (n3 * n3)) = ((Nat.succ (Nat.succ 0)) * n4)) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, ((((((n5 * n5) + (n6 * n6)) + (n7 * n7)) + (n8 * n8)) = n4) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((n0 * n0) + (n1 * n1)) + (n2 * n2)) + (n3 * n3)) = ((Nat.succ (Nat.succ 0)) * n4)) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((((n5 * n5) + (n6 * n6)) + (n7 * n7)) + (n8 * n8)) = n4))))))))))) :=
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
