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
s 1
v n0
+ 2 3
v n1
= 4 5
bot
imp 6 7
all 8
imp 9 7
* 5 3
v n2
= 11 12
imp 13 7
all 14
imp 15 7
= 3 1
imp 17 7
= 3 5
imp 18 19
imp 16 20
all 21
imp 22 7
imp 10 23
imp 24 7
+ 1 3
= 26 5
imp 27 7
all 28
imp 29 7
s 5
+ 31 3
v n4
= 32 33
imp 34 7
all 35
imp 36 7
* 12 12
* 5 5
+ 38 39
+ 40 1
v n3
* 3 42
= 41 43
imp 44 7
imp 37 45
imp 46 7
imp 47 7
imp 30 48
imp 49 7
imp 50 7
all 51
imp 52 7
imp 53 7
all 54
imp 55 7
imp 56 7
all 57
imp 58 7
imp 25 59
all 60"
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
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 8 6
imp 114 89
all 115
imp 116 89
all 117
= 5 1
= 25 5
imp 120 89
all 121
imp 122 89
imp 119 123
all 124
all 125
v n3
+ 127 1
= 128 17
imp 129 89
all 130
imp 131 89
= 128 5
imp 133 89
all 134
imp 135 89
imp 123 136
imp 132 137
all 138
all 139
all 140
v n4
+ 142 1
= 143 127
imp 144 89
all 145
imp 146 89
+ 142 17
+ 148 1
+ 127 5
= 149 150
imp 151 89
all 152
imp 153 89
imp 123 154
imp 147 155
all 156
all 157
all 158
all 159
* 142 17
+ 161 1
* 127 5
= 162 163
imp 164 89
all 165
imp 166 89
imp 123 167
imp 147 168
all 169
all 170
all 171
all 172
+ 150 1
= 174 18
imp 175 89
all 176
imp 177 89
imp 178 132
all 179
all 180
all 181
s 17
+ 183 1
= 184 6
imp 185 89
all 186
imp 187 89
imp 123 188
all 189
all 190
= 7 5
imp 192 89
all 193
imp 194 89
imp 195 89
all 196
= 184 5
imp 198 89
all 199
imp 200 89
imp 119 89
imp 201 202
all 203
all 204
= 1 0
imp 206 89
s 1
= 5 208
imp 209 89
all 210
imp 211 89
imp 207 212
all 213
imp 123 89
= 8 17
imp 216 89
all 217
imp 218 89
imp 215 219
all 220
all 221
imp 202 201
imp 123 223
all 224
all 225
imp 219 119
imp 123 227
all 228
all 229
= 8 0
imp 231 206
all 232
all 233
* 17 208
* 5 208
= 235 236
imp 237 37
imp 132 238
all 239
all 240
all 241
all 238
all 243
all 244
+ 51 1
= 246 5
imp 247 89
all 248
imp 249 89
imp 250 212
all 251
= 246 6
imp 253 89
all 254
imp 255 89
all 256
s 127
= 7 258
imp 259 89
all 260
imp 261 89
* 258 1
+ 263 5
= 264 17
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
imp 271 89
all 272
imp 273 89
all 274
all 275
= 7 127
imp 277 89
all 278
imp 279 89
+ 69 1
= 281 127
imp 282 89
imp 280 283
imp 284 89
imp 285 89
all 286
imp 287 89
imp 288 89
all 289
imp 290 89
imp 250 291
all 292
all 293
= 17 0
= 5 0
imp 295 296
= 246 127
imp 298 89
all 299
imp 300 89
= 7 142
imp 302 89
all 303
imp 304 89
* 127 17
+ 306 1
= 307 142
imp 308 89
imp 305 309
imp 310 89
imp 311 89
all 312
imp 313 89
imp 301 314
imp 315 89
imp 297 316
imp 317 89
imp 285 318
all 319
all 320
all 321
all 322
imp 296 206
= 246 17
imp 325 89
all 326
imp 327 89
imp 328 288
imp 329 89
imp 324 330
imp 331 89
imp 332 89
all 333
imp 334 89
all 335
all 336
= 1 127
imp 295 338
* 127 1
+ 340 5
= 341 142
imp 342 89
all 343
imp 344 89
imp 345 89
imp 280 346
imp 347 89
imp 301 348
imp 349 89
imp 339 350
imp 351 89
imp 285 352
all 353
all 354
all 355
all 356
= 1 17
imp 296 358
= 7 17
imp 360 89
all 361
imp 362 89
+ 70 5
= 364 127
imp 365 89
all 366
imp 367 89
imp 368 89
imp 363 369
imp 370 89
imp 328 371
imp 372 89
imp 359 373
imp 374 89
imp 375 89
all 376
imp 377 89
all 378
all 379
imp 188 123
all 381
all 382
s 51
= 384 0
= 1 5
imp 385 386
= 246 384
imp 388 89
all 389
imp 390 89
= 7 384
imp 392 89
all 393
imp 394 89
* 384 1
+ 396 5
= 397 17
imp 398 89
all 399
imp 400 89
imp 401 89
imp 395 402
imp 403 89
imp 391 404
imp 405 89
imp 387 406
imp 407 89
= 1 51
imp 207 409
imp 408 410
all 411
all 412
+ 1 1
= 5 414
imp 415 89
all 416
imp 417 89
= 396 5
imp 419 89
all 420
imp 421 89
imp 418 422
imp 422 418
imp 424 89
imp 423 425
imp 426 89
all 427
imp 231 89
all 429
imp 430 89
imp 431 206
all 432
= 340 17
imp 434 89
all 435
imp 436 89
= 340 18
imp 438 89
all 439
imp 440 89
= 340 5
imp 442 89
all 443
imp 444 89
imp 441 445
imp 437 446
all 447
all 448
all 449
imp 441 437
imp 445 451
all 452
all 453
all 454
+ 17 163
+ 0 340
= 456 457
imp 458 89
all 459
imp 460 89
imp 461 89
all 462
imp 463 89
= 70 5
imp 465 89
all 466
imp 467 89
imp 464 468
all 469
all 470
* 142 5
+ 127 472
* 142 1
+ 17 474
= 473 475
imp 476 89
all 477
imp 478 89
imp 479 89
all 480
imp 481 89
+ 17 472
+ 127 474
= 483 484
imp 485 89
all 486
imp 487 89
imp 488 89
all 489
imp 490 89
imp 482 491
all 492
all 493
all 494
imp 215 363
all 496
all 497
s 142
+ 499 1
v n5
s 501
= 500 502
imp 503 89
all 504
imp 505 89
* 499 5
+ 507 127
= 508 501
* 499 1
+ 510 17
= 511 501
imp 512 219
imp 509 513
imp 506 514
all 515
all 516
all 517
all 518
all 519
all 520
+ 258 1
= 522 501
imp 523 89
all 524
imp 525 89
* 142 127
+ 527 17
= 528 501
imp 529 89
imp 526 530
imp 531 89
= 7 501
imp 533 89
all 534
imp 535 89
+ 472 1
= 537 501
imp 538 89
imp 536 539
imp 540 89
= 127 5
= 17 1
imp 543 89
imp 542 544
imp 545 89
imp 541 546
imp 532 547
all 548
all 549
all 550
all 551
all 552
all 553
imp 352 285
imp 318 555
imp 301 556
all 557
all 558
all 559
all 560
imp 352 282
imp 318 562
all 563
all 564
all 565
all 566
+ 142 340
= 456 568
imp 569 89
all 570
imp 571 89
imp 572 89
all 573
imp 574 89
imp 375 575
all 576
all 577
all 578
= 25 69
imp 580 89
all 581
imp 582 89
imp 250 583
all 584
all 585
imp 207 123
imp 468 587
all 588
all 589
+ 17 142
* 501 5
+ 591 592
+ 17 127
* 501 1
+ 594 595
= 593 596
imp 597 89
all 598
imp 599 89
imp 600 89
all 601
imp 602 89
+ 142 592
+ 127 595
= 604 605
imp 606 89
all 607
imp 608 89
imp 609 89
all 610
imp 611 89
imp 603 612
all 613
all 614
all 615
all 616
imp 612 603
all 618
all 619
all 620
all 621
imp 468 464
all 623
all 624
+ 127 17
+ 626 474
= 473 627
imp 628 89
all 629
imp 630 89
imp 631 89
all 632
imp 633 89
imp 634 445
imp 445 634
imp 636 89
imp 635 637
imp 638 89
all 639
all 640
all 641
+ 594 1
= 643 5
imp 644 89
all 645
imp 646 89
imp 201 647
imp 482 648
all 649
all 650
all 651
+ 5 127
= 184 653
imp 654 89
all 655
imp 656 89
imp 657 123
imp 482 658
all 659
all 660
all 661
= 184 127
imp 663 89
all 664
imp 665 89
imp 280 119
imp 666 667
imp 482 668
all 669
all 670
all 671
+ 127 592
+ 17 595
= 673 674
imp 675 89
all 676
imp 677 89
imp 678 89
all 679
imp 680 89
= 604 674
imp 682 89
all 683
imp 684 89
imp 685 89
all 686
imp 687 89
imp 681 688
imp 612 689
all 690
all 691
all 692
all 693
+ 17 340
= 456 695
imp 696 89
all 697
imp 698 89
imp 699 89
all 700
imp 701 89
all 702
all 703
* 0 5
+ 127 705
+ 17 48
= 706 707
imp 708 89
all 709
imp 710 89
imp 711 89
all 712
imp 713 89
imp 714 119
imp 119 714
imp 716 89
imp 715 717
imp 718 89
all 719
all 720
= 142 0
= 5 127
imp 722 723
= 246 501
imp 725 89
all 726
imp 727 89
= 184 501
imp 729 89
all 730
imp 731 89
+ 595 17
= 733 142
imp 734 89
all 735
imp 736 89
imp 737 89
imp 732 738
imp 739 89
imp 728 740
imp 741 89
imp 724 742
imp 743 89
imp 722 358
+ 595 5
= 746 127
imp 747 89
all 748
imp 749 89
imp 750 89
imp 536 751
imp 752 89
imp 728 753
imp 754 89
imp 745 755
imp 756 89
v n6
* 758 5
+ 501 759
* 758 1
+ 142 761
= 760 762
imp 763 89
all 764
imp 765 89
imp 766 89
all 767
imp 768 89
imp 769 119
imp 119 769
imp 771 89
imp 770 772
imp 773 89
imp 757 774
imp 744 775
all 776
all 777
all 778
all 779
all 780
imp 295 723
+ 340 17
= 783 142
imp 784 89
all 785
imp 786 89
imp 787 89
imp 666 788
imp 789 89
imp 301 790
imp 791 89
imp 782 792
imp 793 89
imp 352 119
imp 794 795
all 796
all 797
all 798
all 799
= 364 0
imp 801 89
all 802
imp 803 89
imp 804 89
imp 363 805
imp 806 89
imp 328 807
imp 808 89
imp 324 809
imp 810 89
imp 811 206
all 812
all 813
= 70 127
imp 815 89
all 816
imp 817 89
imp 206 818
imp 818 206
imp 820 89
imp 819 821
imp 822 89
imp 375 823
all 824
all 825
all 826
+ 142 69
+ 127 70
= 828 829
imp 830 89
all 831
imp 832 89
imp 833 89
all 834
imp 835 89
imp 296 338
= 364 142
imp 838 89
all 839
imp 840 89
imp 841 89
imp 363 842
imp 843 89
imp 328 844
imp 845 89
imp 837 846
imp 847 89
imp 848 358
all 849
imp 201 850
imp 836 851
all 852
all 853
all 854
imp 408 206
all 856
imp 418 857
imp 857 418
imp 859 89
imp 858 860
imp 861 89
all 862
imp 418 89
imp 408 409
all 865
imp 864 866
imp 866 864
imp 868 89
imp 867 869
imp 870 89
all 871
* 384 5
+ 873 51
= 396 874
imp 875 89
all 876
all 877
imp 877 89
imp 879 89
all 880
= 874 414
imp 882 89
all 883
imp 884 89
imp 885 89
all 886
+ 396 51
= 5 888
imp 889 89
all 890
imp 891 89
imp 864 892
imp 892 864
imp 894 89
imp 893 895
imp 896 89
all 897
* 0 0
+ 899 1
= 900 0
imp 901 89
all 902
imp 903 89
* 51 51
= 246 905
imp 906 89
all 907
imp 908 89
imp 909 89
imp 904 910
imp 911 89
imp 201 89
imp 913 219
all 914
all 915
* 5 5
s 917
+ 918 1
* 6 6
= 919 920
imp 921 89
all 922
imp 923 89
all 924
+ 917 1
= 926 917
imp 927 89
all 928
imp 929 89
imp 924 89
imp 930 931
imp 932 89
all 933
= 926 17
imp 935 89
all 936
imp 937 89
= 184 920
imp 939 89
all 940
imp 941 89
imp 942 89
imp 938 943
imp 944 89
= 926 258
imp 946 89
all 947
imp 948 89
s 258
+ 950 1
= 951 920
imp 952 89
all 953
imp 954 89
imp 955 89
imp 949 956
imp 957 89
imp 958 89
all 959
imp 960 89
imp 945 961
all 962
all 963
imp 945 89
all 965
imp 966 89
all 967
= 5 51
imp 969 89
+ 384 1
= 971 5
imp 972 89
all 973
imp 974 89
= 59 17
imp 976 89
all 977
imp 978 89
imp 409 89
imp 980 386
imp 979 981
all 982
imp 983 89
imp 975 984
imp 985 89
imp 986 89
imp 202 987
imp 970 988
imp 468 989
all 990
all 991
= 971 17
imp 993 89
all 994
imp 995 89
imp 201 987
imp 996 997
imp 468 998
all 999
all 1000
= 500 127
imp 1002 89
all 1003
imp 1004 89
s 161
+ 1006 1
= 1007 163
imp 1008 89
all 1009
imp 1010 89
imp 123 1011
imp 328 1012
imp 1005 1013
all 1014
all 1015
all 1016
all 1017
= 7 917
imp 1019 89
all 1020
imp 1021 89
imp 975 1022
all 1023
imp 945 363
imp 996 1025
all 1026
all 1027
all 1025
imp 975 1029
all 1030
imp 386 89
imp 1032 89
imp 980 1033
imp 1034 89
imp 1035 89
imp 979 1036
imp 1037 89
imp 1038 89
all 1039
imp 1040 89
imp 987 1041
imp 975 1042
all 1043
= 48 5
imp 1045 89
all 1046
imp 1047 89
imp 1048 206
all 1049
imp 296 89
imp 207 1051
imp 468 1052
all 1053
all 1054
imp 363 89
imp 975 1056
imp 1057 89
imp 1058 89
imp 979 1059
imp 1060 89
imp 1061 89
all 1062
imp 1063 89
imp 987 1064
imp 975 1065
all 1066
* 17 17
+ 1068 1
= 1069 127
imp 1070 89
all 1071
imp 1072 89
= 926 127
imp 1074 89
all 1075
imp 1076 89
= 522 920
imp 1078 89
all 1079
imp 1080 89
imp 1081 89
imp 1077 1082
imp 1083 89
imp 1084 123
imp 1073 1085
all 1086
all 1087
all 1088
all 1085
imp 979 89
imp 1090 1091
imp 975 1092
all 1093
imp 1094 89
imp 975 1095
imp 1096 89
imp 986 1097
imp 1097 986
imp 1099 89
imp 1098 1100
imp 1101 89
all 1102
= 59 127
imp 1104 89
all 1105
imp 1106 89
imp 1107 89
imp 219 1108
imp 975 1109
all 1110
imp 980 358
imp 1107 1112
all 1113
imp 1114 89
imp 996 1115
imp 1116 89
imp 1111 1117
imp 942 1118
imp 996 1119
all 1120
all 1121
= 971 384
imp 1123 89
all 1124
imp 1125 89
= 59 384
imp 1127 89
all 1128
imp 1129 89
= 1 384
imp 980 1131
imp 1130 1132
all 1133
imp 1134 89
imp 1126 1135
imp 1136 89
imp 1131 89
imp 1138 892
imp 986 1139
all 1140
= 246 69
imp 1142 89
all 1143
imp 1144 89
imp 250 1145
imp 328 1146
all 1147
all 1148
= 340 69
imp 1150 89
all 1151
imp 1152 89
imp 437 1153
all 1154
all 1155
all 1156
= 8 127
imp 1158 89
all 1159
imp 1160 89
imp 1161 979
imp 250 1162
all 1163
imp 136 89
imp 1164 1165
imp 1166 89
imp 1167 89
imp 250 1168
imp 1169 89
imp 1170 89
all 1171
imp 1172 89
all 1173
all 1174
* 183 127
s 1176
= 7 1177
imp 1178 89
all 1179
imp 1180 89
* 1177 1
+ 1182 5
= 1183 142
imp 1184 89
all 1185
imp 1186 89
imp 1187 89
imp 1181 1188
imp 1189 89
* 1 1177
+ 1191 5
= 142 1192
imp 1193 89
all 1194
imp 1195 89
imp 1196 89
imp 1181 1197
imp 1198 89
imp 1190 1199
all 1200
all 1201
all 1202
all 1203
imp 1199 89
all 1205
imp 1206 89
all 1207
all 1208
all 1209
* 5 917
s 1211
= 58 1212
imp 1213 89
all 1214
imp 1215 89
imp 250 1216
all 1217
* 306 59
* 163 70
= 1219 1220
all 1221
all 1222
all 1223
all 1224
= 246 142
imp 1226 89
all 1227
imp 1228 89
= 8 142
imp 1230 89
all 1231
imp 1232 89
= 59 501
imp 1234 89
all 1235
imp 1236 89
imp 1233 1237
imp 250 1238
all 1239
= 25 127
imp 1241 89
all 1242
imp 1243 89
* 183 501
s 1245
* 1246 5
* 258 501
s 1248
* 1249 1
s 1250
= 1247 1251
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
imp 363 1258
imp 1244 1259
imp 1240 1260
imp 1229 1261
all 1262
all 1263
all 1264
all 1265
s 70
* 5 1267
+ 1268 1
* 17 1269
s 1270
s 69
* 1272 1267
= 1271 1273
all 1274
all 1275
all 1276
imp 219 1107
imp 250 1278
all 1279
* 6 142
s 1281
* 1282 1
* 258 142
s 1284
* 1285 17
s 1286
= 1283 1287
imp 1288 89
all 1289
imp 1290 89
imp 280 1291
all 1292
imp 1293 89
all 1294
imp 1295 89
imp 1280 1296
imp 328 1297
all 1298
all 1299
s 263
+ 306 5
* 1301 1302
+ 17 1303
* 1 1302
+ 1305 17
* 1306 258
+ 1307 5
= 1304 1308
all 1309
all 1310
all 1311
all 1312
= 184 1285
imp 1314 89
all 1315
imp 1316 89
* 1 1285
+ 1318 17
= 501 1319
imp 1320 89
all 1321
imp 1322 89
imp 1323 89
imp 1317 1324
imp 1325 89
* 1285 1
= 1327 5
imp 1328 89
all 1329
imp 1330 89
+ 501 5
= 1332 1319
imp 1333 89
all 1334
imp 1335 89
imp 1336 89
imp 1317 1337
imp 1338 89
imp 1331 1339
imp 1326 1340
all 1341
all 1342
all 1343
all 1344
all 1345
= 59 142
imp 1347 89
all 1348
imp 1349 89
imp 1161 1350
imp 250 1351
all 1352
= 5 1319
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
imp 1317 1358
imp 1359 89
* 183 758
s 1361
= 7 1362
imp 1363 89
all 1364
imp 1365 89
v n7
* 1 1362
+ 1368 5
= 1367 1369
imp 1370 89
all 1371
imp 1372 89
imp 1373 89
imp 1366 1374
imp 1375 89
= 127 1369
imp 1377 89
all 1378
imp 1379 89
imp 1380 89
imp 1366 1381
imp 1382 89
imp 1376 1383
imp 732 1384
all 1385
all 1386
imp 1387 89
imp 1360 1388
imp 1389 89
imp 1390 89
all 1391
imp 1392 89
imp 1161 1393
imp 1353 1394
imp 301 1395
all 1396
all 1397
all 1398
all 1399
imp 1199 1233
all 1401
all 1402
all 1403
all 1404
= 184 258
imp 1406 89
all 1407
imp 1408 89
+ 263 17
= 1410 142
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
imp 1409 1415
imp 1416 89
= 264 142
imp 1418 89
all 1419
imp 1420 89
imp 1421 89
imp 262 1422
imp 1423 89
imp 1424 119
imp 1417 1425
all 1426
all 1427
all 1428
all 1429
imp 1199 1190
all 1431
all 1432
all 1433
all 1434
= 7 1285
imp 1436 89
all 1437
imp 1438 89
+ 1318 5
= 501 1440
imp 1441 89
all 1442
imp 1443 89
imp 1444 89
imp 1439 1445
imp 1446 89
imp 1447 119
imp 1326 1448
all 1449
all 1450
all 1451
all 1452
all 1453
= 143 5
imp 1455 89
all 1456
imp 1457 89
* 183 142
s 1459
= 7 1460
imp 1461 89
all 1462
imp 1463 89
* 1 1460
+ 1465 5
= 127 1466
imp 1467 89
all 1468
imp 1469 89
imp 1470 89
imp 1464 1471
imp 1472 89
imp 1376 1473
imp 732 1474
all 1475
all 1476
imp 1477 89
all 1478
imp 1479 89
imp 1458 1480
imp 1164 1481
imp 250 1482
all 1483
all 1484
all 1485
all 1486
s 507
= 522 1488
imp 1489 89
all 1490
imp 1491 89
* 1 1488
+ 1493 127
= 17 1494
imp 1495 89
all 1496
imp 1497 89
imp 1498 89
imp 1492 1499
imp 1500 89
= 184 758
imp 1502 89
all 1503
imp 1504 89
* 183 1367
s 1506
= 7 1507
imp 1508 89
all 1509
imp 1510 89
v n8
* 1 1507
+ 1513 5
= 1512 1514
imp 1515 89
all 1516
imp 1517 89
imp 1518 89
imp 1511 1519
imp 1520 89
imp 1521 1199
imp 1505 1522
all 1523
all 1524
imp 1525 89
imp 1501 1526
imp 1527 89
imp 1528 89
all 1529
imp 1530 89
imp 1531 89
all 1532
imp 1533 89
all 1534
all 1535
all 1536
all 1537
* 183 1512
s 1539
= 7 1540
imp 1541 89
all 1542
imp 1543 89
v n9
* 1 1540
+ 1546 5
= 1545 1547
imp 1548 89
all 1549
imp 1550 89
imp 1551 89
imp 1544 1552
imp 1553 89
imp 1554 1376
imp 732 1555
all 1556
all 1557
= 501 1466
imp 1559 89
all 1560
imp 1561 89
imp 1562 89
imp 1464 1563
imp 1564 89
imp 1565 1376
imp 666 1566
imp 1558 1567
all 1568
all 1569
all 1570
all 1571
all 1572
all 1573
all 1574
= 184 499
imp 1576 89
all 1577
imp 1578 89
* 127 127
+ 1580 759
+ 17 761
= 1581 1582
imp 1583 89
all 1584
imp 1585 89
imp 1586 89
all 1587
imp 1588 89
imp 1579 1589
= 500 17
imp 1591 89
all 1592
imp 1593 89
+ 1068 51
+ 127 1595
* 1367 5
+ 1596 1597
* 1367 1
+ 0 1599
= 1598 1600
imp 1601 89
all 1602
imp 1603 89
imp 1604 89
all 1605
imp 1606 89
imp 1607 89
imp 1591 1608
imp 1609 89
imp 1610 89
all 1611
imp 1612 89
imp 1594 1613
imp 1614 89
imp 1590 1615
imp 1616 89
imp 1617 89
imp 536 1618
imp 1619 89
imp 1620 89
all 1621
imp 1622 89
imp 363 1623
all 1624
= 7 1367
imp 1626 89
all 1627
imp 1628 89
s 758
= 184 1630
imp 1631 89
all 1632
imp 1633 89
* 1512 5
+ 1580 1635
* 1512 1
+ 17 1637
= 1636 1638
imp 1639 89
all 1640
imp 1641 89
imp 1642 89
all 1643
imp 1644 89
imp 1634 1645
+ 1630 1
= 1647 17
imp 1648 89
all 1649
imp 1650 89
* 1545 5
+ 1596 1652
* 1545 1
+ 0 1654
= 1653 1655
imp 1656 89
all 1657
imp 1658 89
imp 1659 89
all 1660
imp 1661 89
imp 1662 89
imp 1648 1663
imp 1664 89
imp 1665 89
all 1666
imp 1667 89
imp 1651 1668
imp 1669 89
imp 1646 1670
imp 1671 89
imp 1672 89
imp 1629 1673
imp 1674 89
imp 1199 1675
imp 732 1676
all 1677
all 1678
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
imp 1625 1685
all 1686
all 1687
all 1688
s 148
+ 1690 1
= 1691 150
imp 1692 89
all 1693
imp 1694 89
imp 123 1695
imp 1005 1696
all 1697
all 1698
all 1699
all 1700
+ 528 472
= 1702 475
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
all 1707
imp 1708 89
all 1709
all 1710
all 1711
+ 17 69
+ 0 70
= 1713 1714
imp 1715 89
all 1716
imp 1717 89
imp 1718 89
all 1719
imp 1720 89
all 1721
+ 1580 51
+ 17 1723
+ 1724 472
+ 0 474
= 1725 1726
imp 1727 89
all 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
imp 1733 89
imp 280 1734
imp 1735 89
imp 1736 89
all 1737
imp 1738 89
imp 328 1739
all 1740
all 1741
* 258 1367
s 1743
= 7 1744
imp 1745 89
all 1746
imp 1747 89
* 1 1744
+ 1749 5
= 1512 1750
imp 1751 89
all 1752
imp 1753 89
imp 1754 89
imp 1748 1755
imp 1756 89
= 1 501
= 5 142
imp 1758 1759
imp 1758 89
imp 1761 119
imp 1762 89
imp 1760 1763
imp 1764 89
imp 1765 89
imp 1757 1766
imp 1767 89
imp 1768 89
all 1769
imp 1770 89
imp 1771 89
all 1772
imp 1773 89
imp 363 1774
all 1775
* 258 1545
s 1777
= 7 1778
imp 1779 89
all 1780
imp 1781 89
v n10
* 1 1778
+ 1784 5
= 1783 1785
imp 1786 89
all 1787
imp 1788 89
imp 1789 89
imp 1782 1790
imp 1791 89
= 1 1367
= 5 758
imp 1793 1794
imp 1793 89
imp 1796 119
imp 1797 89
imp 1795 1798
imp 1799 89
imp 1800 89
imp 1792 1801
imp 1802 89
imp 1803 89
all 1804
imp 1805 89
imp 1199 1806
imp 732 1807
all 1808
all 1809
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
all 1814
imp 1815 89
imp 1776 1816
all 1817
all 1818
all 1819
all 1820
all 1821
= 142 127
imp 1823 358
imp 1823 89
imp 1825 386
imp 1826 89
imp 1824 1827
imp 1828 89
imp 1829 89
all 1830
imp 1831 89
all 1832
all 1833
all 1834
all 1835
all 1816
all 1837
all 1838
all 1839
all 1840
= 128 142
imp 1842 89
all 1843
imp 1844 89
= 25 142
imp 1846 89
all 1847
imp 1848 89
= 5 17
imp 1850 89
imp 723 358
imp 723 89
imp 1853 386
imp 1854 89
imp 1852 1855
imp 1856 89
imp 1857 305
imp 1851 1858
imp 1849 1859
imp 1845 1860
all 1861
all 1862
all 1863
all 1864
= 17 127
imp 1866 89
= 17 142
imp 1868 338
imp 1868 89
imp 1870 358
imp 1871 89
imp 1869 1872
imp 1873 89
imp 1759 338
imp 1759 89
imp 1876 386
imp 1877 89
imp 1875 1878
imp 1879 89
imp 1880 37
imp 1874 1881
imp 1853 1882
imp 1867 1883
all 1884
all 1885
all 1886
all 1887
all 1888
= 184 502
imp 1890 89
all 1891
imp 1892 89
= 7 499
imp 1894 89
all 1895
imp 1896 89
imp 1554 1897
imp 1893 1898
all 1899
all 1900
= 522 1630
imp 1902 89
all 1903
imp 1904 89
* 183 1545
s 1906
= 7 1907
imp 1908 89
all 1909
imp 1910 89
* 1 1907
+ 1912 5
= 1783 1913
imp 1914 89
all 1915
imp 1916 89
imp 1917 89
imp 1911 1918
imp 1919 89
imp 1920 37
imp 1792 1921
imp 1634 1922
imp 1905 1923
all 1924
all 1925
all 1926
* 258 758
s 1928
= 7 1929
imp 1930 89
all 1931
imp 1932 89
* 1 1929
+ 1934 5
= 1367 1935
imp 1936 89
all 1937
imp 1938 89
imp 1939 89
imp 1933 1940
imp 1941 89
= 1 142
imp 1943 723
imp 1943 89
imp 1945 119
imp 1946 89
imp 1944 1947
imp 1948 89
imp 1949 89
imp 1792 1950
imp 1951 89
imp 1952 89
all 1953
imp 1954 89
imp 1376 1955
imp 732 1956
all 1957
all 1958
imp 1376 305
imp 732 1960
all 1961
all 1962
= 522 758
imp 1964 89
all 1965
imp 1966 89
imp 1521 37
imp 1757 1968
imp 1505 1969
imp 1967 1970
all 1971
all 1972
all 1973
imp 1974 89
imp 1963 1975
imp 1976 89
imp 1959 1977
imp 1942 1978
imp 1927 1979
imp 1901 1980
all 1981
all 1982
all 1983
all 1984
all 1985
all 1986
all 1987
= 7 1545
imp 1989 89
all 1990
imp 1991 89
imp 1199 1992
imp 732 1993
all 1994
all 1995
imp 1565 37
imp 1447 1997
imp 1505 1998
imp 1967 1999
all 2000
all 2001
all 2002
= 128 1367
imp 2004 89
all 2005
imp 2006 89
imp 2003 2007
imp 1996 2008
all 2009
all 2010
all 2011
= 7 1630
imp 2013 89
all 2014
imp 2015 89
imp 1199 2016
imp 1893 2017
all 2018
all 2019
imp 1634 1998
imp 1905 2021
all 2022
all 2023
all 2024
= 522 499
imp 2026 89
all 2027
imp 2028 89
imp 2025 2029
imp 2020 2030
imp 2012 2031
all 2032
all 2033
all 2034
all 2035
= 7 758
imp 2037 89
all 2038
imp 2039 89
imp 1199 2040
imp 732 2041
all 2042
all 2043
imp 2003 1845
imp 2044 2045
all 2046
all 2047
all 2048
all 2049
s 150
+ 2051 1
= 2052 18
imp 2053 89
all 2054
imp 2055 89
= 522 17
imp 2057 89
all 2058
imp 2059 89
imp 2056 2060
all 2061
all 2062
all 2063
imp 979 979
imp 102 2065
all 2066
imp 2067 89
imp 92 2068
imp 2069 89
imp 2070 89
imp 102 2071
imp 2072 89
all 2073
imp 1107 979
imp 1350 2075
all 2076
imp 2077 89
imp 979 2078
imp 2079 89
imp 2080 89
imp 1107 2081
imp 2082 89
imp 1350 979
imp 1107 2084
all 2085
imp 2086 89
imp 1107 2087
imp 2088 89
imp 2089 89
imp 979 2090
imp 2091 89
imp 2083 2092
all 2093
all 2094
all 2095
= 474 127
imp 2097 89
all 2098
imp 2099 89
imp 482 681
imp 2100 2101
all 2102
all 2103
all 2104
all 2105
imp 1237 979
imp 1350 2107
all 2108
imp 2109 89
imp 1350 2110
imp 2111 89
imp 2112 89
imp 1107 2113
imp 2114 89
imp 1107 2107
all 2116
imp 2117 89
imp 1350 2118
imp 2119 89
imp 2120 89
imp 979 2121
imp 2122 89
imp 2115 2123
imp 612 2124
all 2125
all 2126
all 2127
all 2128
= 127 0
imp 2130 1850
= 184 142
imp 2132 89
all 2133
imp 2134 89
+ 474 17
= 2136 127
imp 2137 89
all 2138
imp 2139 89
imp 2140 89
imp 2135 2141
imp 2142 89
imp 1229 2143
imp 2144 89
imp 2131 2145
imp 2146 89
imp 1237 2084
all 2148
imp 2149 89
imp 1107 2150
imp 2151 89
imp 2152 89
imp 1350 2153
imp 2154 89
imp 2123 2155
imp 2147 2156
all 2157
all 2158
all 2159
all 2160
imp 2083 89
all 2162
imp 2163 89
imp 1244 2164
all 2165
all 2166
all 2167
all 2164
all 2169
imp 468 445
imp 437 2171
all 2172
all 2173
all 2174
* 306 1
= 2176 163
imp 2177 89
all 2178
imp 2179 89
imp 468 2180
all 2181
all 2182
all 2183
imp 295 89
imp 2180 468
imp 2185 2186
all 2187
all 2188
all 2189
= 340 501
imp 2191 89
all 2192
imp 2193 89
= 340 142
imp 2195 89
all 2196
imp 2197 89
= 59 758
imp 2199 89
all 2200
imp 2201 89
imp 1237 1350
imp 2202 2203
all 2204
imp 2205 89
imp 2198 2206
imp 2207 89
imp 2208 89
imp 2194 2209
imp 2210 89
* 17 501
= 59 2212
imp 2213 89
all 2214
imp 2215 89
* 17 142
= 59 2217
imp 2218 89
all 2219
imp 2220 89
* 17 127
= 59 2222
imp 2223 89
all 2224
imp 2225 89
imp 2221 2226
imp 2216 2227
imp 2211 2228
all 2229
all 2230
all 2231
all 2232
all 2233
imp 119 468
all 2235
all 2236
imp 979 409
imp 1107 2238
all 2239
= 55 17
imp 2241 89
all 2242
imp 2243 89
= 59 51
imp 2245 89
all 2246
imp 2247 89
imp 979 2248
imp 1107 2249
all 2250
imp 2251 89
imp 97 2252
imp 2253 89
imp 2254 89
imp 2244 2255
imp 2256 89
imp 2240 2257
all 2258
all 2259
imp 1107 409
imp 979 2261
all 2262
= 59 306
imp 2264 89
all 2265
imp 2266 89
imp 2267 1107
imp 1107 2267
imp 2269 89
imp 2268 2270
imp 2271 89
imp 2263 2272
all 2273
all 2274
all 2275
imp 1350 409
imp 979 2277
all 2278
imp 2267 979
imp 979 2267
imp 2281 89
imp 2280 2282
imp 2283 89
imp 2279 2284
all 2285
all 2286
all 2287
= 971 127
imp 2289 89
all 2290
imp 2291 89
imp 980 338
imp 1350 2293
all 2294
imp 2295 89
imp 2292 2296
imp 2297 89
imp 437 89
imp 445 89
imp 1153 89
imp 2300 2301
imp 2299 2302
imp 2298 2303
all 2304
all 2305
all 2306
= 971 501
imp 2308 89
all 2309
imp 2310 89
imp 980 1758
imp 2202 2312
all 2313
imp 2314 89
imp 2311 2315
imp 2316 89
* 384 127
+ 2318 51
= 142 2319
* 142 142
+ 2321 759
+ 1580 761
= 2322 2323
imp 2324 89
all 2325
imp 2326 89
imp 2327 89
all 2328
imp 2329 89
imp 2330 37
imp 120 2331
imp 1579 2332
imp 2029 2333
imp 2320 2334
imp 2317 2335
all 2336
all 2337
all 2338
all 2339
all 2340
= 971 142
imp 2342 89
all 2343
imp 2344 89
imp 980 1943
imp 1237 2346
all 2347
imp 2348 89
imp 2345 2349
imp 2350 89
* 384 17
+ 2352 51
= 127 2353
+ 1580 592
+ 1068 595
= 2355 2356
imp 2357 89
all 2358
imp 2359 89
imp 2360 89
all 2361
imp 2362 89
imp 2363 119
imp 262 2364
imp 1409 2365
imp 2354 2366
imp 2351 2367
all 2368
all 2369
all 2370
all 2371
+ 148 592
+ 626 595
= 2373 2374
imp 2375 89
all 2376
imp 2377 89
imp 2378 89
all 2379
imp 2380 89
imp 2381 612
all 2382
all 2383
all 2384
all 2385
imp 612 2381
all 2387
all 2388
all 2389
all 2390
s 163
+ 2392 1
= 2393 69
imp 2394 89
all 2395
imp 2396 89
imp 2397 2060
all 2398
all 2399
all 2400
s 873
+ 2402 1
= 2403 17
imp 2404 89
all 2405
imp 2406 89
* 873 873
s 2408
+ 2409 1
= 2410 1068
imp 2411 89
all 2412
imp 2413 89
imp 2407 2414
all 2415
all 2416
* 501 501
+ 2418 2321
+ 2419 1580
+ 2420 1068
= 2421 59
* 384 758
s 2423
+ 2424 1
= 2425 5
imp 2426 89
all 2427
imp 2428 89
* 384 501
s 2430
+ 2431 1
= 2432 5
imp 2433 89
all 2434
imp 2435 89
* 384 142
s 2437
+ 2438 1
= 2439 5
imp 2440 89
all 2441
imp 2442 89
s 2318
+ 2444 1
= 2445 5
imp 2446 89
all 2447
imp 2448 89
imp 2449 201
imp 2443 2450
imp 2436 2451
imp 2429 2452
imp 2422 2453
all 2454
all 2455
all 2456
all 2457
all 2458
all 2459
s 384
+ 2461 1
= 2462 17
imp 2463 89
all 2464
imp 2465 89
+ 1068 917
+ 2467 51
* 1 142
= 2468 2469
imp 2470 89
imp 536 2471
imp 2472 89
imp 2473 89
imp 250 2474
imp 2475 89
imp 2476 89
all 2477
imp 2478 89
imp 2479 89
all 2480
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
imp 889 2485
imp 2466 2486
imp 1117 2487
all 2488
all 2489
* 1 127
= 2468 2491
imp 2492 89
imp 305 2493
imp 2494 89
imp 2495 89
imp 250 2496
imp 2497 89
imp 2498 89
all 2499
imp 2500 89
imp 2501 89
all 2502
imp 2503 89
imp 2504 89
all 2505
imp 2506 89
hyp
spec 1140 1 2508
mp 986 2509 2508
mp 1138 2510 2508
= 2462 127
imp 2512 89
all 2513
imp 2514 89
= 17 888
* 1 501
= 2468 2517
imp 2518 89
imp 2040 2519
imp 2520 89
imp 2521 89
imp 250 2522
imp 2523 89
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
all 2528
imp 2529 89
imp 2530 89
all 2531
imp 2532 89
imp 2516 2533
imp 2515 2534
imp 2298 2535
spec 2489 5 2508
spec 2536 1 2537
mp 1117 2538 2508
= 384 5
imp 2540 89
= 384 1
imp 2542 89
= 2462 5
imp 2544 89
all 2545
imp 2546 89
imp 2543 2547
imp 975 2548
spec 225 384 2508
spec 2549 5 2550
mp 996 2508 2508
intro 2552
intro 2553
mp 1116 2508 2554
intro 2555
dne 2556
mp 996 2551 2557
= 5 384
refl 384
law 2560
subst 1131 384 5 2508 2561
mp 2559 2508 2562
intro 2563
mp 2541 2558 2564
mp 2466 2539 2565
mp 889 2566 2508
mp 2485 2508 2567
intro 2568
gen 2569
mp 891 2511 2570
intro 2571
dne 2572
mp 2507 2508 2573
intro 2574
+ 905 917
+ 2576 51
* 1 17
= 2577 2578
imp 2579 89
imp 280 2580
imp 2581 89
imp 2582 89
imp 250 2583
imp 2584 89
imp 2585 89
all 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
spec 2505 51 2508
+ 905 899
+ 2593 51
= 2594 64
imp 2595 89
imp 363 2596
imp 2597 89
imp 2598 89
imp 250 2599
imp 2600 89
imp 2601 89
all 2602
imp 2603 89
spec 2589 0 2508
= 246 51
imp 2606 89
all 2607
imp 2608 89
= 2594 55
imp 2610 89
imp 975 2611
imp 2612 89
imp 2613 89
imp 2609 2614
imp 2615 89
spec 2602 51 2508
+ 51 0
= 2618 51
spec 2607 0 2508
add0 51
law 2621
mp 2619 2620 2622
intro 2623
mp 2609 2508 2624
refl 1
law 2626
subst 386 1 384 2508 2627
+ 384 0
= 2629 384
spec 1124 0 2508
= 2629 1
+ 51 51
= 1 2633
= 2633 1
s 2618
= 2636 208
refl 2636
law 2638
subst 2637 2618 51 2622 2639
addS 51 0
law 2641
subst 2635 2636 384 2640 2642
refl 2633
law 2644
subst 2634 2633 384 2643 2645
subst 1131 384 2633 2646 2561
+ 2633 0
add0 2633
law 2649
+ 1 0
= 2629 2651
refl 2629
law 2653
subst 2652 384 2633 2646 2654
subst 2632 2648 2633 2650 2655
subst 2632 2633 384 2647 2656
mp 2630 2631 2657
intro 2658
subst 975 384 1 2628 2659
mp 975 2508 2660
= 2594 1
* 51 384
= 1 2663
= 2663 1
* 51 2633
= 2666 1
+ 905 905
= 2668 1
+ 51 905
= 2670 246
spec 56 51 2508
refl 2670
law 2673
subst 2671 905 51 2672 2674
+ 1 905
= 2668 2676
refl 2668
law 2678
subst 2677 905 51 2672 2679
subst 2669 2670 2633 2675 2680
* 51 246
+ 905 55
= 2682 2683
* 51 8
* 51 5
+ 2686 55
= 2685 2687
all 2688
spec 74 51 2508
spec 2689 51 2690
spec 2684 51 2691
subst 2667 2668 2633 2681 2692
= 2663 55
refl 2663
law 2695
subst 2694 384 2633 2646 2696
subst 2665 2666 2633 2693 2697
subst 2664 2663 2633 2698 2696
+ 1 51
= 2594 2700
= 2593 1
+ 51 899
= 2703 246
mul0 0
law 2705
refl 2703
law 2707
subst 2704 899 0 2706 2708
+ 1 899
= 2593 2710
refl 2593
law 2712
subst 2711 905 51 2672 2713
subst 2702 2703 2618 2709 2714
subst 2702 2618 51 2622 2715
refl 2594
law 2717
subst 2701 2593 51 2716 2718
subst 2662 2633 2663 2699 2719
subst 2610 384 1 2628 2720
mp 2610 2661 2721
intro 2722
mp 2613 2625 2723
intro 2724
mp 2616 2617 2725
intro 2726
mp 2604 2605 2727
intro 2728
mp 2591 2592 2729
intro 2730
mp 2507 2508 2731
intro 2732
mp 1138 2575 2733
intro 2734
dne 2735
intro 2736
gen 2737
intro 2738
* 384 502
= 184 2740
imp 2741 89
all 2742
imp 2743 89
+ 1580 1597
+ 17 1599
= 2745 2746
imp 2747 89
all 2748
imp 2749 89
imp 2750 89
all 2751
imp 2752 89
imp 1893 2753
+ 502 1
= 2755 17
imp 2756 89
all 2757
imp 2758 89
+ 1596 1635
+ 0 1637
= 2760 2761
imp 2762 89
all 2763
imp 2764 89
imp 2765 89
all 2766
imp 2767 89
imp 2768 89
imp 2756 2769
imp 2770 89
imp 2771 89
all 2772
imp 2773 89
imp 2759 2774
imp 2775 89
imp 2754 2776
imp 2777 89
imp 2778 89
imp 2040 2779
imp 2780 89
imp 1199 2781
imp 2744 2782
all 2783
all 2784
imp 2785 89
all 2786
imp 2787 89
imp 2788 89
all 2789
* 384 183
= 7 2791
imp 2792 89
all 2793
imp 2794 89
= 2355 674
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
all 2800
imp 2801 89
imp 1409 2802
+ 1596 759
+ 0 761
= 2804 2805
imp 2806 89
all 2807
imp 2808 89
imp 2809 89
all 2810
imp 2811 89
imp 2812 89
imp 2057 2813
imp 2814 89
imp 2815 89
all 2816
imp 2817 89
imp 2060 2818
imp 2819 89
imp 2803 2820
imp 2821 89
imp 2822 89
imp 305 2823
imp 2824 89
imp 2825 89
all 2826
imp 2827 89
imp 2795 2828
all 2829
* 384 208
imp 1579 2753
imp 1591 2769
imp 2833 89
imp 2834 89
all 2835
imp 2836 89
imp 1594 2837
imp 2838 89
imp 2832 2839
imp 2840 89
imp 2841 89
imp 2040 2842
imp 2843 89
imp 2844 89
all 2845
imp 2846 89
imp 363 2847
all 2848
= 7 1512
imp 2850 89
all 2851
imp 2852 89
+ 1580 1652
+ 17 1654
= 2854 2855
imp 2856 89
all 2857
imp 2858 89
imp 2859 89
all 2860
imp 2861 89
imp 1634 2862
* 1783 5
+ 1596 2864
* 1783 1
+ 0 2866
= 2865 2867
imp 2868 89
all 2869
imp 2870 89
imp 2871 89
all 2872
imp 2873 89
imp 2874 89
imp 1648 2875
imp 2876 89
imp 2877 89
all 2878
imp 2879 89
imp 1651 2880
imp 2881 89
imp 2863 2882
imp 2883 89
imp 2884 89
imp 2853 2885
imp 2886 89
imp 1199 2887
imp 732 2888
all 2889
all 2890
imp 2891 89
all 2892
imp 2893 89
imp 2894 89
all 2895
imp 2896 89
imp 2849 2897
all 2898
spec 1688 5 2508
spec 2899 1 2900
spec 1686 2831 2901
= 7 183
imp 2903 89
all 2904
imp 2905 89
imp 2906 89
spec 915 1 2508
spec 914 6 2908
mp 2907 2909 2508
= 2322 1582
imp 2911 89
all 2912
imp 2913 89
imp 2914 89
all 2915
imp 2916 89
imp 2029 2917
imp 1002 1608
imp 2919 89
imp 2920 89
all 2921
imp 2922 89
imp 1005 2923
imp 2924 89
imp 2918 2925
imp 2926 89
imp 2927 89
imp 536 2928
imp 2929 89
imp 2930 89
all 2931
imp 2932 89
+ 1724 759
= 2934 2805
imp 2935 89
all 2936
imp 2937 89
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
imp 536 2942
imp 2943 89
imp 2944 89
all 2945
+ 1724 1597
= 2947 1600
imp 2948 89
all 2949
imp 2950 89
imp 2951 89
all 2952
imp 2953 89
imp 2954 89
imp 2040 2955
imp 2956 89
imp 2957 89
all 2958
imp 2959 89
imp 728 2960
spec 1741 127 2508
spec 2961 1 2962
imp 975 250
imp 391 2964
imp 123 250
imp 328 2966
all 2967
spec 140 51 2508
spec 2968 384 2969
spec 2965 127 2970
= 2 51
imp 2972 89
all 2973
imp 2974 89
imp 112 256
spec 190 0 2508
spec 2976 51 2977
spec 112 51 2508
mp 2975 2978 2979
mp 391 2971 2980
mp 2345 2508 2508
intro 2982
intro 2983
mp 2350 2508 2984
intro 2985
dne 2986
mp 2345 2981 2987
mp 1229 2963 2988
+ 2418 1597
= 2990 2746
imp 2991 89
all 2992
imp 2993 89
imp 2994 89
all 2995
imp 2996 89
imp 506 2997
= 2755 142
imp 2999 89
all 3000
imp 3001 89
imp 2999 2769
imp 3003 89
imp 3004 89
all 3005
imp 3006 89
imp 3002 3007
imp 3008 89
imp 2998 3009
imp 3010 89
imp 3011 89
imp 2040 3012
imp 3013 89
imp 3014 89
all 3015
imp 3016 89
spec 3015 1 2508
mp 536 2508 2508
= 522 127
imp 3020 89
all 3021
imp 3022 89
spec 196 17 2508
= 2755 5
imp 3025 89
all 3026
imp 3027 89
= 500 5
imp 3029 89
all 3030
imp 3031 89
imp 3028 3032
imp 506 3033
imp 123 3028
imp 2759 3035
all 3036
spec 140 183 2508
spec 3037 258 3038
spec 3034 17 3039
mp 2029 3040 2508
imp 2029 89
imp 3032 89
imp 3043 1233
spec 915 17 2508
spec 3044 258 3045
mp 3042 3046 2508
mp 1005 3041 3047
mp 3023 3024 3048
intro 3049
dne 3050
intro 3051
mp 2918 2508 3052
+ 258 5
= 3054 17
imp 3055 2942
imp 3056 89
spec 2921 5 2508
mp 3055 2508 2508
mp 2941 3059 2508
intro 3060
mp 3057 3058 3061
intro 3062
intro 3063
mp 2924 3053 3064
intro 3065
mp 2927 3019 3066
intro 3067
mp 2930 3018 3068
intro 3069
intro 3070
mp 2941 2508 2508
intro 3072
intro 3073
mp 2943 2508 3074
intro 3075
dne 3076
mp 2941 3071 3077
intro 3078
intro 3019
intro 3080
mp 2943 2508 3081
intro 3082
dne 3083
mp 536 3079 3084
intro 3085
mp 2944 3086 2508
mp 3017 2508 3087
intro 3088
gen 3089
mp 2946 2989 3090
intro 3091
dne 3092
mp 2933 2508 3093
intro 3094
gen 3095
mp 200 2910 3096
intro 3097
dne 3098
mp 2828 2508 3099
intro 3100
= 537 1068
imp 3102 89
imp 536 3103
imp 3104 89
imp 3105 89
all 3106
imp 3107 89
imp 3108 89
all 3109
= 281 1580
imp 3111 89
imp 280 3112
imp 3113 89
imp 3114 89
all 3115
imp 3116 89
imp 3117 89
all 3118
imp 3119 89
imp 250 3120
* 1 1
spec 293 3122 2508
spec 3121 17 3123
spec 2965 17 2970
mp 391 3125 2980
mp 2292 2508 2508
intro 3127
intro 3128
mp 2297 2508 3129
intro 3130
dne 3131
mp 2292 3126 3132
mp 301 3124 3133
mp 3104 2508 3081
intro 3135
dne 3136
mp 536 2508 3137
+ 17 1597
+ 127 1599
= 3139 3140
imp 3141 89
all 3142
imp 3143 89
imp 3144 89
all 3145
imp 3146 89
mp 3102 2508 2508
intro 3148
intro 3149
mp 3104 2508 3150
intro 3151
dne 3152
* 1367 142
+ 3154 17
+ 3155 1597
= 3156 2746
imp 3157 89
all 3158
imp 3159 89
imp 3160 89
all 3161
imp 3162 89
* 1512 127
+ 3164 17
+ 3165 1635
= 3166 1638
imp 3167 89
all 3168
imp 3169 89
imp 3170 89
all 3171
imp 3172 89
all 3173
spec 1711 142 2508
spec 3174 5 3175
spec 3163 1 3176
subst 3147 537 1068 3153 3177
intro 3178
mp 2918 2508 3179
mp 1005 3041 2508
mp 3023 3024 3181
intro 3182
dne 3183
intro 3184
mp 2924 3180 3185
intro 3186
mp 2927 3138 3187
intro 3188
mp 2930 3018 3189
intro 3190
mp 3017 2508 3191
intro 3192
gen 3193
mp 3107 2508 3194
intro 3195
dne 3196
mp 2933 2508 3197
intro 3198
gen 3199
mp 3110 3134 3200
intro 3201
dne 3202
mp 2828 2508 3203
intro 3204
mp 2907 3101 3205
intro 3206
dne 3207
intro 3208
gen 3209
mp 2830 2902 3210
= 500 142
imp 3212 89
all 3213
imp 3214 89
spec 196 127 2508
* 384 258
+ 3217 1
= 3218 142
imp 3219 89
all 3220
imp 3221 89
= 500 3217
imp 3223 89
all 3224
imp 3225 89
* 384 499
= 2755 3227
imp 3228 89
all 3229
imp 3230 89
+ 3227 1
= 3232 5
imp 3233 89
all 3234
imp 3235 89
imp 3236 3028
imp 3231 3237
= 1647 5
imp 3239 89
all 3240
imp 3241 89
imp 123 3242
imp 1651 3243
all 3244
spec 140 258 2508
spec 3245 2791 3246
spec 3238 127 3247
= 7 3227
imp 3249 89
all 3250
imp 3251 89
refl 127
law 3253
subst 1943 127 2353 2508 3254
s 2353
+ 3256 0
= 3257 2791
s 2319
+ 3259 1
= 3260 3217
imp 3261 89
spec 3262 0 2508
+ 3259 0
= 3264 1
+ 17 17
+ 51 3266
+ 51 3267
= 1 3217
= 3217 1
+ 51 17
* 2633 3271
+ 51 127
* 2633 3273
= 3274 1
+ 3271 3271
+ 3273 3273
= 3277 1
+ 17 3271
+ 51 3279
+ 127 3273
+ 51 3281
= 3282 246
+ 127 246
+ 51 128
= 3284 3285
+ 142 8
+ 5 143
= 3287 3288
all 3289
spec 34 17 2508
spec 3290 51 3291
spec 3286 17 3292
refl 3280
law 3294
subst 3283 3279 3267 3293 3295
+ 3273 1
= 3297 3285
+ 51 5
+ 3299 1
+ 51 8
= 3300 3301
all 3302
spec 23 51 2508
spec 3303 17 3304
spec 3298 3271 3305
subst 3278 3280 3268 3296 3306
* 51 3271
+ 3308 3308
* 51 3273
+ 3310 3310
= 3311 1
+ 3271 3308
+ 3273 3310
= 3314 3297
= 3310 1
* 51 17
+ 905 3317
* 51 127
+ 905 3319
= 3320 1
+ 51 3317
+ 51 3319
= 3323 246
spec 56 17 2508
refl 3322
law 3326
subst 3324 3317 17 3325 3327
+ 1 3319
= 3320 3329
refl 3318
law 3331
subst 3330 905 51 2672 3332
subst 3321 3322 3271 3328 3333
spec 2684 17 2691
subst 3316 3318 3271 3334 3335
refl 3313
law 3337
subst 3315 3308 3271 3336 3338
+ 1 3310
= 3311 3340
refl 3309
law 3342
subst 3341 3308 3271 3336 3343
subst 3312 3313 3276 3339 3344
* 2633 1
+ 55 55
= 3346 3347
* 3299 1
+ 55 59
= 3349 3350
all 3351
spec 80 51 2508
spec 3352 51 3353
spec 3348 3271 3354
subst 3275 3309 3276 3345 3355
subst 3275 3276 3268 3307 3356
* 2633 183
* 2633 258
= 3359 3346
= 258 1
+ 17 51
+ 1 127
= 128 3363
spec 15 17 2508
spec 3364 51 3365
+ 127 51
= 1 3367
= 3367 1
+ 17 0
s 3370
+ 127 0
s 3372
= 3373 208
add0 17
law 3375
refl 3371
law 3377
subst 3374 3370 17 3376 3378
addS 17 0
law 3380
subst 3369 3371 183 3379 3381
refl 3362
law 3383
subst 3368 3362 183 3382 3384
subst 3361 3362 3271 3366 3385
refl 3358
law 3387
subst 3360 183 3271 3386 3388
* 1 258
= 3217 3390
refl 2791
law 3392
subst 3391 384 2633 2646 3393
subst 3270 3358 3272 3389 3394
subst 3270 3272 3268 3357 3395
subst 3269 2791 3268 3396 3393
+ 3268 0
add0 3268
law 3399
= 3264 2651
= 3259 1
+ 3267 51
+ 127 127
+ 51 3404
+ 3405 51
= 3406 1
+ 3266 51
+ 51 3408
+ 3404 51
+ 51 3410
= 3411 246
= 3410 1
+ 17 3362
+ 127 3367
= 3415 128
refl 3414
law 3417
subst 3416 3362 3271 3366 3418
+ 3404 1
+ 127 128
= 3420 3421
+ 142 5
+ 3423 1
= 3424 3287
all 3425
spec 23 17 2508
spec 3426 17 3427
spec 3422 51 3428
subst 3413 3414 3279 3419 3429
subst 3413 3279 3267 3293 3430
refl 3409
law 3432
subst 3412 3408 3267 3431 3433
+ 3405 1
+ 51 3420
= 3435 3436
spec 3303 3266 3304
spec 3437 51 3438
subst 3407 3409 3268 3434 3439
s 3267
= 1 3406
+ 3267 0
s 3443
+ 3405 0
s 3445
= 3446 208
add0 3267
law 3448
refl 3444
law 3450
subst 3447 3443 3267 3449 3451
addS 3267 0
law 3453
subst 3407 3444 3441 3452 3454
refl 3403
law 3456
subst 3442 3403 3441 3455 3457
= 3259 208
= 2319 1
= 2319 2700
= 2318 1
* 2633 17
* 2633 127
= 3464 1
+ 3317 3317
+ 3319 3319
= 3467 1
+ 17 3317
+ 127 3319
= 3470 128
refl 3469
law 3472
subst 3471 3317 17 3325 3473
= 3467 3329
refl 3466
law 3476
subst 3475 3317 17 3325 3477
subst 3468 3469 3266 3474 3478
spec 3348 17 3354
subst 3465 3466 3266 3479 3480
= 2318 2491
refl 2352
law 3483
subst 3482 384 2633 2646 3484
subst 3462 3463 3266 3481 3485
refl 2353
law 3487
subst 3461 2352 3266 3486 3488
subst 3460 3408 3267 3431 3489
refl 3256
law 3491
subst 3459 2353 3267 3490 3492
subst 3402 3441 3403 3458 3493
subst 3402 3403 3268 3440 3494
refl 3257
law 3496
subst 3401 3256 3268 3495 3497
subst 3265 3398 3268 3400 3498
subst 3265 3268 2791 3397 3499
mp 3258 3263 3500
intro 3501
subst 3252 2353 127 3255 3502
mp 3226 3248 3503
* 384 1630
= 522 3505
imp 3506 89
all 3507
imp 3508 89
= 184 3505
imp 3510 89
all 3511
imp 3512 89
imp 3513 1998
imp 3509 3514
all 3515
all 3516
all 3517
imp 2744 2041
all 3519
all 3520
= 501 1192
imp 3522 89
all 3523
imp 3524 89
imp 3525 89
imp 1181 3526
imp 3527 89
imp 3528 1629
imp 3513 3529
all 3530
all 3531
s 1367
* 384 3533
= 522 3534
imp 3535 89
all 3536
imp 3537 89
= 184 3534
imp 3539 89
all 3540
imp 3541 89
= 758 1440
imp 3543 89
all 3544
imp 3545 89
imp 3546 89
imp 1439 3547
imp 3548 89
= 758 1466
imp 3550 89
all 3551
imp 3552 89
imp 3553 89
imp 1464 3554
imp 3555 89
imp 3556 37
imp 3549 3557
imp 3542 3558
imp 3538 3559
all 3560
all 3561
all 3562
= 3232 501
imp 3564 89
all 3565
imp 3566 89
imp 3563 3567
imp 3532 3568
imp 1199 2853
imp 3542 3570
all 3571
all 3572
s 1512
* 384 3574
= 522 3575
imp 3576 89
all 3577
imp 3578 89
= 184 3575
imp 3580 89
all 3581
imp 3582 89
imp 3583 1998
imp 3579 3584
all 3585
all 3586
all 3587
+ 2740 1
= 3589 758
imp 3590 89
all 3591
imp 3592 89
imp 3588 3593
imp 3573 3594
all 3595
spec 2049 127 2508
spec 2011 2791 3597
spec 3596 5 3598
spec 3569 1 3599
intro 2508
mp 2775 2508 2508
intro 3602
intro 3603
mp 2777 2508 3604
intro 3605
dne 3606
mp 2775 3601 3607
intro 3608
mp 2754 2508 2508
intro 3610
intro 3611
mp 2777 2508 3612
intro 3613
dne 3614
mp 2754 3609 3615
intro 3616
mp 2778 2508 2508
intro 3618
intro 3619
mp 2780 2508 3620
intro 3621
dne 3622
mp 2778 3617 3623
intro 3624
mp 2040 2508 2508
intro 3626
intro 3627
mp 2780 2508 3628
intro 3629
dne 3630
mp 2040 3625 3631
intro 3632
+ 2321 1635
= 3634 1638
imp 3635 89
all 3636
imp 3637 89
imp 3638 89
all 3639
imp 3640 89
imp 1905 3641
= 1647 127
imp 3643 89
all 3644
imp 3645 89
imp 3643 1663
imp 3647 89
imp 3648 89
all 3649
imp 3650 89
imp 3646 3651
imp 3652 89
imp 3642 3653
imp 3654 89
imp 3655 89
imp 1629 3656
imp 3657 89
imp 1447 3658
imp 3509 3659
= 7 1246
imp 3661 89
all 3662
imp 3663 89
* 1 1246
+ 3665 5
= 758 3666
imp 3667 89
all 3668
imp 3669 89
imp 3670 89
imp 3664 3671
imp 3672 89
= 184 3533
imp 3674 89
all 3675
imp 3676 89
imp 3677 2862
+ 3533 1
= 3679 17
imp 3680 89
all 3681
imp 3682 89
imp 3680 2875
imp 3684 89
imp 3685 89
all 3686
imp 3687 89
imp 3683 3688
imp 3689 89
imp 3678 3690
imp 3691 89
imp 3692 89
imp 2853 3693
imp 3694 89
imp 3673 3695
imp 3542 3696
all 3697
spec 3698 5 2508
spec 3660 1 3699
mp 2744 3700 2508
mp 1199 3701 2508
mp 2781 3633 3702
intro 3703
intro 3704
gen 3705
gen 3706
mp 3521 3600 3707
imp 1905 89
imp 1634 89
spec 3044 502 3045
mp 3709 3711 2508
mp 3646 2508 3712
= 127 17
= 3679 127
+ 142 1595
+ 3716 2864
= 3717 2867
imp 3718 89
all 3719
imp 3720 89
imp 3721 89
all 3722
imp 3723 89
imp 3724 89
imp 3715 3725
imp 3726 89
imp 3727 89
all 3728
imp 3715 89
all 3730
imp 3731 89
= 522 3533
imp 3733 89
all 3734
imp 3735 89
imp 3736 89
spec 3044 1630 3045
mp 3737 3738 2508
mp 3732 2508 3739
= 184 3574
imp 3741 89
all 3742
imp 3743 89
= 7 3574
imp 3745 89
all 3746
imp 3747 89
= 501 1
+ 3533 5
+ 3574 17
= 3751 1
+ 3574 1
+ 3574 5
= 3753 3754
refl 5
law 3756
subst 358 5 1 2508 3757
refl 3679
law 3759
subst 3755 1 5 3758 3760
subst 3752 3679 127 2508 3761
= 1 3751
refl 3750
law 3764
subst 3763 3750 142 2508 3765
subst 3749 3750 127 3762 3766
intro 3767
+ 1580 2864
+ 1068 2866
= 3769 3770
imp 3771 89
all 3772
imp 3773 89
imp 3774 89
all 3775
imp 3776 89
* 384 1367
+ 3778 51
= 1512 3779
= 971 1545
imp 3781 89
all 3782
imp 3783 89
= 59 1783
imp 3785 89
all 3786
imp 3787 89
= 1 1545
imp 980 3789
imp 3788 3790
all 3791
imp 3792 89
imp 3784 3793
imp 3794 89
= 971 1783
imp 3796 89
all 3797
imp 3798 89
v n11
= 59 3800
imp 3801 89
all 3802
imp 3803 89
= 1 1783
imp 980 3805
imp 3804 3806
all 3807
imp 3808 89
imp 3799 3809
imp 3810 89
* 384 1512
+ 3812 51
= 1545 3813
s 1545
= 522 3815
imp 3816 89
all 3817
imp 3818 89
= 7 3815
imp 3820 89
all 3821
imp 3822 89
* 3800 5
+ 2321 3824
* 3800 1
+ 1068 3826
= 3825 3827
imp 3828 89
all 3829
imp 3830 89
imp 3831 89
all 3832
imp 3833 89
imp 3834 543
imp 3823 3835
imp 3819 3836
imp 3814 3837
imp 3811 3838
= 971 3800
imp 3840 89
all 3841
imp 3842 89
v n12
= 59 3844
imp 3845 89
all 3846
imp 3847 89
= 1 3800
imp 980 3849
imp 3848 3850
all 3851
imp 3852 89
imp 3843 3853
imp 3854 89
* 384 1545
+ 3856 51
= 1783 3857
s 1783
= 184 3859
imp 3860 89
all 3861
imp 3862 89
= 7 3859
imp 3864 89
all 3865
imp 3866 89
* 3844 5
+ 1580 3868
* 3844 1
+ 1068 3870
= 3869 3871
imp 3872 89
all 3873
imp 3874 89
imp 3875 89
all 3876
imp 3877 89
imp 3878 119
imp 3867 3879
imp 3863 3880
imp 3858 3881
imp 3855 3882
all 3883
= 971 3844
imp 3885 89
all 3886
imp 3887 89
v n13
= 59 3889
imp 3890 89
all 3891
imp 3892 89
= 1 3844
imp 980 3894
imp 3893 3895
all 3896
imp 3897 89
imp 3888 3898
imp 3899 89
= 3800 2353
* 3889 5
+ 1580 3902
* 3889 1
+ 1068 3904
= 3903 3905
imp 3906 89
all 3907
imp 3908 89
imp 3909 89
all 3910
imp 3911 89
imp 3912 119
imp 262 3913
imp 1409 3914
imp 3901 3915
imp 3900 3916
all 3917
all 3918
spec 2371 1512 2508
spec 3919 1367 3920
spec 3884 5 3921
spec 3839 1 3922
mp 3795 3923 2508
mp 3780 3924 2508
mp 3744 3925 2508
mp 3748 3926 2508
+ 142 51
+ 1580 3928
+ 3929 2864
+ 1068 3928
+ 3931 2866
= 3930 3932
imp 3933 89
all 3934
imp 3935 89
imp 3936 89
all 3937
imp 3938 89
+ 2321 17
+ 3940 3824
+ 1580 17
+ 3942 3826
= 3941 3943
imp 3944 89
all 3945
imp 3946 89
imp 3947 89
all 3948
imp 3949 89
+ 1580 3826
= 3825 3951
imp 3952 89
all 3953
imp 3954 89
imp 3955 89
all 3956
imp 3957 89
imp 3950 3958
+ 2418 17
+ 3960 3868
+ 626 3870
= 3961 3962
imp 3963 89
all 3964
imp 3965 89
imp 3966 89
all 3967
imp 3968 89
+ 2418 3868
+ 127 3870
= 3970 3971
imp 3972 89
all 3973
imp 3974 89
imp 3975 89
all 3976
imp 3977 89
imp 3969 3978
all 3979
+ 148 3902
+ 626 3904
= 3981 3982
imp 3983 89
all 3984
imp 3985 89
imp 3986 89
all 3987
imp 3988 89
+ 142 3902
+ 127 3904
= 3990 3991
imp 3992 89
all 3993
imp 3994 89
imp 3995 89
all 3996
imp 3997 89
imp 3989 3998
all 3999
all 4000
spec 2385 1512 2508
spec 4001 917 4002
spec 3980 3122 4003
spec 3959 3362 4004
+ 501 51
+ 2321 4006
+ 4007 3824
+ 17 3826
= 4008 4009
imp 4010 89
all 4011
imp 4012 89
imp 4013 89
all 4014
imp 4015 89
+ 3122 51
+ 17 4017
+ 3122 3362
+ 917 51
+ 127 4020
= 4021 1
+ 3122 17
+ 51 4023
+ 917 3367
= 1 4025
= 4025 1
+ 3122 3271
+ 917 246
+ 51 926
= 4029 4030
+ 1068 8
+ 5 1069
= 4032 4033
all 4034
spec 34 3122 2508
spec 4035 51 4036
spec 4031 17 4037
= 4025 926
refl 4019
law 4040
subst 4039 3362 3271 3366 4041
subst 4027 4028 4024 4038 4042
subst 4026 4019 4024 4043 4041
+ 51 3122
+ 17 4045
+ 51 917
+ 127 4047
= 4048 1
+ 17 3122
+ 51 4050
+ 127 917
+ 51 4052
= 4053 246
spec 3364 3122 3365
refl 4051
law 4056
subst 4054 4050 4023 4055 4057
spec 3286 3122 3292
subst 4049 4051 4024 4058 4059
= 4021 128
+ 1 917
= 926 4062
spec 15 3122 2508
spec 4063 51 4064
refl 4018
law 4066
subst 4061 4017 4045 4065 4067
subst 4022 4046 4024 4060 4068
subst 4022 4024 4019 4044 4069
+ 17 3824
+ 501 1723
+ 4072 3826
= 4071 4073
imp 4074 89
all 4075
imp 4076 89
imp 4077 89
all 4078
imp 4079 89
+ 17 4020
+ 917 3362
= 1596 1
+ 917 17
+ 51 4084
+ 1068 3367
= 1 4086
= 4086 1
+ 917 3271
+ 1068 246
+ 51 1069
= 4090 4091
+ 1580 8
+ 1580 1
+ 5 4094
= 4093 4095
all 4096
spec 34 917 2508
spec 4097 51 4098
spec 4092 17 4099
= 4086 1069
refl 4082
law 4102
subst 4101 3362 3271 3366 4103
subst 4088 4089 4085 4100 4104
subst 4087 4082 4085 4105 4103
+ 17 4047
+ 51 1068
+ 127 4108
= 4109 1
+ 17 917
+ 51 4111
+ 127 1068
+ 51 4113
= 4114 246
spec 3364 917 3365
refl 4112
law 4117
subst 4115 4111 4084 4116 4118
spec 3286 917 3292
subst 4110 4112 4085 4119 4120
= 1596 128
+ 1 1068
= 1069 4123
spec 15 917 2508
spec 4124 51 4125
refl 4081
law 4127
subst 4122 4020 4047 4126 4128
subst 4083 4107 4085 4121 4129
subst 4083 4085 4082 4106 4130
+ 0 2864
+ 3716 2866
= 4132 4133
imp 4134 89
all 4135
imp 4136 89
imp 4137 89
all 4138
imp 4139 89
+ 142 1723
+ 4141 2864
= 4142 2867
imp 4143 89
all 4144
imp 4145 89
imp 4146 89
all 4147
imp 4148 89
+ 2321 51
+ 501 4150
+ 4151 3824
+ 0 3826
= 4152 4153
imp 4154 89
all 4155
imp 4156 89
imp 4157 89
all 4158
imp 4159 89
+ 0 3824
= 4161 4009
imp 4162 89
all 4163
imp 4164 89
imp 4165 89
all 4166
imp 4167 89
= 4152 4009
imp 4169 89
all 4170
imp 4171 89
imp 4172 89
all 4173
imp 4174 89
imp 4168 4175
imp 4160 4176
+ 2418 51
+ 758 4178
+ 4179 3868
= 4180 3971
imp 4181 89
all 4182
imp 4183 89
imp 4184 89
all 4185
imp 4186 89
+ 127 3868
+ 17 3870
= 4188 4189
imp 4190 89
all 4191
imp 4192 89
imp 4193 89
all 4194
imp 4195 89
= 4180 4189
imp 4197 89
all 4198
imp 4199 89
imp 4200 89
all 4201
imp 4202 89
imp 4196 4203
imp 4187 4204
all 4205
+ 127 3902
+ 17 3904
= 4207 4208
imp 4209 89
all 4210
imp 4211 89
imp 4212 89
all 4213
imp 4214 89
= 3990 4208
imp 4216 89
all 4217
imp 4218 89
imp 4219 89
all 4220
imp 4221 89
imp 4215 4222
imp 3998 4223
all 4224
all 4225
spec 693 1512 2508
spec 4226 4081 4227
spec 4206 0 4228
spec 4177 4018 4229
mp 4149 4230 2508
+ 4072 3824
= 4232 4009
imp 4233 89
all 4234
imp 4235 89
imp 4236 89
all 4237
imp 4238 89
imp 4239 4080
+ 17 3868
= 4241 3971
imp 4242 89
all 4243
imp 4244 89
imp 4245 89
all 4246
imp 4247 89
imp 4196 4248
all 4249
spec 494 1512 2508
spec 4250 4018 4251
spec 4240 0 4252
mp 3724 4253 2508
mp 4140 4231 4254
subst 4080 4081 4082 4131 4255
subst 4016 4018 4019 4070 4256
mp 3939 4005 4257
mp 3777 3927 4258
mp 119 3768 4259
intro 4260
+ 5 3574
s 4262
+ 4263 1
+ 3574 3574
= 4264 4265
imp 4266 89
all 4267
imp 4268 89
s 18
+ 4270 1
+ 3815 5
= 4271 4272
imp 4273 89
all 4274
imp 4275 89
= 184 3815
imp 4277 89
all 4278
imp 4279 89
imp 4276 4280
spec 2063 1 2508
spec 2062 3533 4282
spec 4281 3533 4283
+ 3815 3815
= 7 4285
imp 4286 89
all 4287
imp 4288 89
+ 1 3533
= 142 1
= 3754 1
+ 1 1367
+ 51 4293
= 1 4262
= 4262 1
+ 51 1367
+ 1 4297
+ 5 246
= 4299 3301
spec 34 1 2508
spec 33 51 4301
spec 4300 1367 4302
= 4262 8
= 3574 1
+ 1367 51
+ 1512 1
+ 1 1512
= 4307 4308
spec 15 1367 2508
spec 4309 51 4310
+ 1512 51
= 1 4312
= 4312 1
+ 1367 0
s 4315
+ 1512 0
s 4317
= 4318 208
add0 1367
law 4320
refl 4316
law 4322
subst 4319 4315 1367 4321 4323
addS 1367 0
law 4325
subst 4314 4316 3533 4324 4326
refl 4306
law 4328
subst 4313 4306 3533 4327 4329
subst 4305 4306 4297 4311 4330
refl 4290
law 4332
subst 4304 3533 4297 4331 4333
subst 4296 4298 4294 4303 4334
subst 4295 4290 4294 4335 4333
+ 4297 1
+ 51 1512
+ 4338 5
= 4339 1
+ 1367 1
+ 51 4341
+ 1512 5
+ 51 4343
= 4344 246
spec 4309 1 4310
refl 4342
law 4347
subst 4345 4341 4293 4346 4348
+ 4338 1
+ 51 4307
= 4350 4351
spec 3303 1367 3304
spec 4352 1 4353
subst 4340 4342 4294 4349 4354
= 3754 13
subst 4356 3533 4297 4331 3760
subst 4292 4337 4294 4355 4357
subst 4292 4294 4290 4336 4358
= 1 3754
subst 4360 3679 127 2508 3760
subst 4291 3679 4290 4359 4361
+ 3533 3533
= 3575 1
+ 1367 1367
+ 51 4365
+ 51 4366
= 1 4265
= 4265 1
+ 4297 4297
+ 4338 4338
= 4371 1
+ 1367 4297
+ 51 4373
+ 1512 4338
+ 51 4375
= 4376 246
+ 1512 246
= 4378 4351
+ 1545 8
+ 1545 1
+ 5 4381
= 4380 4382
all 4383
spec 34 1367 2508
spec 4384 51 4385
spec 4379 1367 4386
refl 4374
law 4388
subst 4377 4373 4366 4387 4389
spec 4352 4297 4353
subst 4372 4374 4367 4390 4391
+ 4297 3533
+ 4338 3574
= 4394 4350
refl 4393
law 4396
subst 4395 3533 4297 4331 4397
+ 1 3574
= 4265 4399
refl 4363
law 4401
subst 4400 3533 4297 4331 4402
subst 4369 4393 4370 4398 4403
subst 4369 4370 4367 4392 4404
subst 4368 4363 4367 4405 4402
* 2633 4297
* 2633 4338
= 4408 1
* 51 4297
+ 4410 4410
* 51 4338
+ 4412 4412
= 4413 1
+ 4297 4410
+ 4338 4412
= 4416 4350
= 4412 1
* 51 1367
+ 905 4419
* 51 1512
+ 905 4421
= 4422 1
+ 51 4419
+ 51 4421
= 4425 246
spec 56 1367 2508
refl 4424
law 4428
subst 4426 4419 1367 4427 4429
+ 1 4421
= 4422 4431
refl 4420
law 4433
subst 4432 905 51 2672 4434
subst 4423 4424 4297 4430 4435
spec 2684 1367 2691
subst 4418 4420 4297 4436 4437
refl 4415
law 4439
subst 4417 4410 4297 4438 4440
+ 1 4412
= 4413 4442
refl 4411
law 4444
subst 4443 4410 4297 4438 4445
subst 4414 4415 4370 4441 4446
spec 3348 4297 3354
subst 4409 4411 4370 4447 4448
subst 4409 4370 4367 4392 4449
* 2633 3533
* 2633 3574
= 4452 3346
refl 4451
law 4454
subst 4453 3533 4297 4331 4455
* 1 3574
= 3575 4457
refl 3534
law 4459
subst 4458 384 2633 2646 4460
subst 4364 4451 4407 4456 4461
subst 4364 4407 4367 4450 4462
subst 4364 4367 4363 4406 4463
subst 3028 3534 4363 4464 2508
subst 4289 127 4290 4362 4465
mp 4269 4284 4466
mp 3748 4261 4467
intro 4468
+ 17 3574
s 4470
+ 4471 1
= 4472 4265
imp 4473 89
all 4474
imp 4475 89
= 2052 4272
imp 4477 89
all 4478
imp 4479 89
imp 4480 3819
s 3423
+ 4482 1
= 4483 18
imp 4484 89
all 4485
imp 4486 89
imp 4487 1594
all 4488
spec 2063 5 2508
spec 4489 3533 4490
spec 4481 3533 4491
+ 5 3533
+ 5 1367
+ 51 4494
= 1 4470
= 4470 1
+ 5 4297
+ 17 246
+ 51 25
= 4499 4500
+ 127 8
+ 5 128
= 4502 4503
all 4504
spec 34 5 2508
spec 4505 51 4506
spec 4501 1367 4507
= 4470 25
refl 4493
law 4510
subst 4509 3533 4297 4331 4511
subst 4497 4498 4495 4508 4512
subst 4496 4493 4495 4513 4511
+ 4297 5
+ 4338 17
= 4516 1
+ 1367 5
+ 51 4518
+ 1512 17
+ 51 4520
= 4521 246
spec 4309 5 4310
refl 4519
law 4524
subst 4522 4518 4494 4523 4525
spec 4352 5 4353
subst 4517 4519 4495 4526 4527
= 3751 42
subst 4529 3533 4297 4331 3765
subst 3752 4515 4495 4528 4530
subst 3752 4495 4493 4514 4531
subst 3749 3750 4493 4532 3766
subst 3242 3534 4363 4464 2508
subst 4289 142 4493 4533 4534
mp 4476 4492 4535
mp 3744 4469 4536
intro 4537
mp 3724 2508 2508
intro 4539
intro 4540
mp 3726 2508 4541
intro 4542
dne 4543
mp 3724 4538 4544
intro 4545
mp 3715 2508 2508
intro 4547
intro 4548
mp 3726 2508 4549
intro 4550
dne 4551
mp 3715 4546 4552
intro 4553
mp 3727 4554 2508
mp 1823 2508 4555
intro 4556
gen 4557
mp 3729 3740 4558
intro 4559
dne 4560
intro 4561
mp 1662 2508 2508
intro 4563
intro 4564
mp 3647 2508 4565
intro 4566
dne 4567
mp 1662 4562 4568
intro 4569
mp 3643 2508 2508
intro 4571
intro 4572
mp 3647 2508 4573
intro 4574
dne 4575
mp 3643 4570 4576
intro 4577
mp 3648 4578 2508
mp 3714 2508 4579
intro 4580
gen 4581
mp 3650 3713 4582
intro 4583
dne 4584
mp 37 2508 4585
intro 4586
= 7 3533
imp 4588 89
all 4589
imp 4590 89
+ 1580 917
+ 4592 51
= 1637 4593
imp 4594 89
all 4595
+ 2321 1068
+ 4597 51
+ 4598 1652
= 4599 1655
imp 4600 89
all 4601
imp 4602 89
imp 4603 89
all 4604
imp 4605 89
+ 17 2864
= 4607 2867
imp 4608 89
all 4609
imp 4610 89
imp 4611 89
all 4612
imp 4613 89
= 1654 5
imp 4615 89
all 4616
imp 4617 89
imp 4614 4618
+ 1068 3122
+ 4620 51
spec 470 1367 2508
spec 4619 4621 4622
+ 1596 1654
= 4599 4624
imp 4625 89
all 4626
imp 4627 89
imp 4628 89
all 4629
imp 4630 89
+ 2418 1580
+ 4632 51
+ 4633 2864
+ 4141 2866
= 4634 4635
imp 4636 89
all 4637
imp 4638 89
imp 4639 89
all 4640
imp 4641 89
+ 17 2866
= 4142 4643
imp 4644 89
all 4645
imp 4646 89
imp 4647 89
all 4648
imp 4649 89
= 4634 4643
imp 4651 89
all 4652
imp 4653 89
imp 4654 89
all 4655
imp 4656 89
imp 4650 4657
imp 4642 4658
* 758 758
+ 4660 2321
+ 4661 51
+ 4662 3824
+ 127 3826
= 4663 4664
imp 4665 89
all 4666
imp 4667 89
imp 4668 89
all 4669
imp 4670 89
+ 127 3824
= 4672 4009
imp 4673 89
all 4674
imp 4675 89
imp 4676 89
all 4677
imp 4678 89
= 4663 4009
imp 4680 89
all 4681
imp 4682 89
imp 4683 89
all 4684
imp 4685 89
imp 4679 4686
imp 4671 4687
all 4688
+ 5 4017
+ 142 3868
= 4691 3971
imp 4692 89
all 4693
imp 4694 89
imp 4695 89
all 4696
imp 4697 89
= 4691 4189
imp 4699 89
all 4700
imp 4701 89
imp 4702 89
all 4703
imp 4704 89
imp 4196 4705
imp 4698 4706
all 4707
all 4708
spec 693 1367 2508
spec 4709 4621 4710
spec 4689 4690 4711
spec 4659 0 4712
refl 4690
law 4714
= 4607 4635
imp 4716 89
all 4717
imp 4718 89
imp 4719 89
all 4720
imp 4721 89
+ 1068 4017
+ 1580 4020
= 4724 1
+ 3122 1068
+ 51 4726
= 1 4593
= 4593 1
+ 4726 51
+ 917 1580
+ 4731 51
= 4732 1
+ 3122 4108
spec 4031 1068 4037
+ 3122 1595
+ 917 1723
= 4737 926
+ 1 1580
= 4094 4739
spec 15 1068 2508
spec 4740 51 4741
refl 4736
law 4743
subst 4738 1595 4108 4742 4744
+ 4731 1
+ 917 4094
= 4746 4747
+ 1068 5
+ 4749 1
= 4750 4032
all 4751
spec 23 3122 2508
spec 4752 1068 4753
spec 4748 51 4754
subst 4733 4736 4734 4745 4755
subst 4733 4734 4727 4735 4756
= 4593 2700
spec 4740 3122 4741
refl 4621
law 4760
subst 4758 4620 4726 4759 4761
subst 4729 4730 4727 4757 4762
subst 4728 4621 4727 4763 4761
+ 1068 4045
+ 1580 4047
= 4766 1
+ 51 4620
+ 51 4592
= 4769 246
refl 4768
law 4771
subst 4770 4620 4726 4759 4772
+ 1580 246
+ 51 4094
= 4774 4775
+ 2321 8
+ 2321 1
+ 5 4778
= 4777 4779
all 4780
spec 34 1068 2508
spec 4781 51 4782
spec 4776 3122 4783
subst 4767 4768 4727 4773 4784
= 4724 4094
refl 4723
law 4787
subst 4786 4017 4045 4065 4788
subst 4725 4765 4727 4785 4789
subst 4725 4727 4621 4764 4790
+ 2321 1652
+ 127 1654
= 4792 4793
imp 4794 89
all 4795
imp 4796 89
imp 4797 89
all 4798
imp 4799 89
+ 2418 2864
+ 142 2866
= 4801 4802
imp 4803 89
all 4804
imp 4805 89
imp 4806 89
all 4807
imp 4808 89
+ 3960 2864
+ 148 2866
= 4810 4811
imp 4812 89
all 4813
imp 4814 89
imp 4815 89
all 4816
imp 4817 89
imp 4809 4818
+ 4660 3824
= 4820 4664
imp 4821 89
all 4822
imp 4823 89
imp 4824 89
all 4825
imp 4826 89
+ 4660 17
+ 4828 3824
+ 626 3826
= 4829 4830
imp 4831 89
all 4832
imp 4833 89
imp 4834 89
all 4835
imp 4836 89
imp 4827 4837
all 4838
+ 148 3868
= 4840 3962
imp 4841 89
all 4842
imp 4843 89
imp 4844 89
all 4845
imp 4846 89
imp 4698 4847
all 4848
all 4849
spec 2390 1367 2508
spec 4850 1068 4851
spec 4839 5 4852
spec 4819 4017 4853
mp 3736 2508 2508
mp 4800 4854 4855
subst 4722 4723 4621 4791 4856
subst 4657 4690 4690 4715 4857
mp 4631 4713 4858
mp 1662 4859 2508
mp 4606 4623 4860
= 7 3844
imp 4862 89
all 4863
imp 4864 89
* 1 3800
= 2468 4866
imp 4867 89
imp 4865 4868
imp 4869 89
imp 4870 89
imp 250 4871
imp 4872 89
imp 4873 89
all 4874
imp 4875 89
imp 4876 89
all 4877
imp 4878 89
imp 4879 89
all 4880
imp 4881 89
= 7 3800
imp 4883 89
all 4884
imp 4885 89
+ 2418 917
+ 4887 51
* 1 1783
= 4888 4889
imp 4890 89
imp 4886 4891
imp 4892 89
imp 4893 89
imp 250 4894
imp 4895 89
imp 4896 89
all 4897
imp 4898 89
imp 4899 89
all 4900
imp 4901 89
spec 4880 127 2508
= 7 1783
imp 4904 89
all 4905
imp 4906 89
* 1 1545
= 4598 4908
imp 4909 89
imp 4907 4910
imp 4911 89
imp 4912 89
imp 250 4913
imp 4914 89
imp 4915 89
all 4916
imp 4917 89
spec 4900 5 2508
* 1 1512
= 4593 4920
imp 4921 89
imp 1992 4922
imp 4923 89
imp 4924 89
imp 250 4925
imp 4926 89
spec 4916 1 2508
= 0 1
imp 4929 89
imp 4930 250
imp 112 4931
spec 225 0 2508
spec 4932 1 4933
spec 112 1 2508
mp 112 4934 4935
= 0 4593
= 246 4598
imp 4938 89
all 4939
imp 4940 89
imp 250 4930
spec 204 0 2508
spec 4942 4593 4943
= 4769 4593
spec 4939 4592 2508
+ 51 4597
= 4947 1
+ 51 4731
= 1 4598
= 4598 1
+ 1068 2321
+ 4952 51
= 4953 1
+ 51 1580
+ 917 4955
spec 4092 1580 4099
+ 1068 4150
= 4958 1069
+ 1 2321
= 4778 4960
spec 15 1580 2508
spec 4961 51 4962
refl 4737
law 4964
subst 4959 1723 4955 4963 4965
+ 4952 1
+ 1068 4778
= 4967 4968
+ 1580 5
+ 4970 1
= 4971 4093
all 4972
spec 23 917 2508
spec 4973 1580 4974
spec 4969 51 4975
subst 4954 4737 4956 4966 4976
subst 4954 4956 4949 4957 4977
= 4598 2700
spec 4961 917 4962
refl 4593
law 4981
subst 4979 4592 4731 4980 4982
subst 4951 4732 4949 4978 4983
subst 4950 4593 4949 4984 4982
= 4947 246
refl 4769
law 4987
subst 4986 4592 4731 4980 4988
subst 4948 4949 4593 4985 4989
mp 4945 4946 4990
intro 4991
mp 4941 4944 4992
= 0 1654
subst 386 1 0 2508 2627
* 1545 0
= 1 4996
* 1512 0
mul0 1512
law 4999
refl 4998
law 5001
subst 4997 4998 0 5000 5002
subst 4994 0 1 4995 5003
subst 4929 1637 4593 2508 5004
mp 4937 4993 5005
intro 5006
refl 0
law 5008
subst 206 0 1 2508 5009
mp 206 5007 5010
intro 5011
mp 4930 4936 5012
mp 250 2508 5013
* 384 0
s 5015
+ 5016 1
= 5017 1545
imp 5018 89
all 5019
imp 5020 89
* 384 51
s 5022
+ 5023 1
= 5024 1545
imp 5025 89
all 5026
imp 5027 89
s 2352
+ 5029 1
= 5030 1545
imp 5031 89
all 5032
imp 5033 89
= 2439 1545
imp 5035 89
all 5036
imp 5037 89
+ 4592 905
+ 5039 899
= 5040 4920
+ 4597 905
+ 5042 899
= 5043 59
= 5024 5
imp 5045 89
all 5046
imp 5047 89
= 5017 5
imp 5049 89
all 5050
imp 5051 89
imp 5052 201
imp 5048 5053
imp 2449 5054
imp 2436 5055
imp 5044 5056
+ 4632 905
+ 5058 899
= 5059 59
imp 2443 5054
imp 2429 5061
imp 5060 5062
all 5063
+ 4661 905
+ 5065 1068
= 5066 59
s 3778
+ 5068 1
= 5069 5
imp 5070 89
all 5071
imp 5072 89
imp 5048 2450
imp 2436 5074
imp 5073 5075
imp 5067 5076
all 5077
all 5078
* 1367 1367
+ 5080 2418
+ 5081 1580
+ 5082 1068
= 5083 59
s 3812
+ 5085 1
= 5086 5
imp 5087 89
all 5088
imp 5089 89
imp 2429 2451
imp 5090 5091
imp 5084 5092
all 5093
all 5094
all 5095
* 1512 1512
+ 5097 2321
+ 5098 1580
+ 5099 1068
= 5100 59
s 3856
+ 5102 1
= 5103 5
imp 5104 89
all 5105
imp 5106 89
imp 5107 2452
imp 5101 5108
all 5109
all 5110
all 5111
all 5112
spec 2459 127 2508
spec 5113 5 5114
spec 5096 51 5115
spec 5079 0 5116
spec 5064 1 5117
spec 5057 1512 5118
= 5043 1
= 1654 4908
spec 66 1512 2508
spec 5121 1 5122
= 1 1652
refl 1637
law 5125
subst 5124 1637 4593 2508 5126
subst 4951 1637 4920 5123 5127
+ 4949 0
add0 4949
law 5130
+ 4949 899
+ 51 4952
+ 5133 899
+ 5133 1
= 5134 5135
refl 5132
law 5137
subst 5136 899 0 2706 5138
= 5043 2710
= 5042 1
+ 4731 905
+ 4952 905
= 5143 4967
refl 5142
law 5145
subst 5144 905 51 2672 5146
= 5042 2676
refl 5039
law 5149
subst 5148 4592 4731 4980 5150
subst 5141 5142 4732 5147 5151
subst 5141 4732 4949 4978 5152
refl 5040
law 5154
subst 5140 5039 4949 5153 5155
subst 5120 5132 5129 5139 5156
subst 5120 5129 4949 5131 5157
subst 5120 4949 4593 4985 5158
subst 5120 4593 4920 5128 5159
mp 5041 5119 5160
= 5085 1
refl 1512
law 5163
subst 3789 1512 3779 2508 5164
= 1 3813
= 3813 1
+ 4365 51
+ 1512 1512
+ 5169 51
= 5170 1
+ 1367 4306
+ 1512 4312
= 5173 4307
refl 5172
law 5175
subst 5174 4306 4297 4311 5176
+ 5169 1
+ 1512 4307
= 5178 5179
+ 1545 5
+ 5181 1
= 5182 4380
all 5183
spec 23 1367 2508
spec 5184 1367 5185
spec 5180 51 5186
subst 5171 5172 4373 5177 5187
subst 5171 4373 4366 4387 5188
= 3813 2700
= 3812 1
* 2633 1367
* 2633 1512
= 5193 1
+ 4419 4419
+ 4421 4421
= 5196 1
+ 1367 4419
+ 1512 4421
= 5199 4307
refl 5198
law 5201
subst 5200 4419 1367 4427 5202
= 5196 4431
refl 5195
law 5205
subst 5204 4419 1367 4427 5206
subst 5197 5198 4365 5203 5207
spec 3348 1367 3354
subst 5194 5195 4365 5208 5209
= 3812 4920
refl 3778
law 5212
subst 5211 384 2633 2646 5213
subst 5191 5192 4365 5210 5214
refl 3779
law 5216
subst 5190 3778 4365 5215 5217
subst 5167 5168 4366 5189 5218
subst 5166 3779 4366 5219 5217
s 4365
= 1 5170
+ 4365 0
s 5223
+ 5169 0
s 5225
= 5226 208
add0 4365
law 5228
refl 5224
law 5230
subst 5227 5223 4365 5229 5231
addS 4365 0
law 5233
subst 5171 5224 5221 5232 5234
refl 5168
law 5236
subst 5222 5168 5221 5235 5237
= 5085 208
refl 5068
law 5240
subst 5239 3778 4365 5215 5241
subst 5162 5221 5168 5238 5242
subst 5162 5168 4366 5189 5243
subst 5162 4366 3779 5220 5244
subst 5162 3779 1512 5165 5245
= 5086 5085
imp 5247 89
all 5248
imp 5249 89
= 2439 5085
imp 5251 89
all 5252
imp 5253 89
= 2432 5102
imp 5255 89
all 5256
imp 5257 89
imp 5107 2436
imp 5258 5259
= 2425 17
imp 5261 89
all 5262
imp 5263 89
imp 123 2429
imp 5264 5265
all 5266
spec 140 2444 2508
spec 5267 5068 5268
spec 5260 5068 5269
+ 2437 1
= 5271 3812
imp 5272 89
all 5273
imp 5274 89
+ 2430 1
= 5276 5
imp 5277 89
all 5278
imp 5279 89
= 2432 6
imp 5281 89
all 5282
imp 5283 89
imp 5280 5284
spec 190 2318 2508
spec 5285 3778 5286
= 143 1512
imp 5288 89
all 5289
imp 5290 89
+ 501 1
= 5292 5
imp 5293 89
all 5294
imp 5295 89
= 5276 873
imp 5297 89
all 5298
imp 5299 89
imp 5296 5300
imp 1126 5301
+ 2352 1
= 5303 873
imp 5304 89
all 5305
imp 5306 89
imp 123 5307
imp 1126 5308
all 5309
= 5303 163
imp 5311 89
all 5312
imp 5313 89
imp 123 5314
imp 2292 5315
all 5316
all 5317
spec 172 384 2508
spec 5318 384 5319
spec 5310 127 5320
spec 5302 1367 5321
spec 107 384 2508
mp 1126 5322 5323
= 500 3574
imp 5325 89
all 5326
imp 5327 89
= 2755 6
imp 5329 89
all 5330
imp 5331 89
imp 5332 5296
spec 382 127 2508
spec 5333 1367 5334
mp 5328 5335 2508
mp 5291 5324 5336
mp 5275 5287 5337
mp 5254 5270 5338
spec 107 5068 2508
mp 5250 5339 5340
subst 2436 5068 1512 5246 5341
mp 5038 5161 5342
= 5030 5085
imp 5344 89
all 5345
imp 5346 89
= 2445 5102
imp 5348 89
all 5349
imp 5350 89
imp 5107 2449
imp 5351 5352
= 2439 17
imp 5354 89
all 5355
imp 5356 89
imp 123 2443
imp 5357 5358
all 5359
spec 140 2402 2508
spec 5360 5068 5361
spec 5353 5068 5362
= 5303 3812
imp 5364 89
all 5365
imp 5366 89
+ 2318 1
= 5368 5
imp 5369 89
all 5370
imp 5371 89
= 2445 6
imp 5373 89
all 5374
imp 5375 89
imp 5372 5376
spec 190 873 2508
spec 5377 3778 5378
= 25 1512
imp 5380 89
all 5381
imp 5382 89
= 5368 873
imp 5384 89
all 5385
imp 5386 89
imp 136 5387
imp 1126 5388
spec 5310 5 5320
spec 5389 1367 5390
mp 1126 5391 5323
= 522 6
imp 5393 89
all 5394
imp 5395 89
imp 5396 136
spec 382 5 2508
spec 5397 1367 5398
mp 3744 5399 2508
mp 5383 5392 5400
mp 5367 5379 5401
mp 5347 5363 5402
mp 5250 5403 5340
subst 2449 5068 1512 5246 5404
mp 5034 5343 5405
= 1 5022
= 5022 1
* 2633 51
= 5409 1
spec 3348 51 3354
subst 5410 2668 2633 2681 5411
= 5022 52
refl 5022
law 5414
subst 5413 384 2633 2646 5415
subst 5408 5409 2633 5412 5416
subst 5407 5022 2633 5417 5415
subst 2542 2633 5022 5418 2646
subst 4907 384 5022 5419 2508
mp 5028 5406 5420
= 1 5015
= 5015 1
* 2633 0
mul0 2633
law 5425
* 1 0
= 5015 5427
refl 5015
law 5429
subst 5428 384 2633 2646 5430
subst 5423 5424 0 5426 5431
subst 5422 5015 0 5432 5430
spec 2965 1512 2970
mp 391 5434 2980
mp 3784 2508 2508
intro 5436
intro 5437
mp 3794 2508 5438
intro 5439
dne 5440
mp 3784 5435 5441
subst 4907 0 5015 5433 5442
mp 5021 5421 5443
mp 1992 2508 5444
mp 4921 5445 5128
intro 5446
mp 4924 5014 5447
intro 5448
mp 4927 4928 5449
intro 5450
mp 4918 4919 5451
intro 5452
mp 4902 4903 5453
intro 5454
mp 4882 2508 5455
mp 89 2508 5456
intro 5457
gen 5458
mp 4596 4861 5459
intro 5460
dne 5461
intro 5462
dne 5463
intro 5464
s 4493
+ 5466 1
= 5467 4363
imp 5468 89
all 5469
imp 5470 89
= 4271 3754
imp 5472 89
all 5473
imp 5474 89
imp 5475 3744
spec 2062 1630 4282
spec 5476 1630 5477
= 7 4265
imp 5479 89
all 5480
imp 5481 89
+ 1 1630
= 3750 1
+ 1 758
+ 51 5485
= 1 4493
= 4493 1
+ 51 758
+ 1 5489
spec 4300 758 4302
= 4493 8
= 3533 1
+ 758 51
= 4341 4293
spec 15 758 2508
spec 5495 51 5496
= 1 4306
= 4306 1
+ 758 0
s 5500
= 4316 208
add0 758
law 5503
refl 5501
law 5505
subst 5502 5500 758 5504 5506
addS 758 0
law 5508
subst 5499 5501 1630 5507 5509
refl 5494
law 5511
subst 5498 5494 1630 5510 5512
subst 5493 5494 5489 5497 5513
refl 5483
law 5515
subst 5492 1630 5489 5514 5516
subst 5488 5490 5486 5491 5517
subst 5487 5483 5486 5518 5516
+ 5489 1
= 4515 1
+ 758 1
+ 51 5522
= 4519 246
spec 5495 1 5496
refl 5523
law 5526
subst 5524 5522 5485 5525 5527
= 4337 4342
spec 3303 758 3304
spec 5529 1 5530
subst 5521 5523 5486 5528 5531
= 3750 13
refl 1647
law 5534
subst 5533 1630 5489 5514 5535
subst 5484 5520 5486 5532 5536
subst 5484 5486 5483 5519 5537
= 1 3750
subst 5539 1647 127 2508 5535
subst 4291 1647 5483 5538 5540
+ 1630 1630
= 3534 1
+ 758 758
+ 51 5544
+ 51 5545
= 1 4363
= 4363 1
+ 5489 5489
= 4370 1
+ 758 5489
+ 51 5551
= 4374 246
+ 1367 246
= 5554 4342
+ 1512 8
+ 5 4307
= 5556 5557
all 5558
spec 34 758 2508
spec 5559 51 5560
spec 5555 758 5561
refl 5552
law 5563
subst 5553 5551 5545 5562 5564
spec 5529 5489 5530
subst 5550 5552 5546 5565 5566
+ 5489 1630
= 4393 4337
refl 5568
law 5570
subst 5569 1630 5489 5514 5571
= 4363 4290
refl 5542
law 5574
subst 5573 1630 5489 5514 5575
subst 5548 5568 5549 5572 5576
subst 5548 5549 5546 5567 5577
subst 5547 5542 5546 5578 5575
* 2633 5489
= 4407 1
* 51 5489
+ 5582 5582
= 4411 1
+ 5489 5582
= 4415 4337
= 4410 1
* 51 758
+ 905 5588
= 4420 1
+ 51 5588
= 4424 246
spec 56 758 2508
refl 5591
law 5594
subst 5592 5588 758 5593 5595
+ 1 4419
= 4420 5597
refl 5589
law 5599
subst 5598 905 51 2672 5600
subst 5590 5591 5489 5596 5601
spec 2684 758 2691
subst 5587 5589 5489 5602 5603
refl 5585
law 5605
subst 5586 5582 5489 5604 5606
+ 1 4410
= 4411 5608
refl 5583
law 5610
subst 5609 5582 5489 5604 5611
subst 5584 5585 5549 5607 5612
spec 3348 5489 3354
subst 5581 5583 5549 5613 5614
subst 5581 5549 5546 5567 5615
* 2633 1630
= 4451 3346
refl 5617
law 5619
subst 5618 1630 5489 5514 5620
* 1 3533
= 3534 5622
refl 3505
law 5624
subst 5623 384 2633 2646 5625
subst 5543 5617 5580 5621 5626
subst 5543 5580 5546 5616 5627
subst 5543 5546 5542 5579 5628
subst 3028 3505 5542 5629 2508
subst 5482 127 5483 5541 5630
mp 5471 5478 5631
mp 4591 5465 5632
intro 5633
mp 1662 5634 4568
intro 5635
mp 3643 5636 4576
intro 5637
mp 3648 5638 2508
mp 3714 2508 5639
intro 5640
gen 5641
mp 3650 3713 5642
intro 5643
dne 5644
mp 37 2508 5645
intro 5646
mp 3710 4587 5647
intro 5648
dne 5649
mp 37 2508 5650
intro 5651
= 522 5
imp 5653 89
all 5654
imp 5655 89
imp 5656 89
imp 5657 1161
spec 915 5 2508
spec 5658 502 5659
mp 3710 5660 2508
mp 1651 2508 5661
+ 2321 917
+ 5663 51
= 1637 5664
imp 5665 89
all 5666
+ 2418 1068
+ 5668 51
+ 5669 1652
= 5670 1655
imp 5671 89
all 5672
imp 5673 89
imp 5674 89
all 5675
imp 5676 89
+ 1580 3122
+ 5678 51
spec 4619 5679 4622
= 5670 4624
imp 5681 89
all 5682
imp 5683 89
imp 5684 89
all 5685
imp 5686 89
+ 4660 1580
+ 5688 51
+ 5689 2864
= 5690 4635
imp 5691 89
all 5692
imp 5693 89
imp 5694 89
all 5695
imp 5696 89
= 5690 4643
imp 5698 89
all 5699
imp 5700 89
imp 5701 89
all 5702
imp 5703 89
imp 4650 5704
imp 5697 5705
+ 5080 2321
+ 5707 51
+ 5708 3824
= 5709 4664
imp 5710 89
all 5711
imp 5712 89
imp 5713 89
all 5714
imp 5715 89
= 5709 4009
imp 5717 89
all 5718
imp 5719 89
imp 5720 89
all 5721
imp 5722 89
imp 4679 5723
imp 5716 5724
all 5725
spec 4709 5679 4710
spec 5726 4690 5727
spec 5706 0 5728
+ 1580 4017
+ 2321 4020
= 5731 1
+ 3122 1580
+ 51 5733
= 1 5664
= 5664 1
+ 5733 51
+ 917 2321
+ 5738 51
= 5739 1
+ 3122 4955
spec 4031 1580 4037
+ 3122 1723
+ 917 4150
= 5744 926
refl 5743
law 5746
subst 5745 1723 4955 4963 5747
+ 5738 1
+ 917 4778
= 5749 5750
spec 4752 1580 4753
spec 5751 51 5752
subst 5740 5743 5741 5748 5753
subst 5740 5741 5734 5742 5754
= 5664 2700
spec 4961 3122 4962
refl 5679
law 5758
subst 5756 5678 5733 5757 5759
subst 5736 5737 5734 5755 5760
subst 5735 5679 5734 5761 5759
+ 1580 4045
+ 2321 4047
= 5764 1
+ 51 5678
+ 51 5663
= 5767 246
refl 5766
law 5769
subst 5768 5678 5733 5757 5770
+ 2321 246
+ 51 4778
= 5772 5773
+ 2418 8
+ 2418 1
+ 5 5776
= 5775 5777
all 5778
spec 34 1580 2508
spec 5779 51 5780
spec 5774 3122 5781
subst 5765 5766 5734 5771 5782
= 5731 4778
refl 5730
law 5785
subst 5784 4017 4045 4065 5786
subst 5732 5763 5734 5783 5787
subst 5732 5734 5679 5762 5788
+ 2418 1652
= 5790 4793
imp 5791 89
all 5792
imp 5793 89
imp 5794 89
all 5795
imp 5796 89
+ 4660 2864
= 5798 4802
imp 5799 89
all 5800
imp 5801 89
imp 5802 89
all 5803
imp 5804 89
+ 4828 2864
= 5806 4811
imp 5807 89
all 5808
imp 5809 89
imp 5810 89
all 5811
imp 5812 89
imp 5805 5813
+ 5080 3824
= 5815 4664
imp 5816 89
all 5817
imp 5818 89
imp 5819 89
all 5820
imp 5821 89
+ 5080 17
+ 5823 3824
= 5824 4830
imp 5825 89
all 5826
imp 5827 89
imp 5828 89
all 5829
imp 5830 89
imp 5822 5831
all 5832
spec 4850 1580 4851
spec 5833 5 5834
spec 5814 4017 5835
= 500 3533
imp 5837 89
all 5838
imp 5839 89
mp 5840 2508 2508
mp 5797 5836 5841
subst 4722 5730 5679 5789 5842
subst 5704 4690 4690 4715 5843
mp 5687 5729 5844
mp 1662 5845 2508
mp 5677 5680 5846
+ 4660 917
+ 5848 51
= 5849 4889
imp 5850 89
imp 4886 5851
imp 5852 89
imp 5853 89
imp 250 5854
imp 5855 89
imp 5856 89
all 5857
imp 5858 89
imp 5859 89
all 5860
imp 5861 89
spec 4880 142 2508
= 5669 4908
imp 5864 89
imp 4907 5865
imp 5866 89
imp 5867 89
imp 250 5868
imp 5869 89
imp 5870 89
all 5871
imp 5872 89
spec 5860 5 2508
= 5664 4920
imp 5875 89
imp 1992 5876
imp 5877 89
imp 5878 89
imp 250 5879
imp 5880 89
spec 5871 1 2508
= 0 5664
= 246 5669
imp 5884 89
all 5885
imp 5886 89
spec 4942 5664 4943
= 5767 5664
spec 5885 5663 2508
+ 51 5668
= 5891 1
+ 51 5738
= 1 5669
= 5669 1
+ 1068 2418
+ 5896 51
= 5897 1
+ 51 2321
+ 917 5899
spec 4092 2321 4099
+ 1068 4178
= 5902 1069
+ 1 2418
= 5776 5904
spec 15 2321 2508
spec 5905 51 5906
refl 5744
law 5908
subst 5903 4150 5899 5907 5909
+ 5896 1
+ 1068 5776
= 5911 5912
spec 4973 2321 4974
spec 5913 51 5914
subst 5898 5744 5900 5910 5915
subst 5898 5900 5893 5901 5916
= 5669 2700
spec 5905 917 5906
refl 5664
law 5920
subst 5918 5663 5738 5919 5921
subst 5895 5739 5893 5917 5922
subst 5894 5664 5893 5923 5921
= 5891 246
refl 5767
law 5926
subst 5925 5663 5738 5919 5927
subst 5892 5893 5664 5924 5928
mp 5889 5890 5929
intro 5930
mp 5887 5888 5931
subst 4929 1637 5664 2508 5004
mp 5883 5932 5933
intro 5934
mp 206 5935 5010
intro 5936
mp 4930 4936 5937
mp 250 2508 5938
= 2432 1545
imp 5940 89
all 5941
imp 5942 89
+ 5663 905
+ 5944 899
= 5945 4920
+ 5668 905
+ 5947 899
= 5948 59
imp 2429 5055
imp 5949 5950
+ 5688 905
+ 5952 899
= 5953 59
imp 5073 5061
imp 5954 5955
all 5956
+ 5707 905
+ 5958 1068
= 5959 59
imp 5090 5075
imp 5960 5961
all 5962
all 5963
+ 5097 2418
+ 5965 1580
+ 5966 1068
= 5967 59
imp 5107 5091
imp 5968 5969
all 5970
all 5971
all 5972
* 1545 1545
+ 5974 2321
+ 5975 1580
+ 5976 1068
= 5977 59
* 384 1783
s 5979
+ 5980 1
= 5981 5
imp 5982 89
all 5983
imp 5984 89
imp 5985 2452
imp 5978 5986
all 5987
all 5988
all 5989
all 5990
spec 2459 142 2508
spec 5991 5 5992
spec 5973 51 5993
spec 5964 0 5994
spec 5957 1 5995
spec 5951 1512 5996
= 5948 1
subst 5124 1637 5664 2508 5126
subst 5895 1637 4920 5123 5999
+ 5893 0
add0 5893
law 6002
+ 5893 899
+ 51 5896
+ 6005 899
+ 6005 1
= 6006 6007
refl 6004
law 6009
subst 6008 899 0 2706 6010
= 5948 2710
= 5947 1
+ 5738 905
+ 5896 905
= 6015 5911
refl 6014
law 6017
subst 6016 905 51 2672 6018
= 5947 2676
refl 5944
law 6021
subst 6020 5663 5738 5919 6022
subst 6013 6014 5739 6019 6023
subst 6013 5739 5893 5917 6024
refl 5945
law 6026
subst 6012 5944 5893 6025 6027
subst 5998 6004 6001 6011 6028
subst 5998 6001 5893 6003 6029
subst 5998 5893 5664 5924 6030
subst 5998 5664 4920 6000 6031
mp 5946 5997 6032
= 2432 5085
imp 6034 89
all 6035
imp 6036 89
= 2425 5102
imp 6038 89
all 6039
imp 6040 89
imp 5107 2429
imp 6041 6042
= 5069 17
imp 6044 89
all 6045
imp 6046 89
imp 123 5073
imp 6047 6048
all 6049
spec 140 2438 2508
spec 6050 5068 6051
spec 6043 5068 6052
= 5276 3812
imp 6054 89
all 6055
imp 6056 89
+ 2423 1
= 6058 5
imp 6059 89
all 6060
imp 6061 89
= 2425 6
imp 6063 89
all 6064
imp 6065 89
imp 6062 6066
spec 190 2437 2508
spec 6067 3778 6068
= 5292 1512
imp 6070 89
all 6071
imp 6072 89
= 5522 5
imp 6074 89
all 6075
imp 6076 89
= 6058 873
imp 6078 89
all 6079
imp 6080 89
imp 6077 6081
imp 1126 6082
spec 5310 142 5320
spec 6083 1367 6084
mp 1126 6085 5323
= 2755 3574
imp 6087 89
all 6088
imp 6089 89
= 1647 6
imp 6091 89
all 6092
imp 6093 89
imp 6094 6077
spec 382 142 2508
spec 6095 1367 6096
mp 6090 6097 2508
mp 6073 6086 6098
mp 6057 6069 6099
mp 6037 6053 6100
mp 5250 6101 5340
subst 2429 5068 1512 5246 6102
mp 5943 6033 6103
mp 5034 6104 5405
mp 5028 6105 5420
mp 5021 6106 5443
mp 1992 2508 6107
mp 5875 6108 6000
intro 6109
mp 5878 5939 6110
intro 6111
mp 5881 5882 6112
intro 6113
mp 5873 5874 6114
intro 6115
mp 5862 5863 6116
intro 6117
mp 4882 2508 6118
mp 89 2508 6119
intro 6120
gen 6121
mp 5667 5847 6122
intro 6123
dne 6124
intro 6125
dne 6126
intro 6127
= 127 1
subst 5539 1647 17 2508 5535
subst 6129 1647 5483 5538 6130
subst 3032 3505 5542 5629 2508
subst 5482 17 5483 6131 6132
mp 5471 5478 6133
mp 4591 6128 6134
intro 6135
mp 1664 2508 4565
intro 6137
dne 6138
mp 1662 6136 6139
intro 6140
mp 1648 2508 2508
intro 6142
intro 6143
mp 1664 2508 6144
intro 6145
dne 6146
mp 1648 6141 6147
intro 6148
mp 1665 6149 2508
mp 3714 2508 6150
intro 6151
gen 6152
mp 1667 5662 6153
intro 6154
dne 6155
mp 37 2508 6156
intro 6157
+ 1580 1637
= 3634 6159
imp 6160 89
all 6161
imp 6162 89
imp 6163 89
all 6164
imp 6165 89
+ 2430 51
= 758 6167
= 971 1367
imp 6169 89
all 6170
imp 6171 89
= 59 1512
imp 6173 89
all 6174
imp 6175 89
imp 980 1793
imp 6176 6177
all 6178
imp 6179 89
imp 6172 6180
imp 6181 89
= 971 1512
imp 6183 89
all 6184
imp 6185 89
= 59 1545
imp 6187 89
all 6188
imp 6189 89
= 1 1512
imp 980 6191
imp 6190 6192
all 6193
imp 6194 89
imp 6186 6195
imp 6196 89
+ 2423 51
= 1367 6198
+ 1068 1654
= 5790 6200
imp 6201 89
all 6202
imp 6203 89
imp 6204 89
all 6205
imp 6206 89
imp 6207 6129
imp 4591 6208
imp 5840 6209
imp 6199 6210
imp 6197 6211
imp 3777 119
imp 3748 6213
imp 3744 6214
imp 3780 6215
imp 3795 6216
all 6217
= 1545 2353
+ 1580 3824
= 6220 3827
imp 6221 89
all 6222
imp 6223 89
imp 6224 89
all 6225
imp 6226 89
imp 6227 119
imp 262 6228
imp 1409 6229
imp 6219 6230
imp 3811 6231
all 6232
all 6233
spec 2371 758 2508
spec 6234 501 6235
spec 6218 17 6236
spec 6212 5 6237
mp 6182 6238 2508
mp 6168 6239 2508
mp 1905 6240 2508
mp 1634 6241 2508
+ 17 1635
= 6243 6159
imp 6244 89
all 6245
imp 6246 89
imp 6247 89
all 6248
imp 6249 89
+ 127 1652
= 6251 2855
imp 6252 89
all 6253
imp 6254 89
imp 6255 89
all 6256
imp 6257 89
= 5790 2855
imp 6259 89
all 6260
imp 6261 89
imp 6262 89
all 6263
imp 6264 89
imp 6258 6265
imp 5797 6266
+ 127 2866
= 5798 6268
imp 6269 89
all 6270
imp 6271 89
imp 6272 89
all 6273
imp 6274 89
+ 127 2864
= 6276 4643
imp 6277 89
all 6278
imp 6279 89
imp 6280 89
all 6281
imp 6282 89
= 5798 4643
imp 6284 89
all 6285
imp 6286 89
imp 6287 89
all 6288
imp 6289 89
imp 6283 6290
imp 6275 6291
all 6292
+ 142 3824
= 6294 4664
imp 6295 89
all 6296
imp 6297 89
imp 6298 89
all 6299
imp 6300 89
= 6294 4009
imp 6302 89
all 6303
imp 6304 89
imp 6305 89
all 6306
imp 6307 89
imp 4679 6308
imp 6301 6309
all 6310
all 6311
spec 693 758 2508
spec 6312 1068 6313
spec 6293 1 6314
spec 6267 917 6315
mp 1905 2508 2508
mp 3641 6316 6317
= 4792 2855
imp 6319 89
all 6320
imp 6321 89
imp 6322 89
all 6323
imp 6324 89
+ 17 1652
+ 2321 1654
= 6326 6327
imp 6328 89
all 6329
imp 6330 89
imp 6331 89
all 6332
imp 6333 89
imp 6325 6334
= 4607 6268
imp 6336 89
all 6337
imp 6338 89
imp 6339 89
all 6340
imp 6341 89
imp 6283 6342
all 6343
spec 494 758 2508
spec 6344 917 6345
spec 6335 1 6346
mp 1634 2508 2508
mp 1645 6347 6348
mp 6250 6318 6349
mp 6166 6242 6350
mp 37 2508 6351
intro 6352
mp 3710 6158 6353
intro 6354
dne 6355
mp 37 2508 6356
intro 6357
mp 3709 5652 6358
intro 6359
dne 6360
intro 6361
mp 1669 2508 2508
intro 6363
intro 6364
mp 1671 2508 6365
intro 6366
dne 6367
mp 1669 6362 6368
intro 6369
mp 1646 2508 2508
intro 6371
intro 6372
mp 1671 2508 6373
intro 6374
dne 6375
mp 1646 6370 6376
intro 6377
mp 1672 2508 2508
intro 6379
intro 6380
mp 1674 2508 6381
intro 6382
dne 6383
mp 1672 6378 6384
intro 6385
mp 1629 2508 2508
intro 6387
intro 6388
mp 1674 2508 6389
intro 6390
dne 6391
mp 1629 6386 6392
intro 6393
= 7 1249
imp 6395 89
all 6396
imp 6397 89
* 1 1249
+ 6399 5
= 758 6400
imp 6401 89
all 6402
imp 6403 89
imp 6404 89
imp 6398 6405
imp 6406 89
imp 3736 6325
imp 3715 2875
imp 6409 89
imp 6410 89
all 6411
imp 6412 89
imp 3732 6413
imp 6414 89
imp 6408 6415
imp 6416 89
imp 6417 89
imp 2853 6418
imp 6419 89
imp 6407 6420
imp 3538 6421
= 3769 4643
imp 6423 89
all 6424
imp 6425 89
imp 6426 89
all 6427
imp 6428 89
imp 3744 6429
= 3753 17
imp 6431 89
all 6432
imp 6433 89
+ 1596 3824
= 6435 4153
imp 6436 89
all 6437
imp 6438 89
imp 6439 89
all 6440
imp 6441 89
imp 6442 89
imp 6431 6443
imp 6444 89
imp 6445 89
all 6446
imp 6447 89
imp 6434 6448
imp 6449 89
imp 6430 6450
imp 6451 89
imp 6452 89
imp 1992 6453
imp 6454 89
imp 1376 6455
imp 3583 6456
all 6457
spec 6458 5 2508
spec 6422 1 6459
mp 3513 6460 2508
mp 1565 6461 2508
mp 1675 6394 6462
intro 6463
mp 3652 2508 2508
intro 6465
intro 6466
mp 3654 2508 6467
intro 6468
dne 6469
mp 3652 6464 6470
intro 6471
mp 3642 2508 2508
intro 6473
intro 6474
mp 3654 2508 6475
intro 6476
dne 6477
mp 3642 6472 6478
intro 6479
mp 3655 2508 2508
intro 6481
intro 6482
mp 3657 2508 6483
intro 6484
dne 6485
mp 3655 6480 6486
intro 6487
mp 3657 2508 6389
intro 6489
dne 6490
mp 1629 6488 6491
intro 6492
= 500 3534
imp 6494 89
all 6495
imp 6496 89
* 499 501
s 6498
= 7 6499
imp 6500 89
all 6501
imp 6502 89
* 1 6499
+ 6504 5
= 758 6505
imp 6506 89
all 6507
imp 6508 89
imp 6509 89
imp 6503 6510
imp 6511 89
imp 5840 6265
= 3679 142
imp 6514 89
all 6515
imp 6516 89
imp 6514 2875
imp 6518 89
imp 6519 89
all 6520
imp 6521 89
imp 6517 6522
imp 6523 89
imp 6513 6524
imp 6525 89
imp 6526 89
imp 2853 6527
imp 6528 89
imp 6512 6529
imp 6497 6530
spec 6458 17 2508
spec 6531 1 6532
mp 3509 6533 2508
mp 1447 6534 2508
mp 3658 6493 6535
intro 6536
intro 6537
intro 6538
intro 6539
gen 6540
gen 6541
gen 6542
mp 3518 3708 6543
mp 3222 3504 6544
mp 3215 3216 6545
mp 89 2508 6546
intro 6547
gen 6548
mp 2787 2508 6549
intro 6550
dne 6551
mp 89 2508 6552
intro 6553
gen 6554
mp 2790 3211 6555
intro 6556
dne 6557
intro 6558
dne 6559
intro 6560
intro 6561
intro 6562
gen 6563
gen 6564
mp 2490 2739 6565
intro 6566
s 2461
* 6568 5
* 17 6569
s 6570
+ 6571 1
* 5 6569
= 6572 6573
imp 6574 89
all 6575
imp 6576 89
* 6568 1
s 472
+ 6579 1
= 6580 69
imp 6581 89
all 6582
imp 6583 89
imp 6584 1594
all 6585
spec 2400 5 2508
spec 6586 1 6587
spec 2398 6578 6588
* 6568 17
* 127 6590
s 6591
+ 6592 1
= 6593 5
imp 6594 89
all 6595
imp 6596 89
+ 3122 3122
+ 6598 3122
+ 6599 3122
* 1 6578
+ 917 917
+ 6602 917
+ 6603 917
= 6604 1
+ 3122 6598
+ 3122 6606
= 1 6573
= 6573 1
+ 1 414
+ 1 6610
* 1 6611
+ 5 5
+ 5 6613
+ 5 6614
* 5 6615
= 6616 1
* 1 6610
+ 3122 6618
* 5 6614
+ 917 6620
= 6621 926
= 6620 1
* 1 414
+ 3122 6624
* 5 6613
+ 917 6626
= 6627 926
* 5 8
+ 917 59
= 6629 6630
spec 74 1 2508
spec 73 1 6632
spec 6631 1 6633
refl 6625
law 6635
subst 6628 6624 6598 6634 6636
spec 6631 414 6633
subst 6623 6625 6606 6637 6638
refl 6619
law 6640
subst 6622 6618 6606 6639 6641
spec 6631 6610 6633
subst 6617 6619 6607 6642 6643
= 6573 59
= 6569 1
+ 51 2633
+ 51 6647
* 6648 1
* 6648 5
= 6650 1
* 6647 1
+ 55 6652
* 6647 5
+ 2686 6654
= 6655 1
+ 1 6652
+ 5 6654
= 6658 8
= 6654 1
+ 55 3346
* 2633 5
+ 2686 6662
= 6663 1
+ 1 3346
+ 5 6662
= 6666 8
= 6662 1
+ 2686 2686
= 6669 1
+ 1 55
+ 5 2686
= 6672 8
spec 56 1 2508
refl 6671
law 6675
subst 6673 55 1 6674 6676
+ 1 2686
= 6669 6678
refl 3347
law 6680
subst 6679 55 1 6674 6681
subst 6670 6671 414 6677 6682
spec 3348 1 3354
subst 6668 3347 414 6683 6684
refl 6665
law 6686
subst 6667 3346 414 6685 6687
+ 1 6662
= 6663 6689
refl 6661
law 6691
subst 6690 55 1 6674 6692
subst 6664 6665 6610 6688 6693
= 6652 6661
spec 3352 2633 3353
spec 6695 1 6696
subst 6660 6661 6610 6694 6697
refl 6657
law 6699
subst 6659 6652 6610 6698 6700
+ 1 6654
= 6655 6702
refl 6653
law 6704
subst 6703 55 1 6674 6705
subst 6656 6657 6611 6701 6706
= 6649 6653
spec 3352 6647 3353
spec 6708 1 6709
subst 6651 6653 6611 6707 6710
= 6569 64
= 6568 1
+ 6647 51
= 6714 1
+ 2633 51
+ 51 6716
= 6717 246
+ 2633 1
+ 51 246
= 6719 6720
spec 3303 51 3304
spec 6721 51 6722
refl 6717
law 6724
subst 6718 6716 6647 6723 6725
+ 6647 1
+ 51 6719
= 6727 6728
spec 3303 2633 3304
spec 6729 51 6730
subst 6715 6717 6648 6726 6731
s 6647
= 1 6714
+ 6647 0
s 6735
= 6736 208
add0 6647
law 6738
refl 6736
law 6740
subst 6737 6735 6647 6739 6741
addS 6647 0
law 6743
subst 6715 6736 6733 6742 6744
refl 6714
law 6746
subst 6734 6714 6733 6745 6747
= 6568 208
= 2461 1
s 2633
= 1 6716
= 6716 1
s 2648
= 6754 208
refl 6754
law 6756
subst 6755 2648 2633 2650 6757
addS 2633 0
law 6759
subst 6753 6754 6751 6758 6760
refl 6716
law 6762
subst 6752 6716 6751 6761 6763
= 2461 208
refl 2461
law 6766
subst 6765 384 2633 2646 6767
subst 6750 6751 6716 6764 6768
subst 6750 6716 6647 6723 6769
refl 6568
law 6771
subst 6749 2461 6647 6770 6772
subst 6713 6733 6714 6748 6773
subst 6713 6714 6648 6732 6774
refl 6578
law 6776
subst 6712 6568 6648 6775 6777
subst 6646 6649 6611 6711 6778
refl 6601
law 6780
subst 6645 6578 6611 6779 6781
subst 6609 6612 6607 6644 6782
subst 6608 6601 6607 6783 6781
+ 6606 3122
+ 917 6602
+ 6786 917
= 6787 1
+ 3122 6599
+ 917 6603
= 6790 926
+ 6602 1
+ 917 926
= 6792 6793
spec 4752 3122 4753
spec 6794 3122 6795
refl 6789
law 6797
subst 6791 6599 6606 6796 6798
+ 6786 1
+ 917 6792
= 6800 6801
spec 4752 6598 4753
spec 6802 3122 6803
subst 6788 6789 6607 6799 6804
= 6604 4062
refl 6600
law 6807
subst 6806 6599 6606 6796 6808
subst 6605 6785 6607 6805 6809
subst 6605 6607 6601 6784 6810
+ 1068 1068
+ 6812 1068
+ 6813 1068
= 7 6814
imp 6815 89
all 6816
imp 6817 89
* 2430 2430
* 2437 2437
+ 6819 6820
* 2318 2318
+ 6821 6822
* 2352 2352
+ 6823 6824
* 5 6578
* 2423 2423
+ 6827 6819
+ 6828 6820
+ 6829 6822
= 6830 1
* 6568 2421
+ 4660 2418
+ 6833 2321
+ 6834 1580
* 6568 6835
= 6836 1
* 6568 59
* 6568 69
= 6839 1
+ 64 64
+ 64 6841
+ 64 6842
= 1 6570
= 6570 1
* 5 6611
* 17 6615
= 6847 1
* 5 6610
+ 59 6849
* 17 6614
+ 69 6851
= 6852 1
+ 64 6849
* 5 17
+ 6855 6851
+ 6855 1
= 6856 6857
= 6851 1
* 5 414
+ 59 6860
* 17 6613
+ 69 6862
= 6863 1
+ 64 6860
+ 6855 6862
= 6866 6857
= 6862 1
+ 59 59
+ 69 69
= 6870 1
+ 64 59
+ 6855 69
= 6873 6857
= 70 2578
spec 66 5 2508
spec 6875 1 6876
refl 6872
law 6878
subst 6874 59 64 6877 6879
+ 1 69
= 6870 6881
refl 6869
law 6883
subst 6882 59 64 6877 6884
subst 6871 6872 6841 6880 6885
* 127 8
+ 163 340
= 6887 6888
all 6889
spec 74 5 2508
spec 6890 1 6891
spec 72 1 6892
subst 6868 6869 6841 6886 6893
refl 6865
law 6895
subst 6867 6860 6841 6894 6896
+ 1 6862
= 6863 6898
refl 6861
law 6900
subst 6899 59 64 6877 6901
subst 6864 6865 6842 6897 6902
spec 72 414 6892
subst 6859 6861 6842 6903 6904
refl 6854
law 6906
subst 6858 6849 6842 6905 6907
+ 1 6851
= 6852 6909
refl 6850
law 6911
subst 6910 59 64 6877 6912
subst 6853 6854 6843 6908 6913
spec 72 6610 6892
subst 6848 6850 6843 6914 6915
= 6570 70
refl 6826
law 6918
subst 6917 6578 6611 6779 6919
subst 6845 6846 6843 6916 6920
subst 6844 6826 6843 6921 6919
* 6648 64
* 6648 6855
= 6924 1
* 51 64
* 6647 64
+ 6926 6927
* 51 6855
* 6647 6855
+ 6929 6930
= 6931 1
+ 64 6927
+ 6855 6930
= 6934 6857
= 6930 1
* 2633 64
+ 6926 6937
* 2633 6855
+ 6929 6939
= 6940 1
+ 64 6937
+ 6855 6939
= 6943 6857
= 6939 1
+ 6926 6926
+ 6929 6929
= 6947 1
+ 64 6926
+ 6855 6929
= 6950 6857
spec 56 64 2508
refl 6949
law 6953
subst 6951 6926 64 6952 6954
+ 1 6929
= 6947 6956
refl 6946
law 6958
subst 6957 6926 64 6952 6959
subst 6948 6949 6841 6955 6960
spec 3348 64 3354
subst 6945 6946 6841 6961 6962
refl 6942
law 6964
subst 6944 6937 6841 6963 6965
+ 1 6939
= 6940 6967
refl 6938
law 6969
subst 6968 6926 64 6952 6970
subst 6941 6942 6842 6966 6971
spec 6695 64 6696
subst 6936 6938 6842 6972 6973
refl 6933
law 6975
subst 6935 6927 6842 6974 6976
+ 1 6930
= 6931 6978
refl 6928
law 6980
subst 6979 6926 64 6952 6981
subst 6932 6933 6843 6977 6982
spec 6708 64 6709
subst 6925 6928 6843 6983 6984
* 6648 59
* 6648 69
= 6987 6649
refl 6986
law 6989
subst 6988 59 64 6877 6990
* 1 69
= 6839 6992
refl 6838
law 6994
subst 6993 6568 6648 6775 6995
subst 6840 6986 6923 6991 6996
subst 6840 6923 6843 6985 6997
subst 6840 6843 6826 6922 6998
= 6836 6578
refl 6832
law 7001
subst 7000 2421 59 2508 7002
subst 6837 6838 6826 6999 7003
+ 2418 2418
+ 2418 7005
+ 2418 7006
+ 2321 7007
+ 2321 7008
+ 2321 7009
+ 2321 7010
+ 1580 7011
+ 1580 7012
+ 1580 7013
+ 1580 7014
+ 1068 7015
+ 1068 7016
+ 1068 7017
+ 1068 7018
= 1 6836
+ 2321 2418
+ 1580 7021
+ 1068 7022
* 6648 7023
+ 2418 4660
+ 2321 7025
+ 1580 7026
* 6648 7027
= 7028 1
+ 2321 7006
+ 2321 7030
+ 2321 7031
+ 1580 7032
+ 1580 7033
+ 1580 7034
+ 1068 7035
+ 1068 7036
+ 1068 7037
+ 7023 7038
+ 4660 4660
+ 4660 7040
+ 2418 7041
+ 2418 7042
+ 2418 7043
+ 2321 7044
+ 2321 7045
+ 2321 7046
+ 1580 7047
+ 1580 7048
+ 1580 7049
+ 7027 7050
= 7051 1
+ 7022 7038
+ 1068 7053
+ 7026 7050
+ 1580 7055
= 7056 4094
= 7055 1
+ 1068 7014
+ 1068 7059
+ 1068 7060
+ 1580 7061
+ 4660 7041
+ 2418 7063
+ 2418 7064
+ 2418 7065
+ 2418 7066
+ 2321 7067
+ 2321 7068
+ 2321 7069
+ 1580 7070
+ 1580 7071
+ 1580 7072
+ 2321 7073
= 7074 1
+ 1580 7060
+ 1068 7076
+ 2321 7072
+ 1580 7078
= 7079 4094
= 7078 1
+ 1580 7059
+ 1068 7082
+ 2321 7071
+ 1580 7084
= 7085 4094
+ 2321 4094
+ 1580 4778
= 7087 7088
spec 5779 1068 5780
spec 7089 7014 7090
refl 7083
law 7092
subst 7086 7082 7016 7091 7093
spec 7089 7059 7090
subst 7081 7083 7017 7094 7095
refl 7077
law 7097
subst 7080 7076 7017 7096 7098
spec 7089 7060 7090
subst 7075 7077 7018 7099 7100
+ 7021 7038
+ 1580 7102
+ 7025 7050
+ 2321 7104
= 7105 4778
= 7104 1
+ 1580 7010
+ 1580 7108
+ 1580 7109
+ 1068 7110
+ 1068 7111
+ 1068 7112
+ 2321 7113
+ 2321 7066
+ 2321 7115
+ 2321 7116
+ 1580 7117
+ 1580 7118
+ 1580 7119
+ 2418 7120
= 7121 1
+ 2321 7112
+ 1068 7123
+ 2418 7119
+ 1580 7125
= 7126 4094
= 7125 1
+ 2321 7111
+ 1068 7129
+ 2418 7118
+ 1580 7131
= 7132 4094
= 7131 1
+ 2321 7110
+ 1068 7135
+ 2418 7117
+ 1580 7137
= 7138 4094
= 7137 1
+ 2321 7109
+ 1580 7141
+ 2418 7116
+ 2321 7143
= 7144 4778
= 7143 1
+ 2321 7108
+ 1580 7147
+ 2418 7115
+ 2321 7149
= 7150 4778
+ 2418 4778
+ 2321 5776
= 7152 7153
+ 4660 8
+ 4660 1
+ 5 7156
= 7155 7157
all 7158
spec 34 2321 2508
spec 7159 1580 7160
spec 7154 7010 7161
refl 7148
law 7163
subst 7151 7147 7012 7162 7164
spec 7154 7108 7161
subst 7146 7148 7013 7165 7166
refl 7142
law 7168
subst 7145 7141 7013 7167 7169
spec 7154 7109 7161
subst 7140 7142 7014 7170 7171
refl 7136
law 7173
subst 7139 7135 7014 7172 7174
+ 2418 4094
+ 1580 5776
= 7176 7177
spec 7159 1068 7160
spec 7178 7110 7179
subst 7134 7136 7059 7175 7180
refl 7130
law 7182
subst 7133 7129 7059 7181 7183
spec 7178 7111 7179
subst 7128 7130 7060 7184 7185
refl 7124
law 7187
subst 7127 7123 7060 7186 7188
spec 7178 7112 7179
subst 7122 7124 7061 7189 7190
+ 2418 7038
+ 2321 7192
+ 4660 7050
+ 2418 7194
= 7195 5776
= 7194 1
+ 2418 7037
+ 1068 7198
+ 4660 7049
+ 1580 7200
= 7201 4094
= 7200 1
+ 2418 7036
+ 1068 7204
+ 4660 7048
+ 1580 7206
= 7207 4094
= 7206 1
+ 2418 7035
+ 1068 7210
+ 4660 7047
+ 1580 7212
= 7213 4094
= 7212 1
+ 2418 7034
+ 1580 7216
+ 4660 7046
+ 2321 7218
= 7219 4778
= 7218 1
+ 2418 7033
+ 1580 7222
+ 4660 7045
+ 2321 7224
= 7225 4778
= 7224 1
+ 2418 7032
+ 1580 7228
+ 4660 7044
+ 2321 7230
= 7231 4778
= 7230 1
+ 2418 7031
+ 2321 7234
+ 4660 7043
+ 2418 7236
= 7237 5776
= 7236 1
+ 2418 7030
+ 2321 7240
+ 4660 7042
+ 2418 7242
= 7243 5776
+ 4660 5776
+ 2418 7156
= 7245 7246
+ 5080 8
+ 5080 1
+ 5 7249
= 7248 7250
all 7251
spec 34 2418 2508
spec 7252 2321 7253
spec 7247 7006 7254
refl 7241
law 7256
subst 7244 7240 7008 7255 7257
spec 7247 7030 7254
subst 7239 7241 7009 7258 7259
refl 7235
law 7261
subst 7238 7234 7009 7260 7262
spec 7247 7031 7254
subst 7233 7235 7010 7263 7264
refl 7229
law 7266
subst 7232 7228 7010 7265 7267
+ 4660 4778
+ 2321 7156
= 7269 7270
spec 7252 1580 7253
spec 7271 7032 7272
subst 7227 7229 7108 7268 7273
refl 7223
law 7275
subst 7226 7222 7108 7274 7276
spec 7271 7033 7272
subst 7221 7223 7109 7277 7278
refl 7217
law 7280
subst 7220 7216 7109 7279 7281
spec 7271 7034 7272
subst 7215 7217 7110 7282 7283
refl 7211
law 7285
subst 7214 7210 7110 7284 7286
+ 4660 4094
+ 1580 7156
= 7288 7289
spec 7252 1068 7253
spec 7290 7035 7291
subst 7209 7211 7111 7287 7292
refl 7205
law 7294
subst 7208 7204 7111 7293 7295
spec 7290 7036 7291
subst 7203 7205 7112 7296 7297
refl 7199
law 7299
subst 7202 7198 7112 7298 7300
spec 7290 7037 7291
subst 7197 7199 7113 7301 7302
refl 7193
law 7304
subst 7196 7192 7113 7303 7305
+ 7025 1
= 7307 7246
+ 4660 5
+ 7309 1
= 7310 7155
all 7311
spec 23 2321 2508
spec 7312 2418 7313
spec 7308 7038 7314
subst 7107 7193 7114 7306 7315
subst 7107 7114 7061 7191 7316
refl 7103
law 7318
subst 7106 7102 7061 7317 7319
+ 7026 1
+ 2321 7307
= 7321 7322
+ 2418 5
+ 7324 1
= 7325 5775
all 7326
spec 23 1580 2508
spec 7327 7021 7328
spec 7323 7038 7329
subst 7058 7103 7062 7320 7330
subst 7058 7062 7018 7101 7331
refl 7054
law 7333
subst 7057 7053 7018 7332 7334
+ 7027 1
+ 1580 7321
= 7336 7337
+ 2321 5
+ 7339 1
= 7340 4777
all 7341
spec 23 1068 2508
spec 7342 7022 7343
spec 7338 7038 7344
subst 7052 7054 7019 7335 7345
* 51 7023
* 6647 7023
+ 7347 7348
* 51 7027
* 6647 7027
+ 7350 7351
= 7352 1
+ 7023 7348
+ 7027 7351
= 7355 7336
= 7351 1
+ 2321 7005
+ 2321 7358
+ 1580 7359
+ 1580 7360
+ 1068 7361
+ 1068 7362
+ 7023 7363
+ 2418 7040
+ 2418 7365
+ 2321 7366
+ 2321 7367
+ 1580 7368
+ 1580 7369
+ 7027 7370
= 7371 1
+ 7022 7363
+ 1068 7373
+ 7026 7370
+ 1580 7375
= 7376 4094
= 7375 1
+ 1068 7034
+ 1068 7379
+ 1580 7380
+ 1580 7046
+ 1580 7382
+ 2321 7383
= 7384 1
+ 1580 7379
+ 1068 7386
+ 2321 7382
+ 1580 7388
= 7389 4094
spec 7089 7034 7090
refl 7387
law 7392
subst 7390 7386 7036 7391 7393
spec 7089 7379 7090
subst 7385 7387 7037 7394 7395
+ 7021 7363
+ 1580 7397
+ 7025 7370
+ 2321 7399
= 7400 4778
= 7399 1
+ 1580 7031
+ 1580 7403
+ 1068 7404
+ 1068 7405
+ 2321 7406
+ 2321 7043
+ 2321 7408
+ 1580 7409
+ 1580 7410
+ 2418 7411
= 7412 1
+ 2321 7405
+ 1068 7414
+ 2418 7410
+ 1580 7416
= 7417 4094
= 7416 1
+ 2321 7404
+ 1068 7420
+ 2418 7409
+ 1580 7422
= 7423 4094
= 7422 1
+ 2321 7403
+ 1580 7426
+ 2418 7408
+ 2321 7428
= 7429 4778
spec 7154 7031 7161
refl 7427
law 7432
subst 7430 7426 7033 7431 7433
spec 7154 7403 7161
subst 7425 7427 7034 7434 7435
refl 7421
law 7437
subst 7424 7420 7034 7436 7438
spec 7178 7404 7179
subst 7419 7421 7379 7439 7440
refl 7415
law 7442
subst 7418 7414 7379 7441 7443
spec 7178 7405 7179
subst 7413 7415 7380 7444 7445
+ 2418 7363
+ 2321 7447
+ 4660 7370
+ 2418 7449
= 7450 5776
= 7449 1
+ 2418 7362
+ 1068 7453
+ 4660 7369
+ 1580 7455
= 7456 4094
= 7455 1
+ 2418 7361
+ 1068 7459
+ 4660 7368
+ 1580 7461
= 7462 4094
= 7461 1
+ 2418 7360
+ 1580 7465
+ 4660 7367
+ 2321 7467
= 7468 4778
= 7467 1
+ 2418 7359
+ 1580 7471
+ 4660 7366
+ 2321 7473
= 7474 4778
= 7473 1
+ 2418 7358
+ 2321 7477
+ 4660 7365
+ 2418 7479
= 7480 5776
spec 7247 7005 7254
refl 7478
law 7483
subst 7481 7477 7030 7482 7484
spec 7247 7358 7254
subst 7476 7478 7031 7485 7486
refl 7472
law 7488
subst 7475 7471 7031 7487 7489
spec 7271 7359 7272
subst 7470 7472 7403 7490 7491
refl 7466
law 7493
subst 7469 7465 7403 7492 7494
spec 7271 7360 7272
subst 7464 7466 7404 7495 7496
refl 7460
law 7498
subst 7463 7459 7404 7497 7499
spec 7290 7361 7291
subst 7458 7460 7405 7500 7501
refl 7454
law 7503
subst 7457 7453 7405 7502 7504
spec 7290 7362 7291
subst 7452 7454 7406 7505 7506
refl 7448
law 7508
subst 7451 7447 7406 7507 7509
spec 7308 7363 7314
subst 7402 7448 7407 7510 7511
subst 7402 7407 7380 7446 7512
refl 7398
law 7514
subst 7401 7397 7380 7513 7515
spec 7323 7363 7329
subst 7378 7398 7381 7516 7517
subst 7378 7381 7037 7396 7518
refl 7374
law 7520
subst 7377 7373 7037 7519 7521
spec 7338 7363 7344
subst 7372 7374 7038 7522 7523
* 2633 7023
+ 7347 7525
* 2633 7027
+ 7350 7527
= 7528 1
+ 7023 7525
+ 7027 7527
= 7531 7336
= 7527 1
+ 7023 7023
+ 7027 7027
= 7535 1
+ 7022 7023
+ 1068 7537
+ 7026 7027
+ 1580 7539
= 7540 4094
= 7539 1
+ 1068 7360
+ 1580 7543
spec 7089 7360 7090
+ 7021 7023
+ 1580 7546
+ 7025 7027
+ 2321 7548
= 7549 4778
= 7548 1
+ 1580 7358
+ 1068 7552
+ 2321 7553
+ 2321 7365
+ 1580 7555
+ 2418 7556
= 7557 1
+ 2321 7552
+ 1068 7559
+ 2418 7555
+ 1580 7561
= 7562 4094
spec 7154 7358 7161
refl 7560
law 7565
subst 7563 7559 7360 7564 7566
spec 7178 7552 7179
subst 7558 7560 7543 7567 7568
+ 2418 7023
+ 2321 7570
+ 4660 7027
+ 2418 7572
= 7573 5776
= 7572 1
+ 2418 7022
+ 1068 7576
+ 4660 7026
+ 1580 7578
= 7579 4094
= 7578 1
+ 2418 7021
+ 1580 7582
+ 4660 7025
+ 2321 7584
= 7585 4778
spec 7247 2418 7254
refl 7583
law 7588
subst 7586 7582 7358 7587 7589
spec 7271 7021 7272
subst 7581 7583 7552 7590 7591
refl 7577
law 7593
subst 7580 7576 7552 7592 7594
spec 7290 7022 7291
subst 7575 7577 7553 7595 7596
refl 7571
law 7598
subst 7574 7570 7553 7597 7599
spec 7308 7023 7314
subst 7551 7571 7554 7600 7601
subst 7551 7554 7543 7569 7602
refl 7547
law 7604
subst 7550 7546 7543 7603 7605
spec 7323 7023 7329
subst 7542 7547 7544 7606 7607
subst 7542 7544 7362 7545 7608
refl 7538
law 7610
subst 7541 7537 7362 7609 7611
spec 7338 7023 7344
subst 7536 7538 7363 7612 7613
+ 7347 7347
+ 7350 7350
= 7616 1
+ 7023 7347
+ 7027 7350
= 7619 7336
= 7350 1
* 51 1068
* 51 7022
+ 7622 7623
* 51 1580
* 51 7026
+ 7625 7626
= 7627 1
+ 1068 7623
+ 1580 7626
= 7630 4094
= 7626 1
* 51 7021
+ 7625 7633
* 51 2321
* 51 7025
+ 7635 7636
= 7637 1
+ 1580 7633
+ 2321 7636
= 7640 4778
= 7636 1
* 51 2418
+ 7635 7643
* 51 4660
+ 7643 7645
= 7646 1
+ 2321 7643
+ 2418 7645
= 7649 5776
spec 56 2418 2508
refl 7648
law 7652
subst 7650 7643 2418 7651 7653
+ 1 7645
= 7646 7655
spec 56 2321 2508
refl 7644
law 7658
subst 7656 7635 2321 7657 7659
subst 7647 7648 7021 7654 7660
* 51 5776
+ 7643 55
= 7662 7663
spec 2689 2321 2690
spec 7664 2418 7665
subst 7642 7644 7021 7661 7666
refl 7639
law 7668
subst 7641 7633 7021 7667 7669
+ 1 7636
= 7637 7671
spec 56 1580 2508
refl 7634
law 7674
subst 7672 7625 1580 7673 7675
subst 7638 7639 7022 7670 7676
* 51 4778
+ 7635 55
= 7678 7679
spec 2689 1580 2690
spec 7680 7021 7681
subst 7632 7634 7022 7677 7682
refl 7629
law 7684
subst 7631 7623 7022 7683 7685
+ 1 7626
= 7627 7687
spec 56 1068 2508
refl 7624
law 7690
subst 7688 7622 1068 7689 7691
subst 7628 7629 7023 7686 7692
* 51 4094
+ 7625 55
= 7694 7695
spec 2689 1068 2690
spec 7696 7022 7697
subst 7621 7624 7023 7693 7698
refl 7618
law 7700
subst 7620 7347 7023 7699 7701
+ 1 7350
= 7616 7703
refl 7615
law 7705
subst 7704 7347 7023 7699 7706
subst 7617 7618 7534 7702 7707
spec 3348 7023 3354
subst 7533 7615 7534 7708 7709
subst 7533 7534 7363 7614 7710
refl 7530
law 7712
subst 7532 7525 7363 7711 7713
+ 1 7527
= 7528 7715
refl 7526
law 7717
subst 7716 7347 7023 7699 7718
subst 7529 7530 7364 7714 7719
spec 6695 7023 6696
subst 7357 7526 7364 7720 7721
subst 7357 7364 7038 7524 7722
refl 7354
law 7724
subst 7356 7348 7038 7723 7725
+ 1 7351
= 7352 7727
refl 7349
law 7729
subst 7728 7347 7023 7699 7730
subst 7353 7354 7039 7726 7731
spec 6708 7023 6709
subst 7029 7349 7039 7732 7733
subst 7029 7039 7019 7346 7734
* 6648 2421
* 6648 6835
= 7737 6649
= 6835 1
+ 7022 1068
+ 7026 1580
= 7741 1
+ 1068 7021
+ 1580 7743
spec 7089 7021 7090
+ 7021 1068
+ 1580 7746
+ 7025 1580
+ 2321 7748
= 7749 4778
= 7748 1
+ 2321 5896
spec 7178 2418 7179
+ 2321 5668
+ 2418 5688
= 7755 5776
+ 1 4660
= 7156 7757
spec 15 2418 2508
spec 7758 1068 7759
refl 7754
law 7761
subst 7756 5668 5896 7760 7762
spec 7308 1068 7314
subst 7751 7754 7752 7763 7764
subst 7751 7752 7743 7753 7765
refl 7747
law 7767
subst 7750 7746 7743 7766 7768
spec 7323 1068 7329
subst 7742 7747 7744 7769 7770
subst 7742 7744 7023 7745 7771
= 6835 4739
= 6834 1
+ 7021 1580
+ 7025 2321
= 7776 1
+ 1580 2418
+ 2321 7778
spec 7154 2418 7161
+ 2321 4632
+ 2418 4661
= 7782 5776
spec 7758 1580 7759
refl 7781
law 7785
subst 7783 4632 7778 7784 7786
spec 7308 1580 7314
subst 7777 7781 7779 7787 7788
subst 7777 7779 7022 7780 7789
= 6834 4960
spec 7758 2321 7759
refl 2420
law 7793
subst 7791 2419 7021 7792 7794
subst 7774 7775 7022 7790 7795
refl 2421
law 7797
subst 7773 2420 7022 7796 7798
subst 7739 7740 7023 7772 7799
refl 7736
law 7801
subst 7738 2421 7023 7800 7802
* 1 6835
= 6836 7804
subst 7805 6568 6648 6775 7002
subst 6837 7736 7024 7803 7806
subst 6837 7024 7019 7735 7807
subst 7020 6832 7019 7808 7002
+ 1068 6812
+ 1068 7810
+ 7015 7811
+ 2321 7070
+ 1580 1580
+ 1580 7814
+ 1580 7815
+ 7813 7816
= 7817 1
+ 1068 7061
+ 1580 7819
+ 1580 7073
+ 2321 7821
= 7822 1
+ 1068 7062
+ 1580 7074
= 7825 4094
refl 7824
law 7827
subst 7826 7062 7018 7101 7828
spec 7089 7061 7090
subst 7823 7824 7019 7829 7830
+ 7014 7811
+ 1580 7832
+ 7070 7816
+ 2321 7834
= 7835 4778
= 7834 1
+ 1068 7013
+ 1068 7838
+ 1068 7839
+ 1068 7840
+ 1580 7841
+ 1580 7069
+ 1580 7843
+ 1580 7844
+ 1580 7845
+ 2321 7846
= 7847 1
+ 1580 7840
+ 1068 7849
+ 2321 7845
+ 1580 7851
= 7852 4094
= 7851 1
+ 1580 7839
+ 1068 7855
+ 2321 7844
+ 1580 7857
= 7858 4094
= 7857 1
+ 1580 7838
+ 1068 7861
+ 2321 7843
+ 1580 7863
= 7864 4094
spec 7089 7013 7090
refl 7862
law 7867
subst 7865 7861 7059 7866 7868
spec 7089 7838 7090
subst 7860 7862 7060 7869 7870
refl 7856
law 7872
subst 7859 7855 7060 7871 7873
spec 7089 7839 7090
subst 7854 7856 7061 7874 7875
refl 7850
law 7877
subst 7853 7849 7061 7876 7878
spec 7089 7840 7090
subst 7848 7850 7819 7879 7880
+ 7013 7811
+ 1580 7882
+ 7069 7816
+ 2321 7884
= 7885 4778
= 7884 1
+ 1068 7012
+ 1068 7888
+ 1068 7889
+ 1068 7890
+ 1580 7891
+ 1580 7068
+ 1580 7893
+ 1580 7894
+ 1580 7895
+ 2321 7896
= 7897 1
+ 1580 7890
+ 1068 7899
+ 2321 7895
+ 1580 7901
= 7902 4094
= 7901 1
+ 1580 7889
+ 1068 7905
+ 2321 7894
+ 1580 7907
= 7908 4094
= 7907 1
+ 1580 7888
+ 1068 7911
+ 2321 7893
+ 1580 7913
= 7914 4094
spec 7089 7012 7090
refl 7912
law 7917
subst 7915 7911 7838 7916 7918
spec 7089 7888 7090
subst 7910 7912 7839 7919 7920
refl 7906
law 7922
subst 7909 7905 7839 7921 7923
spec 7089 7889 7090
subst 7904 7906 7840 7924 7925
refl 7900
law 7927
subst 7903 7899 7840 7926 7928
spec 7089 7890 7090
subst 7898 7900 7841 7929 7930
+ 7012 7811
+ 1580 7932
+ 7068 7816
+ 2321 7934
= 7935 4778
= 7934 1
+ 1068 7011
+ 1068 7938
+ 1068 7939
+ 1068 7940
+ 1580 7941
+ 1580 7067
+ 1580 7943
+ 1580 7944
+ 1580 7945
+ 2321 7946
= 7947 1
+ 1580 7940
+ 1068 7949
+ 2321 7945
+ 1580 7951
= 7952 4094
= 7951 1
+ 1580 7939
+ 1068 7955
+ 2321 7944
+ 1580 7957
= 7958 4094
= 7957 1
+ 1580 7938
+ 1068 7961
+ 2321 7943
+ 1580 7963
= 7964 4094
spec 7089 7011 7090
refl 7962
law 7967
subst 7965 7961 7888 7966 7968
spec 7089 7938 7090
subst 7960 7962 7889 7969 7970
refl 7956
law 7972
subst 7959 7955 7889 7971 7973
spec 7089 7939 7090
subst 7954 7956 7890 7974 7975
refl 7950
law 7977
subst 7953 7949 7890 7976 7978
spec 7089 7940 7090
subst 7948 7950 7891 7979 7980
+ 7011 7811
+ 1580 7982
+ 7067 7816
+ 2321 7984
= 7985 4778
= 7984 1
+ 1068 7010
+ 1068 7988
+ 1068 7989
+ 1068 7990
+ 2321 7991
+ 1580 7066
+ 1580 7993
+ 1580 7994
+ 1580 7995
+ 2418 7996
= 7997 1
+ 2321 7990
+ 1068 7999
+ 2418 7995
+ 1580 8001
= 8002 4094
= 8001 1
+ 2321 7989
+ 1068 8005
+ 2418 7994
+ 1580 8007
= 8008 4094
= 8007 1
+ 2321 7988
+ 1068 8011
+ 2418 7993
+ 1580 8013
= 8014 4094
spec 7178 7010 7179
refl 8012
law 8017
subst 8015 8011 7938 8016 8018
spec 7178 7988 7179
subst 8010 8012 7939 8019 8020
refl 8006
law 8022
subst 8009 8005 7939 8021 8023
spec 7178 7989 7179
subst 8004 8006 7940 8024 8025
refl 8000
law 8027
subst 8003 7999 7940 8026 8028
spec 7178 7990 7179
subst 7998 8000 7941 8029 8030
+ 7010 7811
+ 2321 8032
+ 7066 7816
+ 2418 8034
= 8035 5776
= 8034 1
+ 1068 7009
+ 1068 8038
+ 1068 8039
+ 1068 8040
+ 2321 8041
+ 1580 7065
+ 1580 8043
+ 1580 8044
+ 1580 8045
+ 2418 8046
= 8047 1
+ 2321 8040
+ 1068 8049
+ 2418 8045
+ 1580 8051
= 8052 4094
= 8051 1
+ 2321 8039
+ 1068 8055
+ 2418 8044
+ 1580 8057
= 8058 4094
= 8057 1
+ 2321 8038
+ 1068 8061
+ 2418 8043
+ 1580 8063
= 8064 4094
spec 7178 7009 7179
refl 8062
law 8067
subst 8065 8061 7988 8066 8068
spec 7178 8038 7179
subst 8060 8062 7989 8069 8070
refl 8056
law 8072
subst 8059 8055 7989 8071 8073
spec 7178 8039 7179
subst 8054 8056 7990 8074 8075
refl 8050
law 8077
subst 8053 8049 7990 8076 8078
spec 7178 8040 7179
subst 8048 8050 7991 8079 8080
+ 7009 7811
+ 2321 8082
+ 7065 7816
+ 2418 8084
= 8085 5776
= 8084 1
+ 1068 7008
+ 1068 8088
+ 1068 8089
+ 1068 8090
+ 2321 8091
+ 1580 7064
+ 1580 8093
+ 1580 8094
+ 1580 8095
+ 2418 8096
= 8097 1
+ 2321 8090
+ 1068 8099
+ 2418 8095
+ 1580 8101
= 8102 4094
= 8101 1
+ 2321 8089
+ 1068 8105
+ 2418 8094
+ 1580 8107
= 8108 4094
= 8107 1
+ 2321 8088
+ 1068 8111
+ 2418 8093
+ 1580 8113
= 8114 4094
spec 7178 7008 7179
refl 8112
law 8117
subst 8115 8111 8038 8116 8118
spec 7178 8088 7179
subst 8110 8112 8039 8119 8120
refl 8106
law 8122
subst 8109 8105 8039 8121 8123
spec 7178 8089 7179
subst 8104 8106 8040 8124 8125
refl 8100
law 8127
subst 8103 8099 8040 8126 8128
spec 7178 8090 7179
subst 8098 8100 8041 8129 8130
+ 7008 7811
+ 2321 8132
+ 7064 7816
+ 2418 8134
= 8135 5776
= 8134 1
+ 1068 7007
+ 1068 8138
+ 1068 8139
+ 1068 8140
+ 2321 8141
+ 1580 7063
+ 1580 8143
+ 1580 8144
+ 1580 8145
+ 2418 8146
= 8147 1
+ 2321 8140
+ 1068 8149
+ 2418 8145
+ 1580 8151
= 8152 4094
= 8151 1
+ 2321 8139
+ 1068 8155
+ 2418 8144
+ 1580 8157
= 8158 4094
= 8157 1
+ 2321 8138
+ 1068 8161
+ 2418 8143
+ 1580 8163
= 8164 4094
spec 7178 7007 7179
refl 8162
law 8167
subst 8165 8161 8088 8166 8168
spec 7178 8138 7179
subst 8160 8162 8089 8169 8170
refl 8156
law 8172
subst 8159 8155 8089 8171 8173
spec 7178 8139 7179
subst 8154 8156 8090 8174 8175
refl 8150
law 8177
subst 8153 8149 8090 8176 8178
spec 7178 8140 7179
subst 8148 8150 8091 8179 8180
+ 7007 7811
+ 2321 8182
+ 7063 7816
+ 2418 8184
= 8185 5776
= 8184 1
+ 1068 7006
+ 1068 8188
+ 1068 8189
+ 1068 8190
+ 2418 8191
+ 1580 7041
+ 1580 8193
+ 1580 8194
+ 1580 8195
+ 4660 8196
= 8197 1
+ 2418 8190
+ 1068 8199
+ 4660 8195
+ 1580 8201
= 8202 4094
= 8201 1
+ 2418 8189
+ 1068 8205
+ 4660 8194
+ 1580 8207
= 8208 4094
= 8207 1
+ 2418 8188
+ 1068 8211
+ 4660 8193
+ 1580 8213
= 8214 4094
spec 7290 7006 7291
refl 8212
law 8217
subst 8215 8211 8138 8216 8218
spec 7290 8188 7291
subst 8210 8212 8139 8219 8220
refl 8206
law 8222
subst 8209 8205 8139 8221 8223
spec 7290 8189 7291
subst 8204 8206 8140 8224 8225
refl 8200
law 8227
subst 8203 8199 8140 8226 8228
spec 7290 8190 7291
subst 8198 8200 8141 8229 8230
+ 7006 7811
+ 2418 8232
+ 7041 7816
+ 4660 8234
= 8235 7156
= 8234 1
+ 1068 7005
+ 1068 8238
+ 1068 8239
+ 1068 8240
+ 2418 8241
+ 1580 7040
+ 1580 8243
+ 1580 8244
+ 1580 8245
+ 4660 8246
= 8247 1
+ 2418 8240
+ 1068 8249
+ 4660 8245
+ 1580 8251
= 8252 4094
= 8251 1
+ 2418 8239
+ 1068 8255
+ 4660 8244
+ 1580 8257
= 8258 4094
= 8257 1
+ 2418 8238
+ 1068 8261
+ 4660 8243
+ 1580 8263
= 8264 4094
spec 7290 7005 7291
refl 8262
law 8267
subst 8265 8261 8188 8266 8268
spec 7290 8238 7291
subst 8260 8262 8189 8269 8270
refl 8256
law 8272
subst 8259 8255 8189 8271 8273
spec 7290 8239 7291
subst 8254 8256 8190 8274 8275
refl 8250
law 8277
subst 8253 8249 8190 8276 8278
spec 7290 8240 7291
subst 8248 8250 8191 8279 8280
+ 7005 7811
+ 2418 8282
+ 7040 7816
+ 4660 8284
= 8285 7156
= 8284 1
+ 1068 5896
+ 1068 8288
+ 1068 8289
+ 2418 8290
+ 1580 4660
+ 1580 8292
+ 1580 8293
+ 1580 8294
+ 4660 8295
= 8296 1
+ 2418 8289
+ 1068 8298
+ 4660 8294
+ 1580 8300
= 8301 4094
= 8300 1
+ 2418 8288
+ 1068 8304
+ 4660 8293
+ 1580 8306
= 8307 4094
= 8306 1
+ 2418 5896
+ 1068 8310
+ 4660 8292
+ 1580 8312
= 8313 4094
spec 7290 2418 7291
refl 8311
law 8316
subst 8314 8310 8238 8315 8317
spec 7290 5896 7291
subst 8309 8311 8239 8318 8319
refl 8305
law 8321
subst 8308 8304 8239 8320 8322
spec 7290 8288 7291
subst 8303 8305 8240 8323 8324
refl 8299
law 8326
subst 8302 8298 8240 8325 8327
spec 7290 8289 7291
subst 8297 8299 8241 8328 8329
+ 2418 7811
+ 2418 8331
+ 4660 7816
+ 4660 8333
= 8334 7156
= 8333 1
+ 2418 7810
+ 1068 8337
+ 4660 7815
+ 1580 8339
= 8340 4094
= 8339 1
+ 2418 6812
+ 1068 8343
+ 4660 7814
+ 1580 8345
= 8346 4094
= 8345 1
+ 1068 5668
+ 1580 5688
= 8350 4094
refl 8349
law 8352
subst 8351 5668 5896 7760 8353
spec 7290 1068 7291
subst 8348 8349 8288 8354 8355
refl 8344
law 8357
subst 8347 8343 8288 8356 8358
spec 7290 6812 7291
subst 8342 8344 8289 8359 8360
refl 8338
law 8362
subst 8341 8337 8289 8361 8363
spec 7290 7810 7291
subst 8336 8338 8290 8364 8365
refl 8332
law 8367
subst 8335 8331 8290 8366 8368
+ 7040 1
+ 4660 7156
= 8370 8371
+ 5080 5
+ 8373 1
= 8374 7248
all 8375
spec 23 2418 2508
spec 8376 2418 8377
spec 8372 7811 8378
subst 8287 8332 8291 8369 8379
subst 8287 8291 8241 8330 8380
refl 8283
law 8382
subst 8286 8282 8241 8381 8383
+ 7041 1
+ 4660 8370
= 8385 8386
spec 8376 7005 8377
spec 8387 7811 8388
subst 8237 8283 8242 8384 8389
subst 8237 8242 8191 8281 8390
refl 8233
law 8392
subst 8236 8232 8191 8391 8393
+ 7063 1
+ 4660 8385
= 8395 8396
spec 8376 7006 8377
spec 8397 7811 8398
subst 8187 8233 8192 8394 8399
subst 8187 8192 8141 8231 8400
refl 8183
law 8402
subst 8186 8182 8141 8401 8403
+ 7064 1
+ 2418 8395
= 8405 8406
spec 7312 7007 7313
spec 8407 7811 8408
subst 8137 8183 8142 8404 8409
subst 8137 8142 8091 8181 8410
refl 8133
law 8412
subst 8136 8132 8091 8411 8413
+ 7065 1
+ 2418 8405
= 8415 8416
spec 7312 7008 7313
spec 8417 7811 8418
subst 8087 8133 8092 8414 8419
subst 8087 8092 8041 8131 8420
refl 8083
law 8422
subst 8086 8082 8041 8421 8423
+ 7066 1
+ 2418 8415
= 8425 8426
spec 7312 7009 7313
spec 8427 7811 8428
subst 8037 8083 8042 8424 8429
subst 8037 8042 7991 8081 8430
refl 8033
law 8432
subst 8036 8032 7991 8431 8433
+ 7067 1
+ 2418 8425
= 8435 8436
spec 7312 7010 7313
spec 8437 7811 8438
subst 7987 8033 7992 8434 8439
subst 7987 7992 7941 8031 8440
refl 7983
law 8442
subst 7986 7982 7941 8441 8443
+ 7068 1
+ 2321 8435
= 8445 8446
spec 7327 7011 7328
spec 8447 7811 8448
subst 7937 7983 7942 8444 8449
subst 7937 7942 7891 7981 8450
refl 7933
law 8452
subst 7936 7932 7891 8451 8453
+ 7069 1
+ 2321 8445
= 8455 8456
spec 7327 7012 7328
spec 8457 7811 8458
subst 7887 7933 7892 8454 8459
subst 7887 7892 7841 7931 8460
refl 7883
law 8462
subst 7886 7882 7841 8461 8463
+ 7070 1
+ 2321 8455
= 8465 8466
spec 7327 7013 7328
spec 8467 7811 8468
subst 7837 7883 7842 8464 8469
subst 7837 7842 7819 7881 8470
refl 7833
law 8472
subst 7836 7832 7819 8471 8473
+ 7813 1
+ 2321 8465
= 8475 8476
spec 7327 7014 7328
spec 8477 7811 8478
subst 7818 7833 7820 8474 8479
subst 7818 7820 7019 7831 8480
+ 7015 6824
+ 7813 6822
= 8483 8475
= 6822 1
* 3266 3266
* 3404 3404
= 8487 1
+ 6812 6812
+ 7814 1
+ 1580 4094
= 8490 8491
spec 7342 1068 7343
spec 8492 6812 8493
* 17 3266
+ 8495 8495
* 127 3404
+ 8497 8497
= 8498 1
+ 6812 8495
+ 7814 8497
= 8501 8490
* 127 128
+ 1580 340
= 8503 8504
* 142 8
+ 472 474
= 8506 8507
all 8508
spec 74 17 2508
spec 8509 17 8510
spec 8505 17 8511
refl 8500
law 8513
subst 8502 8495 6812 8512 8514
+ 1 8497
= 8498 8516
refl 8496
law 8518
subst 8517 8495 6812 8512 8519
subst 8499 8500 8489 8515 8520
* 3404 1
+ 340 340
= 8522 8523
* 3423 1
+ 474 59
= 8525 8526
all 8527
spec 80 17 2508
spec 8528 17 8529
spec 8524 3266 8530
subst 8488 8496 8489 8521 8531
subst 8488 8489 7811 8494 8532
* 3266 2352
* 3404 2318
= 8535 8522
refl 8534
law 8537
subst 8536 2352 3266 3486 8538
* 1 2318
= 6822 8540
refl 6824
law 8542
subst 8541 2352 3266 3486 8543
subst 8485 8534 8486 8539 8544
subst 8485 8486 7811 8533 8545
refl 8482
law 8547
subst 8484 6824 7811 8546 8548
+ 1 6822
= 6830 8550
= 6829 1
+ 7011 7816
+ 2321 2321
+ 2321 8554
+ 2321 8555
+ 7067 8556
= 8557 1
+ 1580 7110
+ 2321 8559
+ 2321 7117
+ 2418 8561
= 8562 1
+ 1580 7135
+ 2321 7137
= 8565 4778
refl 8564
law 8567
subst 8566 7135 7014 7172 8568
spec 7154 7110 7161
subst 8563 8564 7015 8569 8570
+ 7010 7816
+ 2321 8572
+ 7066 8556
+ 2418 8574
= 8575 5776
= 8574 1
+ 1580 7009
+ 1580 8578
+ 1580 8579
+ 1580 8580
+ 2321 8581
+ 2321 7065
+ 2321 8583
+ 2321 8584
+ 2321 8585
+ 2418 8586
= 8587 1
+ 2321 8580
+ 1580 8589
+ 2418 8585
+ 2321 8591
= 8592 4778
= 8591 1
+ 2321 8579
+ 1580 8595
+ 2418 8584
+ 2321 8597
= 8598 4778
= 8597 1
+ 2321 8578
+ 1580 8601
+ 2418 8583
+ 2321 8603
= 8604 4778
spec 7154 7009 7161
refl 8602
law 8607
subst 8605 8601 7108 8606 8608
spec 7154 8578 7161
subst 8600 8602 7109 8609 8610
refl 8596
law 8612
subst 8599 8595 7109 8611 8613
spec 7154 8579 7161
subst 8594 8596 7110 8614 8615
refl 8590
law 8617
subst 8593 8589 7110 8616 8618
spec 7154 8580 7161
subst 8588 8590 8559 8619 8620
+ 7009 7816
+ 2321 8622
+ 7065 8556
+ 2418 8624
= 8625 5776
= 8624 1
+ 1580 7008
+ 1580 8628
+ 1580 8629
+ 1580 8630
+ 2321 8631
+ 2321 7064
+ 2321 8633
+ 2321 8634
+ 2321 8635
+ 2418 8636
= 8637 1
+ 2321 8630
+ 1580 8639
+ 2418 8635
+ 2321 8641
= 8642 4778
= 8641 1
+ 2321 8629
+ 1580 8645
+ 2418 8634
+ 2321 8647
= 8648 4778
= 8647 1
+ 2321 8628
+ 1580 8651
+ 2418 8633
+ 2321 8653
= 8654 4778
spec 7154 7008 7161
refl 8652
law 8657
subst 8655 8651 8578 8656 8658
spec 7154 8628 7161
subst 8650 8652 8579 8659 8660
refl 8646
law 8662
subst 8649 8645 8579 8661 8663
spec 7154 8629 7161
subst 8644 8646 8580 8664 8665
refl 8640
law 8667
subst 8643 8639 8580 8666 8668
spec 7154 8630 7161
subst 8638 8640 8581 8669 8670
+ 7008 7816
+ 2321 8672
+ 7064 8556
+ 2418 8674
= 8675 5776
= 8674 1
+ 1580 7007
+ 1580 8678
+ 1580 8679
+ 1580 8680
+ 2321 8681
+ 2321 7063
+ 2321 8683
+ 2321 8684
+ 2321 8685
+ 2418 8686
= 8687 1
+ 2321 8680
+ 1580 8689
+ 2418 8685
+ 2321 8691
= 8692 4778
= 8691 1
+ 2321 8679
+ 1580 8695
+ 2418 8684
+ 2321 8697
= 8698 4778
= 8697 1
+ 2321 8678
+ 1580 8701
+ 2418 8683
+ 2321 8703
= 8704 4778
spec 7154 7007 7161
refl 8702
law 8707
subst 8705 8701 8628 8706 8708
spec 7154 8678 7161
subst 8700 8702 8629 8709 8710
refl 8696
law 8712
subst 8699 8695 8629 8711 8713
spec 7154 8679 7161
subst 8694 8696 8630 8714 8715
refl 8690
law 8717
subst 8693 8689 8630 8716 8718
spec 7154 8680 7161
subst 8688 8690 8631 8719 8720
+ 7007 7816
+ 2321 8722
+ 7063 8556
+ 2418 8724
= 8725 5776
= 8724 1
+ 1580 7006
+ 1580 8728
+ 1580 8729
+ 1580 8730
+ 2418 8731
+ 2321 7041
+ 2321 8733
+ 2321 8734
+ 2321 8735
+ 4660 8736
= 8737 1
+ 2418 8730
+ 1580 8739
+ 4660 8735
+ 2321 8741
= 8742 4778
= 8741 1
+ 2418 8729
+ 1580 8745
+ 4660 8734
+ 2321 8747
= 8748 4778
= 8747 1
+ 2418 8728
+ 1580 8751
+ 4660 8733
+ 2321 8753
= 8754 4778
spec 7271 7006 7272
refl 8752
law 8757
subst 8755 8751 8678 8756 8758
spec 7271 8728 7272
subst 8750 8752 8679 8759 8760
refl 8746
law 8762
subst 8749 8745 8679 8761 8763
spec 7271 8729 7272
subst 8744 8746 8680 8764 8765
refl 8740
law 8767
subst 8743 8739 8680 8766 8768
spec 7271 8730 7272
subst 8738 8740 8681 8769 8770
+ 7006 7816
+ 2418 8772
+ 7041 8556
+ 4660 8774
= 8775 7156
= 8774 1
+ 1580 7005
+ 1580 8778
+ 1580 8779
+ 1580 8780
+ 2418 8781
+ 2321 7040
+ 2321 8783
+ 2321 8784
+ 2321 8785
+ 4660 8786
= 8787 1
+ 2418 8780
+ 1580 8789
+ 4660 8785
+ 2321 8791
= 8792 4778
= 8791 1
+ 2418 8779
+ 1580 8795
+ 4660 8784
+ 2321 8797
= 8798 4778
= 8797 1
+ 2418 8778
+ 1580 8801
+ 4660 8783
+ 2321 8803
= 8804 4778
spec 7271 7005 7272
refl 8802
law 8807
subst 8805 8801 8728 8806 8808
spec 7271 8778 7272
subst 8800 8802 8729 8809 8810
refl 8796
law 8812
subst 8799 8795 8729 8811 8813
spec 7271 8779 7272
subst 8794 8796 8730 8814 8815
refl 8790
law 8817
subst 8793 8789 8730 8816 8818
spec 7271 8780 7272
subst 8788 8790 8731 8819 8820
+ 7005 7816
+ 2418 8822
+ 7040 8556
+ 4660 8824
= 8825 7156
= 8824 1
+ 1580 7778
+ 1580 8828
+ 1580 8829
+ 2418 8830
+ 2321 4660
+ 2321 8832
+ 2321 8833
+ 2321 8834
+ 4660 8835
= 8836 1
+ 2418 8829
+ 1580 8838
+ 4660 8834
+ 2321 8840
= 8841 4778
= 8840 1
+ 2418 8828
+ 1580 8844
+ 4660 8833
+ 2321 8846
= 8847 4778
= 8846 1
+ 2418 7778
+ 1580 8850
+ 4660 8832
+ 2321 8852
= 8853 4778
spec 7271 2418 7272
refl 8851
law 8856
subst 8854 8850 8778 8855 8857
spec 7271 7778 7272
subst 8849 8851 8779 8858 8859
refl 8845
law 8861
subst 8848 8844 8779 8860 8862
spec 7271 8828 7272
subst 8843 8845 8780 8863 8864
refl 8839
law 8866
subst 8842 8838 8780 8865 8867
spec 7271 8829 7272
subst 8837 8839 8781 8868 8869
+ 2418 7816
+ 2418 8871
+ 4660 8556
+ 4660 8873
= 8874 7156
= 8873 1
+ 2418 7815
+ 1580 8877
+ 4660 8555
+ 2321 8879
= 8880 4778
= 8879 1
+ 2418 7814
+ 1580 8883
+ 4660 8554
+ 2321 8885
= 8886 4778
= 8885 1
+ 1580 4632
+ 2321 4661
= 8890 4778
refl 8889
law 8892
subst 8891 4632 7778 7784 8893
spec 7271 1580 7272
subst 8888 8889 8828 8894 8895
refl 8884
law 8897
subst 8887 8883 8828 8896 8898
spec 7271 7814 7272
subst 8882 8884 8829 8899 8900
refl 8878
law 8902
subst 8881 8877 8829 8901 8903
spec 7271 7815 7272
subst 8876 8878 8830 8904 8905
refl 8872
law 8907
subst 8875 8871 8830 8906 8908
spec 8372 7816 8378
subst 8827 8872 8831 8909 8910
subst 8827 8831 8781 8870 8911
refl 8823
law 8913
subst 8826 8822 8781 8912 8914
spec 8387 7816 8388
subst 8777 8823 8782 8915 8916
subst 8777 8782 8731 8821 8917
refl 8773
law 8919
subst 8776 8772 8731 8918 8920
spec 8397 7816 8398
subst 8727 8773 8732 8921 8922
subst 8727 8732 8681 8771 8923
refl 8723
law 8925
subst 8726 8722 8681 8924 8926
spec 8407 7816 8408
subst 8677 8723 8682 8927 8928
subst 8677 8682 8631 8721 8929
refl 8673
law 8931
subst 8676 8672 8631 8930 8932
spec 8417 7816 8418
subst 8627 8673 8632 8933 8934
subst 8627 8632 8581 8671 8935
refl 8623
law 8937
subst 8626 8622 8581 8936 8938
spec 8427 7816 8428
subst 8577 8623 8582 8939 8940
subst 8577 8582 8559 8621 8941
refl 8573
law 8943
subst 8576 8572 8559 8942 8944
spec 8437 7816 8438
subst 8558 8573 8560 8945 8946
subst 8558 8560 7015 8571 8947
+ 7011 6822
+ 7067 6820
= 8950 8435
= 6820 1
+ 142 142
* 8953 8953
= 8954 1
+ 7814 7814
+ 8554 1
+ 2321 4778
= 8957 8958
spec 7327 1580 7328
spec 8959 7814 8960
* 142 8953
+ 8962 8962
= 8963 1
+ 8554 8962
= 8965 8957
* 142 143
+ 2321 474
= 8967 8968
* 501 8
+ 592 595
= 8970 8971
all 8972
spec 74 127 2508
spec 8973 127 8974
spec 8969 127 8975
refl 8501
law 8977
subst 8966 8497 7814 8976 8978
+ 1 8962
= 8963 8980
refl 8498
law 8982
subst 8981 8497 7814 8976 8983
subst 8964 8501 8956 8979 8984
* 8953 1
+ 474 474
= 8986 8987
* 1332 1
+ 595 59
= 8989 8990
all 8991
spec 80 127 2508
spec 8992 127 8993
spec 8988 3404 8994
subst 8955 8498 8956 8985 8995
subst 8955 8956 7816 8961 8996
* 8953 2437
= 8998 8986
= 2437 1
* 2633 142
= 9001 1
* 51 142
+ 9003 9003
= 9004 1
+ 142 9003
= 9006 143
spec 56 127 2508
refl 3470
law 9009
subst 9007 3319 127 9008 9010
+ 1 9003
= 9004 9012
refl 3467
law 9014
subst 9013 3319 127 9008 9015
subst 9005 3470 3404 9011 9016
spec 3348 127 3354
subst 9002 3467 3404 9017 9018
= 2437 2469
refl 2318
law 9021
subst 9020 384 2633 2646 9022
subst 9000 3464 3404 9019 9023
refl 8535
law 9025
subst 8999 2318 3404 9024 9026
* 1 2437
= 6820 9028
refl 6822
law 9030
subst 9029 2318 3404 9024 9031
subst 8952 8535 8487 9027 9032
subst 8952 8487 7816 8997 9033
refl 8949
law 9035
subst 8951 6822 7816 9034 9036
+ 1 6820
= 6829 9038
= 6828 1
+ 7007 8556
+ 7063 7007
= 9042 1
+ 2321 7032
+ 2418 9044
+ 2418 7044
+ 4660 9046
= 9047 1
+ 2321 7228
+ 2418 7230
= 9050 5776
refl 9049
law 9052
subst 9051 7228 7010 7265 9053
spec 7247 7032 7254
subst 9048 9049 7011 9054 9055
+ 7006 8556
+ 2418 9057
+ 7041 7007
+ 4660 9059
= 9060 7156
= 9059 1
+ 2321 7359
+ 2321 9063
+ 2418 9064
+ 2418 7366
+ 2418 9066
+ 4660 9067
= 9068 1
+ 2418 9063
+ 2321 9070
+ 4660 9066
+ 2418 9072
= 9073 5776
= 9072 1
+ 2321 7471
+ 2418 7473
= 9077 5776
refl 9076
law 9079
subst 9078 7471 7031 7487 9080
spec 7247 7359 7254
subst 9075 9076 7032 9081 9082
refl 9071
law 9084
subst 9074 9070 7032 9083 9085
spec 7247 9063 7254
subst 9069 9071 9044 9086 9087
+ 7005 8556
+ 2418 9089
+ 7040 7007
+ 4660 9091
= 9092 7156
= 9091 1
+ 2321 7021
+ 2321 9095
+ 2321 9096
+ 2418 9097
+ 2418 7025
+ 2418 9099
+ 2418 9100
+ 4660 9101
= 9102 1
+ 2418 9096
+ 2321 9104
+ 4660 9100
+ 2418 9106
= 9107 5776
= 9106 1
+ 2418 9095
+ 2321 9110
+ 4660 9099
+ 2418 9112
= 9113 5776
= 9112 1
+ 2321 7582
+ 2418 7584
= 9117 5776
refl 9116
law 9119
subst 9118 7582 7358 7587 9120
spec 7247 7021 7254
subst 9115 9116 7359 9121 9122
refl 9111
law 9124
subst 9114 9110 7359 9123 9125
spec 7247 9095 7254
subst 9109 9111 9063 9126 9127
refl 9105
law 9129
subst 9108 9104 9063 9128 9130
spec 7247 9096 7254
subst 9103 9105 9064 9131 9132
+ 2418 8556
+ 2418 9134
+ 4660 7007
+ 4660 9136
= 9137 7156
= 9136 1
+ 2418 8555
+ 2321 9140
+ 4660 7006
+ 2418 9142
= 9143 5776
= 9142 1
+ 2418 8554
+ 2321 9146
+ 4660 7005
+ 2418 9148
= 9149 5776
= 9148 1
+ 2321 2419
+ 2418 6833
= 9153 5776
refl 9152
law 9155
subst 9154 2419 7021 7792 9156
spec 7247 2321 7254
subst 9151 9152 9095 9157 9158
refl 9147
law 9160
subst 9150 9146 9095 9159 9161
spec 7247 8554 7254
subst 9145 9147 9096 9162 9163
refl 9141
law 9165
subst 9144 9140 9096 9164 9166
spec 7247 8555 7254
subst 9139 9141 9097 9167 9168
refl 9135
law 9170
subst 9138 9134 9097 9169 9171
spec 8372 8556 8378
subst 9094 9135 9098 9172 9173
subst 9094 9098 9064 9133 9174
refl 9090
law 9176
subst 9093 9089 9064 9175 9177
spec 8387 8556 8388
subst 9062 9090 9065 9178 9179
subst 9062 9065 9044 9088 9180
refl 9058
law 9182
subst 9061 9057 9044 9181 9183
spec 8397 8556 8398
subst 9043 9058 9045 9184 9185
subst 9043 9045 7011 9056 9186
+ 7007 6820
+ 7063 6819
= 9189 8395
= 6819 1
+ 501 501
* 9192 9192
= 9193 1
+ 8554 8554
+ 7005 1
+ 2418 5776
= 9196 9197
spec 7312 2321 7313
spec 9198 8554 9199
* 501 9192
+ 9201 9201
= 9202 1
+ 7005 9201
= 9204 9196
* 501 5292
+ 2418 595
= 9206 9207
* 758 8
+ 759 761
= 9209 9210
all 9211
spec 74 142 2508
spec 9212 142 9213
spec 9208 142 9214
refl 8965
law 9216
subst 9205 8962 8554 9215 9217
+ 1 9201
= 9202 9219
refl 8963
law 9221
subst 9220 8962 8554 9215 9222
subst 9203 8965 9195 9218 9223
* 9192 1
+ 595 595
= 9225 9226
+ 758 5
* 9228 1
+ 761 59
= 9229 9230
all 9231
spec 80 142 2508
spec 9232 142 9233
spec 9227 8953 9234
subst 9194 8963 9195 9224 9235
subst 9194 9195 8556 9200 9236
* 9192 2430
= 9238 9225
= 2430 1
* 2633 501
= 9241 1
* 51 501
+ 9243 9243
= 9244 1
+ 501 9243
= 9246 5292
spec 56 142 2508
refl 9006
law 9249
subst 9247 9003 142 9248 9250
+ 1 9243
= 9244 9252
refl 9004
law 9254
subst 9253 9003 142 9248 9255
subst 9245 9006 8953 9251 9256
spec 3348 142 3354
subst 9242 9004 8953 9257 9258
= 2430 2517
refl 2437
law 9261
subst 9260 384 2633 2646 9262
subst 9240 9001 8953 9259 9263
refl 8998
law 9265
subst 9239 2437 8953 9264 9266
* 1 2430
= 6819 9268
refl 6820
law 9270
subst 9269 2437 8953 9264 9271
subst 9191 8998 8954 9267 9272
subst 9191 8954 8556 9237 9273
refl 9188
law 9275
subst 9190 6820 8556 9274 9276
+ 1 6819
= 6828 9278
= 6827 1
* 5544 5544
= 9281 1
+ 7005 7005
spec 8372 7005 8378
* 758 5544
+ 9285 9285
= 9286 1
+ 7040 9285
= 9288 8370
* 758 5522
+ 4660 761
= 9290 9291
* 1367 8
+ 1597 1599
= 9293 9294
all 9295
spec 74 501 2508
spec 9296 501 9297
spec 9292 501 9298
refl 9204
law 9300
subst 9289 9201 7005 9299 9301
+ 1 9285
= 9286 9303
refl 9202
law 9305
subst 9304 9201 7005 9299 9306
subst 9287 9204 9283 9302 9307
* 5544 1
+ 761 761
= 9309 9310
* 4518 1
+ 1599 59
= 9312 9313
all 9314
spec 80 501 2508
spec 9315 501 9316
spec 9311 9192 9317
subst 9282 9202 9283 9308 9318
subst 9282 9283 7007 9284 9319
* 5544 2423
= 9321 9309
= 2423 1
* 2633 758
= 9324 1
+ 5588 5588
= 9326 1
+ 758 5588
= 9328 5522
spec 56 501 2508
refl 9246
law 9331
subst 9329 9243 501 9330 9332
+ 1 5588
= 9326 9334
refl 9244
law 9336
subst 9335 9243 501 9330 9337
subst 9327 9246 9192 9333 9338
spec 3348 501 3354
subst 9325 9244 9192 9339 9340
* 1 758
= 2423 9342
refl 2430
law 9344
subst 9343 384 2633 2646 9345
subst 9323 9241 9192 9341 9346
refl 9238
law 9348
subst 9322 2430 9192 9347 9349
* 1 2423
= 6827 9351
refl 6819
law 9353
subst 9352 2430 9192 9347 9354
subst 9280 9238 9193 9350 9355
subst 9280 9193 7007 9320 9356
refl 6821
law 9358
subst 9279 6819 7007 9357 9359
subst 9040 9188 9041 9277 9360
subst 9040 9041 7011 9187 9361
refl 6823
law 9363
subst 9039 6821 7011 9362 9364
subst 8552 8949 8553 9037 9365
subst 8552 8553 7015 8948 9366
refl 6825
law 9368
subst 8551 6823 7015 9367 9369
subst 6831 8482 7812 8549 9370
subst 6831 7812 7019 8481 9371
subst 6831 7019 6832 7809 9372
subst 6831 6832 6826 7004 9373
+ 6822 1
= 9375 917
imp 9376 89
all 9377
imp 9378 89
s 6829
+ 9380 1
= 9381 6603
imp 9382 89
all 9383
imp 9384 89
* 3778 3778
+ 9386 6827
+ 9387 6819
s 9388
+ 9389 1
= 9390 6813
imp 9391 89
all 9392
imp 9393 89
+ 6820 1
= 9395 5
imp 9396 89
all 9397
imp 9398 89
+ 9388 6820
s 9400
+ 9401 1
+ 6813 5
= 9402 9403
imp 9404 89
all 9405
imp 9406 89
imp 9399 9407
imp 9394 9408
* 3812 3812
+ 9410 9386
+ 9411 6827
s 9412
+ 9413 1
+ 7814 1580
= 9414 9415
imp 9416 89
all 9417
imp 9418 89
+ 9412 17
s 9420
+ 9421 1
+ 9415 5
= 9422 9423
imp 9424 89
all 9425
imp 9426 89
imp 123 9427
imp 9419 9428
all 9429
* 3856 3856
+ 9431 9410
+ 9432 9386
s 9433
+ 9434 1
= 9435 127
imp 9436 89
all 9437
imp 9438 89
+ 9433 17
s 9440
+ 9441 1
= 9442 150
imp 9443 89
all 9444
imp 9445 89
imp 123 9446
imp 9439 9447
all 9448
all 9449
spec 1700 6823 2508
spec 9450 6599 9451
spec 9430 6824 9452
spec 9409 3122 9453
= 9395 917
imp 9455 89
all 9456
imp 9457 89
s 6828
+ 9459 1
= 9460 6602
imp 9461 89
all 9462
imp 9463 89
s 9387
+ 9465 1
= 9466 6812
imp 9467 89
all 9468
imp 9469 89
+ 6819 1
= 9471 5
imp 9472 89
all 9473
imp 9474 89
+ 6812 5
= 9390 9476
imp 9477 89
all 9478
imp 9479 89
imp 9475 9480
imp 9470 9481
s 9411
+ 9483 1
= 9484 7814
imp 9485 89
all 9486
imp 9487 89
+ 9411 17
s 9489
+ 9490 1
+ 7814 5
= 9491 9492
imp 9493 89
all 9494
imp 9495 89
imp 123 9496
imp 9488 9497
all 9498
s 9432
+ 9500 1
= 9501 127
imp 9502 89
all 9503
imp 9504 89
+ 9432 17
s 9506
+ 9507 1
= 9508 150
imp 9509 89
all 9510
imp 9511 89
imp 123 9512
imp 9505 9513
all 9514
all 9515
spec 1700 6821 2508
spec 9516 6598 9517
spec 9499 6822 9518
spec 9482 3122 9519
= 9471 917
imp 9521 89
all 9522
imp 9523 89
s 6827
+ 9525 1
= 9526 917
imp 9527 89
all 9528
imp 9529 89
s 9386
+ 9531 1
= 9532 1068
imp 9533 89
all 9534
imp 9535 89
+ 6827 1
= 9537 5
imp 9538 89
all 9539
imp 9540 89
= 9466 4749
imp 9542 89
all 9543
imp 9544 89
imp 9541 9545
imp 9536 9546
s 9410
+ 9548 1
= 9549 1580
imp 9550 89
all 9551
imp 9552 89
+ 9410 17
s 9554
+ 9555 1
= 9556 4970
imp 9557 89
all 9558
imp 9559 89
imp 123 9560
imp 9553 9561
all 9562
s 9431
+ 9564 1
= 9565 127
imp 9566 89
all 9567
imp 9568 89
+ 9431 17
s 9570
+ 9571 1
= 9572 150
imp 9573 89
all 9574
imp 9575 89
imp 123 9576
imp 9569 9577
all 9578
all 9579
spec 1700 6819 2508
spec 9580 3122 9581
spec 9563 6820 9582
spec 9547 3122 9583
spec 2416 1 2508
spec 2415 501 9585
mp 2429 9586 2508
mp 9530 9584 9587
s 6819
+ 9589 1
= 9590 917
imp 9591 89
all 9592
imp 9593 89
= 9471 9589
imp 9595 89
all 9596
imp 9597 89
= 9537 9525
imp 9599 89
all 9600
imp 9601 89
= 9526 5
imp 9603 89
all 9604
imp 9605 89
imp 9606 9541
imp 9602 9607
+ 9386 1
= 9609 17
imp 9610 89
all 9611
imp 9612 89
= 9609 5
imp 9614 89
all 9615
imp 9616 89
imp 123 9617
imp 9613 9618
all 9619
s 6820
spec 140 6820 2508
spec 9620 9621 9622
spec 9608 3122 9623
spec 117 6820 2508
mp 9598 9624 9625
spec 2415 142 9585
mp 2436 9627 2508
mp 9594 9626 9628
mp 9524 9588 9629
mp 9464 9520 9630
+ 9621 1
= 9632 917
imp 9633 89
all 9634
imp 9635 89
= 9395 9621
imp 9637 89
all 9638
imp 9639 89
= 9590 5
imp 9641 89
all 9642
imp 9643 89
imp 9644 9475
imp 9598 9645
= 9537 17
imp 9647 89
all 9648
imp 9649 89
imp 123 9541
imp 9650 9651
all 9652
s 6822
spec 140 6822 2508
spec 9653 9654 9655
spec 9646 3122 9656
spec 117 6822 2508
mp 9640 9657 9658
spec 2415 127 9585
mp 2443 9660 2508
mp 9636 9659 9661
mp 9458 9631 9662
mp 9385 9454 9663
+ 9654 1
= 9665 917
imp 9666 89
all 9667
imp 9668 89
= 9375 9654
imp 9670 89
all 9671
imp 9672 89
= 9632 5
imp 9674 89
all 9675
imp 9676 89
imp 9677 9399
imp 9640 9678
= 9471 17
imp 9680 89
all 9681
imp 9682 89
imp 123 9475
imp 9683 9684
all 9685
s 6824
spec 140 6824 2508
spec 9686 9687 9688
spec 9679 3122 9689
spec 117 6824 2508
mp 9673 9690 9691
spec 2415 17 9585
mp 2449 9693 2508
mp 9669 9692 9694
mp 9379 9664 9695
subst 6818 6825 6826 9374 9696
subst 6597 6600 6601 6811 9697
mp 6577 6589 9698
intro 9699
intro 9700
intro 9701
intro 9702
intro 9703
gen 9704
gen 9705
gen 9706
gen 9707
gen 9708
gen 9709
mp 2460 6567 9710
intro 9711
* 873 17
s 9713
+ 9714 1
= 9715 1068
imp 9716 89
all 9717
imp 9718 89
= 2410 9714
imp 9720 89
all 9721
imp 9722 89
+ 9687 1
* 2352 127
s 9725
= 9724 9726
imp 9727 89
all 9728
imp 9729 89
+ 9726 1
= 9731 5
imp 9732 89
all 9733
imp 9734 89
= 9724 5
imp 9736 89
all 9737
imp 9738 89
imp 9735 9739
imp 9730 9740
= 9665 17
imp 9742 89
all 9743
imp 9744 89
= 9665 5
imp 9746 89
all 9747
imp 9748 89
imp 123 9749
imp 9745 9750
all 9751
* 396 5
s 9753
* 396 396
s 9755
spec 140 9756 2508
spec 9752 9754 9757
spec 9741 917 9758
+ 2408 1
= 9760 9713
imp 9761 89
all 9762
imp 9763 89
+ 6824 1
= 9765 5
imp 9766 89
all 9767
imp 9768 89
= 9724 6
imp 9770 89
all 9771
imp 9772 89
imp 9769 9773
spec 190 9755 2508
spec 9774 9753 9775
+ 873 1
= 9777 17
imp 9778 89
all 9779
imp 9780 89
= 9777 873
imp 9782 89
all 9783
imp 9784 89
= 5303 2352
imp 9786 89
all 9787
imp 9788 89
= 5303 5
imp 9790 89
all 9791
imp 9792 89
* 2352 5
= 9765 9794
imp 9795 89
all 9796
imp 9797 89
imp 9793 9798
imp 9789 9799
= 5368 2318
imp 9801 89
all 9802
imp 9803 89
* 2318 17
+ 9805 1
* 2318 5
= 9806 9807
imp 9808 89
all 9809
imp 9810 89
imp 123 9811
imp 9804 9812
all 9813
= 5271 127
imp 9815 89
all 9816
imp 9817 89
* 2437 17
+ 9819 1
= 9820 163
imp 9821 89
all 9822
imp 9823 89
imp 123 9824
imp 9818 9825
all 9826
all 9827
spec 172 396 2508
spec 9828 396 9829
spec 9814 396 9830
spec 9800 5 9831
spec 107 396 2508
mp 9785 9832 9833
= 9777 2402
imp 9835 89
all 9836
imp 9837 89
= 5303 5029
imp 9839 89
all 9840
imp 9841 89
= 5030 5
imp 9843 89
all 9844
imp 9845 89
imp 9846 9793
imp 9842 9847
= 5368 17
imp 9849 89
all 9850
imp 9851 89
imp 123 5372
imp 9852 9853
all 9854
s 396
spec 140 396 2508
spec 9855 9856 9857
spec 9848 5 9858
spec 117 396 2508
mp 9838 9859 9860
mp 2407 9861 2508
mp 9781 9834 9862
mp 9764 9776 9863
mp 9723 9759 9864
= 25 17
imp 9866 89
all 9867
imp 9868 89
= 5030 127
imp 9870 89
all 9871
imp 9872 89
= 9731 163
imp 9874 89
all 9875
imp 9876 89
imp 136 9877
imp 301 9878
imp 9873 9879
= 2445 142
imp 9881 89
all 9882
imp 9883 89
s 9805
+ 9885 1
= 9886 472
imp 9887 89
all 9888
imp 9889 89
imp 123 9890
imp 328 9891
imp 9884 9892
all 9893
= 2439 127
imp 9895 89
all 9896
imp 9897 89
s 9819
+ 9899 1
= 9900 163
imp 9901 89
all 9902
imp 9903 89
imp 123 9904
imp 328 9905
imp 9898 9906
all 9907
all 9908
spec 1017 396 2508
spec 9909 5 9910
spec 9894 5 9911
spec 9880 5 9912
mp 2407 9913 2508
= 246 2402
imp 9915 89
all 9916
imp 9917 89
= 246 5029
imp 9919 89
all 9920
imp 9921 89
imp 9846 250
imp 9922 9923
spec 2968 9856 2969
spec 9924 5 9925
= 2 873
imp 9927 89
all 9928
imp 9929 89
spec 2976 396 2977
spec 112 396 2508
mp 9930 9931 9932
mp 9918 9926 9933
mp 2407 9934 2508
mp 328 9914 9935
spec 107 5 2508
mp 9869 9936 9937
mp 9719 9865 9938
intro 9939
gen 9940
gen 9941
mp 2417 9712 9942
intro 9943
imp 1244 89
imp 1165 280
spec 497 5 2508
spec 9946 17 9947
= 2393 163
imp 9949 89
all 9950
imp 9951 89
spec 196 70 2508
= 281 163
imp 9954 89
all 9955
imp 9956 89
= 1007 306
imp 9958 89
all 9959
imp 9960 89
= 307 5
imp 9962 89
all 9963
imp 9964 89
= 1007 5
imp 9966 89
all 9967
imp 9968 89
imp 9965 9969
imp 9961 9970
* 501 127
s 9972
+ 9973 1
= 9974 17
imp 9975 89
all 9976
imp 9977 89
= 9974 5
imp 9979 89
all 9980
imp 9981 89
imp 123 9982
imp 9978 9983
all 9984
spec 140 1267 2508
spec 9985 59 9986
spec 9971 70 9987
mp 2397 9988 2508
= 307 472
imp 9990 89
all 9991
imp 9992 89
imp 123 9993
imp 1845 9994
= 143 501
imp 9996 89
all 9997
imp 9998 89
= 162 592
imp 10000 89
all 10001
imp 10002 89
imp 123 10003
imp 9999 10004
all 10005
= 5292 127
imp 10007 89
all 10008
imp 10009 89
* 501 17
+ 10011 1
= 10012 163
imp 10013 89
all 10014
imp 10015 89
imp 123 10016
imp 10010 10017
all 10018
all 10019
spec 172 5 2508
spec 10020 17 10021
spec 10006 1 10022
spec 9995 1 10023
mp 1244 10024 2508
spec 107 1 2508
mp 107 10025 10026
mp 9957 9989 10027
mp 9952 9953 10028
intro 10029
mp 9945 9948 10030
intro 10031
gen 10032
gen 10033
gen 10034
mp 2401 9944 10035
intro 10036
+ 501 127
+ 10038 759
+ 142 127
+ 10040 761
= 10039 10041
imp 10042 89
all 10043
imp 10044 89
imp 10045 89
all 10046
imp 10047 89
+ 758 142
+ 10049 1597
+ 501 142
+ 10051 1599
= 10050 10052
imp 10053 89
all 10054
imp 10055 89
imp 10056 89
all 10057
imp 10058 89
* 758 17
+ 10038 10060
= 10061 10041
imp 10062 89
all 10063
imp 10064 89
spec 10057 5 2508
spec 10063 1 2508
= 10061 1
+ 604 17
+ 501 10060
+ 10070 127
= 10071 1
+ 605 17
+ 142 759
+ 10074 127
= 10075 1
+ 2517 594
+ 10040 759
= 1 10078
= 10078 1
+ 594 2517
+ 127 142
* 5 758
+ 10082 10083
= 10084 1
+ 2517 127
+ 17 10086
+ 10083 1
+ 127 10088
+ 10083 128
= 10089 10090
spec 3290 2517 3291
spec 10091 127 10092
+ 127 2517
+ 17 10094
+ 142 10083
+ 127 10096
= 10097 128
+ 1 142
= 143 10099
spec 15 127 2508
spec 10100 2517 10101
refl 10095
law 10103
subst 10098 10094 10086 10102 10104
+ 10082 1
+ 127 143
= 10106 10107
spec 3426 127 3427
spec 10108 2517 10109
subst 10085 10095 10087 10105 10110
subst 10085 10087 10077 10093 10111
+ 10082 759
= 10113 10106
= 761 9342
spec 66 501 2508
spec 10115 1 10116
refl 596
law 10118
subst 10114 595 2517 10117 10119
+ 1 759
= 10078 10121
spec 10100 17 10101
refl 2374
law 10124
subst 10122 626 594 10123 10125
subst 10080 596 10081 10120 10126
subst 10080 10081 10077 10112 10127
subst 10079 2374 10077 10128 10125
+ 10086 17
+ 10083 142
+ 10131 127
= 10132 1
+ 2517 626
+ 10083 10040
= 10135 10088
refl 10134
law 10137
subst 10136 626 594 10123 10138
+ 10131 1
+ 10083 143
= 10140 10141
* 17 1367
+ 10143 5
+ 10144 1
+ 10143 8
= 10145 10146
all 10147
spec 23 2517 2508
spec 10148 127 10149
spec 10142 17 10150
subst 10133 10134 10077 10139 10151
= 10075 3363
= 10074 1
= 10074 143
refl 605
law 10156
subst 10155 595 2517 10117 10157
subst 10154 10094 10086 10102 10158
refl 10073
law 10160
subst 10153 605 10086 10159 10161
subst 10076 10130 10077 10152 10162
subst 10076 10077 2374 10129 10163
= 10071 3363
refl 10069
law 10166
subst 10165 604 605 2508 10167
subst 10072 10073 2374 10164 10168
* 5 501
+ 10170 591
= 1 10071
+ 10170 142
+ 10173 17
* 17 758
+ 10175 501
+ 10176 127
= 10177 1
+ 10170 148
+ 10175 10038
+ 10175 1
= 10180 10181
+ 1 501
= 5292 10183
spec 15 142 2508
spec 10184 17 10185
refl 10179
law 10187
subst 10182 148 591 10186 10188
+ 10176 1
+ 10175 5292
= 10190 10191
* 127 1367
+ 10193 5
+ 10194 1
+ 10193 8
= 10195 10196
all 10197
spec 23 10170 2508
spec 10198 142 10199
spec 10192 17 10200
subst 10178 10179 10171 10189 10201
= 10070 1
+ 142 10170
spec 10184 10170 10185
= 10070 5292
spec 10115 5 10116
refl 604
law 10208
subst 10206 592 10170 10207 10209
subst 10203 10204 10173 10205 10210
subst 10165 604 10173 10211 10167
subst 10072 10174 10171 10202 10212
subst 10172 10069 10171 10213 10167
+ 591 10170
+ 127 501
+ 10216 10175
= 10217 1
+ 17 10173
+ 127 10181
+ 10175 128
= 10220 10221
spec 3290 10170 3291
spec 10222 142 10223
+ 17 10204
+ 501 10175
+ 127 10226
= 10227 128
refl 10225
law 10229
subst 10228 10204 10173 10205 10230
+ 10216 1
+ 127 5292
= 10232 10233
spec 3426 142 3427
spec 10234 10170 10235
subst 10218 10225 10219 10231 10236
subst 10218 10219 10171 10224 10237
+ 10216 10060
= 10239 10232
refl 593
law 10241
subst 10240 592 10170 10207 10242
+ 1 10060
= 10061 10244
refl 2373
law 10246
subst 10245 148 591 10186 10247
subst 10068 593 10215 10243 10248
subst 10068 10215 10171 10238 10249
subst 10068 10171 10069 10214 10250
subst 10068 10069 2374 10169 10251
mp 2375 10067 10252
intro 10253
mp 10065 10066 10254
intro 10255
mp 10059 2508 10256
intro 10257
gen 10258
mp 608 2508 10259
intro 10260
dne 10261
mp 10048 2508 10262
intro 10263
gen 10264
mp 611 2508 10265
intro 10266
dne 10267
intro 10268
gen 10269
gen 10270
gen 10271
gen 10272
mp 2391 10037 10273
intro 10274
+ 758 1597
+ 501 1599
= 10276 10277
imp 10278 89
all 10279
imp 10280 89
imp 10281 89
all 10282
imp 10283 89
= 10070 762
imp 10285 89
all 10286
imp 10287 89
spec 10282 5 2508
spec 10286 1 2508
+ 17 604
+ 17 605
= 10291 10292
+ 1 10070
+ 1 10074
= 10294 10295
= 10070 10074
imp 10296 10297
* 1367 127
+ 758 10299
+ 1 10300
= 10301 13
= 10300 5
imp 10302 10303
all 10304
spec 46 604 2508
spec 10305 605 10306
spec 10298 17 10307
+ 127 10070
= 10309 1
+ 127 10074
= 1 10311
= 10311 1
= 10311 128
refl 10292
law 10315
subst 10314 605 10086 10159 10316
subst 10313 10087 10077 10093 10317
subst 10312 10292 10077 10318 10316
subst 10080 10077 10292 10319 10128
subst 10068 2374 10292 10320 2508
= 1 10061
subst 10322 2373 10171 10250 10247
= 10309 128
refl 10291
law 10325
subst 10324 604 10173 10211 10326
subst 10310 10219 10171 10224 10327
subst 10310 10171 2373 10323 10328
subst 10310 2373 10292 10321 10329
mp 10293 10308 10330
mp 606 10290 10331
intro 10332
mp 10288 10289 10333
intro 10334
mp 10284 2508 10335
intro 10336
gen 10337
mp 2377 2508 10338
intro 10339
dne 10340
mp 769 2508 10341
intro 10342
gen 10343
mp 2380 2508 10344
intro 10345
dne 10346
intro 10347
gen 10348
gen 10349
gen 10350
gen 10351
mp 2386 10275 10352
intro 10353
imp 1165 1161
spec 221 5 2508
spec 10355 1 10356
mp 215 10357 2508
+ 2321 761
= 1581 10359
imp 10360 89
all 10361
imp 10362 89
imp 10363 89
all 10364
imp 10365 89
= 971 758
imp 10367 89
all 10368
imp 10369 89
= 59 1367
imp 10371 89
all 10372
imp 10373 89
= 1 758
imp 980 10375
imp 10374 10376
all 10377
imp 10378 89
imp 10370 10379
imp 10380 89
+ 2437 51
= 501 10382
= 522 502
imp 10384 89
all 10385
imp 10386 89
+ 2321 1597
+ 2418 1599
= 10388 10389
imp 10390 89
all 10391
imp 10392 89
imp 10393 89
all 10394
imp 10395 89
imp 10396 1866
imp 1241 10397
imp 506 10398
imp 10387 10399
imp 10383 10400
imp 10381 10401
= 500 1630
imp 10403 89
all 10404
imp 10405 89
+ 2418 1635
= 10407 6159
imp 10408 89
all 10409
imp 10410 89
imp 10411 89
all 10412
imp 10413 89
imp 10414 542
imp 133 10415
imp 1634 10416
imp 10406 10417
imp 6168 10418
imp 6182 10419
all 10420
+ 1580 1654
= 4792 10422
imp 10423 89
all 10424
imp 10425 89
imp 10426 89
all 10427
imp 10428 89
imp 10429 37
imp 120 10430
imp 3677 10431
imp 3736 10432
imp 6199 10433
imp 6197 10434
all 10435
all 10436
= 1512 2319
+ 2321 2864
+ 1580 2866
= 10439 10440
imp 10441 89
all 10442
imp 10443 89
imp 10444 89
all 10445
imp 10446 89
imp 10447 37
imp 120 10448
imp 1579 10449
imp 2029 10450
imp 10438 10451
imp 3795 10452
all 10453
all 10454
all 10455
spec 2340 142 2508
spec 10456 127 10457
spec 10437 5 10458
spec 10421 17 10459
spec 10402 1 10460
mp 2317 10461 2508
mp 2320 10462 2508
mp 1579 10463 2508
mp 2029 10464 2508
mp 216 10465 2508
= 3139 10389
imp 10467 89
all 10468
imp 10469 89
imp 10470 89
all 10471
imp 10472 89
imp 2997 10473
+ 127 1635
= 10475 1638
imp 10476 89
all 10477
imp 10478 89
imp 10479 89
all 10480
imp 10481 89
+ 127 1637
= 6243 10483
imp 10484 89
all 10485
imp 10486 89
imp 10487 89
all 10488
imp 10489 89
imp 10482 10490
all 10491
spec 494 142 2508
spec 10492 1068 10493
spec 10474 917 10494
mp 2330 10495 2508
mp 10366 10466 10496
subst 358 5 17 10497 3757
mp 37 2508 10498
intro 10499
gen 10500
mp 218 10358 10501
intro 10502
dne 10503
mp 119 2508 10504
intro 10505
+ 2321 1599
= 2990 10507
imp 10508 89
all 10509
imp 10510 89
imp 10511 89
all 10512
imp 10513 89
imp 10514 3714
imp 129 10515
imp 10387 10516
imp 506 10517
imp 10383 10518
imp 10381 10519
= 2755 1630
imp 10521 89
all 10522
imp 10523 89
+ 4660 1635
= 10525 6159
imp 10526 89
all 10527
imp 10528 89
imp 10529 89
all 10530
imp 10531 89
= 142 5
imp 10532 10533
imp 1455 10534
imp 1634 10535
imp 10524 10536
imp 6168 10537
imp 6182 10538
all 10539
spec 10437 17 10458
spec 10540 5 10541
spec 10520 1 10542
mp 2317 10543 2508
mp 2320 10544 2508
mp 2029 10545 2508
mp 1579 10546 2508
mp 120 10547 2508
mp 2330 10548 2508
mp 37 2508 10549
intro 10550
gen 10551
mp 122 2508 10552
intro 10553
dne 10554
mp 119 2508 10555
intro 10556
mp 215 10506 10557
intro 10558
dne 10559
intro 10560
intro 10561
intro 10562
intro 10563
intro 10564
gen 10565
gen 10566
gen 10567
gen 10568
mp 2372 10354 10569
intro 10570
imp 37 89
* 5 626
= 595 10573
imp 10574 89
all 10575
imp 10576 89
= 595 626
imp 10578 89
all 10579
imp 10580 89
imp 10581 89
= 595 5
imp 10583 89
all 10584
imp 10585 89
imp 10586 89
= 761 17
imp 10588 89
all 10589
imp 10590 89
imp 10591 89
= 761 5
imp 10593 89
all 10594
imp 10595 89
imp 10596 89
= 761 69
imp 10598 89
all 10599
imp 10600 89
imp 10601 89
imp 10597 10602
imp 10592 10603
imp 10381 10604
= 1599 17
imp 10606 89
all 10607
imp 10608 89
imp 10609 89
= 1599 5
imp 10611 89
all 10612
imp 10613 89
imp 10614 89
= 1599 69
imp 10616 89
all 10617
imp 10618 89
imp 10619 89
imp 10615 10620
imp 10610 10621
imp 6182 10622
all 10623
spec 2306 142 2508
spec 10624 1 10625
spec 10605 18 10626
mp 2317 10627 2508
spec 196 1 2508
imp 6077 201
imp 1505 10630
imp 123 5656
imp 2060 10632
all 10633
spec 140 208 2508
spec 10634 142 10635
spec 10631 1 10636
s 626
+ 10638 1
= 10639 501
imp 10640 89
all 10641
imp 10642 89
= 7 10638
imp 10644 89
all 10645
imp 10646 89
s 10040
= 184 10648
imp 10649 89
all 10650
imp 10651 89
+ 10648 1
= 10653 5
imp 10654 89
all 10655
imp 10656 89
imp 10657 201
imp 10652 10658
spec 10634 4270 10635
spec 10659 142 10660
= 8 626
imp 10662 89
all 10663
imp 10664 89
spec 190 1 2508
spec 189 18 10666
= 174 626
imp 10668 89
all 10669
imp 10670 89
= 8 150
imp 10672 89
all 10673
imp 10674 89
= 25 148
imp 10676 89
all 10677
imp 10678 89
= 149 5
imp 10680 89
all 10681
imp 10682 89
imp 10683 123
imp 10679 10684
spec 140 1 2508
spec 139 25 10686
spec 10685 18 10687
= 42 25
spec 10673 17 2508
= 1 150
spec 3364 1 3365
refl 25
law 10693
subst 10691 25 42 10692 10694
mp 10689 10690 10695
intro 10696
mp 10675 10688 10697
= 8 10040
imp 10699 89
all 10700
imp 10701 89
subst 10691 25 5 2508 10694
+ 5 17
= 10704 18
= 25 626
imp 10706 89
spec 10707 17 2508
= 1 626
spec 3364 5 3365
refl 18
law 10711
subst 10709 18 10704 10710 10712
mp 10705 10708 10713
intro 10714
subst 10702 5 25 10703 10715
mp 10671 10698 10716
mp 10665 10667 10717
mp 10647 10661 10718
+ 258 127
+ 499 142
= 10721 1
refl 142
law 10723
subst 1758 142 2319 2508 10724
= 1 10382
= 10382 1
+ 8953 51
= 10728 1
+ 142 246
+ 51 143
= 10730 10731
+ 501 8
+ 5 5292
= 10733 10734
all 10735
spec 34 127 2508
spec 10736 51 10737
spec 10732 127 10738
+ 142 3928
= 10740 143
spec 10100 51 10101
refl 3415
law 10743
subst 10741 3367 3273 10742 10744
+ 8953 1
+ 142 143
= 10746 10747
+ 1332 1
= 10749 10733
all 10750
spec 23 127 2508
spec 10751 127 10752
spec 10748 51 10753
subst 10729 3415 3281 10745 10754
subst 10729 3281 3405 10739 10755
= 10382 2700
refl 2319
law 10758
subst 10757 2318 3404 9024 10759
subst 10727 3410 3405 10756 10760
subst 10726 2319 3405 10761 10759
+ 3273 127
+ 51 142
+ 10764 1
= 10765 10731
spec 3303 127 3304
spec 10766 127 10767
= 10721 10099
= 499 1
= 1 3928
= 3928 1
+ 142 0
s 10773
= 10774 208
add0 127
law 10776
refl 3373
law 10778
subst 10775 3372 127 10777 10779
addS 127 0
law 10781
subst 10772 3373 258 10780 10782
refl 3367
law 10784
subst 10771 3367 258 10783 10785
subst 10770 3367 3273 10742 10786
refl 10720
law 10788
subst 10769 258 3273 10787 10789
subst 10722 10763 3405 10768 10790
subst 10722 3405 2319 10762 10791
subst 10722 2319 142 10725 10792
+ 502 5
= 10653 10794
imp 10795 89
all 10796
imp 10797 89
imp 136 10798
imp 506 10799
+ 501 17
s 10801
+ 10802 1
+ 1630 5
= 10803 10804
imp 10805 89
all 10806
imp 10807 89
imp 123 10808
imp 10524 10809
all 10810
+ 758 17
s 10812
+ 10813 1
= 10814 150
imp 10815 89
all 10816
imp 10817 89
imp 123 10818
imp 3646 10819
all 10820
all 10821
spec 1700 17 2508
spec 10822 258 10823
spec 10811 5 10824
spec 10800 127 10825
mp 2029 10826 2508
spec 5397 127 5398
mp 1579 10828 2508
mp 1849 10827 10829
subst 10657 10720 142 10793 10830
mp 10643 10719 10831
mp 536 10637 10832
imp 207 6077
imp 10596 10834
spec 589 142 2508
spec 10835 1 10836
mp 10586 10837 2508
= 127 128
= 1 3372
refl 3370
law 10841
subst 10840 3370 17 3376 10842
subst 10839 0 1 4995 10843
subst 6129 25 5 2508 10844
mp 37 2508 10845
intro 10846
mp 207 10838 10847
mp 5296 10833 10848
mp 195 10629 10849
intro 10850
mp 10587 10628 10851
= 10639 626
imp 10853 89
all 10854
imp 10855 89
spec 196 18 2508
= 5292 626
imp 10858 89
all 10859
imp 10860 89
= 10653 758
imp 10862 89
all 10863
imp 10864 89
imp 6077 10657
imp 10865 10866
s 10051
+ 10868 1
= 10869 17
imp 10870 89
all 10871
imp 10872 89
= 10869 5
imp 10874 89
all 10875
imp 10876 89
imp 123 10877
imp 10873 10878
all 10879
spec 140 4270 2508
spec 10880 142 10881
spec 10867 18 10882
mp 10643 10883 10831
= 18 0
imp 10885 89
spec 10835 18 10836
mp 10581 10887 2508
spec 229 1 2508
spec 228 0 10889
+ 626 1
= 10891 0
imp 10892 89
all 10893
imp 10894 89
= 25 10040
imp 10896 89
all 10897
imp 10898 89
+ 10040 1
= 10900 5
imp 10901 89
all 10902
imp 10903 89
imp 10904 123
imp 10899 10905
spec 139 18 10686
spec 10906 0 10907
mp 10665 10908 10717
= 626 1
imp 10910 10904
spec 125 18 2508
spec 10911 0 10912
mp 10885 10913 2508
mp 10895 10909 10914
mp 431 10890 10915
mp 112 10916 4935
mp 206 10847 10917
intro 10918
mp 10886 10888 10919
mp 10861 10884 10920
mp 10856 10857 10921
intro 10922
mp 10582 10852 10923
* 17 10040
+ 10925 759
= 10926 2805
imp 10927 89
all 10928
imp 10929 89
imp 10930 89
all 10931
imp 10932 89
= 3139 1600
imp 10934 89
all 10935
imp 10936 89
imp 10937 89
all 10938
imp 10939 89
imp 10940 10596
* 1 18
spec 470 142 2508
spec 10941 10942 10943
+ 0 759
+ 10925 761
= 10945 10946
imp 10947 89
all 10948
imp 10949 89
imp 10950 89
all 10951
imp 10952 89
+ 0 1597
= 10954 2746
imp 10955 89
all 10956
imp 10957 89
imp 10958 89
all 10959
imp 10960 89
imp 10961 10940
spec 10492 0 10493
spec 10962 10942 10963
+ 2321 0
+ 10965 759
+ 2321 10925
+ 10967 761
= 10966 10968
imp 10969 89
all 10970
imp 10971 89
imp 10972 89
all 10973
imp 10974 89
+ 3370 1597
* 127 10051
+ 17 10977
+ 10978 1599
= 10976 10979
imp 10980 89
all 10981
imp 10982 89
imp 10983 89
all 10984
imp 10985 89
+ 10977 1599
= 10954 10987
imp 10988 89
all 10989
imp 10990 89
imp 10991 89
all 10992
imp 10993 89
imp 10986 10994
+ 3370 1635
+ 594 1637
= 10996 10997
imp 10998 89
all 10999
imp 11000 89
imp 11001 89
all 11002
imp 11003 89
+ 0 1635
= 11005 10483
imp 11006 89
all 11007
imp 11008 89
imp 11009 89
all 11010
imp 11011 89
imp 11004 11012
all 11013
+ 591 1652
+ 594 1654
= 11015 11016
imp 11017 89
all 11018
imp 11019 89
imp 11020 89
all 11021
imp 11022 89
+ 142 1652
= 11024 4793
imp 11025 89
all 11026
imp 11027 89
imp 11028 89
all 11029
imp 11030 89
imp 11023 11031
all 11032
all 11033
spec 616 142 2508
spec 11034 0 11035
spec 11014 10942 11036
spec 10995 1068 11037
+ 2418 0
+ 11039 1597
= 11040 2746
imp 11041 89
all 11042
imp 11043 89
imp 11044 89
all 11045
imp 11046 89
+ 1068 10942
= 1068 1
* 25 25
* 150 150
= 11051 1
+ 17 25
* 1 11053
+ 1068 11054
* 5 128
+ 1580 11056
+ 1580 10573
= 11057 11058
refl 11048
law 11060
subst 11059 5 25 10703 11061
+ 2578 1068
+ 2578 11063
+ 3122 11064
+ 127 150
* 5 11066
+ 1580 11067
= 1 11068
= 11068 1
+ 2578 2578
+ 3122 11071
+ 1068 11072
* 5 127
+ 11074 11074
+ 917 11075
+ 1580 11076
= 11077 1
+ 1068 11071
+ 3122 11079
+ 1580 11075
+ 917 11081
= 11082 926
= 11081 1
+ 1068 2578
+ 2578 11085
+ 1580 11074
+ 11074 11087
+ 11074 1
= 11088 11089
spec 4740 2578 4741
refl 11086
law 11092
subst 11090 11085 11063 11091 11093
+ 1580 11089
+ 11074 4094
= 11095 11096
spec 4781 2578 4782
spec 11097 2578 11098
subst 11084 11086 11064 11094 11099
refl 11080
law 11101
subst 11083 11079 11064 11100 11102
+ 1580 926
= 11104 4747
spec 4781 3122 4782
spec 11105 11071 11106
subst 11078 11080 11065 11103 11107
= 11068 4094
= 11067 1
+ 1 3266
* 1 11111
+ 5 3404
* 5 11113
= 11114 1
* 1 3266
+ 3122 11116
* 5 3404
+ 917 11118
= 11119 926
+ 11074 59
= 11056 11121
spec 73 17 6632
spec 11122 17 11123
refl 11117
law 11125
subst 11120 11116 11071 11124 11126
spec 6631 3266 6633
subst 11115 11117 11072 11127 11128
= 11067 59
= 11066 1
+ 17 42
spec 3290 1 3291
spec 4504 17 11133
= 11066 128
refl 11053
law 11136
subst 11135 25 42 10692 11137
subst 11131 11132 11111 11134 11138
refl 11054
law 11140
subst 11130 11053 11111 11139 11141
subst 11110 11112 11072 11129 11142
refl 11055
law 11144
subst 11109 11054 11072 11143 11145
subst 11070 11073 11065 11108 11146
subst 11069 11055 11065 11147 11145
* 42 42
* 653 653
= 11150 1
+ 3122 2578
+ 11152 11063
+ 917 11074
+ 11154 1
+ 917 11089
= 11155 11156
spec 4752 2578 4753
spec 11157 11063 11158
* 1 42
* 17 42
+ 11160 11161
* 5 653
* 127 653
+ 11163 11164
= 11165 1
+ 11152 11161
+ 11154 11164
= 11168 11155
= 11164 1
+ 70 1068
+ 163 1580
= 11172 4739
= 340 2491
spec 66 17 2508
spec 11174 1 11175
refl 11171
law 11177
subst 11173 70 2578 11176 11178
spec 8509 1 8510
spec 6889 17 11180
subst 11170 11171 11063 11179 11181
refl 11167
law 11183
subst 11169 11161 11063 11182 11184
+ 1 11164
= 11165 11186
spec 6631 17 6633
refl 11162
law 11189
subst 11187 11160 11152 11188 11190
subst 11166 11167 11153 11185 11191
* 653 1
+ 59 340
= 11193 11194
spec 80 1 2508
spec 79 17 11196
spec 11195 42 11197
subst 11151 11162 11153 11192 11198
subst 11151 11153 11065 11159 11199
* 42 25
* 653 150
= 11202 11193
refl 11201
law 11204
subst 11203 25 42 10692 11205
* 1 150
= 11051 11207
refl 11050
law 11209
subst 11208 25 42 10692 11210
subst 11052 11201 11149 11206 11211
subst 11052 11149 11065 11200 11212
subst 11052 11065 11055 11148 11213
subst 11052 11055 11048 11062 11214
= 3122 11051
subst 358 5 25 10703 3757
subst 11216 25 5 11217 11210
subst 11049 11050 11048 11215 11218
= 3139 10507
imp 11220 89
all 11221
imp 11222 89
imp 11223 89
all 11224
imp 11225 89
+ 1068 0
+ 1580 0
= 1 11228
add0 1068
law 11230
refl 11227
law 11232
subst 11229 11227 1068 11231 11233
subst 11226 1068 11227 11234 2508
subst 11047 917 11048 11219 11235
mp 10975 11038 11236
mp 10953 10964 11237
mp 10933 10944 11238
mp 10577 10924 11239
intro 11240
dne 11241
mp 37 2508 11242
intro 11243
mp 37 2508 2508
intro 11245
mp 10572 11244 11246
intro 11247
dne 11248
intro 11249
intro 11250
intro 11251
intro 11252
intro 11253
intro 11254
gen 11255
gen 11256
gen 11257
gen 11258
gen 11259
mp 2341 10571 11260
intro 11261
imp 1153 445
imp 445 1153
imp 11264 89
imp 11263 11265
imp 1350 2261
all 11267
imp 1237 409
imp 979 11269
all 11270
= 59 161
imp 11272 89
all 11273
imp 11274 89
imp 11275 979
imp 979 11275
imp 11277 89
imp 11276 11278
imp 11279 89
imp 11271 11280
all 11281
spec 2287 5 2508
spec 11282 1 11283
spec 2285 17 11284
mp 2348 2508 2508
intro 11286
intro 11287
mp 2350 2508 11288
intro 11289
dne 11290
spec 2347 1 11291
mp 1350 11292 2508
mp 980 11293 2508
subst 1350 1 127 11294 2508
mp 2100 2508 11295
intro 11296
dne 11297
intro 11298
intro 11299
gen 11300
mp 11268 11285 11301
mp 11263 2508 2508
intro 11303
intro 11304
mp 11266 11302 11305
intro 11306
dne 11307
mp 1153 11308 2508
mp 445 2508 11309
intro 11310
intro 11311
intro 11312
intro 11313
gen 11314
gen 11315
gen 11316
mp 2307 11262 11317
intro 11318
imp 2226 979
imp 979 2226
imp 11321 89
imp 11320 11322
* 127 142
= 59 11324
imp 11325 89
all 11326
imp 11327 89
imp 11328 1107
imp 1107 11328
imp 11330 89
imp 11329 11331
imp 11332 89
imp 11271 11333
imp 11275 1350
imp 1350 11275
imp 11336 89
imp 11335 11337
imp 11338 89
imp 2263 11339
all 11340
spec 2275 5 2508
spec 11341 17 11342
spec 11334 1 11343
mp 2279 11344 2508
mp 11320 2508 2508
intro 11346
intro 11347
mp 11323 11345 11348
intro 11349
dne 11350
spec 11174 5 11175
subst 468 69 6855 11352 2508
mp 2226 11351 11353
intro 11354
mp 2280 2508 11355
= 1 306
refl 69
law 11358
subst 11357 69 6855 11352 11359
= 70 163
imp 11361 89
all 11362
imp 11363 89
imp 818 11364
spec 1156 1 2508
spec 1155 5 11366
spec 11365 17 11367
mp 979 11368 2508
subst 468 6855 69 11360 11369
intro 11370
mp 2281 11356 11371
intro 11372
intro 11373
gen 11374
gen 11375
gen 11376
mp 2288 11319 11377
intro 11378
* 17 51
spec 53 17 2508
= 59 163
imp 11382 89
all 11383
imp 11384 89
imp 1107 2248
imp 979 11386
all 11387
imp 11388 89
imp 2244 11389
imp 11390 89
imp 11391 89
imp 97 11392
imp 11393 89
= 55 127
imp 11395 89
all 11396
imp 11397 89
imp 1350 2248
imp 1107 11399
all 11400
imp 11401 89
imp 11398 11402
imp 11403 89
imp 11404 89
imp 2244 11405
imp 11406 89
= 59 527
imp 11408 89
all 11409
imp 11410 89
* 142 51
= 59 11412
imp 11413 89
all 11414
imp 11415 89
imp 11411 11416
imp 11275 11417
imp 11407 11418
= 55 142
imp 11420 89
all 11421
imp 11422 89
imp 1237 2248
imp 1350 11424
all 11425
imp 11426 89
imp 11423 11427
imp 11428 89
imp 11429 89
imp 11398 11430
imp 11431 89
= 59 11380
imp 11433 89
all 11434
imp 11435 89
imp 2221 11436
imp 2226 11437
imp 11432 11438
all 11439
imp 2202 1350
imp 1237 11441
all 11442
imp 11443 89
imp 2194 11444
imp 11445 89
imp 11446 89
imp 2198 11447
imp 11448 89
imp 2216 2226
imp 2221 11450
imp 11449 11451
all 11452
all 11453
spec 2233 1 2508
spec 2232 5 11455
spec 11454 51 11456
spec 11440 17 11457
spec 11419 1 11458
spec 2259 1 2508
spec 2258 5 11460
mp 2263 11461 2508
mp 11394 11459 11462
= 2578 70
spec 11383 17 2508
= 1 163
refl 70
law 11467
subst 11466 70 2578 11176 11468
mp 11464 11465 11469
intro 11470
mp 11385 11463 11471
mp 2267 11472 2508
subst 468 11380 17 11381 11473
intro 11474
mp 2268 2508 11475
= 70 142
imp 11477 89
all 11478
imp 11479 89
= 70 472
imp 11481 89
all 11482
imp 11483 89
imp 11480 11484
spec 1155 17 11366
spec 11485 5 11486
mp 1107 11487 2508
intro 11488
mp 2269 11476 11489
intro 11490
intro 11491
gen 11492
gen 11493
gen 11494
mp 2276 11379 11495
intro 11496
spec 97 5 2508
mp 2244 2508 11498
spec 97 1 2508
mp 97 2508 11500
spec 2236 1 2508
spec 2235 51 11502
spec 11267 1 2508
mp 1107 11504 2508
mp 979 11505 2508
mp 409 11503 11506
intro 11507
intro 11508
gen 11509
mp 2251 11501 11510
intro 11511
mp 2254 11499 11512
intro 11513
intro 11514
gen 11515
gen 11516
mp 2260 11497 11517
intro 11518
spec 92 5 2508
subst 445 5 1 2508 11520
intro 11521
gen 11522
gen 11523
mp 2237 11519 11524
intro 11525
* 127 758
= 59 11527
imp 11528 89
all 11529
imp 11530 89
* 127 501
= 59 11532
imp 11533 89
all 11534
imp 11535 89
* 142 1367
= 59 11537
imp 11538 89
all 11539
imp 11540 89
* 142 758
= 59 11542
imp 11543 89
all 11544
imp 11545 89
imp 11546 979
imp 11541 11547
all 11548
imp 11549 89
imp 11536 11550
imp 11551 89
imp 11552 89
imp 11531 11553
imp 11554 89
imp 11555 89
all 11556
* 501 1512
= 59 11558
imp 11559 89
all 11560
imp 11561 89
imp 11562 2075
all 11563
imp 11564 89
imp 979 11565
imp 11566 89
imp 11567 89
imp 11541 11568
imp 11569 89
imp 11570 89
all 11571
imp 11572 89
* 5 142
spec 2169 11574 2508
spec 11573 11074 11575
= 70 11324
imp 11577 89
all 11578
imp 11579 89
= 340 11532
imp 11581 89
all 11582
imp 11583 89
= 340 11527
imp 11585 89
all 11586
imp 11587 89
mp 11552 2508 2508
intro 11589
intro 11590
mp 11554 2508 11591
intro 11592
dne 11593
mp 11549 2508 2508
intro 11595
intro 11596
mp 11551 11594 11597
intro 11598
dne 11599
spec 11548 17 11600
= 2212 2212
spec 11586 501 2508
refl 2212
law 11604
mp 11602 11603 11605
intro 11606
mp 11588 11601 11607
= 2217 2217
spec 11582 142 2508
refl 2217
law 11611
mp 11609 11610 11612
intro 11613
mp 11584 11608 11614
* 142 501
= 340 11616
imp 11617 89
all 11618
imp 11619 89
= 70 11616
imp 11621 89
all 11622
imp 11623 89
= 474 5
imp 11625 89
all 11626
imp 11627 89
imp 445 11628
imp 2100 11629
= 595 17
imp 11631 89
all 11632
imp 11633 89
imp 468 10586
imp 11634 11635
all 11636
spec 2174 17 2508
spec 11637 5 11638
spec 11630 11324 11639
= 340 11542
imp 11641 89
all 11642
imp 11643 89
= 340 11537
imp 11645 89
all 11646
imp 11647 89
* 501 1367
= 59 11649
imp 11650 89
all 11651
imp 11652 89
imp 11653 1107
imp 11562 11654
= 70 11542
imp 11656 89
all 11657
imp 11658 89
all 11655
imp 11660 89
imp 11659 11661
= 70 11537
imp 11663 89
all 11664
imp 11665 89
imp 11662 89
imp 11667 89
imp 11666 11668
mp 11667 2508 2508
intro 11670
intro 11671
mp 11669 2508 11672
intro 11673
dne 11674
mp 11660 2508 2508
intro 11676
intro 11677
mp 11662 11675 11678
intro 11679
dne 11680
spec 11655 17 11681
mp 11648 11682 2508
mp 11644 11683 2508
mp 437 11640 11684
* 501 758
= 59 11686
imp 11687 89
all 11688
imp 11689 89
* 10011 1
= 11691 592
imp 11692 89
all 11693
imp 11694 89
imp 468 11695
* 10060 1
= 11697 759
imp 11698 89
all 11699
imp 11700 89
imp 468 11701
all 11702
spec 2183 127 2508
spec 11703 1 11704
spec 11696 142 11705
imp 10374 2202
imp 6176 11707
= 595 758
imp 11709 89
all 11710
imp 11711 89
all 11708
imp 11713 89
imp 11712 11714
= 595 1367
imp 11716 89
all 11717
imp 11718 89
imp 11715 89
imp 11720 89
imp 11719 11721
mp 11720 2508 2508
intro 11723
intro 11724
mp 11722 2508 11725
intro 11726
dne 11727
mp 11713 2508 2508
intro 11729
intro 11730
mp 11715 11728 11731
intro 11732
dne 11733
spec 11708 1 11734
* 472 1
= 11736 11537
imp 11737 89
all 11738
imp 11739 89
imp 2130 89
imp 722 89
imp 11695 468
imp 11742 11743
= 501 0
imp 11745 89
imp 11701 468
imp 11746 11747
all 11748
spec 2189 127 2508
spec 11749 1 11750
spec 11744 758 11751
mp 11741 11752 2508
= 1 472
refl 340
law 11755
subst 11754 340 5 2508 11756
mp 11666 2508 2508
intro 11758
intro 11759
mp 11669 2508 11760
intro 11761
dne 11762
subst 11562 5 340 11757 11763
mp 11740 11753 11764
mp 10374 11735 11765
= 11736 11542
imp 11767 89
all 11768
imp 11769 89
spec 11744 501 11751
mp 11741 11771 2508
mp 11659 2508 2508
intro 11773
intro 11774
mp 11662 11675 11775
intro 11776
dne 11777
subst 11653 5 340 11757 11778
mp 11770 11772 11779
mp 2202 11766 11780
mp 1237 11706 11781
subst 11690 340 5 2508 11782
mp 11624 11685 11783
mp 11620 2508 11784
intro 11785
gen 11786
mp 444 11615 11787
intro 11788
dne 11789
mp 11580 2508 11790
intro 11791
gen 11792
mp 11557 11576 11793
intro 11794
dne 11795
mp 2226 2508 11796
intro 11797
= 1 2222
= 2491 0
subst 358 5 0 2508 3757
spec 49 17 2508
subst 11800 0 5 11801 11802
refl 6855
law 11804
subst 11799 6855 0 11803 11805
spec 102 1 2508
subst 468 0 6855 11806 11807
mp 2226 2508 11808
intro 11809
mp 1051 11798 11810
intro 11811
dne 11812
intro 11813
intro 11814
intro 11815
gen 11816
gen 11817
gen 11818
gen 11819
gen 11820
mp 2234 11526 11821
intro 11822
spec 435 1 2508
= 142 208
imp 11825 89
all 11826
spec 213 127 2508
mp 11741 11828 2508
= 163 17
* 163 208
= 11831 235
* 161 208
* 127 208
= 11833 11834
= 161 127
imp 11835 11836
* 9972 208
= 11838 236
= 9972 5
imp 11839 11840
all 11841
spec 244 163 2508
spec 11842 17 11843
spec 11837 1 11844
* 161 1
= 11846 340
* 161 501
= 11848 1
* 527 5
* 501 142
* 11851 17
= 11852 1
= 595 2517
spec 66 142 2508
spec 11854 17 11855
subst 11853 161 2217 11856 2508
* 5 11324
= 1 11852
* 11324 5
* 11616 17
= 11861 1
* 127 11574
* 142 2212
= 11864 1
* 11074 142
* 2217 1
* 17 474
= 11867 11868
* 163 1
* 127 59
= 11870 11871
all 11872
spec 86 5 2508
spec 11873 127 11874
spec 11869 142 11875
* 163 142
= 11848 2517
= 474 2469
spec 66 127 2508
spec 11879 5 11880
refl 11877
law 11882
subst 11878 163 11074 11881 11883
= 1 11848
* 142 70
= 11846 11886
* 592 1
* 501 59
= 11888 11889
all 11890
spec 86 127 2508
spec 11891 5 11892
spec 11887 142 11893
subst 11885 11877 11863 11894 11883
subst 11865 11877 11866 11884 11895
subst 11865 11866 11858 11876 11896
* 127 472
* 142 10011
= 11899 474
spec 11854 5 11855
refl 11898
law 11902
subst 11900 472 11574 11901 11903
* 11616 1
* 142 595
= 11905 11906
spec 11891 142 11892
spec 11907 5 11908
subst 11862 11898 11863 11904 11909
subst 11862 11863 11858 11897 11910
= 11852 2578
spec 11854 127 11855
refl 11850
law 11914
subst 11912 527 11324 11913 11915
subst 11853 11860 11858 11911 11916
subst 11859 11850 11858 11917 11915
subst 11849 11866 11858 11876 11884
subst 11849 11858 11850 11918 11919
subst 11849 11850 2217 11857 11920
subst 11847 142 208 2508 11921
mp 11832 11845 11922
mp 11830 2508 11923
intro 11924
gen 11925
mp 11827 11829 11926
intro 11927
dne 11928
mp 465 11824 11929
intro 11930
mp 437 2508 11931
intro 11932
gen 11933
mp 2179 2508 11934
intro 11935
dne 11936
intro 11937
intro 11938
gen 11939
gen 11940
gen 11941
mp 2190 11823 11942
intro 11943
* 527 1
= 11945 161
imp 11946 89
all 11947
imp 11948 89
spec 11947 1 2508
= 11850 1
* 127 70
* 142 163
= 11953 474
refl 11952
law 11955
subst 11954 70 5 2508 11956
* 1 2222
= 1 11953
= 11953 1
* 127 2578
* 142 11074
= 11962 1
* 1 306
* 5 527
= 11965 59
spec 11879 17 11880
refl 11964
law 11968
subst 11966 306 2222 11967 11969
* 2491 17
* 11574 1
* 5 474
= 11972 11973
spec 86 1 2508
spec 85 127 11975
spec 11974 17 11976
* 340 17
* 472 127
= 11979 2491
spec 11879 1 11880
refl 11978
law 11982
subst 11980 340 2491 11981 11983
= 1 11979
* 142 59
= 11736 11986
spec 11891 1 11892
spec 11987 17 11988
subst 11985 11978 11961 11989 11983
subst 11963 11978 11971 11984 11990
subst 11963 11971 11964 11977 11991
subst 11963 11964 11958 11970 11992
subst 11954 70 2578 11176 11956
subst 11960 11961 11958 11993 11994
subst 11959 11952 11958 11995 11956
* 2222 1
= 11860 1
* 17 2491
= 11863 1
* 2578 127
* 11074 1
* 5 340
= 12002 12003
spec 85 17 11975
spec 12004 127 12005
* 70 127
= 11877 2469
refl 12007
law 12009
subst 12008 70 2578 11176 12010
= 1 11877
all 11987
spec 86 17 2508
spec 12013 1 12014
spec 11872 127 12015
subst 12012 12007 11999 12016 12010
subst 12000 12007 12001 12011 12017
subst 12000 12001 11958 12006 12018
* 17 340
= 11898 340
refl 12020
law 12022
subst 12021 340 2491 11981 12023
* 11324 1
* 127 474
= 12025 12026
spec 12013 127 12014
spec 12027 1 12028
subst 11998 12020 11999 12024 12029
subst 11998 11999 11958 12019 12030
= 11850 64
refl 2176
law 12033
subst 12032 306 2222 11967 12034
subst 11951 11997 11958 12031 12035
subst 11951 11958 11952 11996 12036
subst 11951 11952 163 11957 12037
mp 2177 11950 12038
intro 12039
mp 11949 2508 12040
intro 12041
gen 12042
mp 467 2508 12043
intro 12044
dne 12045
intro 12046
gen 12047
gen 12048
gen 12049
mp 2184 11944 12050
intro 12051
= 474 17
imp 12053 89
all 12054
imp 12055 89
= 595 127
imp 12057 89
all 12058
imp 12059 89
= 11986 17
spec 12058 59 2508
* 501 69
= 12063 1
* 10011 5
= 12065 1
= 12065 64
refl 11736
law 12068
subst 12067 472 127 2508 12069
subst 12066 340 17 2508 12070
= 1 12065
* 501 70
= 11691 12073
* 759 1
* 758 59
= 12075 12076
all 12077
spec 86 142 2508
spec 12078 5 12079
spec 12074 1 12080
subst 12072 11736 11986 12081 12069
subst 12064 11736 17 12071 12082
mp 12061 12062 12083
intro 12084
mp 12060 2508 12085
intro 12086
gen 12087
mp 436 2508 12088
intro 12089
dne 12090
mp 12056 2508 12091
intro 12092
gen 12093
mp 436 2508 12094
intro 12095
dne 12096
intro 12097
intro 12098
gen 12099
gen 12100
gen 12101
mp 2175 12052 12102
intro 12103
= 128 127
imp 12105 89
all 12106
imp 12107 89
imp 1237 2075
all 12109
imp 12110 89
imp 979 12111
imp 12112 89
imp 12113 89
imp 1350 12114
imp 12115 89
imp 12116 89
all 12117
imp 12118 89
imp 12108 12119
imp 1849 2164
all 12121
spec 2167 5 2508
spec 12122 5 12123
spec 12120 1 12124
mp 9869 12125 9937
gen 12126
gen 12127
mp 2170 12104 12128
intro 12129
= 25 258
imp 12131 89
all 12132
imp 12133 89
imp 12134 2164
all 12135
all 12136
imp 2167 12137
all 12138
= 25 0
imp 12140 89
all 12141
imp 12142 89
imp 12143 2164
all 12144
all 12145
ind 2167
imp 1107 2065
all 12148
imp 12149 89
imp 92 12150
imp 12151 89
imp 12152 89
imp 979 12153
imp 12154 89
spec 2162 1 2508
= 70 17
imp 12157 89
all 12158
imp 12159 89
imp 1107 1107
imp 979 12161
all 12162
imp 12163 89
imp 12160 12164
imp 12165 89
imp 12166 89
imp 468 12167
imp 12168 89
spec 432 5 2508
mp 12143 12170 2508
subst 358 5 0 12171 3757
spec 2073 1 2508
subst 12169 0 5 12172 12173
mp 12155 12156 12174
intro 12175
intro 12176
gen 12177
gen 12178
mp 12146 12147 12179
imp 295 386
= 341 17
imp 12182 89
all 12183
imp 12184 89
imp 12185 89
imp 280 12186
imp 12187 89
imp 301 12188
imp 12189 89
imp 12181 12190
imp 12191 89
imp 12192 89
all 12193
spec 379 1 2508
spec 378 5 12195
imp 2155 89
all 12197
imp 12198 89
imp 2123 89
all 12200
= 25 501
imp 12202 89
all 12203
imp 12204 89
imp 12205 2164
= 25 758
imp 12207 89
all 12208
imp 12209 89
imp 12210 2164
all 12211
spec 12212 1 2508
spec 12206 17 12213
spec 382 1 2508
spec 381 127 12215
= 128 499
imp 12217 89
all 12218
imp 12219 89
imp 1458 201
imp 2135 12221
spec 10634 17 10635
spec 12222 258 12223
mp 12189 2508 2508
intro 12225
intro 12226
mp 12191 2508 12227
intro 12228
dne 12229
= 0 17
imp 12231 89
= 2 127
imp 12233 89
all 12234
imp 12235 89
spec 4932 17 4933
spec 112 17 2508
mp 12236 12237 12238
subst 206 0 17 2508 5009
mp 295 2508 12240
intro 12241
mp 12232 12239 12242
mp 301 12230 12243
mp 280 2508 2508
intro 12245
intro 12246
mp 12187 12244 12247
intro 12248
dne 12249
mp 280 12224 12250
mp 12220 12251 2508
mp 1897 12216 12252
mp 1233 12214 12253
imp 2202 2107
all 12255
imp 12256 89
imp 1350 12257
imp 12258 89
imp 12259 89
imp 1237 12260
imp 12261 89
imp 12262 89
all 12263
imp 12264 89
spec 12263 1 2508
imp 722 1866
+ 595 127
= 12268 142
imp 12269 89
all 12270
imp 12271 89
imp 12272 89
imp 526 12273
imp 12274 89
imp 728 12275
imp 12276 89
imp 12267 12277
imp 12278 89
imp 2202 979
imp 1350 12280
all 12281
imp 12282 89
imp 1237 12283
imp 12284 89
imp 12285 89
imp 1107 12286
imp 12287 89
imp 12288 12262
imp 12279 12289
imp 11745 1759
= 246 758
imp 12292 89
all 12293
imp 12294 89
+ 761 17
= 12296 501
imp 12297 89
all 12298
imp 12299 89
imp 12300 89
imp 1505 12301
imp 12302 89
imp 12295 12303
imp 12304 89
imp 12291 12305
imp 12306 89
imp 10374 979
imp 1107 12308
all 12309
imp 12310 89
imp 2202 12311
imp 12312 89
imp 12313 89
imp 979 12314
imp 12315 89
imp 10374 12280
all 12317
imp 12318 89
imp 1237 12319
imp 12320 89
imp 12321 89
imp 2202 12322
imp 12323 89
imp 12316 12324
imp 12307 12325
all 12326
= 758 0
imp 12328 1850
= 246 1367
imp 12330 89
all 12331
imp 12332 89
= 184 1367
imp 12334 89
all 12335
imp 12336 89
+ 1599 17
= 12338 127
imp 12339 89
all 12340
imp 12341 89
imp 12342 89
imp 12337 12343
imp 12344 89
imp 12333 12345
imp 12346 89
imp 12329 12347
imp 12348 89
imp 6176 979
imp 1107 12350
all 12351
imp 12352 89
imp 10374 12353
imp 12354 89
imp 12355 89
imp 979 12356
imp 12357 89
imp 6176 2084
all 12359
imp 12360 89
imp 1107 12361
imp 12362 89
imp 12363 89
imp 10374 12364
imp 12365 89
imp 12358 12366
imp 12349 12367
all 12368
all 12369
spec 2160 127 2508
spec 12370 17 12371
spec 12327 5 12372
spec 12290 1 12373
mp 2147 12374 2508
mp 2123 12375 2508
mp 2155 12266 12376
intro 12377
mp 12265 2508 12378
intro 12379
gen 12380
mp 12201 12254 12381
intro 12382
dne 12383
mp 12199 2508 12384
intro 12385
gen 12386
mp 12194 12196 12387
intro 12388
dne 12389
mp 2164 2508 12390
intro 12391
subst 12169 0 5 11801 12173
mp 12155 12156 12393
intro 12394
mp 2164 2508 12395
intro 12396
mp 1051 12392 12397
intro 12398
dne 12399
intro 12400
gen 12401
gen 12402
intro 12403
gen 12404
mp 12139 12180 12405
mp 2168 12130 12406
intro 12407
imp 1237 12280
all 12409
imp 12410 89
imp 1237 12411
imp 12412 89
imp 12413 89
imp 1350 12414
imp 12415 89
imp 12416 12262
imp 2202 2075
all 12418
imp 12419 89
imp 979 12420
imp 12421 89
imp 12422 89
imp 1237 12423
imp 12424 89
imp 1107 12280
all 12426
imp 12427 89
imp 1237 12428
imp 12429 89
imp 12430 89
imp 979 12431
imp 12432 89
imp 12425 12433
all 12434
spec 2095 17 2508
spec 12435 127 12436
spec 12417 1 12437
+ 142 595
= 673 12439
imp 12440 89
all 12441
imp 12442 89
imp 12443 89
all 12444
imp 12445 89
+ 501 761
= 10074 12447
imp 12448 89
all 12449
imp 12450 89
imp 12451 89
all 12452
imp 12453 89
imp 12288 12416
imp 12454 12455
+ 501 1597
= 12457 3140
imp 12458 89
all 12459
imp 12460 89
imp 12461 89
all 12462
imp 12463 89
imp 1237 12308
all 12465
imp 12466 89
imp 2202 12467
imp 12468 89
imp 12469 89
imp 1350 12470
imp 12471 89
imp 12472 12316
imp 12464 12473
all 12474
+ 142 1635
= 12476 10483
imp 12477 89
all 12478
imp 12479 89
imp 12480 89
all 12481
imp 12482 89
imp 1350 12350
all 12484
imp 12485 89
imp 10374 12486
imp 12487 89
imp 12488 89
imp 1107 12489
imp 12490 89
imp 12491 12358
imp 12483 12492
all 12493
all 12494
spec 2128 127 2508
spec 12495 5 12496
spec 12475 17 12497
spec 12456 1 12498
imp 722 338
= 746 142
imp 12501 89
all 12502
imp 12503 89
imp 12504 89
imp 536 12505
imp 12506 89
imp 728 12507
imp 12508 89
imp 12500 12509
imp 12510 89
+ 17 759
= 12512 12447
imp 12513 89
all 12514
imp 12515 89
imp 12516 89
all 12517
imp 12518 89
imp 12511 12519
imp 296 1943
= 364 501
imp 12522 89
all 12523
imp 12524 89
imp 12525 89
imp 363 12526
imp 12527 89
imp 328 12528
imp 12529 89
imp 12521 12530
imp 12531 89
+ 758 340
= 456 12533
imp 12534 89
all 12535
imp 12536 89
imp 12537 89
all 12538
imp 12539 89
imp 12532 12540
all 12541
spec 578 17 2508
spec 12542 127 12543
spec 12520 5 12544
mp 2147 12545 2508
mp 12446 12499 12546
mp 2123 12547 2508
mp 2115 12438 12548
intro 12549
intro 12550
gen 12551
gen 12552
gen 12553
gen 12554
mp 2161 12408 12555
intro 12556
+ 127 69
= 12558 1714
imp 12559 89
all 12560
imp 12561 89
imp 12562 89
all 12563
imp 12564 89
spec 470 1 2508
spec 469 5 12566
= 828 1714
imp 12568 89
all 12569
imp 12570 89
imp 12571 89
all 12572
imp 12573 89
+ 142 70
= 12558 12575
imp 12576 89
all 12577
imp 12578 89
imp 12579 89
all 12580
imp 12581 89
+ 142 163
+ 501 340
= 12583 12584
imp 12585 89
all 12586
imp 12587 89
imp 12588 89
all 12589
imp 12590 89
+ 501 163
= 12592 695
imp 12593 89
all 12594
imp 12595 89
imp 12596 89
all 12597
imp 12598 89
= 12583 695
imp 12600 89
all 12601
imp 12602 89
imp 12603 89
all 12604
imp 12605 89
imp 12599 12606
imp 12591 12607
+ 501 472
= 12609 484
imp 12610 89
all 12611
imp 12612 89
imp 12613 89
all 12614
imp 12615 89
= 12609 475
imp 12617 89
all 12618
imp 12619 89
imp 12620 89
all 12621
imp 12622 89
imp 482 12623
imp 12616 12624
all 12625
spec 693 1 2508
spec 692 5 12627
spec 12626 17 12628
spec 12608 0 12629
= 456 12584
imp 12631 89
all 12632
imp 12633 89
imp 12634 89
all 12635
imp 12636 89
imp 12599 12637
spec 494 1 2508
spec 493 17 12639
spec 12638 5 12640
= 70 501
imp 12642 89
all 12643
imp 12644 89
= 760 1582
imp 12646 89
all 12647
imp 12648 89
imp 12649 89
all 12650
imp 12651 89
imp 12652 12599
imp 12645 12653
= 340 758
imp 12655 89
all 12656
imp 12657 89
+ 127 1597
= 12659 2746
imp 12660 89
all 12661
imp 12662 89
imp 12663 89
all 12664
imp 12665 89
imp 12666 482
imp 12658 12667
all 12668
spec 2105 1 2508
spec 2104 127 12670
spec 12669 17 12671
spec 12654 5 12672
mp 2112 2508 2508
intro 12674
intro 12675
mp 2114 2508 12676
intro 12677
dne 12678
mp 1350 2508 2508
intro 12680
intro 12681
mp 2111 12679 12682
intro 12683
dne 12684
mp 1350 12673 12685
mp 612 12686 2508
mp 836 12641 12687
mp 12582 12630 12688
spec 624 1 2508
spec 623 17 12690
mp 1107 2508 2508
intro 12692
intro 12693
mp 2114 2508 12694
intro 12695
dne 12696
mp 1107 12691 12697
mp 12574 12689 12698
mp 12565 12567 12699
mp 979 2508 12700
mp 1350 2508 12685
imp 2202 1107
imp 1237 12703
all 12704
imp 12705 89
imp 12645 12706
imp 12707 89
imp 12708 89
imp 11480 12709
mp 12708 2508 2508
intro 12711
intro 12712
mp 12710 2508 12713
intro 12714
dne 12715
mp 12705 2508 2508
intro 12717
intro 12718
mp 12707 12716 12719
intro 12720
dne 12721
spec 12704 1 12722
+ 501 69
= 12724 1714
imp 12725 89
all 12726
imp 12727 89
imp 12728 89
all 12729
imp 12730 89
spec 469 127 12566
= 12724 12575
imp 12733 89
all 12734
imp 12735 89
imp 12736 89
all 12737
imp 12738 89
+ 758 163
= 12740 12584
imp 12741 89
all 12742
imp 12743 89
imp 12744 89
all 12745
imp 12746 89
= 12740 695
imp 12748 89
all 12749
imp 12750 89
imp 12751 89
all 12752
imp 12753 89
imp 12599 12754
imp 12747 12755
+ 1367 472
= 12757 484
imp 12758 89
all 12759
imp 12760 89
imp 12761 89
all 12762
imp 12763 89
= 12757 475
imp 12765 89
all 12766
imp 12767 89
imp 12768 89
all 12769
imp 12770 89
imp 482 12771
imp 12764 12772
all 12773
spec 692 127 12627
spec 12774 17 12775
spec 12756 0 12776
+ 501 70
= 828 12778
imp 12779 89
all 12780
imp 12781 89
imp 12782 89
all 12783
imp 12784 89
spec 12638 127 12640
= 70 758
imp 12787 89
all 12788
imp 12789 89
= 12457 2746
imp 12791 89
all 12792
imp 12793 89
imp 12794 89
all 12795
imp 12796 89
imp 12797 12599
imp 12790 12798
= 340 1367
imp 12800 89
all 12801
imp 12802 89
imp 10482 482
imp 12803 12804
all 12805
spec 2104 142 12670
spec 12806 17 12807
spec 12799 127 12808
mp 1237 12809 2508
= 10276 2746
imp 12811 89
all 12812
imp 12813 89
imp 12814 89
all 12815
imp 12816 89
+ 758 1599
= 3139 12818
imp 12819 89
all 12820
imp 12821 89
imp 12822 89
all 12823
imp 12824 89
imp 12817 12825
spec 10492 127 10493
spec 12826 17 12827
mp 769 12828 2508
mp 12454 12810 12829
mp 12785 12786 12830
mp 12739 12777 12831
mp 1107 12691 2508
mp 12574 12832 12833
mp 12731 12732 12834
mp 1350 12723 12835
mp 1237 12836 2508
intro 12837
intro 12838
gen 12839
mp 2117 12702 12840
intro 12841
mp 2120 12701 12842
intro 12843
intro 12844
intro 12845
gen 12846
gen 12847
gen 12848
gen 12849
mp 2129 12557 12850
intro 12851
+ 127 761
= 10074 12853
imp 12854 89
all 12855
imp 12856 89
imp 12857 89
all 12858
imp 12859 89
+ 142 1599
= 12457 12861
imp 12862 89
all 12863
imp 12864 89
imp 12865 89
all 12866
imp 12867 89
+ 758 1635
+ 501 1637
= 12869 12870
imp 12871 89
all 12872
imp 12873 89
imp 12874 89
all 12875
imp 12876 89
* 1367 306
+ 501 12878
= 12879 12861
imp 12880 89
all 12881
imp 12882 89
spec 12875 69 2508
* 758 69
+ 142 12885
* 758 70
+ 127 12887
= 12886 12888
spec 12881 70 2508
= 12879 1
* 10060 5
+ 142 12892
* 10299 17
+ 501 12894
= 12895 1
+ 127 11697
* 10299 5
+ 142 12898
= 12899 1
* 1 10175
+ 12901 127
* 1367 163
+ 142 12903
= 1 12904
= 12904 1
+ 127 12901
spec 10100 12901 10101
= 12904 143
= 12903 1
* 758 2578
* 1367 11074
= 12912 1
* 1 10060
* 5 10299
= 12915 59
* 1 1367
= 1599 12917
spec 66 758 2508
spec 12918 17 12919
refl 12914
law 12921
subst 12916 10060 10175 12920 12922
* 9342 17
* 5 1367
* 12925 1
* 5 1599
= 12926 12927
spec 85 758 11975
spec 12928 17 12929
* 761 17
* 1597 127
= 12932 2491
spec 12918 1 12919
refl 12931
law 12935
subst 12933 761 9342 12934 12936
= 1 12932
* 1597 1
* 1367 59
= 12939 12940
* 1635 1
* 1512 59
= 12942 12943
all 12944
spec 86 758 2508
spec 12945 1 12946
spec 12941 17 12947
subst 12938 12931 12911 12948 12936
subst 12913 12931 12924 12937 12949
subst 12913 12924 12914 12930 12950
subst 12913 12914 12901 12923 12951
= 12903 1599
refl 12887
law 12954
subst 12953 70 2578 11176 12955
subst 12910 12911 12901 12952 12956
refl 12888
law 12958
subst 12909 12887 12901 12957 12959
subst 12906 12907 12902 12908 12960
subst 12905 12888 12902 12961 12959
= 12899 143
= 12898 1
* 10175 1
* 10193 5
= 12966 1
* 17 9342
* 127 12925
= 12969 1
* 2578 758
spec 12004 758 12005
* 70 758
* 163 1367
= 12974 12917
refl 12973
law 12976
subst 12975 70 2578 11176 12977
= 1 12974
spec 11872 758 12015
subst 12979 12973 12968 12980 12977
subst 12970 12973 12971 12978 12981
subst 12970 12971 12901 12972 12982
* 17 761
* 127 1597
= 12985 340
refl 12984
law 12987
subst 12986 761 9342 12934 12988
* 10193 1
* 127 1599
= 12990 12991
spec 12013 758 12014
spec 12992 1 12993
subst 12967 12984 12968 12989 12994
subst 12967 12968 12901 12983 12995
= 12898 64
refl 11697
law 12998
subst 12997 10060 10175 12920 12999
subst 12964 12965 12901 12996 13000
refl 12897
law 13002
subst 12963 11697 12901 13001 13003
subst 12900 12907 12902 12908 13004
subst 12900 12902 12888 12962 13005
+ 142 64
= 10074 13007
= 1 10299
refl 10060
law 13010
subst 13009 10060 501 2508 13011
subst 13008 501 10060 13012 10157
subst 10154 12897 12888 13006 13013
subst 10203 605 12888 13014 2508
+ 501 2578
= 12895 13016
refl 12893
law 13018
subst 13017 10060 501 2508 13019
subst 12896 604 12888 13015 13020
* 5 10175
+ 13022 142
= 1 12895
+ 142 13022
spec 10184 13022 10185
= 12895 5292
= 12894 1
* 10175 5
* 10193 17
= 13030 1
* 17 10083
* 127 10143
= 13033 1
* 6855 758
= 11997 12020
spec 11873 17 11874
spec 13036 758 13037
* 69 758
* 306 1367
= 13040 12917
refl 13039
law 13042
subst 13041 69 6855 11352 13043
= 1 13040
= 2176 11952
spec 12013 5 12014
spec 13046 758 13047
subst 13045 13039 13032 13048 13043
subst 13034 13039 13035 13044 13049
subst 13034 13035 13022 13038 13050
* 17 759
* 1367 17
* 127 13053
= 13054 340
spec 12918 5 12919
refl 13052
law 13057
subst 13055 759 10083 13056 13058
spec 12992 5 12993
subst 13031 13052 13032 13059 13060
subst 13031 13032 13022 13051 13061
= 12894 2578
refl 12892
law 13064
subst 13063 10060 10175 12920 13065
subst 13028 13029 13022 13062 13066
subst 13027 12892 13022 13067 13019
subst 12896 13025 13023 13026 13068
subst 13024 12893 13023 13069 13019
= 12879 5292
= 12878 1
* 758 6855
* 1367 2222
= 13074 1
* 5 10060
* 17 10299
= 13077 70
refl 13076
law 13079
subst 13078 10060 10175 12920 13080
* 10083 17
* 10143 1
* 17 1599
= 13083 13084
spec 11873 758 11874
spec 13085 17 13086
* 759 17
* 13053 127
= 13089 2491
refl 13088
law 13091
subst 13090 759 10083 13056 13092
= 1 13089
* 13053 1
* 1367 70
= 13095 13096
spec 12945 5 12946
spec 13097 17 13098
subst 13094 13088 13073 13099 13092
subst 13075 13088 13082 13093 13100
subst 13075 13082 13076 13087 13101
subst 13075 13076 13022 13081 13102
= 12878 1599
refl 12885
law 13105
subst 13104 69 6855 11352 13106
subst 13072 13073 13022 13103 13107
refl 12886
law 13109
subst 13071 12885 13022 13108 13110
subst 12891 13025 13023 13026 13111
subst 12891 13023 12893 13070 13112
subst 12891 12893 12888 13021 13113
mp 12889 12890 13114
intro 13115
mp 12883 12884 13116
intro 13117
mp 12877 2508 13118
intro 13119
gen 13120
mp 608 2508 13121
intro 13122
dne 13123
mp 12868 2508 13124
intro 13125
gen 13126
mp 611 2508 13127
intro 13128
dne 13129
mp 12860 2508 13130
intro 13131
gen 13132
mp 2099 2508 13133
intro 13134
dne 13135
intro 13136
intro 13137
gen 13138
gen 13139
gen 13140
gen 13141
mp 2106 12852 13142
intro 13143
mp 2080 2508 2508
intro 13145
intro 13146
mp 2082 2508 13147
intro 13148
dne 13149
mp 979 2508 2508
intro 13151
intro 13152
mp 2079 13150 13153
intro 13154
dne 13155
mp 979 2508 13156
mp 2082 2508 12694
intro 13158
dne 13159
mp 1107 2508 13160
imp 1350 1107
imp 1237 13162
all 13163
imp 13164 89
imp 818 13165
imp 13166 89
imp 13167 89
imp 11480 13168
mp 13167 2508 2508
intro 13170
intro 13171
mp 13169 2508 13172
intro 13173
dne 13174
mp 13164 2508 2508
intro 13176
intro 13177
mp 13166 13175 13178
intro 13179
dne 13180
spec 13163 1 13181
mp 1350 13182 2508
mp 1107 13183 2508
intro 13184
intro 13185
gen 13186
mp 2086 13161 13187
intro 13188
mp 2089 13157 13189
intro 13190
intro 13191
gen 13192
gen 13193
gen 13194
mp 2096 13144 13195
intro 13196
mp 102 2508 11807
spec 92 1 2508
mp 92 2508 13199
intro 3601
gen 13201
mp 2067 13200 13202
intro 13203
mp 2070 13198 13204
intro 13205
gen 13206
mp 2074 13197 13207
intro 13208
+ 3054 1
= 13210 18
imp 13211 89
all 13212
imp 13213 89
+ 499 5
+ 13215 1
= 13216 150
imp 13217 89
all 13218
imp 13219 89
imp 13220 1005
+ 10794 1
= 13222 18
imp 13223 89
all 13224
imp 13225 89
imp 13226 2759
all 13227
spec 181 183 2508
spec 13228 5 13229
spec 13221 1 13230
= 13210 2051
imp 13232 89
all 13233
imp 13234 89
+ 499 17
+ 13236 1
= 13237 1690
imp 13238 89
all 13239
imp 13240 89
= 1691 5
imp 13242 89
all 13243
imp 13244 89
= 13237 5
imp 13246 89
all 13247
imp 13248 89
imp 13245 13249
imp 13241 13250
+ 502 127
+ 13252 1
= 13253 17
imp 13254 89
all 13255
imp 13256 89
= 13253 5
imp 13258 89
all 13259
imp 13260 89
imp 123 13261
imp 13257 13262
all 13263
s 25
spec 140 184 2508
spec 13264 13265 13266
spec 13251 8 13267
= 184 13265
= 3054 1
imp 13270 13249
spec 125 184 2508
spec 13271 13265 13272
s 128
= 522 13274
spec 11 17 2508
spec 13275 1 13276
mp 13269 13273 13277
mp 13235 13268 13278
mp 2056 13279 2508
mp 13214 13231 13280
intro 13281
gen 13282
gen 13283
gen 13284
mp 2064 13209 13285
intro 13286
imp 732 2017
all 13288
all 13289
imp 2003 12220
imp 13290 13291
all 13292
all 13293
all 13294
imp 2049 13295
all 13296
= 7 0
imp 13298 89
all 13299
imp 13300 89
imp 1199 13301
imp 732 13302
all 13303
all 13304
= 128 0
imp 13306 89
all 13307
imp 13308 89
imp 2003 13309
imp 13305 13310
all 13311
all 13312
all 13313
ind 2049
s 3317
= 7 13316
imp 13317 89
all 13318
imp 13319 89
* 1 13316
+ 13321 5
= 127 13322
imp 13323 89
all 13324
imp 13325 89
imp 13326 89
imp 13320 13327
imp 13328 89
imp 13329 89
all 13330
imp 3528 89
all 13332
imp 13333 89
all 13334
spec 1209 5 2508
spec 13335 1 13336
spec 1207 0 13337
= 143 0
imp 13339 89
all 13340
imp 13341 89
= 184 0
imp 13343 89
all 13344
imp 13345 89
imp 112 201
imp 13346 13347
spec 10634 0 10635
spec 13348 1 13349
s 3319
= 7 13351
imp 13352 89
all 13353
imp 13354 89
* 1 13351
+ 13356 5
= 142 13357
imp 13358 89
all 13359
imp 13360 89
imp 13361 89
imp 13355 13362
imp 13363 89
imp 13364 13301
imp 728 13365
imp 1565 13301
imp 1505 13367
all 13368
spec 13369 0 2508
spec 13366 1 13370
= 0 127
imp 13372 89
= 2 142
imp 13374 89
all 13375
imp 13376 89
spec 4932 127 4933
spec 112 127 2508
mp 13377 13378 13379
subst 206 0 127 2508 5009
mp 2130 2508 13381
intro 13382
mp 13373 13380 13383
mp 1229 13371 13384
mp 13329 13385 2508
mp 13301 13350 13386
mp 112 13387 4935
mp 195 10629 13388
intro 13389
dne 13390
mp 13342 2508 13391
intro 13392
gen 13393
mp 13331 13338 13394
intro 13395
dne 13396
mp 13309 2508 13397
intro 13398
refl 17
law 13400
subst 338 17 0 2508 13401
spec 112 0 2508
subst 431 0 17 13402 13403
mp 13309 2508 13404
intro 13405
mp 2185 13399 13406
intro 13407
dne 13408
intro 13409
intro 13410
gen 13411
gen 13412
gen 13413
mp 13314 13315 13414
= 127 208
imp 13416 89
all 13417
spec 213 17 2508
mp 2185 13419 2508
= 143 502
imp 13421 89
all 13422
imp 13423 89
= 8 1630
imp 13425 89
all 13426
imp 13427 89
subst 1943 127 208 2508 3254
imp 3673 37
imp 6407 13430
imp 1579 13431
imp 2029 13432
all 13433
all 13434
all 13435
imp 1565 4591
imp 1409 13437
all 13438
all 13439
imp 1199 4907
imp 732 13441
all 13442
all 13443
= 128 1512
imp 13445 89
all 13446
imp 13447 89
imp 2003 13448
imp 13444 13449
all 13450
all 13451
all 13452
imp 1199 4886
imp 732 13454
all 13455
all 13456
= 128 1545
imp 13458 89
all 13459
imp 13460 89
imp 2003 13461
imp 13457 13462
all 13463
all 13464
all 13465
= 758 1192
imp 13467 89
all 13468
imp 13469 89
imp 13470 89
imp 1181 13471
imp 13472 89
imp 13473 3748
imp 1579 13474
all 13475
all 13476
= 1367 1440
imp 13478 89
all 13479
imp 13480 89
imp 13481 89
imp 1439 13482
imp 13483 89
= 1367 1466
imp 13485 89
all 13486
imp 13487 89
imp 13488 89
imp 1464 13489
imp 13490 89
imp 13491 37
imp 13484 13492
imp 1893 13493
imp 10387 13494
all 13495
all 13496
all 13497
imp 13498 1634
imp 13477 13499
imp 13466 13500
imp 1199 4865
imp 732 13502
all 13503
all 13504
= 128 1783
imp 13506 89
all 13507
imp 13508 89
imp 2003 13509
imp 13505 13510
all 13511
all 13512
all 13513
imp 1199 3823
imp 1893 13515
all 13516
all 13517
imp 2025 3736
imp 13518 13519
imp 13514 13520
all 13521
= 7 3889
imp 13523 89
all 13524
imp 13525 89
imp 1199 13526
imp 732 13527
all 13528
all 13529
= 128 3800
imp 13531 89
all 13532
imp 13533 89
imp 2003 13534
imp 13530 13535
all 13536
all 13537
all 13538
imp 1199 3867
imp 1893 13540
all 13541
all 13542
= 522 3574
imp 13544 89
all 13545
imp 13546 89
imp 2025 13547
imp 13543 13548
imp 13539 13549
all 13550
all 13551
spec 2035 142 2508
spec 13552 1 13553
spec 13522 17 13554
spec 13501 5 13555
mp 13453 13556 2508
imp 3673 3748
imp 666 13558
all 13559
all 13560
subst 13561 127 208 2508 2508
mp 13440 13557 13562
= 522 142
imp 13564 89
all 13565
imp 13566 89
imp 1376 37
imp 1942 13568
imp 2135 13569
imp 13567 13570
all 13571
all 13572
all 13573
subst 13574 127 208 2508 2508
mp 13436 13563 13575
subst 13428 208 127 13429 13576
mp 13424 2508 13577
intro 13578
gen 13579
mp 13418 13420 13580
intro 13581
dne 13582
mp 12220 2508 13583
intro 13584
= 8 502
imp 13586 89
all 13587
imp 13588 89
spec 112 258 2508
subst 13589 0 17 13402 13590
mp 12220 2508 13591
intro 13592
mp 2185 13585 13593
intro 13594
dne 13595
intro 13596
intro 13597
gen 13598
gen 13599
gen 13600
intro 13601
gen 13602
mp 13297 13415 13603
mp 2050 13287 13604
intro 13605
* 499 17
s 13607
= 7 13608
imp 13609 89
all 13610
imp 13611 89
* 1 13608
+ 13613 5
= 127 13614
imp 13615 89
all 13616
imp 13617 89
imp 13618 89
imp 13612 13619
imp 13620 89
imp 13621 89
all 13622
spec 1207 17 13337
= 184 1512
imp 13625 89
all 13626
imp 13627 89
= 5 501
imp 3789 13629
imp 3789 89
imp 13631 119
imp 13632 89
imp 13630 13633
imp 13634 89
imp 13635 89
imp 1757 13636
imp 13637 89
imp 13638 89
all 13639
imp 13640 89
imp 1199 13641
imp 13628 13642
all 13643
all 13644
imp 13645 89
all 13646
imp 13647 89
imp 13648 89
all 13649
* 258 1512
s 13651
= 7 13652
imp 13653 89
all 13654
imp 13655 89
* 1 13652
+ 13657 5
= 1545 13658
imp 13659 89
all 13660
imp 13661 89
imp 13662 89
imp 13656 13663
imp 13664 89
imp 3805 1794
imp 3805 89
imp 13667 119
imp 13668 89
imp 13666 13669
imp 13670 89
imp 13671 89
imp 13665 13672
imp 13673 89
imp 13674 89
all 13675
imp 13676 89
imp 1199 13677
imp 732 13678
all 13679
all 13680
imp 13681 89
all 13682
imp 13683 89
imp 13684 89
all 13685
imp 13686 89
imp 3849 1794
imp 3849 89
imp 13689 119
imp 13690 89
imp 13688 13691
imp 13692 89
imp 13693 89
imp 1792 13694
imp 13695 89
imp 13696 89
all 13697
imp 13698 89
imp 1199 13699
imp 732 13700
all 13701
all 13702
imp 13703 89
all 13704
imp 13705 89
imp 13706 89
all 13707
imp 13708 89
all 13709
* 258 1783
s 13711
= 7 13712
imp 13713 89
all 13714
imp 13715 89
* 1 13712
+ 13717 5
= 3800 13718
imp 13719 89
all 13720
imp 13721 89
imp 13722 89
imp 13716 13723
imp 13724 89
imp 13725 1801
imp 13726 89
imp 13727 89
all 13728
imp 13729 89
imp 1199 13730
imp 732 13731
all 13732
all 13733
imp 13734 89
all 13735
imp 13736 89
imp 13737 89
all 13738
imp 13739 89
all 13740
all 13741
= 3844 1785
imp 13743 89
all 13744
imp 13745 89
imp 13746 89
imp 1782 13747
imp 13748 89
imp 13749 1801
imp 13750 89
imp 13751 89
all 13752
imp 13753 89
imp 1199 13754
imp 732 13755
all 13756
all 13757
imp 13758 89
all 13759
imp 13760 89
imp 13761 89
all 13762
imp 13763 89
all 13764
all 13765
all 13766
spec 1840 17 2508
spec 13767 5 13768
spec 13742 142 13769
spec 13710 1 13770
spec 13687 127 13771
= 1647 3533
imp 13773 89
all 13774
imp 13775 89
imp 13628 1993
all 13777
all 13778
= 522 1545
imp 13780 89
all 13781
imp 13782 89
= 184 1545
imp 13784 89
all 13785
imp 13786 89
imp 13787 1998
imp 13783 13788
all 13789
all 13790
all 13791
imp 13792 89
imp 13779 13793
imp 13794 89
= 5522 1367
imp 13796 89
all 13797
imp 13798 89
= 4341 5
imp 13800 89
all 13801
imp 13802 89
= 3679 6
imp 13804 89
all 13805
imp 13806 89
imp 13803 13807
spec 190 501 2508
spec 13808 758 13809
imp 3528 4907
imp 13787 13811
all 13812
all 13813
= 522 1783
imp 13815 89
all 13816
imp 13817 89
= 184 1783
imp 13819 89
all 13820
imp 13821 89
imp 13822 3558
imp 13818 13823
all 13824
all 13825
all 13826
= 4341 1512
imp 13828 89
all 13829
imp 13830 89
imp 13827 13831
imp 13814 13832
imp 13822 13454
all 13834
all 13835
= 522 3800
imp 13837 89
all 13838
imp 13839 89
= 184 3800
imp 13841 89
all 13842
imp 13843 89
imp 13844 1998
imp 13840 13845
all 13846
all 13847
all 13848
= 4307 1545
imp 13850 89
all 13851
imp 13852 89
imp 13849 13853
imp 13836 13854
all 13855
spec 13513 501 2508
spec 13856 5 13857
spec 13833 1 13858
mp 13779 13859 2508
mp 13792 13860 2508
mp 13799 13810 13861
intro 13862
mp 13792 2508 2508
intro 13864
intro 13865
mp 13794 2508 13866
intro 13867
dne 13868
mp 13792 13863 13869
intro 13870
mp 13779 2508 2508
intro 13872
intro 13873
mp 13794 2508 13874
intro 13875
dne 13876
mp 13779 13871 13877
intro 13878
* 1630 142
s 13880
= 522 13881
imp 13882 89
all 13883
imp 13884 89
* 1 13881
+ 13886 127
= 501 13887
imp 13888 89
all 13889
imp 13890 89
imp 13891 89
imp 13885 13892
imp 13893 89
imp 4280 1969
imp 3819 13895
all 13896
all 13897
all 13898
imp 1376 3823
imp 3744 13900
all 13901
all 13902
imp 1521 3867
imp 4280 13904
all 13905
all 13906
= 522 3859
imp 13908 89
all 13909
imp 13910 89
imp 1554 37
imp 13665 13912
imp 3863 13913
imp 13911 13914
all 13915
all 13916
all 13917
* 3533 501
s 13919
= 7 13920
imp 13921 89
all 13922
imp 13923 89
* 1 13920
+ 13925 5
= 758 13926
imp 13927 89
all 13928
imp 13929 89
imp 13930 89
imp 13924 13931
imp 13932 89
imp 3805 723
imp 13934 13669
imp 13935 89
imp 13936 89
imp 13665 13937
imp 13938 89
imp 13939 89
all 13940
imp 13941 89
imp 1565 13942
imp 13787 13943
all 13944
all 13945
imp 1565 4907
imp 13787 13947
all 13948
all 13949
imp 13822 13431
imp 13818 13951
all 13952
all 13953
all 13954
imp 13955 89
imp 13950 13956
imp 13957 89
imp 13946 13958
imp 13933 13959
imp 13918 13960
imp 13907 13961
imp 3863 1898
all 13963
all 13964
s 3800
= 522 13966
imp 13967 89
all 13968
imp 13969 89
= 184 13966
imp 13971 89
all 13972
imp 13973 89
imp 13974 1922
imp 13970 13975
all 13976
all 13977
all 13978
* 3574 758
s 13980
= 7 13981
imp 13982 89
all 13983
imp 13984 89
* 1 13981
+ 13986 5
= 1367 13987
imp 13988 89
all 13989
imp 13990 89
imp 13991 89
imp 13985 13992
imp 13993 89
imp 3673 1955
imp 13822 13995
all 13996
all 13997
imp 3673 305
imp 13822 13999
all 14000
all 14001
imp 13844 13569
imp 13840 14003
all 14004
all 14005
all 14006
imp 14007 89
imp 14002 14008
imp 14009 89
imp 13998 14010
imp 13994 14011
imp 13979 14012
imp 13965 14013
all 14014
imp 1920 1897
imp 1893 14016
all 14017
all 14018
* 183 1783
s 14020
= 7 14021
imp 14022 89
all 14023
imp 14024 89
* 1 14021
+ 14026 5
= 3800 14027
imp 14028 89
all 14029
imp 14030 89
imp 14031 89
imp 14025 14032
imp 14033 89
imp 14034 37
imp 13725 14035
imp 1634 14036
imp 1905 14037
all 14038
all 14039
all 14040
imp 13725 1950
imp 14042 89
imp 14043 89
all 14044
imp 14045 89
imp 1376 14046
imp 732 14047
all 14048
all 14049
imp 14050 1977
imp 1757 14051
imp 14041 14052
imp 14019 14053
all 14054
all 14055
imp 14034 1897
imp 1893 14057
all 14058
all 14059
* 258 3800
s 14061
= 7 14062
imp 14063 89
all 14064
imp 14065 89
* 1 14062
+ 14067 5
= 3844 14068
imp 14069 89
all 14070
imp 14071 89
imp 14072 89
imp 14066 14073
imp 14074 89
* 183 3800
s 14076
= 7 14077
imp 14078 89
all 14079
imp 14080 89
* 1 14077
+ 14082 5
= 3844 14083
imp 14084 89
all 14085
imp 14086 89
imp 14087 89
imp 14081 14088
imp 14089 89
imp 14090 37
imp 14075 14091
imp 1634 14092
imp 1905 14093
all 14094
all 14095
all 14096
= 1512 1369
imp 14098 89
all 14099
imp 14100 89
imp 14101 89
imp 1366 14102
imp 14103 89
imp 14075 1950
imp 14105 89
imp 14106 89
all 14107
imp 14108 89
imp 14104 14109
imp 732 14110
all 14111
all 14112
imp 14104 305
imp 732 14114
all 14115
all 14116
= 1545 1750
imp 14118 89
all 14119
imp 14120 89
imp 14121 89
imp 1748 14122
imp 14123 89
= 1545 1514
imp 14125 89
all 14126
imp 14127 89
imp 14128 89
imp 1511 14129
imp 14130 89
imp 14131 37
imp 14124 14132
imp 1505 14133
imp 1967 14134
all 14135
all 14136
all 14137
imp 14138 89
imp 14117 14139
imp 14140 89
imp 14113 14141
imp 13665 14142
imp 14097 14143
imp 14060 14144
all 14145
all 14146
all 14147
imp 14090 1897
imp 1893 14149
all 14150
all 14151
* 258 3844
s 14153
= 7 14154
imp 14155 89
all 14156
imp 14157 89
* 1 14154
+ 14159 5
= 3889 14160
imp 14161 89
all 14162
imp 14163 89
imp 14164 89
imp 14158 14165
imp 14166 89
* 183 3844
s 14168
= 7 14169
imp 14170 89
all 14171
imp 14172 89
* 1 14169
+ 14174 5
= 3889 14175
imp 14176 89
all 14177
imp 14178 89
imp 14179 89
imp 14173 14180
imp 14181 89
imp 14182 37
imp 14167 14183
imp 1634 14184
imp 1905 14185
all 14186
all 14187
all 14188
imp 14167 1950
imp 14190 89
imp 14191 89
all 14192
imp 14193 89
imp 1376 14194
imp 732 14195
all 14196
all 14197
imp 14198 1977
imp 1792 14199
imp 14189 14200
imp 14152 14201
all 14202
all 14203
all 14204
all 14205
= 3889 1547
imp 14207 89
all 14208
imp 14209 89
imp 14210 89
imp 1544 14211
imp 14212 89
imp 14213 1897
imp 1893 14214
all 14215
all 14216
v n14
= 14218 1785
imp 14219 89
all 14220
imp 14221 89
imp 14222 89
imp 1782 14223
imp 14224 89
= 14218 1913
imp 14226 89
all 14227
imp 14228 89
imp 14229 89
imp 1911 14230
imp 14231 89
imp 14232 37
imp 14225 14233
imp 1634 14234
imp 1905 14235
all 14236
all 14237
all 14238
= 3800 1935
imp 14240 89
all 14241
imp 14242 89
imp 14243 89
imp 1933 14244
imp 14245 89
imp 14225 1950
imp 14247 89
imp 14248 89
all 14249
imp 14250 89
imp 1376 14251
imp 732 14252
all 14253
all 14254
imp 14255 1977
imp 14246 14256
imp 14239 14257
imp 14217 14258
all 14259
all 14260
all 14261
all 14262
all 14263
spec 1987 142 2508
spec 14264 127 14265
spec 14206 5 14266
spec 14148 1 14267
spec 14056 501 14268
spec 14015 758 14269
spec 13962 17 14270
mp 13903 14271 2508
mp 13899 14272 2508
mp 13894 14273 2508
mp 13645 14274 2508
mp 13795 13879 14275
mp 13776 2508 14276
intro 14277
gen 14278
mp 13647 2508 14279
intro 14280
dne 14281
mp 10524 2508 14282
intro 14283
gen 14284
mp 13650 13772 14285
intro 14286
dne 14287
mp 506 2508 14288
intro 14289
gen 14290
mp 13623 13624 14291
intro 14292
dne 14293
intro 14294
intro 14295
intro 14296
gen 14297
gen 14298
gen 14299
gen 14300
mp 2036 13606 14301
intro 14302
* 499 1783
s 14304
= 7 14305
imp 14306 89
all 14307
imp 14308 89
* 1 14305
+ 14310 5
= 3800 14311
imp 14312 89
all 14313
imp 14314 89
imp 14315 89
imp 14309 14316
imp 14317 89
imp 14318 1766
imp 14319 89
imp 14320 89
all 14321
imp 14322 89
imp 1757 14323
imp 1967 14324
imp 10375 13629
imp 10375 89
imp 14327 119
imp 14328 89
imp 14326 14329
imp 14330 89
imp 14331 89
imp 14075 14332
imp 14333 89
imp 14334 89
all 14335
imp 14336 89
imp 1554 14337
imp 12337 14338
all 14339
spec 14340 5 2508
spec 14325 1 14341
mp 732 14342 2508
mp 1376 14343 2508
imp 338 89
= 8 501
imp 14346 89
all 14347
imp 14348 89
= 5292 758
imp 14350 89
all 14351
imp 14352 89
imp 13629 1943
imp 13629 89
imp 14355 386
imp 14356 89
imp 14354 14357
imp 14358 89
imp 14359 2040
imp 1876 14360
imp 12210 14361
imp 14353 14362
= 25 1367
imp 14364 89
all 14365
imp 14366 89
imp 1794 1758
imp 1794 89
imp 14369 386
imp 14370 89
imp 14368 14371
imp 14372 89
imp 14373 1629
imp 14355 14374
imp 14367 14375
imp 13799 14376
all 14377
= 5 1367
imp 14379 358
imp 14379 89
imp 14381 386
imp 14382 89
imp 14380 14383
imp 14384 89
imp 14385 2853
imp 1851 14386
imp 5383 14387
imp 13448 14388
all 14389
all 14390
spec 1864 142 2508
spec 14391 127 14392
spec 14378 1 14393
spec 14363 5 14394
spec 5333 142 5334
* 1630 1545
s 14397
= 500 14398
imp 14399 89
all 14400
imp 14401 89
* 1 14398
+ 14403 142
= 1783 14404
imp 14405 89
all 14406
imp 14407 89
imp 14408 89
imp 14402 14409
imp 14410 89
= 1647 1630
imp 14412 89
all 14413
imp 14414 89
= 3679 3533
imp 14416 89
all 14417
imp 14418 89
* 3533 1783
s 14420
= 7 14421
imp 14422 89
all 14423
imp 14424 89
* 1 14421
+ 14426 5
= 3800 14427
imp 14428 89
all 14429
imp 14430 89
imp 14431 89
imp 14425 14432
imp 14433 89
imp 14434 2016
imp 14419 14435
imp 14090 4591
imp 3744 14437
all 14438
spec 14439 501 2508
spec 14436 127 14440
spec 107 502 2508
mp 14415 14441 14442
mp 14411 14443 2508
mp 506 14396 14444
mp 9999 14395 14445
= 7 502
imp 14447 89
all 14448
imp 14449 89
spec 381 142 12215
imp 14318 2016
imp 5840 14452
spec 14439 17 2508
spec 14453 1 14454
= 5522 1630
imp 14456 89
all 14457
imp 14458 89
= 500 1367
imp 14460 89
all 14461
imp 14462 89
imp 13803 3032
imp 14463 14464
spec 3037 501 3038
spec 14465 502 14466
mp 1967 14467 2508
spec 117 501 2508
mp 14459 14468 14469
mp 1905 14455 14470
mp 1792 14471 2508
mp 14450 14451 14472
mp 14349 14446 14473
= 17 501
imp 6129 89
imp 3032 14476
spec 204 17 2508
spec 14477 501 14478
mp 1967 14479 2508
= 500 1778
imp 14481 89
all 14482
imp 14483 89
+ 1784 142
= 1783 14485
imp 14486 89
all 14487
imp 14488 89
imp 14489 89
imp 14484 14490
imp 14491 89
= 127 758
imp 14434 14493
imp 14318 14494
imp 14419 14495
imp 5840 14496
* 502 3800
s 14498
= 7 14499
imp 14500 89
all 14501
imp 14502 89
* 1 14499
+ 14504 5
= 3844 14505
imp 14506 89
all 14507
imp 14508 89
imp 14509 89
imp 14503 14510
imp 14511 89
imp 14090 10533
imp 14512 14513
imp 3744 14514
imp 6090 14515
all 14516
imp 4280 14184
imp 3819 14518
all 14519
all 14520
spec 14521 17 2508
spec 14517 501 14522
spec 14497 127 14523
mp 1905 14524 14470
mp 14415 14525 14442
subst 14318 1 127 2508 2508
mp 14492 14526 14527
mp 14411 14528 2508
mp 14475 14480 14529
intro 14530
mp 14345 14474 14531
mp 1949 14532 2508
intro 14533
mp 1949 2508 2508
intro 14535
intro 14536
mp 1951 2508 14537
intro 14538
dne 14539
mp 1949 14534 14540
intro 14541
mp 1792 2508 2508
intro 14543
intro 14544
mp 1951 2508 14545
intro 14546
dne 14547
mp 1792 14542 14548
intro 14549
mp 1952 14550 2508
mp 732 2508 14551
intro 14552
gen 14553
mp 1954 14344 14554
intro 14555
dne 14556
intro 14557
intro 14558
gen 14559
gen 14560
mp 1963 2508 14561
* 499 1512
s 14563
= 7 14564
imp 14565 89
all 14566
imp 14567 89
* 1 14564
+ 14569 5
= 1545 14570
imp 14571 89
all 14572
imp 14573 89
imp 14574 89
imp 14568 14575
imp 14576 89
imp 14512 14332
imp 14578 89
imp 14579 89
all 14580
imp 14581 89
imp 14577 14582
imp 14463 14583
imp 14167 1801
imp 14585 89
imp 14586 89
all 14587
imp 14588 89
imp 1920 14589
imp 13628 14590
all 14591
spec 14592 17 2508
spec 14584 1 14593
mp 1967 14594 2508
mp 1757 14595 2508
* 499 3800
s 14597
= 7 14598
imp 14599 89
all 14600
imp 14601 89
* 1 14598
+ 14603 5
= 3844 14604
imp 14605 89
all 14606
imp 14607 89
imp 14608 89
imp 14602 14609
imp 14610 89
imp 10375 14475
imp 14327 543
imp 14613 89
imp 14612 14614
imp 14615 89
imp 14616 89
imp 14611 14617
imp 14618 89
imp 14619 89
all 14620
= 184 13652
imp 14622 89
all 14623
imp 14624 89
+ 13657 17
= 1545 14626
imp 14627 89
all 14628
imp 14629 89
imp 14630 89
imp 14625 14631
imp 14632 89
= 522 1367
imp 14634 89
all 14635
imp 14636 89
= 500 1512
imp 14638 89
all 14639
imp 14640 89
* 499 1545
s 14642
= 7 14643
imp 14644 89
all 14645
imp 14646 89
* 1 14643
+ 14648 5
= 1783 14649
imp 14650 89
all 14651
imp 14652 89
imp 14653 89
imp 14647 14654
imp 14655 89
* 502 3844
s 14657
= 7 14658
imp 14659 89
all 14660
imp 14661 89
* 1 14658
+ 14663 5
= 3889 14664
imp 14665 89
all 14666
imp 14667 89
imp 14668 89
imp 14662 14669
imp 14670 89
imp 14671 1801
imp 14672 89
imp 14673 89
all 14674
imp 14675 89
imp 14656 14676
imp 14641 14677
* 258 3889
s 14679
= 7 14680
imp 14681 89
all 14682
imp 14683 89
* 1 14680
+ 14685 5
= 14218 14686
imp 14687 89
all 14688
imp 14689 89
imp 14690 89
imp 14684 14691
imp 14692 89
imp 6191 14379
imp 6191 89
imp 14695 119
imp 14696 89
imp 14694 14697
imp 14698 89
imp 14699 89
imp 14693 14700
imp 14701 89
imp 14702 89
all 14703
imp 14704 89
imp 14034 14705
imp 13787 14706
all 14707
spec 14708 17 2508
spec 14678 5 14709
mp 14637 14710 2508
mp 14633 14711 2508
= 1647 3815
imp 14713 89
all 14714
imp 14715 89
= 2755 3815
imp 14717 89
all 14718
imp 14719 89
* 1630 3844
s 14721
= 7 14722
imp 14723 89
all 14724
imp 14725 89
* 1 14722
+ 14727 5
= 3889 14728
imp 14729 89
all 14730
imp 14731 89
imp 14732 89
imp 14726 14733
imp 14734 89
= 501 142
imp 14671 14736
imp 14735 14737
imp 14720 14738
imp 14716 14739
= 3679 3859
imp 14741 89
all 14742
imp 14743 89
* 3533 3889
s 14745
= 7 14746
imp 14747 89
all 14748
imp 14749 89
* 1 14746
+ 14751 5
= 14218 14752
imp 14753 89
all 14754
imp 14755 89
imp 14756 89
imp 14750 14757
imp 14758 89
* 183 3889
s 14760
= 7 14761
imp 14762 89
all 14763
imp 14764 89
* 1 14761
+ 14766 5
= 14218 14767
imp 14768 89
all 14769
imp 14770 89
imp 14771 89
imp 14765 14772
imp 14773 89
= 758 5
imp 14774 14775
imp 14759 14776
imp 3863 14777
imp 14744 14778
all 14779
* 258 14218
s 14781
= 7 14782
imp 14783 89
all 14784
imp 14785 89
v n15
* 1 14782
+ 14788 5
= 14787 14789
imp 14790 89
all 14791
imp 14792 89
imp 14793 89
imp 14786 14794
imp 14795 89
* 183 14218
s 14797
= 7 14798
imp 14799 89
all 14800
imp 14801 89
* 1 14798
+ 14803 5
= 14787 14804
imp 14805 89
all 14806
imp 14807 89
imp 14808 89
imp 14802 14809
imp 14810 89
imp 14811 37
imp 14796 14812
imp 13974 14813
imp 13970 14814
all 14815
all 14816
spec 14817 142 2508
spec 14780 127 14818
spec 14740 1 14819
= 4307 3574
imp 14821 89
all 14822
imp 14823 89
= 2755 1512
imp 14825 89
all 14826
imp 14827 89
= 1647 1545
imp 14829 89
all 14830
imp 14831 89
= 4381 5
imp 14833 89
all 14834
imp 14835 89
imp 14836 3242
imp 14832 14837
= 3679 5
imp 14839 89
all 14840
imp 14841 89
imp 123 14842
imp 3683 14843
all 14844
spec 140 499 2508
spec 14845 1367 14846
spec 14838 3533 14847
mp 14828 14848 2508
spec 117 1367 2508
mp 14824 14849 14850
mp 6090 14820 14851
= 2755 1545
imp 14853 89
all 14854
imp 14855 89
imp 14836 3028
imp 14856 14857
spec 3245 1367 3246
spec 14858 3533 14859
mp 14641 14860 2508
mp 14824 14861 14850
mp 5328 14852 14862
imp 1794 14475
imp 14369 37
imp 14865 89
imp 14864 14866
imp 14867 89
= 17 758
imp 14869 89
= 17 1367
imp 14871 10375
imp 14871 89
imp 14873 358
imp 14874 89
imp 14872 14875
imp 14876 89
imp 14379 10375
imp 14878 14383
imp 14879 89
imp 14880 37
imp 14877 14881
imp 14369 14882
imp 14870 14883
= 127 1367
imp 14885 89
= 127 1512
imp 14887 1793
imp 14887 89
imp 14889 338
imp 14890 89
imp 14888 14891
imp 14892 89
= 5 1512
imp 14894 1793
imp 14894 89
imp 14896 386
imp 14897 89
imp 14895 14898
imp 14899 89
imp 14900 542
imp 14893 14901
imp 14381 14902
imp 14886 14903
all 14904
= 17 1512
imp 14906 89
= 17 1545
imp 14908 6191
imp 14908 89
imp 14910 358
imp 14911 89
imp 14909 14912
imp 14913 89
= 5 1545
imp 14915 6191
imp 14915 89
imp 14917 386
imp 14918 89
imp 14916 14919
imp 14920 89
imp 14921 37
imp 14914 14922
imp 14896 14923
imp 14907 14924
all 14925
all 14926
= 17 1783
imp 14928 338
imp 14928 89
imp 14930 358
imp 14931 89
imp 14929 14932
imp 14933 89
= 5 1783
imp 14935 338
imp 14935 89
imp 14937 386
imp 14938 89
imp 14936 14939
imp 14940 89
imp 14941 37
imp 14934 14942
imp 1853 14943
imp 1867 14944
all 14945
all 14946
all 14947
spec 1888 758 2508
spec 14948 501 14949
spec 14927 5 14950
spec 14905 1 14951
spec 14884 17 14952
= 142 1367
imp 3749 89
imp 3242 14955
spec 204 142 2508
spec 14956 1367 14957
mp 14828 14958 2508
* 3574 3800
s 14960
= 1647 14961
imp 14962 89
all 14963
imp 14964 89
* 1 14961
+ 14966 758
= 3844 14967
imp 14968 89
all 14969
imp 14970 89
imp 14971 89
imp 14965 14972
imp 14973 89
= 1647 14499
imp 14975 89
all 14976
imp 14977 89
+ 14504 758
= 3844 14979
imp 14980 89
all 14981
imp 14982 89
imp 14983 89
imp 14978 14984
imp 14985 89
= 3753 3574
imp 14987 89
all 14988
imp 14989 89
+ 3815 1
= 14991 3815
imp 14992 89
all 14993
imp 14994 89
* 3815 3844
s 14996
= 7 14997
imp 14998 89
all 14999
imp 15000 89
* 1 14997
+ 15002 5
= 3889 15003
imp 15004 89
all 15005
imp 15006 89
imp 15007 89
imp 15001 15008
imp 15009 89
= 501 1512
imp 15010 15011
imp 14735 15012
imp 14995 15013
imp 14716 15014
spec 14780 1367 14818
spec 15015 501 15016
mp 6090 15017 14851
spec 107 3533 2508
mp 14990 15018 15019
subst 14735 5 501 2508 2508
mp 14986 15020 15021
mp 14974 15022 2508
mp 14954 14959 15023
intro 15024
mp 14355 14953 15025
imp 4291 89
imp 3028 15027
spec 204 127 2508
spec 15028 1367 15029
mp 14641 15030 2508
= 1647 14598
imp 15032 89
all 15033
imp 15034 89
+ 14603 758
= 3844 15036
imp 15037 89
all 15038
imp 15039 89
imp 15040 89
imp 15035 15041
imp 15042 89
= 142 1512
imp 15010 15044
imp 14671 15045
imp 14995 15046
imp 14720 15047
= 1647 3859
imp 15049 89
all 15050
imp 15051 89
* 1630 3889
s 15053
= 7 15054
imp 15055 89
all 15056
imp 15057 89
* 1 15054
+ 15059 5
= 14218 15060
imp 15061 89
all 15062
imp 15063 89
imp 15064 89
imp 15058 15065
imp 15066 89
= 501 5
imp 14774 15068
imp 15067 15069
imp 3863 15070
imp 15052 15071
all 15072
spec 14817 127 2508
spec 15073 1367 15074
spec 15048 501 15075
mp 5328 15076 14862
mp 14990 15077 15019
subst 14671 1 501 2508 2508
mp 15043 15078 15079
mp 14974 15080 2508
mp 14885 15031 15081
intro 15082
mp 1761 15026 15083
mp 14868 15084 2508
mp 14616 15085 2508
subst 14735 5 1 15086 2508
mp 14512 14863 15087
mp 14611 15088 2508
intro 15089
mp 14616 2508 2508
intro 15091
intro 15092
mp 14618 2508 15093
intro 15094
dne 15095
mp 14616 15090 15096
intro 15097
mp 14611 2508 2508
intro 15099
intro 15100
mp 14618 2508 15101
intro 15102
dne 15103
mp 14611 15098 15104
intro 15105
mp 14619 15106 2508
mp 1823 2508 15107
intro 15108
gen 15109
mp 14621 14712 15110
intro 15111
dne 15112
intro 15113
mp 1765 2508 2508
intro 15115
intro 15116
mp 14319 2508 15117
intro 15118
dne 15119
mp 1765 15114 15120
intro 15121
mp 14318 2508 2508
intro 15123
intro 15124
mp 14319 2508 15125
intro 15126
dne 15127
mp 14318 15122 15128
intro 15129
mp 14320 15130 2508
mp 3714 2508 15131
intro 15132
gen 15133
mp 14322 14596 15134
intro 15135
dne 15136
intro 15137
intro 15138
intro 15139
intro 15140
gen 15141
gen 15142
gen 15143
mp 1974 14562 15144
intro 15145
intro 15146
intro 15147
intro 15148
intro 15149
gen 15150
gen 15151
gen 15152
gen 15153
gen 15154
gen 15155
gen 15156
mp 1988 14303 15157
intro 15158
mp 1877 2508 2508
intro 15160
intro 15161
mp 1879 2508 15162
intro 15163
dne 15164
mp 1876 15165 2508
mp 1871 2508 2508
intro 15167
intro 15168
mp 1873 2508 15169
intro 15170
dne 15171
mp 1870 15172 2508
subst 386 1 17 15173 2627
subst 6129 1 5 15166 15174
mp 37 2508 15175
intro 15176
mp 1875 2508 2508
intro 15178
intro 15179
mp 1879 2508 15180
intro 15181
dne 15182
mp 1759 15183 2508
subst 6129 1 127 15184 15174
mp 1866 2508 15185
intro 15186
dne 15187
mp 37 2508 15188
intro 15189
mp 1876 15177 15190
intro 15191
dne 15192
mp 37 2508 15193
intro 15194
mp 1869 2508 2508
intro 15196
intro 15197
mp 1873 2508 15198
intro 15199
dne 15200
mp 1868 15201 2508
subst 386 1 5 15166 2627
subst 543 1 127 15202 15203
mp 723 2508 15204
intro 15205
dne 15206
mp 37 2508 15207
intro 15208
subst 358 5 142 2508 3757
subst 6129 142 5 15210 2508
mp 37 2508 15211
intro 15212
mp 1876 15209 15213
intro 15214
dne 15215
mp 37 2508 15216
intro 15217
mp 1870 15195 15218
intro 15219
dne 15220
intro 15221
intro 15222
intro 15223
intro 15224
gen 15225
gen 15226
gen 15227
gen 15228
gen 15229
mp 1889 15159 15230
intro 15231
mp 1854 2508 2508
intro 15233
intro 15234
mp 1856 2508 15235
intro 15236
dne 15237
mp 1853 15238 2508
subst 386 1 5 15239 2627
imp 544 5656
imp 136 15241
spec 225 5 2508
spec 15242 127 15243
mp 1849 15244 2508
mp 1853 15245 2508
subst 536 5 1 15240 15246
mp 305 2508 15247
intro 15248
mp 1852 2508 2508
intro 15250
intro 15251
mp 1856 2508 15252
intro 15253
dne 15254
mp 723 15255 2508
subst 386 1 17 15256 2627
imp 14476 3032
imp 1458 15258
spec 225 17 2508
spec 15259 127 15260
mp 1845 15261 2508
subst 338 17 127 2508 13401
subst 543 127 17 15263 2508
mp 1850 2508 15264
intro 15265
mp 1867 15262 15266
subst 536 17 1 15257 15267
mp 305 2508 15268
intro 15269
mp 1853 15249 15270
intro 15271
dne 15272
intro 15273
intro 15274
intro 15275
intro 15276
gen 15277
gen 15278
gen 15279
gen 15280
mp 1865 15232 15281
intro 15282
imp 13665 14332
imp 15284 89
imp 15285 89
all 15286
imp 15287 89
imp 15288 89
all 15289
imp 15290 89
imp 363 15291
all 15292
imp 13725 14700
imp 15294 89
imp 15295 89
all 15296
imp 15297 89
imp 1199 15298
imp 732 15299
all 15300
all 15301
imp 15302 89
all 15303
imp 15304 89
imp 15305 89
all 15306
imp 15307 89
imp 15293 15308
imp 1793 1759
imp 15310 1798
imp 15311 89
imp 15312 89
imp 1792 15313
imp 15314 89
imp 15315 89
all 15316
imp 15317 89
imp 15318 89
all 15319
imp 15320 89
imp 363 15321
all 15322
imp 3789 1794
imp 15324 13633
imp 15325 89
imp 15326 89
imp 14075 15327
imp 15328 89
imp 15329 89
all 15330
imp 15331 89
imp 1199 15332
imp 732 15333
all 15334
all 15335
imp 15336 89
all 15337
imp 15338 89
imp 15339 89
all 15340
imp 15341 89
imp 15323 15342
all 15343
imp 13725 1766
imp 15345 89
imp 15346 89
all 15347
imp 15348 89
imp 15349 89
all 15350
imp 15351 89
imp 363 15352
all 15353
imp 1199 14589
imp 732 15355
all 15356
all 15357
imp 15358 89
all 15359
imp 15360 89
imp 15361 89
all 15362
imp 15363 89
imp 15354 15364
all 15365
all 15366
= 3844 1750
imp 15368 89
all 15369
imp 15370 89
imp 15371 89
imp 1748 15372
imp 15373 89
imp 15374 1766
imp 15375 89
imp 15376 89
all 15377
imp 15378 89
imp 15379 89
all 15380
imp 15381 89
imp 363 15382
all 15383
imp 14225 1801
imp 15385 89
imp 15386 89
all 15387
imp 15388 89
imp 1199 15389
imp 732 15390
all 15391
all 15392
imp 15393 89
all 15394
imp 15395 89
imp 15396 89
all 15397
imp 15398 89
imp 15384 15399
all 15400
all 15401
all 15402
spec 1821 142 2508
spec 15403 127 15404
spec 15367 17 15405
spec 15344 5 15406
spec 15309 1 15407
imp 1376 89
all 15409
imp 1521 89
all 15411
imp 15412 89
= 1545 1192
imp 15414 89
all 15415
imp 15416 89
imp 15417 89
imp 1181 15418
imp 15419 89
imp 15420 89
all 15421
imp 15422 89
all 15423
spec 1209 501 2508
spec 15424 142 15425
spec 15413 1 15426
imp 14577 14332
imp 15428 89
imp 15429 89
all 15430
imp 15431 89
imp 15432 89
all 15433
imp 15434 89
imp 14359 89
all 15436
imp 14869 1758
imp 14870 386
imp 15439 89
imp 15438 15440
imp 15441 89
imp 15442 89
all 15443
imp 15444 89
imp 14885 358
imp 14886 386
imp 15447 89
imp 15446 15448
imp 15449 89
imp 15450 89
all 15451
imp 15452 89
all 15453
spec 1835 1 2508
spec 1834 142 15455
spec 15454 127 15456
spec 15445 1 15457
* 502 1545
s 15459
= 7 15460
imp 15461 89
all 15462
imp 15463 89
* 1 15460
+ 15465 5
= 1783 15466
imp 15467 89
all 15468
imp 15469 89
imp 15470 89
imp 15464 15471
imp 15472 89
imp 15473 1801
imp 15474 89
imp 15475 89
all 15476
imp 15477 89
imp 15478 89
all 15479
imp 15480 89
spec 15479 1 2508
= 184 1744
imp 15483 89
all 15484
imp 15485 89
+ 1749 17
= 1512 15487
imp 15488 89
all 15489
imp 15490 89
imp 15491 89
imp 15486 15492
imp 15493 89
imp 15494 15436
imp 15495 89
spec 15430 5 2508
mp 15494 2508 2508
mp 14359 15498 2508
intro 15499
mp 15496 15497 15500
intro 15501
mp 15432 15482 15502
intro 15503
mp 15481 2508 15504
intro 15505
gen 15506
mp 15437 15458 15507
intro 15508
dne 15509
mp 15435 2508 15510
intro 15511
gen 15512
mp 15410 15427 15513
intro 15514
dne 15515
intro 15516
gen 15517
mp 1776 15408 15518
gen 15519
gen 15520
gen 15521
gen 15522
gen 15523
mp 1841 15283 15524
intro 15525
imp 3714 89
imp 3714 386
= 1 1
imp 15527 15529
imp 15530 89
imp 15528 15531
imp 15532 89
spec 1830 1 2508
mp 3714 2508 2508
intro 15535
dne 15536
intro 15537
mp 15528 2508 15538
intro 2627
mp 15530 15539 15540
intro 15541
mp 15533 15534 15542
intro 15543
mp 1832 2508 15544
intro 15545
= 5 5
imp 3714 15547
imp 15527 119
imp 15549 89
imp 15548 15550
imp 15551 89
spec 1830 5 2508
intro 3757
mp 15548 2508 15554
mp 15549 15555 15538
intro 15556
mp 15552 15553 15557
intro 15558
mp 1832 2508 15559
intro 15560
mp 15527 15546 15561
intro 15562
dne 15563
gen 15564
gen 15565
gen 15566
gen 15567
mp 1836 15526 15568
intro 15569
imp 2906 1774
all 15571
imp 1893 1807
all 15573
all 15574
imp 15575 89
all 15576
imp 15577 89
imp 15578 89
all 15579
imp 15580 89
imp 15572 15581
imp 1817 15582
all 15583
imp 1942 1950
imp 15585 89
imp 15586 89
all 15587
imp 15588 89
imp 15589 89
all 15590
imp 15591 89
imp 13301 15592
all 15593
imp 1199 15288
imp 13346 15595
all 15596
all 15597
imp 15598 89
all 15599
imp 15600 89
imp 15601 89
all 15602
imp 15603 89
imp 15594 15604
ind 1817
= 0 1192
imp 15607 89
all 15608
imp 15609 89
imp 15610 89
imp 1181 15611
imp 15612 89
imp 15613 1771
imp 13346 15614
all 15615
all 15616
imp 15617 89
all 15618
imp 15619 89
spec 15602 0 2508
* 183 0
s 15622
= 7 15623
imp 15624 89
all 15625
imp 15626 89
* 1 15623
+ 15628 5
= 0 15629
imp 15630 89
all 15631
imp 15632 89
imp 15633 89
imp 15627 15634
imp 15635 89
imp 15636 15589
imp 13346 15637
all 15638
all 15639
spec 15618 0 2508
= 184 17
imp 15642 89
all 15643
imp 15644 89
spec 196 5 2508
= 2 17
imp 15647 89
all 15648
imp 15649 89
= 522 0
imp 15651 89
all 15652
imp 15653 89
imp 112 5656
imp 15654 15655
imp 123 3032
imp 1594 15657
all 15658
spec 140 6 2508
spec 15659 0 15660
spec 15656 5 15661
mp 13346 15662 2508
spec 112 5 2508
mp 15650 15663 15664
mp 15645 15646 15665
intro 15666
dne 15667
intro 15668
intro 15669
gen 15670
gen 15671
mp 15640 15641 15672
intro 15673
mp 15620 15621 15674
intro 15675
intro 15676
mp 15605 15606 15677
imp 262 15291
spec 15679 1 2508
= 25 183
imp 15681 89
all 15682
imp 15683 89
imp 136 201
imp 666 15685
spec 10634 5 10635
spec 15686 6 15687
mp 363 15688 2508
spec 117 5 2508
mp 15684 15689 15690
mp 2906 15680 15691
intro 15692
gen 15693
mp 1776 2508 15694
imp 1634 15299
all 15696
all 15697
imp 15698 89
all 15699
imp 15700 89
imp 15701 89
all 15702
imp 15703 89
imp 3789 14894
imp 15705 13633
imp 15706 89
imp 15707 89
imp 14075 15708
imp 15709 89
imp 15710 89
all 15711
imp 15712 89
imp 1199 15713
imp 3677 15714
all 15715
all 15716
imp 15717 89
all 15718
imp 15719 89
imp 15720 89
all 15721
imp 15722 89
* 502 1512
s 15724
= 7 15725
imp 15726 89
all 15727
imp 15728 89
* 1 15725
+ 15730 5
= 1545 15731
imp 15732 89
all 15733
imp 15734 89
imp 15735 89
imp 15729 15736
imp 15737 89
imp 15738 14332
imp 15739 89
imp 15740 89
all 15741
imp 15742 89
imp 15743 89
all 15744
= 522 258
imp 15746 89
all 15747
imp 15748 89
imp 1806 89
all 15750
imp 15751 89
imp 1897 15752
spec 15753 17 2508
spec 107 183 2508
mp 15749 15754 15755
imp 3805 14915
imp 15757 13669
imp 15758 89
imp 15759 89
imp 14167 15760
imp 15761 89
imp 15762 89
all 15763
imp 15764 89
imp 1199 15765
imp 3744 15766
all 15767
all 15768
imp 15769 89
all 15770
imp 15771 89
imp 15772 89
all 15773
imp 15774 89
* 1630 5
s 15776
= 522 15777
imp 15778 89
all 15779
imp 15780 89
* 1 15777
+ 15782 127
= 17 15783
imp 15784 89
all 15785
imp 15786 89
imp 15787 89
imp 15781 15788
imp 15789 89
imp 1376 1199
imp 13628 15791
all 15792
all 15793
imp 15794 89
imp 15790 15795
imp 15796 89
imp 15797 89
all 15798
imp 15799 89
imp 15800 89
all 15801
* 3533 5
s 15803
= 522 15804
imp 15805 89
all 15806
imp 15807 89
* 1 15804
+ 15809 127
= 17 15810
imp 15811 89
all 15812
imp 15813 89
imp 15814 89
imp 15808 15815
imp 15816 89
imp 13787 1522
all 15818
all 15819
imp 15820 89
imp 15817 15821
imp 15822 89
imp 15823 89
all 15824
imp 15825 89
imp 15826 89
all 15827
imp 15828 89
imp 1554 1199
imp 1505 15830
all 15831
all 15832
imp 15833 89
imp 1501 15834
imp 15835 89
imp 15836 89
all 15837
imp 15838 89
imp 15839 89
all 15840
imp 15841 89
all 15842
= 1783 1514
imp 15844 89
all 15845
imp 15846 89
imp 15847 89
imp 1511 15848
imp 15849 89
imp 15850 1199
imp 1505 15851
all 15852
all 15853
imp 15854 89
imp 1501 15855
imp 15856 89
imp 15857 89
all 15858
imp 15859 89
imp 15860 89
all 15861
imp 15862 89
all 15863
all 15864
spec 1537 17 2508
spec 15865 5 15866
spec 15843 127 15867
spec 15829 1 15868
imp 3849 14935
imp 15870 13691
imp 15871 89
imp 15872 89
imp 14693 15873
imp 15874 89
imp 15875 89
all 15876
imp 15877 89
imp 1199 15878
imp 4280 15879
all 15880
all 15881
imp 15882 89
all 15883
imp 15884 89
imp 15885 89
all 15886
imp 15887 89
= 5 3800
imp 3894 15889
imp 3894 89
imp 15891 119
imp 15892 89
imp 15890 15893
imp 15894 89
imp 15895 89
imp 14796 15896
imp 15897 89
imp 15898 89
all 15899
imp 15900 89
imp 1199 15901
imp 3863 15902
all 15903
all 15904
imp 15905 89
all 15906
imp 15907 89
imp 15908 89
all 15909
imp 15910 89
imp 3528 15878
imp 4280 15912
all 15913
all 15914
imp 15915 89
all 15916
imp 15917 89
spec 15909 5 2508
spec 15916 1 2508
* 499 3889
s 15921
= 7 15922
imp 15923 89
all 15924
imp 15925 89
* 1 15922
+ 15927 5
= 14218 15928
imp 15929 89
all 15930
imp 15931 89
imp 15932 89
imp 15926 15933
imp 15934 89
imp 15935 15873
imp 15936 89
imp 15937 89
all 15938
imp 15939 89
imp 1757 15940
imp 13783 15941
imp 1554 15901
imp 13822 15943
all 15944
spec 15945 5 2508
spec 15942 1 15946
mp 13628 15947 2508
imp 1554 3673
imp 13822 15949
all 15950
all 15951
imp 1920 1376
imp 13844 15953
all 15954
all 15955
imp 1447 1757
imp 13783 15957
imp 15956 15958
= 184 3844
imp 15960 89
all 15961
imp 15962 89
imp 14034 1521
imp 15963 15964
all 15965
all 15966
imp 3673 1554
imp 13822 15968
imp 15967 15969
all 15970
imp 14090 1554
imp 732 15972
all 15973
all 15974
imp 1376 1920
imp 666 15976
imp 15975 15977
all 15978
all 15979
= 1783 1369
imp 15981 89
all 15982
imp 15983 89
imp 15984 89
imp 1366 15985
imp 15986 89
imp 14182 15987
imp 732 15988
all 15989
all 15990
= 1512 1466
imp 15992 89
all 15993
imp 15994 89
imp 15995 89
imp 1464 15996
imp 15997 89
imp 15998 14034
imp 666 15999
imp 15991 16000
all 16001
all 16002
all 16003
imp 14774 1376
imp 732 16005
all 16006
all 16007
imp 1565 14090
imp 666 16009
imp 16008 16010
all 16011
all 16012
all 16013
all 16014
= 14787 1547
imp 16016 89
all 16017
imp 16018 89
imp 16019 89
imp 1544 16020
imp 16021 89
imp 16022 1376
imp 732 16023
all 16024
all 16025
= 3889 1369
imp 16027 89
all 16028
imp 16029 89
imp 16030 89
imp 1366 16031
imp 16032 89
imp 1565 16033
imp 666 16034
imp 16026 16035
all 16036
all 16037
all 16038
all 16039
all 16040
spec 1574 758 2508
spec 16041 501 16042
spec 16015 127 16043
spec 16004 17 16044
spec 15980 1367 16045
spec 15971 5 16046
spec 15959 1 16047
mp 15952 16048 2508
mp 13628 16049 2508
mp 1199 16050 2508
mp 1376 15948 16051
intro 16052
spec 15242 1367 15243
mp 5383 16054 5400
mp 14381 16055 2508
mp 13628 16053 16056
mp 15765 2508 16057
intro 16058
imp 3849 14928
imp 13689 543
imp 16061 89
imp 16060 16062
imp 16063 89
imp 16064 89
imp 14774 16065
imp 16066 89
imp 16067 89
all 16068
imp 16069 89
subst 358 5 1367 2508 3757
* 3859 3889
s 16072
= 7 16073
imp 16074 89
all 16075
imp 16076 89
* 1 16073
+ 16078 5
= 14218 16079
imp 16080 89
all 16081
imp 16082 89
imp 16083 89
imp 16077 16084
imp 16085 89
imp 16086 15873
imp 16087 89
imp 16088 89
all 16089
imp 16090 89
* 3574 127
s 16092
= 7 16093
imp 16094 89
all 16095
imp 16096 89
* 1 16093
+ 16098 5
= 142 16099
imp 16100 89
all 16101
imp 16102 89
imp 16103 89
imp 16097 16104
imp 16105 89
= 2755 16093
imp 16107 89
all 16108
imp 16109 89
+ 16098 501
= 142 16111
imp 16112 89
all 16113
imp 16114 89
imp 16115 89
imp 16110 16116
imp 16117 89
* 3815 142
s 16119
= 1647 16120
imp 16121 89
all 16122
imp 16123 89
* 1 16120
+ 16125 758
= 501 16126
imp 16127 89
all 16128
imp 16129 89
imp 16130 89
imp 16124 16131
imp 16132 89
= 7 16120
imp 16134 89
all 16135
imp 16136 89
+ 16125 5
= 501 16138
imp 16139 89
all 16140
imp 16141 89
imp 16142 89
imp 16137 16143
imp 16144 89
imp 16145 3749
imp 16133 16146
* 3859 501
s 16148
= 184 16149
imp 16150 89
all 16151
imp 16152 89
* 1 16149
+ 16154 17
= 758 16155
imp 16156 89
all 16157
imp 16158 89
imp 16159 89
imp 16153 16160
imp 16161 89
= 7 16149
imp 16163 89
all 16164
imp 16165 89
+ 16154 5
= 758 16167
imp 16168 89
all 16169
imp 16170 89
imp 16171 89
imp 16166 16172
imp 16173 89
imp 16174 119
imp 16162 16175
all 16176
= 184 1929
imp 16178 89
all 16179
imp 16180 89
+ 1934 17
= 1367 16182
imp 16183 89
all 16184
imp 16185 89
imp 16186 89
imp 16181 16187
imp 16188 89
imp 1942 119
imp 16189 16190
all 16191
all 16192
= 1512 1319
imp 16194 89
all 16195
imp 16196 89
imp 16197 89
imp 1317 16198
imp 16199 89
= 1512 1440
imp 16201 89
all 16202
imp 16203 89
imp 16204 89
imp 1439 16205
imp 16206 89
imp 16207 119
imp 16200 16208
all 16209
all 16210
all 16211
spec 1453 127 2508
spec 16212 17 16213
spec 16193 1367 16214
spec 16177 142 16215
spec 16147 1 16216
mp 16118 16217 2508
= 184 1282
imp 16219 89
all 16220
imp 16221 89
* 1 1282
+ 16223 17
= 501 16224
imp 16225 89
all 16226
imp 16227 89
imp 16228 89
imp 16222 16229
imp 16230 89
subst 16231 5 1367 2508 2508
mp 16106 16218 16232
subst 16091 142 1 16233 2508
subst 16070 1367 5 16071 16234
mp 15765 2508 16235
intro 16236
mp 14381 16059 16237
intro 16238
dne 16239
intro 16240
intro 16241
gen 16242
gen 16243
mp 15769 15920 16244
intro 16245
mp 15918 15919 16246
intro 16247
intro 16248
mp 15794 2508 2508
intro 16250
intro 16251
mp 15796 2508 16252
intro 16253
dne 16254
mp 15794 16249 16255
intro 16256
mp 15790 2508 2508
intro 16258
intro 16259
mp 15796 2508 16260
intro 16261
dne 16262
mp 15790 16257 16263
intro 16264
mp 15797 16265 2508
mp 15911 2508 16266
intro 16267
gen 16268
mp 15799 2508 16269
intro 16270
dne 16271
mp 15888 2508 16272
intro 16273
gen 16274
mp 15802 15869 16275
intro 16276
dne 16277
mp 15775 2508 16278
intro 16279
gen 16280
mp 15745 15756 16281
intro 16282
dne 16283
mp 15723 2508 16284
intro 16285
gen 16286
mp 1812 2508 16287
intro 16288
dne 16289
mp 15704 2508 16290
intro 16291
gen 16292
mp 1815 15695 16293
intro 16294
dne 16295
intro 16296
intro 16297
gen 16298
mp 15584 15678 16299
gen 16300
gen 16301
gen 16302
gen 16303
mp 1822 15570 16304
intro 16305
+ 163 1
= 16307 1595
imp 16308 89
imp 305 16309
imp 16310 89
imp 16311 89
all 16312
imp 16313 89
imp 16314 89
all 16315
= 281 1723
imp 16317 89
imp 280 16318
imp 16319 89
imp 16320 89
all 16321
imp 16322 89
imp 16323 89
all 16324
imp 16325 89
imp 250 16326
spec 293 4017 2508
spec 16327 5 16328
mp 328 16329 2508
+ 17 4150
+ 16331 592
+ 0 595
= 16332 16333
imp 16334 89
all 16335
imp 16336 89
imp 16337 89
all 16338
imp 16339 89
imp 16340 89
imp 305 16341
imp 16342 89
imp 16343 89
all 16344
imp 16345 89
+ 17 4178
+ 16347 759
= 16348 2805
imp 16349 89
all 16350
imp 16351 89
imp 16352 89
all 16353
imp 16354 89
imp 16355 89
imp 536 16356
imp 16357 89
imp 16358 89
all 16359
imp 16360 89
imp 201 123
imp 15684 16362
spec 139 208 10686
spec 16363 127 16364
spec 117 1 2508
mp 117 16365 16366
mp 305 16367 2508
+ 4660 51
+ 17 16369
+ 16370 1597
= 16371 1600
imp 16372 89
all 16373
imp 16374 89
imp 16375 89
all 16376
imp 16377 89
imp 16378 89
imp 2040 16379
imp 16380 89
imp 16381 89
all 16382
imp 16383 89
spec 16382 1 2508
= 7 626
imp 16386 89
all 16387
imp 16388 89
spec 3 1 2508
+ 0 17
s 16391
+ 16392 1
= 16393 150
imp 16394 89
all 16395
imp 16396 89
imp 123 16397
imp 301 16398
= 16393 3423
imp 16400 89
all 16401
imp 16402 89
imp 123 16403
imp 1229 16404
all 16405
all 16399
all 16407
spec 1700 0 2508
spec 16408 5 16409
spec 16406 1 16410
spec 16399 1 16411
= 0 5
imp 16413 89
spec 4932 5 4933
mp 15650 16415 15664
subst 206 0 5 2508 5009
mp 296 2508 16417
intro 16418
mp 16414 16416 16419
mp 328 16412 16420
mp 107 16421 10026
subst 16389 2 1 16390 16422
subst 201 8 142 2508 16423
mp 536 2508 16424
+ 758 759
= 16426 2805
imp 16427 89
all 16428
imp 16429 89
imp 16430 89
all 16431
imp 16432 89
+ 758 761
= 16348 16434
imp 16435 89
all 16436
imp 16437 89
imp 16438 89
all 16439
imp 16440 89
+ 127 16369
+ 16442 1597
+ 1367 1599
= 16443 16444
imp 16445 89
all 16446
imp 16447 89
imp 16448 89
all 16449
imp 16450 89
+ 1367 1597
= 16452 2746
imp 16453 89
all 16454
imp 16455 89
imp 16456 89
all 16457
imp 16458 89
= 16443 2746
imp 16460 89
all 16461
imp 16462 89
imp 16463 89
all 16464
imp 16465 89
imp 16459 16466
imp 16451 16467
+ 5080 51
+ 142 16469
+ 16470 1635
= 16471 10483
imp 16472 89
all 16473
imp 16474 89
imp 16475 89
all 16476
imp 16477 89
= 16471 1638
imp 16479 89
all 16480
imp 16481 89
imp 16482 89
all 16483
imp 16484 89
imp 10482 16485
imp 16478 16486
all 16487
= 11024 2855
imp 16489 89
all 16490
imp 16491 89
imp 16492 89
all 16493
imp 16494 89
imp 6258 16495
imp 11031 16496
all 16497
all 16498
+ 1 1723
spec 693 142 2508
spec 16499 16500 16501
spec 16488 142 16502
spec 16468 0 16503
= 10704 1
= 1 18
= 25 42
spec 15 5 2508
spec 16507 1 16508
refl 8
law 16510
subst 16506 8 13 16509 16511
subst 16505 8 142 2508 16512
+ 10082 1599
= 3139 16514
imp 16515 89
all 16516
imp 16517 89
imp 16518 89
all 16519
imp 16520 89
refl 16500
law 16522
+ 4178 759
= 16524 12853
imp 16525 89
all 16526
imp 16527 89
imp 16528 89
all 16529
imp 16530 89
+ 16369 1597
= 16532 12861
imp 16533 89
all 16534
imp 16535 89
imp 16536 89
all 16537
imp 16538 89
+ 591 1599
= 16371 16540
imp 16541 89
all 16542
imp 16543 89
imp 16544 89
all 16545
imp 16546 89
imp 16539 16547
+ 16469 1635
= 16549 10483
imp 16550 89
all 16551
imp 16552 89
imp 16553 89
all 16554
imp 16555 89
+ 17 16469
+ 16557 1635
= 16558 10997
imp 16559 89
all 16560
imp 16561 89
imp 16562 89
all 16563
imp 16564 89
imp 16556 16565
all 16566
imp 11031 11023
all 16568
all 16569
spec 621 142 2508
spec 16570 1723 16571
spec 16567 5 16572
spec 16548 1 16573
= 3139 12861
imp 16575 89
all 16576
imp 16577 89
imp 16578 89
all 16579
imp 16580 89
+ 161 5
= 16582 1723
imp 16583 89
imp 732 16584
mp 16583 2508 2508
intro 16586
intro 16587
mp 16585 2508 16588
intro 16589
dne 16590
* 1367 501
+ 16592 17
+ 16593 1597
= 16594 2746
imp 16595 89
all 16596
imp 16597 89
imp 16598 89
all 16599
imp 16600 89
spec 3174 17 3175
spec 16601 5 16602
subst 16581 16582 1723 16591 16603
mp 16531 16574 16604
subst 16521 16500 16500 16523 16605
subst 16466 13 142 16513 16606
mp 16441 16504 16607
spec 1721 142 2508
mp 16433 16608 16609
mp 16355 16425 16610
intro 16611
mp 16358 16385 16612
intro 16613
mp 16384 2508 16614
intro 16615
gen 16616
mp 1232 16368 16617
intro 16618
dne 16619
mp 16361 2508 16620
intro 16621
+ 0 4150
+ 16623 592
= 16624 16333
imp 16625 89
all 16626
imp 16627 89
imp 16628 89
all 16629
imp 16630 89
imp 16631 89
imp 1229 16632
imp 16633 89
spec 16359 0 2508
mp 1229 2508 2508
+ 0 4178
+ 16637 759
= 16638 1582
imp 16639 89
all 16640
imp 16641 89
imp 16642 89
all 16643
imp 16644 89
= 12512 12853
imp 16646 89
all 16647
imp 16648 89
imp 16649 89
all 16650
imp 16651 89
+ 0 1595
= 1723 1
+ 0 1723
= 1 16655
= 16655 1
+ 0 4108
spec 3 4108 2508
= 16655 2
refl 16653
law 16661
subst 16660 1595 4108 4742 16662
subst 16657 16658 4108 16659 16663
subst 16656 16653 4108 16664 16662
subst 16654 4108 16653 16665 4742
mp 16308 2508 2508
intro 16667
intro 16668
mp 16310 2508 16669
intro 16670
dne 16671
* 758 142
+ 16673 17
+ 16674 759
= 16675 1582
imp 16676 89
all 16677
imp 16678 89
imp 16679 89
all 16680
imp 16681 89
+ 10299 17
+ 16683 1597
= 16684 2746
imp 16685 89
all 16686
imp 16687 89
imp 16688 89
all 16689
imp 16690 89
all 16691
spec 1711 127 2508
spec 16692 5 16693
spec 16682 1 16694
subst 16652 16307 1595 16672 16695
subst 16652 1595 16653 16666 16696
subst 16645 1 0 2508 16697
mp 16631 16636 16698
intro 16699
mp 16634 16635 16700
intro 16701
mp 16361 2508 16702
intro 16703
mp 207 16622 16704
intro 16705
dne 16706
intro 16707
mp 16308 16708 16672
intro 16709
mp 305 2508 2508
intro 16711
intro 16712
mp 16310 2508 16713
intro 16714
dne 16715
mp 305 16710 16716
intro 16717
mp 16311 16718 2508
mp 16361 2508 16719
intro 16720
gen 16721
mp 16313 2508 16722
intro 16723
dne 16724
mp 16346 2508 16725
intro 16726
gen 16727
mp 16316 16330 16728
intro 16729
dne 16730
intro 16731
gen 16732
gen 16733
mp 1742 16306 16734
intro 16735
* 5 0
+ 5 16737
+ 0 59
= 16738 16739
imp 16740 89
all 16741
imp 16742 89
spec 1719 0 2508
+ 1 5427
+ 0 52
= 16745 16746
spec 16741 51 2508
= 16738 1
* 5 51
+ 0 16750
= 1 16751
= 16751 1
= 16751 2
spec 53 1 2508
refl 16746
law 16756
subst 16754 52 1 16755 16757
subst 16753 2 1 16390 16758
subst 16752 16746 1 16759 16757
add0 1
law 16761
= 16738 8
mul0 1
law 16764
refl 16745
law 16766
subst 16763 5427 0 16765 16767
subst 16749 2651 1 16762 16768
subst 16749 1 16746 16760 16769
mp 16747 16748 16770
intro 16771
mp 16743 16744 16772
intro 16773
gen 16774
mp 1722 16736 16775
intro 16776
* 127 0
+ 1302 16778
+ 5 340
= 16779 16780
imp 16781 89
all 16782
imp 16783 89
spec 1707 0 2508
* 17 0
+ 281 16786
= 16787 6881
spec 16782 5 2508
= 16779 1
+ 1 6855
+ 5 306
= 1 16792
= 16792 8
refl 6881
law 16795
subst 16794 69 6855 11352 16796
subst 16793 6881 16791 16797 16796
+ 16791 0
add0 16791
law 16800
+ 16791 16786
+ 5 2222
+ 16803 16778
+ 16803 1
= 16804 16805
mul0 17
law 16807
refl 16802
law 16809
subst 16806 16786 0 16808 16810
+ 1 16778
= 16779 16812
= 1302 1
+ 2222 1
+ 1 2222
= 16815 16816
spec 15 6855 2508
spec 16817 1 16818
= 1302 13
refl 281
law 16821
subst 16820 69 6855 11352 16822
subst 16814 6857 16791 16819 16823
refl 16787
law 16825
subst 16813 281 16791 16824 16826
subst 16790 16802 16799 16811 16827
subst 16790 16799 16791 16801 16828
subst 16790 16791 6881 16798 16829
mp 16788 16789 16830
intro 16831
mp 16784 16785 16832
intro 16833
gen 16834
gen 16835
gen 16836
mp 1712 16777 16837
intro 16838
= 13237 150
imp 16840 89
all 16841
imp 16842 89
= 1691 13236
imp 16844 89
all 16845
imp 16846 89
s 10038
+ 16848 1
= 16849 13252
imp 16850 89
all 16851
imp 16852 89
= 16849 5
imp 16854 89
all 16855
imp 16856 89
imp 13261 16857
imp 16853 16858
s 10049
+ 16860 1
= 16861 17
imp 16862 89
all 16863
imp 16864 89
= 16861 5
imp 16866 89
all 16867
imp 16868 89
imp 123 16869
imp 16865 16870
all 16871
spec 140 2051 2508
spec 16872 3054 16873
spec 16859 25 16874
= 2051 3054
= 1690 1
imp 16877 16857
spec 125 2051 2508
spec 16878 3054 16879
= 1 13236
s 143
= 500 16882
spec 11 127 2508
spec 16883 5 16884
refl 3054
law 16886
subst 16881 3054 2051 16885 16887
mp 16876 16880 16888
mp 16847 16875 16889
= 13253 3423
imp 16891 89
all 16892
imp 16893 89
imp 136 16894
imp 3002 16895
= 1647 501
imp 16897 89
all 16898
imp 16899 89
+ 1630 17
+ 16901 1
= 16902 1332
imp 16903 89
all 16904
imp 16905 89
imp 123 16906
imp 16900 16907
all 16908
+ 3533 17
+ 16910 1
= 16911 150
imp 16912 89
all 16913
imp 16914 89
imp 123 16915
imp 3732 16916
all 16917
all 16918
spec 159 258 2508
spec 16919 17 16920
spec 16909 5 16921
spec 16896 1 16922
mp 1005 16923 2508
mp 123 16924 2508
mp 16843 16890 16925
intro 16926
intro 16927
gen 16928
gen 16929
gen 16930
gen 16931
mp 1701 16839 16932
intro 16933
imp 2906 1623
all 16935
imp 1893 1676
all 16937
all 16938
imp 16939 89
all 16940
imp 16941 89
imp 16942 89
all 16943
imp 16944 89
imp 16936 16945
imp 1686 16946
all 16947
imp 13301 2828
all 16949
imp 13346 2782
all 16951
all 16952
imp 16953 89
all 16954
imp 16955 89
imp 16956 89
all 16957
imp 16958 89
imp 16950 16959
ind 1686
imp 15613 1620
imp 13346 16962
all 16963
all 16964
imp 16965 89
all 16966
imp 16967 89
spec 16957 0 2508
imp 15636 2825
imp 13346 16970
all 16971
all 16972
spec 16966 0 2508
mp 16973 16974 15672
intro 16975
mp 16968 16969 16976
intro 16977
intro 16978
mp 16960 16961 16979
imp 2781 89
all 16981
imp 16982 89
imp 262 16983
spec 16984 1 2508
mp 2906 16985 15691
intro 16986
gen 16987
mp 1625 2508 16988
imp 1199 3695
imp 1634 16990
all 16991
all 16992
imp 16993 89
all 16994
imp 16995 89
imp 16996 89
all 16997
imp 16998 89
imp 1199 6455
imp 3677 17000
all 17001
all 17002
imp 17003 89
all 17004
imp 17005 89
imp 17006 89
all 17007
imp 17008 89
imp 1675 89
all 17010
imp 17011 89
imp 1897 17012
spec 17013 17 2508
mp 15749 17014 15755
= 6220 4009
imp 17016 89
all 17017
imp 17018 89
imp 17019 89
all 17020
imp 17021 89
imp 4280 17022
= 14991 17
imp 17024 89
all 17025
imp 17026 89
+ 1596 3868
+ 0 3870
= 17028 17029
imp 17030 89
all 17031
imp 17032 89
imp 17033 89
all 17034
imp 17035 89
imp 17036 89
imp 17024 17037
imp 17038 89
imp 17039 89
all 17040
imp 17041 89
imp 17027 17042
imp 17043 89
imp 17023 17044
imp 17045 89
imp 17046 89
imp 4907 17047
imp 17048 89
imp 1199 17049
imp 3744 17050
all 17051
all 17052
imp 17053 89
all 17054
imp 17055 89
imp 17056 89
all 17057
imp 17058 89
= 3869 4189
imp 17060 89
all 17061
imp 17062 89
imp 17063 89
all 17064
imp 17065 89
imp 3863 17066
+ 3859 1
= 17068 17
imp 17069 89
all 17070
imp 17071 89
+ 1596 3902
+ 0 3904
= 17073 17074
imp 17075 89
all 17076
imp 17077 89
imp 17078 89
all 17079
imp 17080 89
imp 17081 89
imp 17069 17082
imp 17083 89
imp 17084 89
all 17085
imp 17086 89
imp 17072 17087
imp 17088 89
imp 17067 17089
imp 17090 89
imp 17091 89
imp 4886 17092
imp 17093 89
imp 1199 17094
imp 4280 17095
all 17096
all 17097
imp 17098 89
all 17099
imp 17100 89
imp 17101 89
all 17102
imp 17103 89
= 3903 4208
imp 17105 89
all 17106
imp 17107 89
imp 17108 89
all 17109
imp 17110 89
imp 13974 17111
+ 13966 1
= 17113 17
imp 17114 89
all 17115
imp 17116 89
* 14218 5
+ 1596 17118
* 14218 1
+ 0 17120
= 17119 17121
imp 17122 89
all 17123
imp 17124 89
imp 17125 89
all 17126
imp 17127 89
imp 17128 89
imp 17114 17129
imp 17130 89
imp 17131 89
all 17132
imp 17133 89
imp 17117 17134
imp 17135 89
imp 17112 17136
imp 17137 89
imp 17138 89
imp 4865 17139
imp 17140 89
imp 1199 17141
imp 3863 17142
all 17143
all 17144
imp 17145 89
all 17146
imp 17147 89
imp 17148 89
all 17149
imp 17150 89
imp 3528 17094
imp 4280 17152
all 17153
all 17154
imp 17155 89
all 17156
imp 17157 89
spec 17149 5 2508
spec 17156 1 2508
+ 2321 3868
= 17161 4189
imp 17162 89
all 17163
imp 17164 89
imp 17165 89
all 17166
imp 17167 89
imp 13911 17168
= 17068 127
imp 17170 89
all 17171
imp 17172 89
imp 17170 17082
imp 17174 89
imp 17175 89
all 17176
imp 17177 89
imp 17173 17178
imp 17179 89
imp 17169 17180
imp 17181 89
imp 17182 89
imp 4886 17183
imp 17184 89
imp 1757 17185
imp 13783 17186
imp 1554 17141
imp 13822 17188
all 17189
spec 17190 5 2508
spec 17187 1 17191
mp 13628 17192 2508
mp 1376 17193 16051
intro 17194
mp 13628 17195 16056
mp 17049 2508 17196
intro 17197
+ 1068 3868
= 17199 3971
imp 17200 89
all 17201
imp 17202 89
imp 17203 89
all 17204
imp 17205 89
imp 3867 17206
= 17068 5
imp 17208 89
all 17209
imp 17210 89
+ 3716 3902
= 17212 17074
imp 17213 89
all 17214
imp 17215 89
imp 17216 89
all 17217
imp 17218 89
imp 17219 89
imp 17208 17220
imp 17221 89
imp 17222 89
all 17223
imp 17224 89
imp 17211 17225
imp 17226 89
imp 17207 17227
imp 17228 89
imp 17229 89
imp 13844 17230
imp 17231 89
= 14991 3859
imp 17233 89
all 17234
imp 17235 89
* 1783 1783
+ 17237 3868
= 17238 4189
imp 17239 89
all 17240
imp 17241 89
imp 17242 89
all 17243
imp 17244 89
imp 17236 17245
= 17068 1545
imp 17247 89
all 17248
imp 17249 89
imp 17247 17082
imp 17251 89
imp 17252 89
all 17253
imp 17254 89
imp 17250 17255
imp 17256 89
imp 17246 17257
imp 17258 89
imp 17259 89
imp 4886 17260
imp 17261 89
subst 17262 142 1 16233 2508
subst 17232 1367 5 16071 17263
mp 17049 2508 17264
intro 17265
mp 14381 17198 17266
intro 17267
dne 17268
intro 17269
intro 17270
gen 17271
gen 17272
mp 17053 17160 17273
intro 17274
mp 17158 17159 17275
intro 17276
intro 17277
mp 15794 17278 16255
intro 17279
mp 15790 17280 16263
intro 17281
mp 15797 17282 2508
mp 17151 2508 17283
intro 17284
gen 17285
mp 15799 2508 17286
intro 17287
dne 17288
mp 17104 2508 17289
intro 17290
gen 17291
mp 15802 15869 17292
intro 17293
dne 17294
mp 17059 2508 17295
intro 17296
gen 17297
mp 3016 17015 17298
intro 17299
dne 17300
mp 17009 2508 17301
intro 17302
gen 17303
mp 1681 2508 17304
intro 17305
dne 17306
mp 16999 2508 17307
intro 17308
gen 17309
mp 1684 16989 17310
intro 17311
dne 17312
intro 17313
intro 17314
gen 17315
mp 16948 16980 17316
gen 17317
gen 17318
mp 1689 16934 17319
intro 17320
imp 1757 89
all 17322
imp 1554 89
all 17324
imp 17325 89
= 1783 1192
imp 17327 89
all 17328
imp 17329 89
imp 17330 89
imp 1181 17331
imp 17332 89
imp 17333 89
all 17334
imp 17335 89
all 17336
spec 1209 758 2508
spec 17337 501 17338
spec 17326 5 17339
= 184 1249
imp 17341 89
all 17342
imp 17343 89
+ 6399 17
= 758 17345
imp 17346 89
all 17347
imp 17348 89
imp 17349 89
imp 17344 17350
imp 17351 89
* 499 758
s 17353
= 184 17354
imp 17355 89
all 17356
imp 17357 89
* 1 17354
+ 17359 17
= 1367 17360
imp 17361 89
all 17362
imp 17363 89
imp 17364 89
imp 17358 17365
imp 17366 89
= 7 17354
imp 17368 89
all 17369
imp 17370 89
+ 17359 5
= 1367 17372
imp 17373 89
all 17374
imp 17375 89
imp 17376 89
imp 17371 17377
imp 17378 89
imp 17379 119
imp 17367 17380
* 502 1367
s 17382
= 184 17383
imp 17384 89
all 17385
imp 17386 89
* 1 17383
+ 17388 17
= 1512 17389
imp 17390 89
all 17391
imp 17392 89
imp 17393 89
imp 17387 17394
imp 17395 89
= 7 17383
imp 17397 89
all 17398
imp 17399 89
+ 17388 5
= 1512 17401
imp 17402 89
all 17403
imp 17404 89
imp 17405 89
imp 17400 17406
imp 17407 89
imp 17408 119
imp 17396 17409
all 17410
imp 13665 119
imp 14633 17412
all 17413
all 17414
= 1783 1319
imp 17416 89
all 17417
imp 17418 89
imp 17419 89
imp 1317 17420
imp 17421 89
= 1783 1440
imp 17423 89
all 17424
imp 17425 89
imp 17426 89
imp 1439 17427
imp 17428 89
imp 17429 119
imp 17422 17430
all 17431
all 17432
all 17433
spec 1453 501 2508
spec 17434 142 17435
spec 17415 17 17436
spec 17411 1 17437
spec 17381 5 17438
= 500 501
imp 17440 89
all 17441
imp 17442 89
imp 14577 17379
imp 17443 17444
imp 1920 1521
imp 1505 17446
all 17447
spec 17448 17 2508
spec 17445 1 17449
mp 13567 17450 2508
mp 1757 17451 2508
mp 6407 17439 17452
mp 17352 17453 2508
subst 14577 1 5 17454 2508
mp 15494 2508 17455
intro 17456
gen 17457
mp 17323 17340 17458
intro 17459
dne 17460
intro 17461
intro 17462
intro 17463
gen 17464
gen 17465
gen 17466
gen 17467
gen 17468
gen 17469
gen 17470
mp 1575 17321 17471
intro 17472
imp 1233 979
imp 250 17474
all 17475
+ 10801 1
= 17477 5
imp 17478 89
all 17479
imp 17480 89
imp 17481 89
imp 17476 17482
imp 17483 89
imp 17484 89
imp 250 17485
imp 17486 89
imp 17487 89
all 17488
+ 758 127
+ 17490 1
= 17491 5
imp 17492 89
all 17493
imp 17494 89
imp 17495 89
imp 1164 17496
imp 17497 89
imp 17498 89
imp 250 17499
imp 17500 89
imp 17501 89
all 17502
imp 17503 89
spec 1174 128 2508
spec 17504 5 17505
* 502 5
s 17507
= 500 17508
imp 17509 89
all 17510
imp 17511 89
* 1 17508
+ 17513 142
= 17 17514
imp 17515 89
all 17516
imp 17517 89
imp 17518 89
imp 17512 17519
imp 17520 89
imp 12337 15830
all 17522
all 17523
imp 17524 89
imp 17521 17525
imp 17526 89
imp 17527 89
all 17528
imp 17529 89
imp 17530 89
all 17531
imp 17532 89
imp 1521 1473
imp 1505 17534
all 17535
all 17536
imp 17537 89
all 17538
imp 14349 979
imp 250 17540
all 17541
imp 1554 1473
imp 12337 17543
all 17544
all 17545
imp 17546 89
all 17547
imp 17548 89
imp 6077 17549
imp 17542 17550
imp 250 17551
imp 1920 1473
imp 732 17553
all 17554
all 17555
imp 17556 89
all 17557
imp 17558 89
imp 13803 17559
imp 1164 17560
imp 250 17561
all 17562
= 4307 5
imp 17564 89
all 17565
imp 17566 89
= 3800 1369
imp 17568 89
all 17569
imp 17570 89
imp 17571 89
imp 1366 17572
imp 17573 89
imp 17574 1473
imp 732 17575
all 17576
all 17577
imp 17578 89
all 17579
imp 17580 89
imp 17567 17581
imp 1164 17582
imp 250 17583
all 17584
all 17585
spec 1486 142 2508
spec 17586 127 17587
spec 17563 17 17588
spec 17552 1 17589
mp 250 17590 2508
mp 17476 17591 2508
= 5292 10801
imp 17593 89
all 17594
imp 17595 89
= 5522 17490
imp 17597 89
all 17598
imp 17599 89
imp 17495 6077
imp 17600 17601
= 4341 17
imp 17603 89
all 17604
imp 17605 89
imp 123 13803
imp 17606 17607
all 17608
spec 140 142 2508
spec 17609 3423 17610
spec 17602 1 17611
= 3423 3423
spec 17594 5 2508
refl 3423
law 17615
mp 17613 17614 17616
intro 17617
mp 17596 17612 17618
mp 17481 17619 2508
mp 5296 17592 17620
= 2755 15777
imp 17622 89
all 17623
imp 17624 89
+ 15782 501
= 17 17626
imp 17627 89
all 17628
imp 17629 89
imp 17630 89
imp 17625 17631
imp 17632 89
imp 1920 1199
imp 13628 17634
all 17635
all 17636
imp 17637 89
imp 17633 17638
imp 17639 89
imp 17640 89
all 17641
imp 17642 89
imp 17643 89
all 17644
imp 17645 89
* 502 127
s 17647
= 500 17648
imp 17649 89
all 17650
imp 17651 89
* 1 17648
+ 17653 142
= 5 17654
imp 17655 89
all 17656
imp 17657 89
imp 17658 89
imp 17652 17659
imp 17660 89
= 142 3666
imp 17662 89
all 17663
imp 17664 89
imp 17665 89
imp 3664 17666
imp 17667 89
= 127 3666
imp 17669 89
all 17670
imp 17671 89
imp 17672 89
imp 3664 17673
imp 17674 89
imp 17668 17675
imp 12337 17676
all 17677
all 17678
imp 17679 89
imp 17661 17680
imp 17681 89
imp 17682 89
all 17683
imp 14349 1107
imp 250 17685
all 17686
= 8 758
imp 17688 89
all 17689
imp 17690 89
imp 17691 1350
imp 250 17692
all 17693
= 184 13881
imp 17695 89
all 17696
imp 17697 89
+ 13886 17
= 5 17699
imp 17700 89
all 17701
imp 17702 89
imp 17703 89
imp 17698 17704
imp 17705 89
= 501 1369
imp 17707 89
all 17708
imp 17709 89
imp 17710 89
imp 1366 17711
imp 17712 89
imp 17713 1383
imp 13628 17714
all 17715
all 17716
imp 17717 89
imp 17706 17718
imp 17719 89
imp 17720 89
all 17721
imp 17722 89
imp 1161 17723
imp 17694 17724
imp 301 17725
imp 1161 1237
imp 250 17727
all 17728
= 5 17345
imp 17730 89
all 17731
imp 17732 89
imp 17733 89
imp 17344 17734
imp 17735 89
= 758 1514
imp 17737 89
all 17738
imp 17739 89
imp 17740 89
imp 1511 17741
imp 17742 89
= 127 1514
imp 17744 89
all 17745
imp 17746 89
imp 17747 89
imp 1511 17748
imp 17749 89
imp 17743 17750
imp 732 17751
all 17752
all 17753
imp 17754 89
imp 17736 17755
imp 17756 89
imp 17757 89
all 17758
imp 17759 89
imp 1233 17760
imp 17729 17761
imp 1229 17762
all 17763
spec 1399 1 2508
spec 1398 5 17765
spec 17764 127 17766
spec 17726 17 17767
mp 328 17768 2508
mp 17687 17769 2508
= 17491 17
imp 17771 89
all 17772
imp 17773 89
= 128 17490
imp 17775 89
all 17776
imp 17777 89
+ 1367 142
= 143 17779
imp 17780 89
all 17781
imp 17782 89
+ 17779 1
= 17784 5
imp 17785 89
all 17786
imp 17787 89
imp 17788 1458
imp 17783 17789
= 5292 17
imp 17791 89
all 17792
imp 17793 89
imp 123 5296
imp 17794 17795
all 17796
spec 140 17 2508
spec 17797 10801 17798
spec 17790 5 17799
+ 17 501
= 17801 10801
spec 17776 501 2508
spec 3364 501 3365
mp 17802 17803 17804
intro 17805
mp 17778 17800 17806
mp 17774 17807 2508
mp 132 17770 17808
= 1647 15804
imp 17810 89
all 17811
imp 17812 89
+ 15809 758
= 17 17814
imp 17815 89
all 17816
imp 17817 89
imp 17818 89
imp 17813 17819
imp 17820 89
imp 14034 1199
imp 13787 17822
all 17823
all 17824
imp 17825 89
imp 17821 17826
imp 17827 89
imp 17828 89
all 17829
imp 17830 89
imp 17831 89
all 17832
imp 17833 89
spec 17832 1 2508
imp 1554 17675
imp 12337 17836
all 17837
all 17838
imp 17839 89
imp 17661 17840
imp 17841 89
spec 17641 17 2508
mp 17661 2508 2508
= 522 1512
imp 17845 89
all 17846
imp 17847 89
= 501 1935
imp 17849 89
all 17850
imp 17851 89
imp 17852 89
imp 1933 17853
imp 17854 89
= 142 1935
imp 17856 89
all 17857
imp 17858 89
imp 17859 89
imp 1933 17860
imp 17861 89
imp 17855 17862
imp 17848 17863
= 501 1514
imp 17865 89
all 17866
imp 17867 89
imp 17868 89
imp 1511 17869
imp 17870 89
imp 17743 17871
imp 13787 17872
all 17873
spec 17874 5 2508
spec 17864 1 17875
mp 12337 17876 2508
imp 1792 17855
imp 17848 17878
imp 14034 17743
imp 13787 17880
all 17881
spec 17882 5 2508
spec 17879 1 17883
mp 12337 17884 2508
mp 1554 17885 2508
mp 17668 17877 17886
intro 17887
intro 17888
gen 17889
gen 17890
mp 17839 17844 17891
intro 17892
mp 17842 17843 17893
intro 17894
mp 17643 17835 17895
intro 17896
intro 17897
mp 17679 2508 2508
intro 17899
intro 17900
mp 17681 2508 17901
intro 17902
dne 17903
mp 17679 17898 17904
intro 17905
intro 17844
intro 17907
mp 17681 2508 17908
intro 17909
dne 17910
mp 17661 17906 17911
intro 17912
mp 17682 17913 2508
mp 17834 2508 17914
intro 17915
gen 17916
mp 17684 17809 17917
intro 17918
dne 17919
mp 17646 2508 17920
intro 17921
gen 17922
mp 17539 17621 17923
intro 17924
dne 17925
intro 17926
mp 17481 2508 2508
intro 17928
intro 17929
mp 17483 2508 17930
intro 17931
dne 17932
mp 17481 17927 17933
intro 17934
mp 17476 2508 2508
intro 17936
intro 17937
mp 17483 2508 17938
intro 17939
dne 17940
mp 17476 17935 17941
intro 17942
mp 17484 2508 2508
intro 17944
intro 17945
mp 17486 2508 17946
intro 17947
dne 17948
mp 17484 17943 17949
intro 17950
mp 250 2508 2508
intro 17952
intro 17953
mp 17486 2508 17954
intro 17955
dne 17956
mp 250 17951 17957
intro 17958
mp 17487 17959 2508
mp 17533 2508 17960
intro 17961
gen 17962
mp 17489 17506 17963
intro 17964
dne 17965
gen 17966
gen 17967
gen 17968
gen 17969
mp 1538 17473 17970
intro 17971
imp 1521 17675
imp 2135 17973
all 17974
all 17975
imp 17976 89
all 17977
imp 17978 89
imp 1161 17979
all 17980
spec 17980 5 2508
mp 9869 17982 9937
intro 17983
imp 1579 17973
all 17985
all 17986
imp 17987 89
all 17988
imp 17989 89
imp 280 17990
imp 17980 17991
all 17992
imp 13346 1474
all 17994
all 17995
imp 17996 89
all 17997
imp 17998 89
imp 15650 17999
ind 17980
imp 3673 15613
imp 13346 18002
all 18003
all 18004
spec 17997 0 2508
mp 18005 18006 15672
intro 18007
intro 18008
mp 18000 18001 18009
mp 1161 2508 2508
imp 1554 1383
imp 1893 18012
all 18013
all 18014
imp 18015 89
all 18016
imp 18017 89
imp 1942 89
all 18019
spec 15413 5 15426
imp 1920 17750
imp 1634 18022
all 18023
all 18024
imp 18025 89
all 18026
imp 18027 89
= 184 6499
imp 18029 89
all 18030
imp 18031 89
+ 6504 17
= 5 18033
imp 18034 89
all 18035
imp 18036 89
imp 18037 89
imp 18032 18038
imp 18039 89
imp 17871 17750
imp 1505 18041
all 18042
all 18043
imp 18044 89
imp 18040 18045
imp 18046 89
imp 18047 89
all 18048
imp 14349 2202
imp 250 18050
all 18051
* 502 758
s 18053
= 184 18054
imp 18055 89
all 18056
imp 18057 89
* 1 18054
+ 18059 17
= 5 18060
imp 18061 89
all 18062
imp 18063 89
imp 18064 89
imp 18058 18065
imp 18066 89
= 758 1547
imp 18068 89
all 18069
imp 18070 89
imp 18071 89
imp 1544 18072
imp 18073 89
= 127 1547
imp 18075 89
all 18076
imp 18077 89
imp 18078 89
imp 1544 18079
imp 18080 89
imp 18074 18081
imp 12337 18082
all 18083
all 18084
imp 18085 89
imp 18067 18086
imp 18087 89
imp 18088 89
all 18089
imp 18090 89
imp 14349 18091
imp 18052 18092
imp 728 18093
imp 1161 10374
imp 250 18095
all 18096
= 5 15487
imp 18098 89
all 18099
imp 18100 89
imp 18101 89
imp 15486 18102
imp 18103 89
= 1367 1913
imp 18105 89
all 18106
imp 18107 89
imp 18108 89
imp 1911 18109
imp 18110 89
= 127 1913
imp 18112 89
all 18113
imp 18114 89
imp 18115 89
imp 1911 18116
imp 18117 89
imp 18111 18118
imp 732 18119
all 18120
all 18121
imp 18122 89
imp 18104 18123
imp 18124 89
imp 18125 89
all 18126
imp 18127 89
imp 17691 18128
imp 18097 18129
imp 12295 18130
all 18131
imp 14104 1383
imp 732 18133
all 18134
all 18135
imp 18136 89
imp 1360 18137
imp 18138 89
imp 18139 89
all 18140
imp 18141 89
imp 1161 18142
imp 1353 18143
imp 301 18144
all 18145
all 18146
spec 1399 5 2508
spec 18147 127 18148
spec 18132 17 18149
spec 18094 1 18150
mp 1229 18151 2508
= 8 1367
imp 18153 89
all 18154
imp 18155 89
imp 18156 2202
imp 250 18157
spec 18158 1 2508
mp 250 18159 2508
= 143 758
imp 18161 89
all 18162
imp 18163 89
imp 5296 123
imp 12205 18165
spec 139 127 10686
spec 18166 501 18167
mp 1233 18168 2508
mp 18164 18169 2508
mp 17691 18160 18170
intro 18171
intro 18172
gen 18173
mp 1240 18152 18174
= 4341 142
imp 18176 89
all 18177
imp 18178 89
imp 17567 123
imp 5383 18180
spec 139 758 10686
spec 18181 127 18182
* 499 1367
s 18184
= 7 18185
imp 18186 89
all 18187
imp 18188 89
* 1 18185
+ 18190 5
= 1512 18191
imp 18192 89
all 18193
imp 18194 89
imp 18195 89
imp 18189 18196
imp 18197 89
= 8 1512
imp 18199 89
all 18200
imp 18201 89
imp 18198 18202
= 8 1545
imp 18204 89
all 18205
imp 18206 89
imp 1554 18207
all 18208
= 8 1783
imp 18210 89
all 18211
imp 18212 89
imp 17333 18213
all 18214
all 18215
spec 1404 758 2508
spec 18216 501 18217
spec 18209 17 18218
spec 18203 1 18219
mp 1942 18220 2508
mp 18156 18183 18221
mp 18179 18222 2508
mp 1233 18175 18223
imp 14034 18081
imp 3677 18225
all 18226
all 18227
imp 18228 89
all 18229
imp 18230 89
spec 18229 1 2508
= 758 13658
imp 18233 89
all 18234
imp 18235 89
imp 18236 89
imp 13656 18237
imp 18238 89
= 142 13658
imp 18240 89
all 18241
imp 18242 89
imp 18243 89
imp 13656 18244
imp 18245 89
imp 18239 18246
imp 14637 18247
= 501 1913
imp 18249 89
all 18250
imp 18251 89
imp 18252 89
imp 1911 18253
imp 18254 89
imp 18111 18255
imp 13628 18256
all 18257
spec 18258 5 2508
spec 18248 1 18259
mp 1505 18260 2508
imp 13725 18239
imp 14637 18262
imp 14090 18111
imp 13628 18264
all 18265
spec 18266 5 2508
spec 18263 1 18267
mp 1505 18268 2508
mp 1920 18269 2508
mp 17871 18261 18270
intro 18271
spec 15242 501 15243
spec 5397 501 5398
mp 1634 18274 2508
mp 12210 18273 18275
mp 14355 18276 2508
mp 1505 18272 18277
mp 17750 2508 18278
intro 18279
* 6 1512
s 18281
= 184 18282
imp 18283 89
all 18284
imp 18285 89
* 1 18282
+ 18287 17
= 142 18288
imp 18289 89
all 18290
imp 18291 89
imp 18292 89
imp 18286 18293
imp 18294 89
subst 358 5 501 2508 3757
= 7 14398
imp 18297 89
all 18298
imp 18299 89
+ 14403 5
= 1783 18301
imp 18302 89
all 18303
imp 18304 89
imp 18305 89
imp 18300 18306
imp 18307 89
* 3533 1512
s 18309
= 7 18310
imp 18311 89
all 18312
imp 18313 89
* 1 18310
+ 18315 5
= 142 18316
imp 18317 89
all 18318
imp 18319 89
imp 18320 89
imp 18314 18321
imp 18322 89
= 2755 14421
imp 18324 89
all 18325
imp 18326 89
+ 14426 501
= 3800 18328
imp 18329 89
all 18330
imp 18331 89
imp 18332 89
imp 18327 18333
imp 18334 89
imp 14434 4291
imp 18335 18336
= 184 14961
imp 18338 89
all 18339
imp 18340 89
+ 14966 17
= 3844 18342
imp 18343 89
all 18344
imp 18345 89
imp 18346 89
imp 18341 18347
imp 18348 89
= 7 14961
imp 18350 89
all 18351
imp 18352 89
+ 14966 5
= 3844 18354
imp 18355 89
all 18356
imp 18357 89
imp 18358 89
imp 18353 18359
imp 18360 89
imp 18361 119
imp 18349 18362
all 18363
= 184 14154
imp 18365 89
all 18366
imp 18367 89
+ 14159 17
= 3889 18369
imp 18370 89
all 18371
imp 18372 89
imp 18373 89
imp 18368 18374
imp 18375 89
imp 14167 119
imp 18376 18377
all 18378
all 18379
= 14218 1319
imp 18381 89
all 18382
imp 18383 89
imp 18384 89
imp 1317 18385
imp 18386 89
= 14218 1440
imp 18388 89
all 18389
imp 18390 89
imp 18391 89
imp 1439 18392
imp 18393 89
imp 18394 119
imp 18387 18395
all 18396
all 18397
all 18398
spec 1453 1545 2508
spec 18399 1512 18400
spec 18380 501 18401
spec 18364 127 18402
spec 18337 1 18403
mp 14411 18404 2508
mp 18308 18405 2508
subst 18323 127 1 18406 2508
intro 18407
* 6 1783
s 18409
= 184 18410
imp 18411 89
all 18412
imp 18413 89
* 1 18410
+ 18415 17
= 3800 18416
imp 18417 89
all 18418
imp 18419 89
imp 18420 89
imp 18414 18421
imp 18422 89
refl 501
law 18424
subst 10375 501 5 18296 18425
subst 18423 5 501 18426 2508
mp 18308 18408 18427
subst 18295 501 5 18296 18428
mp 17750 2508 18429
intro 18430
mp 14355 18280 18431
intro 18432
dne 18433
intro 18434
intro 18435
gen 18436
gen 18437
mp 18025 18232 18438
intro 18439
intro 18440
mp 18044 2508 2508
intro 18442
intro 18443
mp 18046 2508 18444
intro 18445
dne 18446
mp 18044 18441 18447
intro 18448
mp 18040 2508 2508
intro 18450
intro 18451
mp 18046 2508 18452
intro 18453
dne 18454
mp 18040 18449 18455
intro 18456
mp 18047 18457 2508
mp 18231 2508 18458
intro 18459
gen 18460
mp 18049 18224 18461
intro 18462
dne 18463
mp 18028 2508 18464
intro 18465
gen 18466
mp 18020 18021 18467
intro 18468
dne 18469
mp 18018 2508 18470
intro 18471
gen 18472
mp 17978 18011 18473
intro 18474
dne 18475
intro 18476
spec 16363 17 16364
mp 117 18478 16366
mp 280 18479 2508
mp 1161 18477 18480
intro 18481
intro 18482
gen 18483
mp 17993 18010 18484
mp 17981 17984 18485
intro 18486
intro 18487
intro 18488
gen 18489
gen 18490
gen 18491
gen 18492
mp 1487 17972 18493
intro 18494
+ 1327 5
= 18496 501
imp 18497 89
all 18498
imp 18499 89
imp 18500 89
imp 1439 18501
imp 18502 89
+ 1327 17
= 18504 501
imp 18505 89
all 18506
imp 18507 89
imp 18508 89
imp 1317 18509
imp 18510 89
= 522 6499
imp 18512 89
all 18513
imp 18514 89
* 6499 1
+ 18516 127
= 18517 758
imp 18518 89
all 18519
imp 18520 89
imp 18521 89
imp 18515 18522
imp 18523 89
+ 18516 5
= 18525 758
imp 18526 89
all 18527
imp 18528 89
imp 18529 89
imp 6503 18530
imp 18531 89
imp 18532 543
imp 18524 18533
* 18054 1
+ 18535 17
= 18536 1367
imp 18537 89
all 18538
imp 18539 89
imp 18540 89
imp 18058 18541
imp 18542 89
= 7 18054
imp 18544 89
all 18545
imp 18546 89
+ 18535 5
= 18548 1367
imp 18549 89
all 18550
imp 18551 89
imp 18552 89
imp 18547 18553
imp 18554 89
imp 18555 119
imp 18543 18556
all 18557
= 1410 1512
imp 18559 89
all 18560
imp 18561 89
imp 18562 89
imp 1409 18563
imp 18564 89
= 264 1512
imp 18566 89
all 18567
imp 18568 89
imp 18569 89
imp 262 18570
imp 18571 89
imp 18572 119
imp 18565 18573
all 18574
all 18575
spec 1429 142 2508
spec 18576 1176 18577
spec 18558 5 18578
spec 18534 1 18579
imp 6512 18532
* 1362 1
+ 18582 5
= 18583 1367
imp 18584 89
all 18585
imp 18586 89
imp 18587 89
imp 1366 18588
imp 18589 89
imp 1376 18590
all 18591
= 1512 1192
imp 18593 89
all 18594
imp 18595 89
imp 18596 89
imp 1181 18597
imp 18598 89
= 1183 1512
imp 18600 89
all 18601
imp 18602 89
imp 18603 89
imp 1181 18604
imp 18605 89
imp 18599 18606
all 18607
all 18608
spec 1434 142 2508
spec 18609 127 18610
spec 18592 17 18611
spec 18581 5 18612
mp 1326 18613 2508
mp 18511 18580 18614
spec 18581 1 18612
mp 1447 18616 2508
mp 18503 18615 18617
intro 18618
intro 18619
gen 18620
gen 18621
gen 18622
gen 18623
gen 18624
mp 1454 18495 18625
intro 18626
mp 1181 2508 2508
intro 18628
intro 18629
mp 1198 2508 18630
intro 18631
dne 18632
mp 1181 2508 18633
mp 1196 2508 2508
intro 18635
intro 18636
mp 1198 2508 18637
intro 18638
dne 18639
spec 18506 1 2508
* 1285 5
+ 18642 17
= 18643 1
subst 1758 142 1192 2508 10724
= 18643 42
= 1327 1318
spec 66 1177 2508
spec 18647 1 18648
refl 1183
law 18650
subst 18646 1182 1191 18649 18651
subst 18644 1192 142 18645 18652
mp 1184 18641 18653
intro 18654
mp 18508 2508 18655
intro 18656
gen 18657
mp 1195 18640 18658
intro 18659
dne 18660
mp 1187 18634 18661
intro 18662
intro 18663
gen 18664
gen 18665
gen 18666
gen 18667
mp 1435 18627 18668
intro 18669
imp 512 89
all 18671
+ 507 17
= 508 18673
= 10099 3363
imp 18675 1823
= 10183 13
imp 18677 15068
all 18678
spec 46 127 2508
spec 18679 17 18680
spec 18676 507 18681
* 502 17
+ 18683 142
= 18684 1
= 758 1
* 502 1
+ 18687 127
+ 18683 127
= 18688 18689
imp 1161 543
imp 136 18691
spec 229 5 2508
spec 18692 1 18693
+ 17507 127
= 18695 758
+ 18687 142
= 18697 758
imp 18698 219
imp 18696 18699
imp 10406 18700
= 2755 3533
imp 18702 89
all 18703
imp 18704 89
+ 15776 142
= 18706 1367
* 1630 1
+ 18708 501
= 18709 1367
imp 18710 219
imp 18707 18711
imp 18705 18712
all 18713
= 1647 3574
imp 18715 89
all 18716
imp 18717 89
+ 15803 501
= 18719 1512
* 3533 1
+ 18721 17
= 18722 1512
imp 18723 219
imp 18720 18724
imp 18718 18725
all 18726
all 18727
= 500 3815
imp 18729 89
all 18730
imp 18731 89
* 3574 5
+ 18733 127
= 18734 1545
* 3574 1
+ 18736 17
= 18737 1545
imp 18738 219
imp 18735 18739
imp 18732 18740
all 18741
all 18742
all 18743
= 508 1783
= 511 1783
imp 18746 219
imp 18745 18747
imp 506 18748
all 18749
all 18750
all 18751
all 18752
spec 520 501 2508
spec 18753 142 18754
spec 18744 17 18755
spec 18728 127 18756
spec 18714 1 18757
spec 18701 5 18758
mp 10387 18759 2508
mp 512 18760 2508
mp 509 18761 2508
mp 123 18694 18762
= 18684 758
= 18688 758
imp 18765 1161
imp 18764 18766
imp 10524 18767
+ 15776 501
= 18769 1367
+ 18708 142
= 18771 1367
imp 18772 219
imp 18770 18773
imp 13776 18774
all 18775
= 3679 3574
imp 18777 89
all 18778
imp 18779 89
+ 15803 758
= 18781 1512
imp 18782 18724
imp 18780 18783
all 18784
all 18785
spec 18744 127 18755
spec 18786 17 18787
spec 18776 5 18788
spec 18768 1 18789
mp 506 18790 2508
mp 509 18791 2508
mp 512 18792 2508
mp 219 18763 18793
subst 358 5 1 18794 3757
subst 386 1 5 18795 2627
refl 18673
law 18797
subst 18690 5 1 18796 18798
= 1 18695
refl 511
law 18801
subst 18800 511 501 2508 18802
subst 18686 511 18673 18799 18803
subst 18685 501 18673 18804 2508
mp 18674 18682 18805
mp 3714 2508 18806
intro 18807
gen 18808
mp 18672 2508 18809
intro 18810
dne 18811
mp 37 2508 18812
intro 18813
gen 18814
mp 1413 2508 18815
intro 18816
dne 18817
intro 18818
mp 1421 2508 2508
intro 18820
intro 18821
mp 1423 2508 18822
intro 18823
dne 18824
mp 1421 18819 18825
intro 18826
mp 262 2508 2508
intro 18828
intro 18829
mp 1423 2508 18830
intro 18831
dne 18832
mp 262 18827 18833
intro 18834
mp 1424 18835 2508
intro 18836
mp 1414 2508 2508
intro 18838
intro 18839
mp 1416 2508 18840
intro 18841
dne 18842
mp 1414 18837 18843
intro 18844
mp 1409 2508 2508
intro 18846
intro 18847
mp 1416 2508 18848
intro 18849
dne 18850
mp 1409 18845 18851
intro 18852
mp 1417 18853 2508
intro 18854
intro 18855
gen 18856
gen 18857
gen 18858
gen 18859
mp 1430 18670 18860
intro 18861
+ 5 1191
= 18863 142
spec 12203 1191 2508
* 5 1285
+ 17 18866
= 18867 1
spec 16507 1191 16508
subst 18868 1192 142 18645 18869
mp 18864 18865 18870
intro 18871
mp 12205 2508 18872
intro 18873
gen 18874
mp 1195 18640 18875
intro 18876
dne 18877
intro 18878
gen 18879
gen 18880
gen 18881
gen 18882
mp 1405 18862 18883
intro 18884
* 6 501
s 18886
* 18887 1
* 6499 17
s 18889
= 18888 18890
imp 18891 89
all 18892
imp 18893 89
imp 305 18894
all 18895
imp 18896 89
all 18897
imp 219 1237
imp 250 18899
all 18900
* 6 758
s 18902
* 18903 1
* 1929 17
s 18905
= 18904 18906
imp 18907 89
all 18908
imp 18909 89
imp 280 18910
all 18911
imp 18912 89
all 18913
imp 18914 89
imp 18901 18915
imp 1229 18916
spec 1299 17 2508
spec 18917 5 18918
mp 301 18919 2508
mp 1353 18920 2508
+ 6504 127
= 5 18922
imp 18923 89
all 18924
imp 18925 89
imp 18926 89
imp 18515 18927
imp 18928 89
imp 1521 17750
imp 1505 18930
all 18931
all 18932
imp 18933 89
imp 18929 18934
imp 18935 89
imp 18936 89
all 18937
imp 18938 89
s 18642
* 1284 501
+ 18941 17
* 18940 18942
+ 501 18943
= 18944 1319
imp 18945 89
all 18946
imp 18947 89
imp 18948 89
imp 1317 18949
imp 18950 89
* 18054 127
s 18952
* 18053 1367
+ 18954 142
* 18953 18955
+ 1367 18956
= 18957 1369
imp 18958 89
all 18959
imp 18960 89
imp 18961 89
imp 1366 18962
imp 18963 89
imp 1376 18964
imp 732 18965
all 18966
all 18967
imp 18968 89
imp 18951 18969
imp 18970 89
s 1182
* 1176 142
+ 18973 5
* 18972 18974
+ 142 18975
spec 18937 18976 2508
= 25 1284
imp 18978 89
all 18979
imp 18980 89
imp 136 5396
spec 190 5 2508
spec 18982 1176 18983
= 143 1284
imp 18985 89
all 18986
imp 18987 89
= 128 501
imp 18989 89
all 18990
imp 18991 89
imp 5296 136
imp 18992 18993
= 143 17
imp 18995 89
all 18996
imp 18997 89
imp 123 1458
imp 18998 18999
all 19000
spec 140 5 2508
spec 19001 127 19002
spec 18994 1176 19003
mp 1849 19004 2508
+ 9003 1
= 19006 1284
imp 19007 89
all 19008
imp 19009 89
= 143 9003
imp 19011 89
all 19012
imp 19013 89
= 5292 9243
imp 19015 89
all 19016
imp 19017 89
+ 9243 1
= 19019 5
imp 19020 89
all 19021
imp 19022 89
imp 19023 5296
imp 19018 19024
= 5522 17
imp 19026 89
all 19027
imp 19028 89
imp 123 6077
imp 19029 19030
all 19031
spec 140 127 2508
spec 19032 3319 19033
spec 19025 1176 19034
= 127 3319
imp 4291 5296
spec 125 127 2508
spec 19037 3319 19038
= 1 9003
refl 3319
law 19041
subst 19040 3319 127 9008 19042
mp 19036 19039 19043
mp 19014 19035 19044
= 143 142
imp 19046 89
all 19047
imp 19048 89
= 246 258
imp 19050 89
all 19051
imp 19052 89
= 246 499
imp 19054 89
all 19055
imp 19056 89
= 19019 507
imp 19058 89
all 19059
imp 19060 89
imp 5296 19061
imp 19057 19062
= 246 502
imp 19064 89
all 19065
imp 19066 89
+ 3317 1
= 19068 17507
imp 19069 89
all 19070
imp 19071 89
imp 123 19072
imp 19067 19073
all 19074
= 19068 163
imp 19076 89
all 19077
imp 19078 89
imp 123 19079
imp 301 19080
all 19081
all 19082
spec 172 51 2508
spec 19083 183 19084
spec 19075 127 19085
spec 19063 127 19086
spec 256 17 2508
mp 19053 19087 19088
spec 107 127 2508
mp 19049 19089 19090
mp 19010 19045 19091
mp 18988 19005 19092
mp 18981 18984 19093
mp 1317 2508 19094
* 1 18974
+ 19096 142
* 19097 1177
+ 19098 5
= 18976 19099
spec 18946 19097 2508
s 1327
* 19102 18942
+ 501 19103
* 1 18942
+ 19105 501
* 19106 1285
+ 19107 17
= 19104 19108
s 18516
* 6498 758
+ 19111 5
* 19110 19112
+ 758 19113
* 1 19112
+ 19115 758
* 19116 6499
+ 19117 5
= 19114 19118
all 19119
s 18535
* 18053 17
+ 19122 5
* 19121 19123
+ 17 19124
* 1 19123
+ 19126 17
* 19127 18054
+ 19128 5
= 19125 19129
all 19130
all 19131
spec 1312 1176 2508
spec 19132 142 19133
spec 19120 5 19134
spec 19109 1 19135
mp 19100 19101 19136
intro 19137
mp 18948 19095 19138
intro 19139
mp 18951 2508 19140
= 18582 18956
imp 19142 89
all 19143
imp 19144 89
* 1744 1
= 19146 5
imp 19147 89
all 19148
imp 19149 89
= 4343 15487
imp 19151 89
all 19152
imp 19153 89
imp 19154 89
imp 15486 19155
imp 19156 89
imp 19150 19157
imp 15494 19158
+ 19111 127
* 18890 19160
= 184 14564
imp 19162 89
all 19163
imp 19164 89
+ 14569 17
= 1545 19166
imp 19167 89
all 19168
imp 19169 89
imp 19170 89
imp 19165 19171
imp 19172 89
* 14564 1
= 19174 5
imp 19175 89
all 19176
imp 19177 89
= 5181 19166
imp 19179 89
all 19180
imp 19181 89
imp 19182 89
imp 19165 19183
imp 19184 89
imp 19178 19185
imp 19173 19186
all 19187
= 184 1778
imp 19189 89
all 19190
imp 19191 89
+ 1784 17
= 1783 19193
imp 19194 89
all 19195
imp 19196 89
imp 19197 89
imp 19192 19198
imp 19199 89
* 1778 1
= 19201 5
imp 19202 89
all 19203
imp 19204 89
+ 1783 5
= 19206 19193
imp 19207 89
all 19208
imp 19209 89
imp 19210 89
imp 19192 19211
imp 19212 89
imp 19205 19213
imp 19200 19214
all 19215
all 19216
= 3800 1319
imp 19218 89
all 19219
imp 19220 89
imp 19221 89
imp 1317 19222
imp 19223 89
+ 3800 5
= 19225 1319
imp 19226 89
all 19227
imp 19228 89
imp 19229 89
imp 1317 19230
imp 19231 89
imp 1331 19232
imp 19224 19233
all 19234
all 19235
all 19236
spec 1345 758 2508
spec 19237 501 19238
spec 19217 5 19239
spec 19188 1 19240
spec 19159 19161 19241
mp 1376 19242 2508
= 18582 18953
imp 19244 89
all 19245
imp 19246 89
* 1630 1367
s 19248
* 19249 142
s 19250
= 19146 19251
imp 19252 89
all 19253
imp 19254 89
* 19251 5
= 19146 19256
imp 19257 89
all 19258
imp 19259 89
imp 19255 19260
= 19174 17
imp 19262 89
all 19263
imp 19264 89
= 19174 69
imp 19266 89
all 19267
imp 19268 89
imp 19265 19269
all 19270
spec 1156 18887 2508
spec 19271 18890 19272
spec 19261 19160 19273
* 6 1367
s 19275
* 19276 1
= 19277 19251
imp 19278 89
all 19279
imp 19280 89
imp 2040 19281
spec 19282 5 2508
mp 732 19283 2508
mp 19247 19274 19284
mp 19145 19243 19285
intro 19286
intro 19287
gen 19288
gen 19289
mp 18968 19141 19290
intro 19291
mp 18971 18977 19292
intro 19293
mp 18939 2508 19294
intro 19295
gen 19296
mp 18898 18921 19297
intro 19298
dne 19299
intro 19300
intro 19301
intro 19302
gen 19303
gen 19304
gen 19305
gen 19306
mp 1400 18885 19307
intro 19308
mp 1317 2508 2508
intro 19310
intro 19311
mp 1325 2508 19312
intro 19313
dne 19314
mp 1317 2508 19315
mp 1323 2508 2508
intro 19317
intro 19318
mp 1325 2508 19319
intro 19320
dne 19321
= 10812 18922
imp 19323 89
all 19324
imp 19325 89
= 18516 17
imp 19327 89
all 19328
+ 1367 127
+ 18059 142
= 19330 19331
imp 19332 89
all 19333
imp 19334 89
* 8 6499
+ 19336 127
= 10812 19337
spec 19333 8 2508
* 18 18054
+ 19340 142
= 3363 19341
* 5 6499
+ 19343 127
refl 758
law 19345
subst 1793 758 19344 2508 19346
* 17 18054
+ 19348 142
+ 19349 1
= 19350 19341
* 18054 5
= 1 19352
refl 18516
law 19354
subst 19353 18516 17 2508 19355
subst 338 17 18516 19356 13401
+ 19349 19352
= 19358 1
* 1 11616
* 5 11616
+ 10170 127
+ 19361 19362
+ 5 19363
+ 2517 19364
+ 19360 19365
+ 1 19366
= 1 19341
= 19341 1
+ 19361 10170
+ 5 19370
+ 2517 19371
+ 19360 19372
+ 1 19373
+ 19374 127
* 5 11686
* 17 11686
+ 19377 10175
+ 17 19378
+ 10083 19379
+ 19376 19380
+ 5 19381
+ 19382 142
= 19383 1
+ 19373 127
+ 1 19385
+ 19381 142
+ 5 19387
= 19388 8
= 19387 1
+ 19372 127
+ 19360 19391
+ 19380 142
+ 19376 19393
+ 19376 1
= 19394 19395
= 19393 1
+ 19371 127
+ 2517 19398
+ 19379 142
+ 10083 19400
= 19401 10088
= 19400 1
+ 19370 127
+ 5 19404
+ 19378 142
+ 17 19406
= 19407 25
+ 19378 1
+ 19377 10181
= 19409 19410
* 758 1367
* 127 19412
+ 19413 5
+ 19414 1
+ 19413 8
= 19415 19416
all 19417
spec 23 19361 2508
spec 19418 10170 19419
spec 19411 127 19420
refl 19405
law 19422
subst 19408 19404 19363 19421 19423
+ 19379 1
+ 17 19409
= 19425 19426
= 174 4502
all 19428
spec 23 5 2508
spec 19429 19370 19430
spec 19427 127 19431
subst 19403 19405 19364 19424 19432
refl 19399
law 19434
subst 19402 19398 19364 19433 19435
+ 19380 1
+ 10083 19425
= 19437 19438
spec 10148 19371 10149
spec 19439 127 19440
subst 19397 19399 19365 19436 19441
refl 19392
law 19443
subst 19396 19391 19365 19442 19444
+ 19381 1
+ 19376 19437
= 19446 19447
* 17 19412
+ 19449 5
+ 19450 1
+ 19449 8
= 19451 19452
all 19453
spec 23 19360 2508
spec 19454 19372 19455
spec 19448 127 19456
subst 19390 19392 19366 19445 19457
refl 19386
law 19459
subst 19389 19385 19366 19458 19460
+ 19382 1
+ 5 19446
= 19462 19463
spec 23 1 2508
spec 22 19373 19465
spec 19464 127 19466
subst 19384 19386 19367 19461 19467
= 19341 10099
= 19340 1
+ 11616 501
+ 51 19471
* 13 19472
+ 11686 758
+ 51 19474
* 10704 19475
= 19476 1
+ 19360 2517
+ 1 19478
+ 19479 19371
+ 19376 10083
+ 5 19481
+ 19482 19379
= 19483 1
+ 19478 19371
+ 1 19485
+ 19481 19379
+ 5 19487
= 19488 8
+ 19481 1
+ 19376 10088
= 19490 19491
spec 19454 2517 19455
spec 19492 19371 19493
refl 19486
law 19495
subst 19489 19485 19373 19494 19496
+ 19482 1
+ 5 19490
= 19498 19499
spec 22 19478 19465
spec 19500 19371 19501
subst 19484 19486 19374 19497 19502
* 1 19472
* 5 19472
+ 19504 19505
* 5 19475
* 17 19475
+ 19507 19508
= 19509 1
+ 19479 19505
+ 19482 19508
= 19512 19498
= 19508 1
* 5 19471
+ 16750 19515
* 17 19474
+ 11380 19517
= 19518 1
+ 5 19515
+ 17 19517
= 19521 25
+ 11686 1
* 17 19523
+ 19377 70
= 19524 19525
spec 6890 11616 6891
spec 19526 501 19527
refl 19520
law 19529
subst 19522 19515 19370 19528 19530
+ 1 19517
= 19518 19532
spec 53 5 2508
refl 19516
law 19535
subst 19533 16750 5 19534 19536
subst 19519 19520 19371 19531 19537
* 17 246
+ 11380 70
= 19539 19540
spec 6890 51 6891
spec 19541 19471 19542
subst 19514 19516 19371 19538 19543
refl 19511
law 19545
subst 19513 19505 19371 19544 19546
+ 1 19508
= 19509 19548
= 19507 1
* 1 19471
+ 52 19551
* 5 19474
+ 16750 19553
= 19554 1
+ 1 19551
+ 5 19553
= 19557 8
* 5 19523
+ 19376 59
= 19559 19560
spec 73 11616 6632
spec 19561 501 19562
refl 19556
law 19564
subst 19558 19551 19478 19563 19565
+ 1 19553
= 19554 19567
refl 19552
law 19569
subst 19568 52 1 16755 19570
subst 19555 19556 19479 19566 19571
* 5 246
+ 16750 59
= 19573 19574
spec 73 51 6632
spec 19575 19471 19576
subst 19550 19552 19479 19572 19577
refl 19506
law 19579
subst 19549 19504 19479 19578 19580
subst 19510 19511 19480 19547 19581
* 10704 1
+ 59 70
= 19583 19584
spec 79 5 11196
spec 19585 19472 19586
subst 19477 19506 19480 19582 19587
subst 19477 19480 19374 19503 19588
* 13 6499
* 10704 18054
= 19591 19583
= 18054 1
+ 19471 51
+ 19474 51
= 19595 1
+ 51 501
+ 11616 19597
+ 11686 246
+ 51 19523
= 19599 19600
+ 19412 8
+ 19412 1
+ 5 19603
= 19602 19604
all 19605
spec 34 11616 2508
spec 19606 51 19607
spec 19601 501 19608
+ 11616 4006
+ 11686 5494
= 19611 19523
= 5522 5485
spec 15 501 2508
spec 19613 51 19614
refl 19610
law 19616
subst 19612 4006 19597 19615 19617
+ 19474 1
+ 11686 5522
= 19619 19620
+ 19412 5
+ 19622 1
= 19623 19602
all 19624
spec 23 11616 2508
spec 19625 501 19626
spec 19621 51 19627
subst 19596 19610 19598 19618 19628
subst 19596 19598 19472 19609 19629
s 19471
= 1 19595
+ 19471 0
s 19633
+ 19474 0
s 19635
= 19636 208
add0 19471
law 19638
refl 19634
law 19640
subst 19637 19633 19471 19639 19641
addS 19471 0
law 19643
subst 19596 19634 19631 19642 19644
refl 19594
law 19646
subst 19632 19594 19631 19645 19647
= 18054 208
= 18053 1
* 10764 501
* 19597 758
= 19652 1
+ 501 11616
spec 19613 11616 19614
+ 9243 11616
+ 5588 11686
+ 1 11686
= 19657 19658
refl 19656
law 19660
subst 19659 9243 501 9330 19661
* 19597 1
+ 55 595
= 19663 19664
spec 3352 142 3353
spec 19665 501 19666
subst 19653 19656 19654 19662 19667
subst 19653 19654 19471 19655 19668
= 18053 9342
= 502 1
spec 10184 51 10185
= 1 4006
= 4006 1
+ 501 0
s 19675
= 19676 208
add0 142
law 19678
refl 10774
law 19680
subst 19677 10773 142 19679 19681
addS 142 0
law 19683
subst 19674 10774 499 19682 19684
refl 3928
law 19686
subst 19673 3928 499 19685 19687
subst 19671 3928 10764 19672 19688
refl 6498
law 19690
subst 19670 499 10764 19689 19691
subst 19650 19651 19471 19669 19692
refl 6499
law 19694
subst 19649 6498 19471 19693 19695
subst 19593 19631 19594 19648 19696
subst 19593 19594 19472 19630 19697
refl 19590
law 19699
subst 19592 6499 19472 19698 19700
= 19340 18059
refl 19336
law 19703
subst 19702 8 13 16509 19704
subst 19470 19590 19473 19701 19705
subst 19470 19473 19374 19589 19706
refl 19337
law 19708
subst 19469 19336 19374 19707 19709
subst 19369 19375 19367 19468 19710
subst 19368 19337 19367 19711 19709
+ 19364 19479
+ 10175 142
+ 19377 19714
+ 17 19715
+ 19716 19482
= 19717 1
+ 2517 19363
+ 19360 19719
+ 1 19720
+ 5 19721
+ 10083 19715
+ 19376 19723
+ 5 19724
+ 17 19725
= 19726 1
+ 5 19720
+ 1 19728
+ 17 19724
+ 5 19730
= 19731 8
= 19730 1
+ 5 19719
+ 19360 19734
+ 17 19723
+ 19376 19736
= 19737 19395
+ 17 10088
+ 10083 25
= 19739 19740
spec 4505 2517 4506
spec 19741 19363 19742
refl 19735
law 19744
subst 19738 19734 19365 19743 19745
+ 17 19395
+ 19376 25
= 19747 19748
spec 4505 19360 4506
spec 19749 19719 19750
subst 19733 19735 19366 19746 19751
refl 19729
law 19753
subst 19732 19728 19366 19752 19754
spec 4505 1 4506
spec 32 19720 19756
subst 19727 19729 19367 19755 19757
+ 19363 19479
+ 5 19759
+ 19715 19482
+ 17 19761
= 19762 25
= 19761 1
+ 2517 19362
+ 19360 19765
+ 1 19766
+ 19361 19767
+ 10083 19714
+ 19376 19769
+ 5 19770
+ 19377 19771
= 19772 1
+ 19361 19766
+ 1 19774
+ 19377 19770
+ 5 19776
= 19777 8
= 19776 1
+ 19361 19765
+ 19360 19780
+ 19377 19769
+ 19376 19782
= 19783 19395
+ 19377 10088
+ 19377 1
+ 10083 19786
= 19785 19787
+ 19413 1
+ 5 19789
= 19416 19790
all 19791
spec 34 19361 2508
spec 19792 2517 19793
spec 19788 19362 19794
refl 19781
law 19796
subst 19784 19780 19719 19795 19797
+ 19377 19395
+ 19376 19786
= 19799 19800
spec 19792 19360 19793
spec 19801 19765 19802
subst 19779 19781 19720 19798 19803
refl 19775
law 19805
subst 19778 19774 19720 19804 19806
+ 19377 8
+ 5 19786
= 19808 19809
spec 19792 1 19793
spec 19810 19766 19811
subst 19773 19775 19721 19807 19812
+ 19362 19479
+ 19361 19814
+ 19714 19482
+ 19377 19816
= 19817 19786
= 19816 1
+ 19360 10086
+ 1 19820
+ 10170 19821
+ 19376 10131
+ 5 19823
+ 10175 19824
= 19825 1
+ 10170 19820
+ 1 19827
+ 10175 19823
+ 5 19829
= 19830 8
= 19829 1
+ 10170 10086
+ 19360 19833
+ 10175 10131
+ 19376 19835
= 19836 19395
+ 10175 10088
+ 10083 10181
= 19838 19839
+ 10193 1
+ 5 19841
= 10196 19842
all 19843
spec 34 10170 2508
spec 19844 2517 19845
spec 19840 127 19846
refl 19834
law 19848
subst 19837 19833 19765 19847 19849
+ 10175 19395
+ 19376 10181
= 19851 19852
spec 19844 19360 19845
spec 19853 10086 19854
subst 19832 19834 19766 19850 19855
refl 19828
law 19857
subst 19831 19827 19766 19856 19858
+ 10175 8
+ 5 10181
= 19860 19861
spec 19844 1 19845
spec 19862 19820 19863
subst 19826 19828 19767 19859 19864
+ 127 19479
+ 10170 19866
+ 142 19482
+ 10175 19868
= 19869 10181
= 19868 1
+ 127 19478
+ 1 19872
+ 142 19481
+ 5 19874
= 19875 8
= 19874 1
+ 19360 10094
+ 19376 10096
= 19879 19395
refl 19878
law 19881
subst 19880 10094 10086 10102 19882
+ 142 19395
+ 19376 143
= 19884 19885
spec 10736 19360 10737
spec 19886 2517 19887
subst 19877 19878 19820 19883 19888
refl 19873
law 19890
subst 19876 19872 19820 19889 19891
spec 10736 1 10737
spec 3289 19478 19893
subst 19871 19873 19821 19892 19894
refl 19867
law 19896
subst 19870 19866 19821 19895 19897
+ 19714 1
+ 10175 143
= 19899 19900
spec 10198 127 10199
spec 19901 19479 19902
subst 19819 19867 19822 19898 19903
subst 19819 19822 19767 19865 19904
refl 19815
law 19906
subst 19818 19814 19767 19905 19907
+ 19715 1
+ 19377 19899
= 19909 19910
spec 19418 19362 19419
spec 19911 19479 19912
subst 19764 19815 19768 19908 19913
subst 19764 19768 19721 19813 19914
refl 19760
law 19916
subst 19763 19759 19721 19915 19917
+ 19716 1
+ 17 19909
= 19919 19920
spec 19429 19363 19430
spec 19921 19479 19922
subst 19718 19760 19722 19918 19923
subst 19718 19722 19367 19758 19924
+ 19364 18516
+ 19716 19352
= 19927 19919
= 19352 1
* 19472 1
* 19475 5
= 19931 1
* 19471 1
+ 55 19933
* 19474 5
+ 2686 19935
= 19936 1
+ 1 19933
+ 5 19935
= 19939 8
= 19935 1
+ 11905 595
* 11686 5
+ 19943 759
= 19944 1
+ 19360 595
+ 19376 759
= 19947 19395
refl 19946
law 19949
subst 19948 595 2517 10117 19950
= 19944 10121
= 19943 1
* 142 2517
* 501 10083
= 19955 1
* 2469 501
* 10170 1
* 5 595
= 19958 19959
spec 85 142 11975
spec 19960 501 19961
* 474 501
* 592 758
= 19964 9342
spec 11854 1 11855
refl 19963
law 19967
subst 19965 474 2469 19966 19968
= 1 19964
spec 12078 1 12079
spec 11890 501 19971
subst 19970 19963 19954 19972 19968
subst 19956 19963 19957 19969 19973
subst 19956 19957 19360 19962 19974
* 501 759
= 19976 595
refl 11906
law 19978
subst 19977 595 2517 10117 19979
* 11686 1
* 501 761
= 19981 19982
spec 12078 501 12079
spec 19983 1 19984
subst 19953 11906 19954 19980 19985
subst 19953 19954 19360 19975 19986
refl 19942
law 19988
subst 19952 11905 19360 19987 19989
subst 19945 19946 19478 19951 19990
* 19474 1
+ 19981 761
= 19992 19993
* 19622 1
* 19412 1
+ 19996 59
= 19995 19997
all 19998
spec 80 11616 2508
spec 19999 501 20000
spec 19994 1 20001
subst 19941 19942 19478 19991 20002
refl 19938
law 20004
subst 19940 19933 19478 20003 20005
+ 1 19935
= 19936 20007
refl 19934
law 20009
subst 20008 55 1 6674 20010
subst 19937 19938 19479 20006 20011
* 19475 1
+ 55 19992
= 20013 20014
spec 3352 19471 3353
spec 20015 1 20016
subst 19932 19934 19479 20012 20017
= 19352 64
subst 20019 6499 19472 19698 19355
subst 19929 19930 19479 20018 20020
refl 19926
law 20022
subst 19928 18516 19479 20021 20023
+ 1 19352
= 19358 20025
= 19349 1
= 19349 10099
= 19348 1
= 19348 70
refl 19343
law 20031
subst 20030 6499 19472 19698 20032
subst 20029 19505 19371 19544 20033
refl 19344
law 20035
subst 20028 19343 19371 20034 20036
subst 20027 19398 19364 19433 20037
+ 19344 18516
refl 20039
law 20040
subst 20026 19344 19364 20038 20041
subst 19359 19926 19713 20024 20042
subst 19359 19713 19367 19925 20043
subst 19359 19367 19337 19712 20044
subst 19351 18516 17 19357 20045
subst 19342 19344 758 19347 20046
mp 19338 19339 20047
intro 20048
mp 19335 2508 20049
intro 20050
gen 20051
mp 19329 2508 20052
intro 20053
dne 20054
mp 19326 2508 20055
intro 20056
gen 20057
mp 1322 19322 20058
intro 20059
dne 20060
mp 1336 19316 20061
intro 20062
intro 20063
intro 20064
gen 20065
gen 20066
gen 20067
gen 20068
gen 20069
mp 1346 19309 20070
intro 20071
* 1488 528
+ 127 20073
= 20074 1
* 1 11074
* 17 1580
* 1 20077
+ 17 2222
+ 5 20079
+ 20078 20080
+ 11958 20081
+ 20076 20082
+ 64 20083
* 5 528
+ 20085 127
* 20086 499
+ 20087 17
= 1 20088
= 20088 1
+ 20078 20079
+ 11958 20091
+ 20076 20092
+ 64 20093
+ 20094 5
* 5 2217
* 127 2321
* 5 20097
+ 127 11324
+ 20098 20099
+ 11858 20100
+ 20096 20101
+ 6855 20102
+ 20103 17
= 20104 1
+ 20093 5
+ 64 20106
+ 20102 17
+ 6855 20108
= 20109 6857
= 20108 1
+ 20092 5
+ 20076 20112
+ 20101 17
+ 20096 20114
+ 20096 1
= 20115 20116
= 20114 1
+ 20091 5
+ 11958 20119
+ 20100 17
+ 11858 20121
+ 11858 1
= 20122 20123
= 20121 1
+ 20079 5
+ 20078 20126
+ 20099 17
+ 20098 20128
+ 20098 1
= 20129 20130
= 20128 1
+ 17 16803
+ 127 25
+ 17 128
= 20134 20135
spec 3290 5 3291
spec 20136 2222 20137
+ 2222 5
+ 17 20139
+ 11324 17
+ 127 20141
= 20142 128
+ 11324 1
+ 1 11324
= 20144 20145
spec 15 2222 2508
spec 20146 5 20147
refl 20140
law 20149
subst 20143 20139 16803 20148 20150
+ 20099 1
+ 127 20144
= 20152 20153
spec 3426 2222 3427
spec 20154 5 20155
subst 20132 20140 20133 20151 20156
subst 20132 20133 20080 20138 20157
refl 20127
law 20159
subst 20131 20126 20080 20158 20160
+ 20100 1
+ 20098 20152
= 20162 20163
* 142 2418
* 17 20165
+ 20166 5
+ 20167 1
+ 20166 8
= 20168 20169
all 20170
spec 23 20078 2508
spec 20171 20079 20172
spec 20164 5 20173
subst 20125 20127 20081 20161 20174
refl 20120
law 20176
subst 20124 20119 20081 20175 20177
+ 20101 1
+ 11858 20162
= 20179 20180
* 17 11616
+ 20182 5
+ 20183 1
+ 20182 8
= 20184 20185
all 20186
spec 23 11958 2508
spec 20187 20091 20188
spec 20181 5 20189
subst 20118 20120 20082 20178 20190
refl 20113
law 20192
subst 20117 20112 20082 20191 20193
+ 20102 1
+ 20096 20179
= 20195 20196
* 17 11532
+ 20198 5
+ 20199 1
+ 20198 8
= 20200 20201
all 20202
spec 23 20076 2508
spec 20203 20092 20204
spec 20197 5 20205
subst 20111 20113 20083 20194 20206
refl 20107
law 20208
subst 20110 20106 20083 20207 20209
+ 20103 1
+ 6855 20195
= 20211 20212
+ 20139 1
+ 2222 8
= 20214 20215
all 20216
spec 23 64 2508
spec 20217 20093 20218
spec 20213 5 20219
subst 20105 20107 20084 20210 20220
= 20088 42
= 20087 1
+ 11958 17
+ 64 20224
* 20225 3273
+ 11858 127
+ 6855 20227
* 20228 10764
= 20229 1
+ 64 20076
+ 20231 20092
+ 6855 20096
+ 20233 1
+ 6855 20116
= 20234 20235
spec 20217 20076 20218
spec 20236 20092 20237
* 64 3273
* 20224 3273
+ 20239 20240
* 6855 10764
* 20227 10764
+ 20242 20243
= 20244 1
+ 20231 20240
+ 20233 20243
= 20247 20234
= 20243 1
+ 11958 20078
+ 20250 20079
+ 11858 20098
+ 20252 1
+ 11858 20130
= 20253 20254
spec 20187 20078 20188
spec 20255 20079 20256
* 11958 3273
* 17 3273
+ 20258 20259
* 11858 10764
* 127 10764
+ 20261 20262
= 20263 1
+ 20250 20259
+ 20252 20262
= 20266 20253
= 20262 1
+ 11380 2222
* 127 51
+ 20270 11324
= 20271 20145
refl 20269
law 20273
subst 20272 11380 17 11381 20274
* 127 246
+ 20270 340
= 20276 20277
spec 8509 51 8510
spec 20278 127 20279
subst 20268 20269 20079 20275 20280
refl 20265
law 20282
subst 20267 20259 20079 20281 20283
+ 1 20262
= 20263 20285
= 20261 1
* 11958 51
* 11958 127
+ 20288 20289
* 11858 51
* 11858 142
+ 20291 20292
= 20293 1
+ 11958 20289
+ 11858 20292
= 20296 20123
= 20292 1
* 2222 127
* 1 20299
* 11324 142
* 5 20301
= 20302 59
spec 12027 127 12028
refl 20300
law 20305
subst 20303 20299 20077 20304 20306
* 11858 1
* 5 12025
= 20308 20309
spec 85 2222 11975
spec 20310 127 20311
subst 20298 20300 20078 20307 20312
refl 20295
law 20314
subst 20297 20289 20078 20313 20315
+ 1 20292
= 20293 20317
spec 53 11958 2508
refl 20290
law 20320
subst 20318 20288 11958 20319 20321
subst 20294 20295 20250 20316 20322
* 11858 246
+ 20291 20308
= 20324 20325
* 20182 8
* 20182 5
* 20182 1
+ 20328 20329
= 20327 20330
all 20331
spec 74 11958 2508
spec 20332 51 20333
spec 20326 127 20334
subst 20287 20290 20250 20323 20335
refl 20260
law 20337
subst 20286 20258 20250 20336 20338
subst 20264 20265 20251 20284 20339
* 20227 1
+ 20308 340
= 20341 20342
* 20183 1
+ 20329 59
= 20344 20345
all 20346
spec 80 11958 2508
spec 20347 17 20348
spec 20343 3273 20349
subst 20249 20260 20251 20340 20350
subst 20249 20251 20092 20257 20351
refl 20246
law 20353
subst 20248 20240 20092 20352 20354
+ 1 20243
= 20244 20356
= 20242 1
* 64 51
* 64 127
+ 20359 20360
* 6855 51
* 6855 142
+ 20362 20363
= 20364 1
+ 64 20360
+ 6855 20363
= 20367 6857
* 6855 1
* 5 70
= 20369 20370
spec 85 5 11975
spec 20371 127 20372
refl 20366
law 20374
subst 20368 20360 20076 20373 20375
+ 1 20363
= 20364 20377
spec 53 64 2508
refl 20361
law 20380
subst 20378 20359 64 20379 20381
subst 20365 20366 20231 20376 20382
* 6855 246
+ 20362 20369
= 20384 20385
* 2222 8
* 2222 5
+ 20388 11997
= 20387 20389
all 20390
spec 74 64 2508
spec 20391 51 20392
spec 20386 127 20393
subst 20358 20361 20231 20383 20394
refl 20241
law 20396
subst 20357 20239 20231 20395 20397
subst 20245 20246 20232 20355 20398
* 20228 1
+ 20369 20341
= 20400 20401
* 20139 1
+ 11997 59
= 20403 20404
all 20405
spec 80 64 2508
spec 20406 20224 20407
spec 20402 3273 20408
subst 20230 20241 20232 20399 20409
subst 20230 20232 20094 20238 20410
* 20225 258
* 20228 499
= 20413 20400
refl 20412
law 20415
subst 20414 258 3273 10787 20416
* 1 499
= 20087 20418
= 20086 1
+ 64 11958
+ 20421 17
+ 6855 11858
+ 20423 1
+ 6855 20123
= 20424 20425
spec 20217 11958 20218
spec 20426 17 20427
= 20086 3363
= 20085 1
* 1 16803
* 5 25
+ 6855 59
= 20432 20433
spec 73 5 6632
spec 20434 2222 20435
= 20085 59
= 528 1
= 528 42
refl 1302
law 20440
subst 20439 306 2222 11967 20441
subst 20438 20139 16803 20148 20442
refl 1305
law 20444
subst 20437 1302 16803 20443 20445
subst 20430 20431 20421 20436 20446
refl 1306
law 20448
subst 20429 1305 20421 20447 20449
subst 20420 20422 20225 20428 20450
refl 1307
law 20452
subst 20419 1306 20225 20451 20453
subst 20223 20412 20226 20417 20454
subst 20223 20226 20094 20411 20455
refl 1308
law 20457
subst 20222 1307 20094 20456 20458
subst 20090 20095 20084 20221 20459
subst 20089 1308 20084 20460 20458
+ 20078 16803
+ 11958 20462
+ 20076 20463
+ 64 20464
+ 17 20465
+ 17 11324
+ 20098 20467
+ 11858 20468
+ 20096 20469
+ 6855 20470
+ 127 20471
= 20472 1
+ 17 20464
+ 64 20474
+ 127 20470
+ 6855 20476
= 20477 6857
= 20476 1
+ 17 20463
+ 20076 20480
+ 127 20469
+ 20096 20482
= 20483 20116
= 20482 1
+ 17 20462
+ 11958 20486
+ 127 20468
+ 11858 20488
= 20489 20123
= 20488 1
+ 20078 20133
+ 127 20467
+ 20098 20493
= 20494 20130
refl 20492
law 20496
subst 20495 20133 20080 20138 20497
+ 127 20130
+ 20098 128
= 20499 20500
spec 3290 20078 3291
spec 20501 16803 20502
subst 20491 20492 20081 20498 20503
refl 20487
law 20505
subst 20490 20486 20081 20504 20506
+ 127 20123
+ 11858 128
= 20508 20509
spec 3290 11958 3291
spec 20510 20462 20511
subst 20485 20487 20082 20507 20512
refl 20481
law 20514
subst 20484 20480 20082 20513 20515
+ 127 20116
+ 20096 128
= 20517 20518
spec 3290 20076 3291
spec 20519 20463 20520
subst 20479 20481 20083 20516 20521
refl 20475
law 20523
subst 20478 20474 20083 20522 20524
+ 127 6857
+ 6855 128
= 20526 20527
spec 3290 64 3291
spec 20528 20464 20529
subst 20473 20475 20084 20525 20530
= 20074 128
= 20073 1
+ 1 2491
+ 51 20534
* 20535 16803
+ 5 11574
+ 51 20537
* 20538 20467
= 20539 1
+ 20076 20250
+ 64 20541
+ 16803 20542
+ 20096 20252
+ 6855 20544
+ 20467 20545
= 20546 1
+ 20078 2222
+ 11958 20548
+ 20076 20549
+ 64 20550
+ 5 20551
+ 20098 11324
+ 11858 20553
+ 20096 20554
+ 6855 20555
+ 17 20556
= 20557 1
+ 5 20550
+ 64 20559
+ 17 20555
+ 6855 20561
= 20562 6857
= 20561 1
+ 5 20549
+ 20076 20565
+ 17 20554
+ 20096 20567
= 20568 20116
= 20567 1
+ 5 20548
+ 11958 20571
+ 17 20553
+ 11858 20573
= 20574 20123
+ 17 20130
+ 20098 25
= 20576 20577
spec 4505 20078 4506
spec 20578 2222 20579
refl 20572
law 20581
subst 20575 20571 20462 20580 20582
+ 17 20123
+ 11858 25
= 20584 20585
spec 4505 11958 4506
spec 20586 20548 20587
subst 20570 20572 20463 20583 20588
refl 20566
law 20590
subst 20569 20565 20463 20589 20591
+ 17 20116
+ 20096 25
= 20593 20594
spec 4505 20076 4506
spec 20595 20549 20596
subst 20564 20566 20464 20592 20597
refl 20560
law 20599
subst 20563 20559 20464 20598 20600
+ 17 6857
+ 6855 25
= 20602 20603
spec 4505 64 4506
spec 20604 20550 20605
subst 20558 20560 20465 20601 20606
+ 2222 20542
+ 5 20608
+ 11324 20545
+ 17 20610
= 20611 25
= 20610 1
+ 2222 20541
+ 64 20614
+ 11324 20544
+ 6855 20616
= 20617 6857
= 20616 1
+ 2222 20250
+ 20076 20620
+ 11324 20252
+ 20096 20622
= 20623 20116
= 20622 1
+ 2222 20078
+ 11958 20626
+ 11324 20098
+ 11858 20628
= 20629 20123
spec 20146 20078 20147
refl 20627
law 20632
subst 20630 20626 20548 20631 20633
+ 11324 20123
+ 11858 20144
= 20635 20636
+ 11616 8
+ 11616 1
+ 5 20639
= 20638 20640
all 20641
spec 34 2222 2508
spec 20642 11958 20643
spec 20637 20078 20644
subst 20625 20627 20549 20634 20645
refl 20621
law 20647
subst 20624 20620 20549 20646 20648
+ 11324 20116
+ 20096 20144
= 20650 20651
spec 20642 20076 20643
spec 20652 20250 20653
subst 20619 20621 20550 20649 20654
refl 20615
law 20656
subst 20618 20614 20550 20655 20657
+ 11324 6857
+ 6855 20144
= 20659 20660
spec 20642 64 20643
spec 20661 20541 20662
subst 20613 20615 20551 20658 20663
refl 20609
law 20665
subst 20612 20608 20551 20664 20666
+ 20467 1
+ 17 20144
= 20668 20669
spec 19429 2222 19430
spec 20670 20542 20671
subst 20547 20609 20552 20667 20672
subst 20547 20552 20465 20607 20673
* 51 16803
* 20534 16803
+ 20675 20676
* 51 20467
* 20537 20467
+ 20678 20679
= 20680 1
+ 16803 20676
+ 20467 20679
= 20683 20668
= 20679 1
+ 20076 20078
+ 20421 20686
+ 20096 20098
+ 20423 20688
= 20689 1
+ 11958 20686
+ 64 20691
+ 11858 20688
+ 6855 20693
= 20694 6857
+ 11858 20116
+ 20096 20123
= 20696 20697
+ 20182 1
+ 5 20699
= 20185 20700
all 20701
spec 34 11958 2508
spec 20702 20076 20703
spec 20698 20078 20704
refl 20692
law 20706
subst 20695 20691 20541 20705 20707
spec 20426 20686 20427
subst 20690 20692 20542 20708 20709
* 2491 16803
+ 20431 20711
* 5 20467
* 11574 20467
+ 20713 20714
= 20715 1
+ 20421 20711
+ 20423 20714
= 20718 20424
= 20714 1
* 2491 5
* 2491 2222
+ 20721 20722
* 11574 17
* 11574 11324
+ 20724 20725
= 20726 1
+ 20076 20722
+ 20096 20725
= 20729 20116
= 20725 1
* 127 2222
* 1 20732
* 142 11324
* 5 20734
= 20735 59
= 20734 1
* 306 127
* 527 142
= 20739 2469
refl 20738
law 20741
subst 20740 306 2222 11967 20742
= 1 20739
* 142 340
= 11945 20745
spec 11891 17 11892
spec 20746 127 20747
subst 20744 20738 20732 20748 20742
subst 20737 20738 20299 20743 20749
subst 20737 20299 20077 20304 20750
refl 20733
law 20752
subst 20736 20732 20077 20751 20753
spec 11974 2222 11976
subst 20731 20733 20078 20754 20755
refl 20728
law 20757
subst 20730 20722 20078 20756 20758
+ 1 20725
= 20726 20760
= 20724 1
* 1 163
* 5 161
= 20764 59
refl 20763
law 20766
subst 20765 163 11074 11881 20767
spec 11974 5 11976
subst 20762 20763 20076 20768 20769
refl 20723
law 20771
subst 20761 20721 20076 20770 20772
subst 20727 20728 20686 20759 20773
* 11574 25
+ 20724 11972
= 20775 20776
* 2212 8
* 2212 5
* 2212 1
+ 20779 20780
= 20778 20781
all 20782
spec 74 2491 2508
spec 20783 5 20784
spec 20777 2222 20785
subst 20720 20723 20686 20774 20786
refl 20717
law 20788
subst 20719 20711 20686 20787 20789
+ 1 20714
= 20715 20791
refl 20712
law 20793
subst 20792 20431 20421 20436 20794
subst 20716 20717 20687 20790 20795
* 20537 1
+ 59 11972
= 20797 20798
spec 79 2491 11196
spec 20799 16803 20800
subst 20685 20712 20687 20796 20801
subst 20685 20687 20542 20710 20802
refl 20682
law 20804
subst 20684 20676 20542 20803 20805
+ 1 20679
= 20680 20807
= 20678 1
* 51 2222
+ 2686 20810
* 51 11324
+ 3317 20812
= 20813 1
+ 5 20810
+ 17 20812
= 20816 25
spec 56 2222 2508
refl 20815
law 20819
subst 20817 20810 2222 20818 20820
+ 1 20812
= 20813 20822
spec 56 5 2508
refl 20811
law 20825
subst 20823 2686 5 20824 20826
subst 20814 20815 16803 20821 20827
* 51 25
+ 3317 55
= 20829 20830
spec 2689 5 2690
spec 20831 2222 20832
subst 20809 20811 16803 20828 20833
refl 20677
law 20835
subst 20808 20675 16803 20834 20836
subst 20681 20682 20543 20806 20837
* 20538 1
+ 55 20797
= 20839 20840
spec 3352 20534 3353
spec 20841 16803 20842
subst 20540 20677 20543 20838 20843
subst 20540 20543 20465 20674 20844
* 20535 1302
* 20538 528
= 20847 20839
refl 20846
law 20849
subst 20848 1302 16803 20443 20850
* 1 528
= 20073 20852
= 1488 1
+ 20534 51
+ 20537 51
= 20856 1
+ 51 2491
+ 1 20858
spec 4300 2491 4302
+ 2491 51
+ 1 20861
+ 11574 51
+ 5 20863
= 20864 8
+ 11574 1
+ 1 11574
= 20866 20867
spec 15 2491 2508
spec 20868 51 20869
refl 20862
law 20871
subst 20865 20861 20858 20870 20872
+ 20537 1
+ 5 20866
= 20874 20875
spec 22 2491 19465
spec 20876 51 20877
subst 20857 20862 20859 20873 20878
subst 20857 20859 20535 20860 20879
s 20534
= 1 20856
+ 20534 0
s 20883
+ 20537 0
s 20885
= 20886 208
add0 20534
law 20888
refl 20884
law 20890
subst 20887 20883 20534 20889 20891
addS 20534 0
law 20893
subst 20857 20884 20881 20892 20894
refl 20855
law 20896
subst 20882 20855 20881 20895 20897
= 1488 208
= 507 1
* 3273 1
* 10764 5
= 20902 1
+ 55 340
+ 2686 472
= 20905 1
+ 1 340
+ 5 472
= 20908 8
refl 20907
law 20910
subst 20909 340 2491 11981 20911
+ 1 472
= 20905 20913
refl 20904
law 20915
subst 20914 55 1 6674 20916
subst 20906 20907 20534 20912 20917
* 10764 1
+ 55 474
= 20919 20920
spec 3352 127 3353
spec 20921 1 20922
subst 20903 20904 20534 20918 20923
= 507 64
refl 263
law 20926
subst 20925 258 3273 10787 20927
subst 20900 20901 20534 20924 20928
refl 1301
law 20930
subst 20899 263 20534 20929 20931
subst 20854 20881 20855 20898 20932
subst 20854 20855 20535 20880 20933
refl 1303
law 20935
subst 20853 1301 20535 20934 20936
subst 20533 20846 20536 20851 20937
subst 20533 20536 20465 20845 20938
refl 1304
law 20940
subst 20532 1303 20465 20939 20941
subst 20075 20466 20084 20531 20942
subst 20075 20084 1308 20461 20943
gen 20944
gen 20945
gen 20946
gen 20947
mp 1313 20072 20948
intro 20949
imp 280 18894
all 20951
imp 20952 89
all 20953
imp 20954 89
imp 219 20955
all 20956
spec 20956 1 2508
mp 107 20958 10026
intro 20959
imp 262 18894
all 20961
imp 20962 89
all 20963
imp 20964 89
imp 363 20965
imp 20956 20966
all 20967
imp 13301 1291
all 20969
imp 20970 89
all 20971
imp 20972 89
imp 112 20973
ind 20956
* 6 127
s 20976
* 20977 1
* 1177 0
s 20979
= 20978 20980
imp 20981 89
all 20982
imp 20983 89
imp 13301 20984
all 20985
spec 20971 0 2508
mp 13301 13350 2508
mp 112 20988 4935
mp 195 10629 20989
intro 20990
dne 20991
intro 20992
gen 20993
mp 20986 20987 20994
intro 20995
intro 20996
mp 20974 20975 20997
spec 16363 5 16364
mp 117 20999 16366
mp 363 21000 2508
mp 219 2508 21001
* 18054 17
s 21003
= 18904 21004
imp 21005 89
all 21006
imp 21007 89
imp 1897 21008
all 21009
imp 21010 89
all 21011
imp 21012 89
* 1249 5
= 21014 19110
imp 21015 89
all 21016
imp 21017 89
imp 21018 89
all 21019
* 1362 5
= 21021 19121
imp 21022 89
all 21023
imp 21024 89
imp 21025 89
all 21026
imp 21027 89
imp 305 21028
imp 19049 21029
imp 18052 21030
imp 728 21031
imp 17691 10374
imp 250 21033
all 21034
* 1507 5
s 19146
= 21036 21037
imp 21038 89
all 21039
imp 21040 89
imp 21041 89
all 21042
imp 21043 89
imp 363 21044
imp 12205 21045
imp 21035 21046
imp 12295 21047
all 21048
imp 1233 6176
imp 250 21050
all 21051
* 1540 5
* 13652 1
s 21054
= 21053 21055
imp 21056 89
all 21057
imp 21058 89
imp 21059 89
all 21060
imp 21061 89
imp 363 21062
imp 1244 21063
imp 21052 21064
imp 12333 21065
all 21066
all 21067
spec 1265 127 2508
spec 21068 17 21069
spec 21049 17 21070
spec 21032 5 21071
mp 1229 21072 2508
mp 1240 21073 2508
spec 107 17 2508
mp 12108 21074 21075
mp 666 21076 2508
* 19249 17
s 21078
= 19277 21079
imp 21080 89
all 21081
imp 21082 89
imp 14450 21083
all 21084
imp 21085 89
all 21086
imp 21087 89
* 18282 1
* 18310 17
s 21090
= 21089 21091
imp 21092 89
all 21093
imp 21094 89
imp 2016 21095
all 21096
imp 21097 89
all 21098
imp 21099 89
* 142 21079
+ 21101 17
* 19249 21102
s 21103
= 19277 21104
imp 21105 89
all 21106
imp 21107 89
imp 14450 21108
all 21109
* 17 19110
+ 21111 1
spec 21098 21112 2508
* 1540 1
= 21114 5
imp 21115 89
all 21116
imp 21117 89
s 19352
* 18953 21119
* 127 21119
+ 21121 5
* 18054 21122
s 21123
= 1 21104
* 19249 1
s 21126
* 142 21127
+ 21128 1
* 19249 21129
s 21130
* 19251 21127
= 21131 21132
* 18310 1
s 21134
* 5 21135
+ 21136 1
* 18310 21137
s 21138
* 18310 5
s 21140
* 21141 21135
= 21139 21142
all 21143
spec 1276 18054 2508
spec 21144 127 21145
spec 21133 5 21146
refl 21124
law 21148
subst 21125 21124 21120 21147 21149
* 19251 21079
= 19277 21151
imp 21152 89
all 21153
imp 21154 89
* 18310 501
s 21156
= 21114 21157
imp 21158 89
all 21159
imp 21160 89
* 21157 5
= 21114 21162
imp 21163 89
all 21164
imp 21165 89
imp 21161 21166
= 19201 17
imp 21168 89
all 21169
imp 21170 89
= 19201 69
imp 21172 89
all 21173
imp 21174 89
imp 21171 21175
all 21176
* 208 758
s 21178
spec 1156 21179 2508
spec 21177 18953 21180
spec 21167 21119 21181
= 21089 21157
imp 21183 89
all 21184
imp 21185 89
imp 2040 21186
spec 21187 1 2508
spec 225 1 2508
spec 224 142 21189
mp 14450 14451 2508
mp 14349 21190 21191
mp 1945 21192 2508
mp 536 21188 21193
mp 19281 21182 21194
mp 21155 2508 21195
intro 21196
* 18310 127
s 21198
* 21157 21199
= 21089 21200
imp 21201 89
all 21202
imp 21203 89
subst 386 1 142 2508 2627
* 1630 1512
s 21206
* 21207 1
= 21208 5
imp 21209 89
all 21210
imp 21211 89
* 21119 18953
= 1 21151
* 19251 1
* 1 19251
= 21215 21216
spec 66 18953 2508
spec 21217 21119 21218
refl 21120
law 21220
subst 21214 21120 21213 21219 21221
* 17383 1
= 21223 21079
imp 21224 89
all 21225
imp 21226 89
= 21208 21199
imp 21228 89
all 21229
imp 21230 89
* 21199 5
= 21208 21232
imp 21233 89
all 21234
imp 21235 89
imp 21231 21236
* 3533 1545
s 21238
* 21239 1
= 21240 17
imp 21241 89
all 21242
imp 21243 89
= 21240 69
imp 21245 89
all 21246
imp 21247 89
imp 21244 21248
all 21249
spec 1156 17354 2508
spec 21250 21119 21251
spec 21237 18953 21252
* 17354 17
= 21254 21119
spec 21225 17 2508
mp 21255 21256 2508
intro 21257
mp 21227 21253 21258
subst 21212 21213 21120 21222 21259
subst 21204 142 1 21205 21260
mp 21155 2508 21261
intro 21262
mp 1945 21197 21263
intro 21264
dne 21265
subst 21118 21120 21124 21150 21266
intro 21267
gen 21268
mp 21110 21113 21269
intro 21270
mp 21100 2508 21271
intro 21272
gen 21273
mp 21017 2508 21274
intro 21275
dne 21276
mp 21088 2508 21277
intro 21278
gen 21279
mp 21020 21077 21280
intro 21281
dne 21282
mp 21013 2508 21283
intro 21284
gen 21285
mp 20954 21002 21286
intro 21287
dne 21288
intro 21289
intro 21290
gen 21291
mp 20968 20998 21292
mp 20957 20960 21293
intro 21294
intro 21295
gen 21296
gen 21297
mp 1300 20950 21298
intro 21299
* 17 2392
+ 21301 5
* 127 21302
s 21303
= 21304 1
* 5 1068
* 1 21306
+ 2578 6855
+ 21307 21308
+ 51 21309
s 306
* 21311 2392
= 1 21312
= 21312 1
+ 51 6855
+ 51 2578
* 21315 21316
+ 51 2222
+ 51 11074
* 21318 21319
= 21320 1
+ 21307 6855
+ 21316 21322
* 5 20077
+ 21324 2222
+ 21319 21325
= 21326 1
+ 2578 21322
+ 51 21328
+ 11074 21325
+ 51 21330
= 21331 246
+ 21324 1
+ 11074 21333
+ 21324 11089
= 21334 21335
+ 2217 8
+ 2217 1
+ 5 21338
= 21337 21339
all 21340
spec 34 2578 2508
spec 21341 21307 21342
spec 21336 6855 21343
refl 21329
law 21345
subst 21332 21328 21309 21344 21346
+ 21319 1
+ 51 11089
= 21348 21349
spec 3303 2578 3304
spec 21350 21322 21351
subst 21327 21329 21310 21347 21352
* 51 21316
* 6855 21316
+ 21354 21355
* 51 21319
* 2222 21319
+ 21357 21358
= 21359 1
+ 21316 21355
+ 21319 21358
= 21362 21348
= 21358 1
+ 6855 21307
spec 16817 21307 16818
* 6855 2578
+ 20362 21367
* 2222 51
* 2222 11074
+ 21369 21370
= 21371 1
+ 6855 21367
+ 2222 21370
= 21374 16815
= 21370 1
* 1 1068
* 5 21377
* 5 1580
* 17 21379
= 21380 1
* 64 1068
spec 20371 1068 20372
* 59 1068
* 69 1580
* 1 1580
= 21385 21386
refl 21384
law 21388
subst 21387 59 64 6877 21389
= 1 21385
spec 11873 1 11874
spec 84 1068 21392
subst 21391 21384 21378 21393 21389
subst 21381 21384 21382 21390 21394
subst 21381 21382 21307 21383 21395
* 17 2578
* 5 21397
* 127 11074
* 17 21399
= 21400 70
= 21399 1
* 2578 17
spec 12004 17 12005
* 70 17
* 163 127
= 21406 2491
refl 21405
law 21408
subst 21407 70 2578 11176 21409
= 1 21406
spec 11872 17 12015
subst 21411 21405 21397 21412 21409
subst 21402 21405 21403 21410 21413
subst 21402 21403 21377 21404 21414
refl 21398
law 21416
subst 21401 21397 21377 21415 21417
spec 13036 2578 13037
subst 21376 21398 21378 21418 21419
subst 21376 21378 21307 21396 21420
refl 21373
law 21422
subst 21375 21367 21307 21421 21423
+ 1 21370
= 21371 21425
spec 53 6855 2508
refl 21368
law 21428
subst 21426 20362 6855 21427 21429
subst 21372 21373 21365 21424 21430
* 2222 246
+ 21369 11997
= 21432 21433
* 11324 8
+ 11860 12025
= 21435 21436
all 21437
spec 74 6855 2508
spec 21438 51 21439
spec 21434 2578 21440
subst 21364 21368 21365 21431 21441
subst 21364 21365 21322 21366 21442
refl 21361
law 21444
subst 21363 21355 21322 21443 21445
+ 1 21358
= 21359 21447
= 21357 1
* 51 2578
+ 905 21450
* 51 11074
+ 905 21452
= 21453 1
+ 51 21450
+ 51 21452
= 21456 246
spec 56 2578 2508
refl 21455
law 21459
subst 21457 21450 2578 21458 21460
+ 1 21452
= 21453 21462
refl 21451
law 21464
subst 21463 905 51 2672 21465
subst 21454 21455 21316 21461 21466
spec 2684 2578 2691
subst 21449 21451 21316 21467 21468
refl 21356
law 21470
subst 21448 21354 21316 21469 21471
subst 21360 21361 21323 21446 21472
* 21318 1
+ 55 11997
= 21474 21475
spec 3352 6855 3353
spec 21476 21316 21477
subst 21321 21356 21323 21473 21478
subst 21321 21323 21310 21353 21479
* 21315 1267
* 21318 2392
= 21482 21474
= 2392 1
+ 2578 51
+ 1 11074
= 11089 21486
spec 15 2578 2508
spec 21487 51 21488
s 2578
+ 11074 51
= 1 21491
= 21491 1
+ 2578 0
s 21494
+ 11074 0
s 21496
= 21497 208
add0 2578
law 21499
refl 21495
law 21501
subst 21498 21494 2578 21500 21502
addS 2578 0
law 21504
subst 21493 21495 21490 21503 21505
refl 21485
law 21507
subst 21492 21485 21490 21506 21508
= 2392 208
refl 1267
law 21511
subst 21510 70 2578 11176 21512
subst 21484 21490 21485 21509 21513
subst 21484 21485 21316 21489 21514
refl 21481
law 21516
subst 21483 1267 21316 21515 21517
* 1 2392
= 21312 21519
= 21311 1
+ 6855 51
spec 16817 51 16818
s 6855
+ 2222 51
= 1 21525
= 21525 1
+ 6855 0
s 21528
+ 2222 0
s 21530
= 21531 208
add0 6855
law 21533
refl 21529
law 21535
subst 21532 21528 6855 21534 21536
addS 6855 0
law 21538
subst 21527 21529 21524 21537 21539
refl 21522
law 21541
subst 21526 21522 21524 21540 21542
= 21311 208
refl 1272
law 21545
subst 21544 69 6855 11352 21546
subst 21521 21524 21522 21543 21547
subst 21521 21522 21315 21523 21548
refl 1273
law 21550
subst 21520 1272 21315 21549 21551
subst 21314 21481 21317 21518 21552
subst 21314 21317 21310 21480 21553
subst 21313 1273 21310 21554 21551
+ 21309 51
+ 11074 2222
+ 21324 21557
+ 21558 51
= 21559 1
+ 51 21308
+ 21307 21561
+ 21324 246
+ 51 21333
= 21563 21564
* 17 20097
+ 21566 8
+ 21566 1
+ 5 21568
= 21567 21569
all 21570
spec 34 21307 2508
spec 21571 51 21572
spec 21565 21308 21573
+ 21308 51
+ 21307 21575
+ 21557 51
+ 21324 21577
= 21578 21333
= 21577 1
+ 2578 21315
+ 11074 246
= 21582 21349
spec 21341 51 21342
spec 21583 6855 21584
+ 2578 21522
+ 11074 21525
= 21587 11089
refl 21586
law 21589
subst 21588 21522 21315 21523 21590
+ 21557 1
+ 11074 16815
= 21592 21593
+ 2217 5
+ 21595 1
= 21596 21337
all 21597
spec 23 2578 2508
spec 21598 6855 21599
spec 21594 51 21600
subst 21580 21586 21581 21591 21601
subst 21580 21581 21561 21585 21602
refl 21576
law 21604
subst 21579 21575 21561 21603 21605
+ 21558 1
+ 21324 21592
= 21607 21608
+ 21566 5
+ 21610 1
= 21611 21567
all 21612
spec 23 21307 2508
spec 21613 21308 21614
spec 21609 51 21615
subst 21560 21576 21562 21606 21616
subst 21560 21562 21310 21574 21617
s 21309
= 1 21559
+ 21309 0
s 21621
+ 21558 0
s 21623
= 21624 208
add0 21309
law 21626
refl 21622
law 21628
subst 21625 21621 21309 21627 21629
addS 21309 0
law 21631
subst 21560 21622 21619 21630 21632
refl 21556
law 21634
subst 21620 21556 21619 21633 21635
= 21304 208
= 21303 1
* 1 6855
+ 21639 5
+ 1 21640
* 17 21641
* 5 2222
+ 21643 17
+ 5 21644
* 127 21645
= 21646 1
* 17 21640
+ 70 21648
* 127 21644
+ 163 21650
= 21651 1
+ 2578 21648
+ 11074 21650
= 21654 11089
= 21650 1
* 17 21639
+ 21657 69
* 127 21643
+ 21659 306
= 21660 1
+ 21307 69
+ 21324 306
= 21663 21333
refl 21662
law 21665
subst 21664 69 6855 11352 21666
+ 1 306
= 21660 21668
= 21659 1
* 17 6855
* 1 21671
* 5 20732
= 21673 59
= 20732 1
* 6855 17
spec 13036 17 13037
* 69 17
= 20738 2491
refl 21678
law 21680
subst 21679 69 6855 11352 21681
= 1 20738
spec 13046 17 13047
subst 21683 21678 21671 21684 21681
subst 21675 21678 21676 21682 21685
subst 21675 21676 21306 21677 21686
refl 21672
law 21688
subst 21674 21671 21306 21687 21689
* 2578 6855
spec 12004 6855 12005
* 70 6855
* 163 2222
= 21694 11958
refl 21693
law 21696
subst 21695 70 2578 11176 21697
= 1 21694
spec 11872 6855 12015
subst 21699 21693 21657 21700 21697
subst 21670 21693 21691 21698 21701
subst 21670 21691 21672 21692 21702
subst 21670 21672 21307 21690 21703
refl 21658
law 21705
subst 21669 21657 21307 21704 21706
subst 21661 21662 21322 21667 21707
+ 21643 1
* 127 21709
+ 21659 340
= 21710 21711
spec 8509 21639 8510
spec 21712 5 21713
subst 21656 21658 21322 21708 21714
refl 21653
law 21716
subst 21655 21648 21322 21715 21717
+ 1 21650
= 21651 21719
refl 21649
law 21721
subst 21720 70 2578 11176 21722
subst 21652 21653 21328 21718 21723
spec 6889 21640 11180
subst 21647 21649 21328 21724 21725
subst 21647 21328 21309 21344 21726
= 21303 340
= 21302 1
+ 21640 1
+ 21644 5
= 21731 1
+ 21639 13
+ 21643 8
+ 5 21709
= 21734 21735
* 17 11324
+ 21737 8
+ 21737 1
+ 5 21739
= 21738 21740
all 21741
spec 34 21639 2508
spec 21742 1 21743
spec 21736 5 21744
+ 21639 8
+ 21643 18
= 21747 21709
refl 21746
law 21749
subst 21748 8 13 16509 21750
+ 21644 1
+ 21643 25
= 21752 21753
+ 21737 5
+ 21755 1
= 21756 21738
all 21757
spec 23 21639 2508
spec 21758 5 21759
spec 21754 1 21760
subst 21732 21746 21733 21751 21761
subst 21732 21733 21641 21745 21762
= 21302 13
= 21301 1
* 5 21316
* 17 21319
= 21767 1
+ 5 21639
spec 16507 21639 16508
* 5 2578
+ 16750 21771
* 17 11074
+ 11380 21773
= 21774 1
+ 5 21771
+ 17 21773
= 21777 25
= 21773 1
* 64 17
spec 20371 17 20372
* 59 17
* 69 127
= 21783 2491
refl 21782
law 21785
subst 21784 59 64 6877 21786
= 1 21783
spec 84 17 21392
subst 21788 21782 21771 21789 21786
subst 21779 21782 21780 21787 21790
subst 21779 21780 21639 21781 21791
refl 21776
law 21793
subst 21778 21771 21639 21792 21794
+ 1 21773
= 21774 21796
refl 21772
law 21798
subst 21797 16750 5 19534 21799
subst 21775 21776 21769 21795 21800
spec 19541 2578 19542
subst 21768 21772 21769 21801 21802
subst 21768 21769 21640 21770 21803
= 21301 70
refl 1268
law 21806
subst 21805 1267 21316 21515 21807
subst 21765 21766 21640 21804 21808
refl 1269
law 21810
subst 21764 1268 21640 21809 21811
subst 21729 21730 21641 21763 21812
refl 1270
law 21814
subst 21728 1269 21641 21813 21815
subst 21638 21642 21309 21727 21816
refl 1271
law 21818
subst 21637 1270 21309 21817 21819
subst 21305 21619 21556 21636 21820
subst 21305 21556 21310 21618 21821
subst 21305 21310 1273 21555 21822
gen 21823
gen 21824
gen 21825
mp 1277 21300 21826
intro 21827
* 1929 5
* 17354 1
s 21830
= 21829 21831
imp 21832 89
all 21833
imp 21834 89
imp 21835 89
all 21836
imp 21837 89
= 58 501
imp 21839 89
all 21840
spec 18051 208 2508
spec 256 1 2508
mp 256 21842 21843
spec 12222 127 12223
+ 208 5
= 21846 17
spec 278 5 2508
+ 6 17
= 21849 1
+ 51 13
+ 183 5
= 1 21852
= 21852 1
+ 3271 5
= 21855 1
+ 51 18
= 21857 246
refl 3301
law 21859
subst 21858 8 13 16509 21860
+ 3271 1
= 21862 4500
spec 3303 5 3304
spec 21863 1 21864
subst 21856 3301 21851 21861 21865
= 21852 13
= 183 1
+ 5 51
spec 16507 51 16508
= 1 3362
= 3362 1
+ 5 0
s 21873
= 3371 208
add0 5
law 21876
refl 21874
law 21878
subst 21875 21873 5 21877 21879
addS 5 0
law 21881
subst 21872 21874 6 21880 21882
refl 21869
law 21884
subst 21871 21869 6 21883 21885
subst 21868 21869 3299 21870 21886
refl 7
law 21888
subst 21867 6 3299 21887 21889
subst 21854 3300 21851 21866 21890
subst 21853 7 21851 21891 21889
+ 246 5
spec 3303 1 3304
spec 3302 5 21894
= 21849 42
= 6 1
spec 15 1 2508
spec 14 51 21898
= 1 21869
= 21869 1
s 2651
= 21874 208
refl 21902
law 21904
subst 21903 2651 1 16762 21905
addS 1 0
law 21907
subst 21901 21902 208 21906 21908
refl 2700
law 21910
subst 21900 2700 208 21909 21911
subst 21897 2700 246 21899 21912
refl 21846
law 21914
subst 21896 208 246 21913 21915
subst 21850 21893 21851 21895 21916
subst 21850 21851 7 21892 21917
subst 21850 7 17 2508 21918
mp 21847 21848 21919
intro 21920
mp 280 21845 21921
mp 1845 21922 2508
mp 305 21844 21923
* 18185 5
s 21223
= 21925 21926
imp 21927 89
all 21928
imp 21929 89
imp 21930 89
all 21931
imp 21932 89
* 1929 1
* 1928 1928
* 1928 21935
s 21936
= 21934 21937
imp 21938 89
all 21939
= 246 1928
imp 21941 89
all 21942
imp 21943 89
spec 1217 1245 2508
= 246 507
imp 21946 89
all 21947
imp 21948 89
imp 250 21949
imp 19057 21950
spec 1148 183 2508
spec 21951 501 21952
mp 19053 21953 19088
mp 12295 21954 2508
mp 21944 21945 21955
* 15725 5
s 21208
= 21957 21958
imp 21959 89
all 21960
imp 21961 89
imp 21962 89
all 21963
imp 21964 89
* 499 18184
* 13607 21966
+ 21967 5
* 18185 21968
= 21969 21926
imp 21970 89
all 21971
imp 21972 89
* 258 5
* 258 1928
* 21974 21975
+ 21976 1
spec 21963 21977 2508
* 1929 21977
* 17354 21976
s 21980
= 21979 21981
spec 21971 21976 2508
= 21969 1
* 1929 21976
+ 21985 21934
* 18185 21967
+ 21987 21925
= 21988 1
+ 21985 21937
* 18184 18184
* 18184 21991
s 21992
+ 21987 21993
= 21994 1
* 1361 21976
s 21996
+ 21985 21997
* 1743 21967
s 21999
+ 21987 22000
= 22001 1
+ 1929 1361
* 22003 21976
s 22004
+ 18185 1743
* 22006 21967
s 22007
* 1 21967
s 22009
= 22008 22010
= 1 17383
= 17383 1
+ 258 183
* 22014 758
s 22015
+ 499 258
* 22017 1367
s 22018
= 22019 1
+ 1928 1361
s 22021
= 1 22006
+ 18185 1
+ 18184 1
s 22025
= 22024 22026
spec 11 1928 2508
spec 22027 1361 22028
refl 22003
law 22030
subst 22023 22003 22022 22029 22031
= 22019 208
* 22017 1
+ 510 263
= 22034 22035
* 10794 1
+ 18687 59
= 22037 22038
all 22039
spec 80 258 2508
spec 22040 183 22041
spec 22036 758 22042
refl 22016
law 22044
subst 22033 22015 22021 22043 22045
subst 22020 22022 22003 22032 22046
s 12917
= 17383 22048
+ 258 17
s 22050
= 1 22017
addS 258 17
law 22053
refl 22014
law 22055
subst 22052 22014 22051 22054 22056
= 502 208
+ 499 127
= 1 22059
refl 22050
law 22061
subst 22060 22050 142 2508 22062
refl 499
law 22064
subst 22058 142 22050 22063 22065
subst 19671 22051 22014 22057 22066
refl 17354
law 22068
subst 22049 499 22014 22067 22069
subst 22013 22016 22003 22047 22070
subst 22012 17354 22003 22071 22069
refl 22005
law 22073
subst 22011 22003 17354 22072 22074
+ 21985 21996
s 22076
+ 21987 21999
s 22078
= 22079 208
= 1 22007
* 22006 1
* 18185 1
* 1743 1
+ 22083 22084
= 22082 22085
+ 15725 5
* 22087 1
* 15725 1
+ 22089 59
= 22088 22090
all 22091
spec 80 1929 2508
spec 22092 1361 22093
spec 22086 21976 22094
refl 22004
law 22096
subst 22081 22004 22076 22095 22097
refl 22077
law 22099
subst 22080 22076 22004 22098 22100
addS 21985 21996
law 22102
subst 22002 22077 22005 22101 22103
subst 22002 22005 21981 22075 22104
+ 21987 208
= 21994 22106
= 1 21999
= 21999 1
* 183 21974
* 758 21975
* 22110 22111
* 1367 21966
* 1 22113
= 22114 21992
* 258 13607
= 1 22116
= 22116 1
* 183 5
* 258 22119
* 258 17
* 499 22121
= 22122 510
refl 22120
law 22124
subst 22123 22119 758 2508 22125
+ 21643 11074
+ 6855 22127
+ 5 22128
= 1 22122
= 22122 1
+ 5 6855
* 3273 22132
* 10764 20079
= 22134 1
+ 22132 22127
+ 20079 1
+ 17 16815
= 22137 22138
spec 19429 6855 19430
spec 22139 22127 22140
* 51 22132
* 127 22132
+ 22142 22143
* 51 20079
* 142 20079
+ 22145 22146
= 22147 1
+ 22132 22143
+ 20079 22146
= 22150 22137
= 22146 1
+ 11074 21643
+ 1 2217
= 21338 22154
spec 15 11074 2508
spec 22155 21643 22156
* 127 6855
+ 163 22158
* 142 2222
+ 161 22160
= 22161 1
+ 11074 22158
+ 2217 22160
= 22164 21338
= 22160 1
* 5 306
* 17 527
= 22168 70
refl 22167
law 22170
subst 22169 306 2222 11967 22171
* 11074 17
spec 11869 17 11875
* 163 17
* 161 127
= 22176 2491
refl 22175
law 22178
subst 22177 163 11074 11881 22179
= 1 22176
spec 11887 17 11893
subst 22181 22175 22158 22182 22179
subst 22166 22175 22173 22180 22183
subst 22166 22173 22167 22174 22184
subst 22166 22167 21643 22172 22185
refl 22163
law 22187
subst 22165 22158 21643 22186 22188
+ 1 22160
= 22161 22190
refl 22159
law 22192
subst 22191 163 11074 11881 22193
subst 22162 22163 22153 22189 22194
* 142 25
+ 161 474
= 22196 22197
spec 8973 5 8974
spec 22198 6855 22199
subst 22152 22159 22153 22195 22200
subst 22152 22153 22127 22157 22201
refl 22149
law 22203
subst 22151 22143 22127 22202 22204
+ 1 22146
= 22147 22206
= 22145 1
+ 2686 6929
+ 3317 20810
= 22210 1
+ 5 6929
+ 17 20810
= 22213 25
spec 56 6855 2508
refl 22212
law 22216
subst 22214 6929 6855 22215 22217
+ 1 20810
= 22210 22219
refl 22209
law 22221
subst 22220 2686 5 20824 22222
subst 22211 22212 22132 22218 22223
spec 20831 6855 20832
subst 22208 22209 22132 22224 22225
refl 22144
law 22227
subst 22207 22142 22132 22226 22228
subst 22148 22149 22136 22205 22229
spec 20921 22132 20922
subst 22135 22144 22136 22230 22231
subst 22135 22136 22129 22141 22232
* 3273 22119
* 10764 22121
= 22235 20919
= 22121 1
* 3271 5
* 3273 17
= 22239 1
+ 2686 69
+ 3317 306
= 22242 1
+ 5 69
+ 17 306
= 22245 25
refl 22244
law 22247
subst 22246 69 6855 11352 22248
= 22242 21668
refl 22241
law 22251
subst 22250 2686 5 20824 22252
subst 22243 22244 22132 22249 22253
= 20901 20904
spec 3352 17 3353
spec 22255 5 22256
subst 22240 22241 22132 22254 22257
= 22121 2578
refl 22119
law 22260
subst 22259 183 3271 3386 22261
subst 22237 22238 22132 22258 22262
refl 22234
law 22264
subst 22236 22119 22132 22263 22265
* 1 22121
= 22122 22267
subst 22268 258 3273 10787 22125
subst 22131 22234 22133 22266 22269
subst 22131 22133 22129 22233 22270
subst 22130 22120 22129 22271 22125
+ 5 11074
* 3271 22273
+ 17 2217
* 3273 22275
= 22276 1
+ 6855 21643
+ 22273 22278
+ 2222 21737
+ 22275 22280
= 22281 1
+ 11074 22278
+ 5 22283
+ 2217 22280
+ 17 22285
= 22286 25
= 22285 1
+ 6855 22153
+ 2217 21737
+ 2222 22290
= 22291 16815
refl 22289
law 22293
subst 22292 22153 22127 22157 22294
+ 2217 16815
+ 2222 21338
= 22296 22297
+ 11532 8
+ 11532 1
+ 5 22300
= 22299 22301
all 22302
spec 34 11074 2508
spec 22303 6855 22304
spec 22298 21643 22305
subst 22288 22289 22128 22295 22306
refl 22284
law 22308
subst 22287 22283 22128 22307 22309
+ 22275 1
+ 17 21338
= 22311 22312
spec 19429 11074 19430
spec 22313 22278 22314
subst 22282 22284 22129 22310 22315
* 51 22273
* 17 22273
+ 22317 22318
* 51 22275
* 127 22275
+ 22320 22321
= 22322 1
+ 22273 22318
+ 22275 22321
= 22325 22311
= 22321 1
+ 69 21773
* 127 2217
+ 306 22329
= 22330 1
+ 6855 21773
+ 2222 22329
= 22333 16815
= 22329 1
* 6855 127
spec 13036 127 13037
* 306 142
= 22338 2469
refl 21783
law 22340
subst 22339 69 6855 11352 22341
= 1 22338
spec 13046 127 13047
subst 22343 21783 21773 22344 22341
subst 22335 21783 22336 22342 22345
subst 22335 22336 21643 22337 22346
refl 22332
law 22348
subst 22334 21773 21643 22347 22349
+ 1 22329
= 22330 22351
refl 22328
law 22353
subst 22352 69 6855 11352 22354
subst 22331 22332 22278 22350 22355
* 127 25
+ 306 340
= 22357 22358
spec 8509 5 8510
spec 22359 11074 22360
subst 22327 22328 22278 22356 22361
refl 22324
law 22363
subst 22326 22318 22278 22362 22364
+ 1 22321
= 22322 22366
= 22320 1
+ 2686 21452
* 51 2217
+ 3317 22370
= 22371 1
+ 5 21452
+ 17 22370
= 22374 25
spec 56 11074 2508
refl 22373
law 22377
subst 22375 21452 11074 22376 22378
+ 1 22370
= 22371 22380
refl 22369
law 22382
subst 22381 2686 5 20824 22383
subst 22372 22373 22273 22379 22384
spec 20831 11074 20832
subst 22368 22369 22273 22385 22386
refl 22319
law 22388
subst 22367 22317 22273 22387 22389
subst 22323 22324 22279 22365 22390
spec 22255 22273 22256
subst 22277 22319 22279 22391 22392
subst 22277 22279 22129 22316 22393
* 3271 21974
* 3273 13607
= 22396 20901
= 13607 1
* 3273 5
* 10764 17
= 22400 1
+ 2686 163
+ 3317 161
= 22403 1
+ 5 163
+ 17 161
= 22406 25
refl 22405
law 22408
subst 22407 163 11074 11881 22409
+ 1 161
= 22403 22411
refl 22402
law 22413
subst 22412 2686 5 20824 22414
subst 22404 22405 22273 22410 22415
spec 20921 5 20922
subst 22401 22402 22273 22416 22417
= 13607 2578
refl 21974
law 22420
subst 22419 258 3273 10787 22421
subst 22398 22399 22273 22418 22422
refl 22395
law 22424
subst 22397 21974 22273 22423 22425
* 1 13607
= 22116 22427
refl 22110
law 22429
subst 22428 183 3271 3386 22430
subst 22118 22395 22274 22426 22431
subst 22118 22274 22129 22394 22432
subst 22118 22129 22120 22272 22433
subst 22118 22120 1928 22126 22434
subst 22117 22110 1928 22435 22430
* 18184 1
= 22437 21992
= 1 22113
= 22113 1
* 758 258
* 22441 1928
* 1367 499
* 22443 18184
* 1 18184
= 22444 22445
spec 12918 258 12919
refl 22442
law 22448
subst 22446 22441 1928 22447 22449
= 1 22444
* 22443 1
* 1367 510
= 22452 22453
spec 12945 258 12946
spec 22454 1928 22455
subst 22451 22442 22111 22456 22449
subst 22440 22442 21935 22450 22457
refl 22111
law 22459
subst 22439 22111 21935 22458 22460
refl 21936
law 22462
subst 22438 21935 22111 22461 22463
subst 22115 1928 22110 22436 22464
* 13607 1
* 1743 22466
* 22116 1599
= 22467 22468
* 14563 59
* 507 1637
= 22470 22471
all 22472
* 18683 59
* 17507 70
= 22474 22475
all 22476
all 22477
spec 1224 183 2508
spec 22478 758 22479
spec 22473 21974 22480
spec 22469 21975 22481
subst 22109 22112 21936 22465 22482
refl 21996
law 22484
subst 22108 21996 21936 22483 22485
refl 21990
law 22487
subst 22107 21936 21996 22486 22488
subst 21995 21998 21981 22105 22489
+ 21987 1
= 21988 22491
refl 21986
law 22493
subst 22492 21934 21937 2508 22494
subst 21989 21990 21981 22490 22495
+ 21967 1
* 18185 22497
+ 21987 22083
= 22498 22499
* 15725 8
+ 21957 22089
= 22501 22502
all 22503
spec 74 1929 2508
spec 22504 21976 22505
spec 22500 1 22506
subst 21984 21986 21981 22496 22507
mp 21982 21983 22508
intro 22509
mp 21973 21978 22510
intro 22511
mp 21965 2508 22512
intro 22513
gen 22514
mp 21940 21956 22515
intro 22516
dne 22517
mp 21933 2508 22518
intro 22519
gen 22520
mp 21841 21924 22521
intro 22522
dne 22523
mp 21838 2508 22524
intro 22525
gen 22526
mp 362 2508 22527
intro 22528
dne 22529
intro 22530
intro 22531
intro 22532
intro 22533
gen 22534
gen 22535
gen 22536
gen 22537
mp 1266 21828 22538
intro 22539
* 527 69
= 22541 1
* 127 83
* 127 69
* 142 22544
= 22545 1
* 127 20370
* 161 163
= 1 22548
spec 11887 70 11893
refl 1220
law 22551
subst 22549 1220 22547 22550 22552
= 22545 474
= 22544 1
* 17 163
= 1 22556
= 22556 1
= 22556 70
refl 20370
law 22560
subst 22559 70 2578 11176 22561
subst 22558 21771 21639 21792 22562
subst 22557 20370 21639 22563 22561
* 17 64
= 22158 1
= 22167 59
refl 6992
law 22568
subst 22567 69 6855 11352 22569
* 2578 5
spec 12004 5 12005
* 70 5
= 22175 2578
refl 22573
law 22575
subst 22574 70 2578 11176 22576
= 1 22175
spec 11872 5 12015
subst 22578 22573 22565 22579 22576
subst 22566 22573 22571 22577 22580
subst 22566 22571 6992 22572 22581
subst 22566 6992 21639 22570 22582
= 22544 340
refl 83
law 22585
subst 22584 59 64 6877 22586
subst 22555 22565 21639 22583 22587
subst 22555 21639 20370 22564 22588
refl 22543
law 22590
subst 22554 83 20370 22589 22591
subst 22546 22547 1220 22553 22592
spec 20746 59 20747
subst 22542 22543 1220 22593 22594
gen 22595
gen 22596
gen 22597
gen 22598
mp 1225 22540 22599
intro 22600
spec 251 1 2508
mp 250 22602 2508
* 183 1
* 17 1068
s 22605
= 22604 22606
imp 22607 89
all 22608
imp 22609 89
s 59
* 6 22611
= 22612 1212
spec 22608 22611 2508
s 64
* 208 22615
* 1 3122
s 22617
= 22616 22618
subst 358 5 208 2508 3757
s 6
* 6 5
s 22622
* 22621 22623
= 22624 1
+ 3122 22617
+ 3122 22626
+ 3122 22627
+ 1 22628
+ 1 22629
+ 1 22630
+ 51 22631
+ 51 22632
* 208 208
* 208 22634
s 22635
* 6 920
s 22637
= 1 22638
= 22638 1
+ 22632 51
+ 917 1211
+ 917 22642
+ 917 22643
+ 5 22644
+ 5 22645
+ 5 22646
+ 51 22647
+ 22648 51
= 22649 1
+ 22631 51
+ 51 22651
+ 22647 51
+ 51 22653
= 22654 246
= 22653 1
+ 51 22630
+ 1 22657
spec 4300 22630 4302
+ 22630 51
+ 1 22660
+ 22646 51
+ 5 22662
= 22663 8
= 22662 1
+ 51 22629
+ 1 22666
spec 4300 22629 4302
+ 22629 51
+ 1 22669
+ 22645 51
+ 5 22671
= 22672 8
= 22671 1
+ 51 22628
+ 1 22675
spec 4300 22628 4302
+ 22628 51
+ 1 22678
+ 22644 51
+ 5 22680
= 22681 8
= 22680 1
+ 51 22627
+ 3122 22684
spec 4031 22627 4037
+ 22627 51
+ 3122 22687
+ 22643 51
+ 917 22689
= 22690 926
= 22689 1
+ 51 22626
+ 3122 22693
spec 4031 22626 4037
+ 22626 51
+ 3122 22696
+ 22642 51
+ 917 22698
= 22699 926
= 22698 1
+ 51 22617
+ 3122 22702
spec 4031 22617 4037
+ 22617 51
+ 3122 22705
+ 1211 51
+ 917 22707
= 22708 926
+ 1211 1
+ 1 1211
= 22710 22711
spec 15 22617 2508
spec 22712 51 22713
refl 22706
law 22715
subst 22709 22705 22702 22714 22716
+ 22642 1
+ 917 22710
= 22718 22719
spec 4752 22617 4753
spec 22720 51 22721
subst 22701 22706 22703 22717 22722
subst 22701 22703 22693 22704 22723
refl 22697
law 22725
subst 22700 22696 22693 22724 22726
+ 22643 1
+ 917 22718
= 22728 22729
spec 4752 22626 4753
spec 22730 51 22731
subst 22692 22697 22694 22727 22732
subst 22692 22694 22684 22695 22733
refl 22688
law 22735
subst 22691 22687 22684 22734 22736
+ 22644 1
+ 917 22728
= 22738 22739
spec 4752 22627 4753
spec 22740 51 22741
subst 22683 22688 22685 22737 22742
subst 22683 22685 22675 22686 22743
refl 22679
law 22745
subst 22682 22678 22675 22744 22746
+ 22645 1
+ 5 22738
= 22748 22749
spec 22 22628 19465
spec 22750 51 22751
subst 22674 22679 22676 22747 22752
subst 22674 22676 22666 22677 22753
refl 22670
law 22755
subst 22673 22669 22666 22754 22756
+ 22646 1
+ 5 22748
= 22758 22759
spec 22 22629 19465
spec 22760 51 22761
subst 22665 22670 22667 22757 22762
subst 22665 22667 22657 22668 22763
refl 22661
law 22765
subst 22664 22660 22657 22764 22766
+ 22647 1
+ 5 22758
= 22768 22769
spec 22 22630 19465
spec 22770 51 22771
subst 22656 22661 22658 22767 22772
subst 22656 22658 22632 22659 22773
refl 22652
law 22775
subst 22655 22651 22632 22774 22776
+ 22648 1
+ 51 22768
= 22778 22779
spec 3303 22631 3304
spec 22780 51 22781
subst 22650 22652 22633 22777 22782
s 22632
= 1 22649
+ 22632 0
s 22786
+ 22648 0
s 22788
= 22789 208
add0 22632
law 22791
refl 22787
law 22793
subst 22790 22786 22632 22792 22794
addS 22632 0
law 22796
subst 22650 22787 22784 22795 22797
refl 22641
law 22799
subst 22785 22641 22784 22798 22800
= 22638 208
= 22637 1
+ 1 3122
+ 1 22804
+ 51 22805
* 246 22806
+ 5 917
+ 5 22808
+ 51 22809
* 3299 22810
= 22811 1
+ 1 22627
+ 22806 22813
+ 5 22643
+ 22810 22815
= 22816 1
+ 22805 22813
+ 51 22818
+ 22809 22815
+ 51 22820
= 22821 246
= 22820 1
+ 22804 22813
+ 1 22824
+ 22808 22815
+ 5 22826
= 22827 8
= 22826 1
+ 3122 22813
+ 1 22830
+ 917 22815
+ 5 22832
= 22833 8
+ 917 8
+ 5 926
= 22835 22836
spec 4035 1 4036
spec 22837 22627 22838
refl 22831
law 22840
subst 22834 22830 22629 22839 22841
+ 22808 1
= 22843 22836
spec 22 3122 19465
spec 22844 22813 22845
subst 22829 22831 22630 22842 22846
refl 22825
law 22848
subst 22828 22824 22630 22847 22849
+ 22809 1
+ 5 22843
= 22851 22852
spec 22 22804 19465
spec 22853 22813 22854
subst 22823 22825 22631 22850 22855
refl 22819
law 22857
subst 22822 22818 22631 22856 22858
+ 22810 1
+ 51 22851
= 22860 22861
spec 3303 22805 3304
spec 22862 22813 22863
subst 22817 22819 22632 22859 22864
* 51 22806
* 1 22806
+ 22866 22867
* 51 22810
* 5 22810
+ 22869 22870
= 22871 1
+ 22806 22867
+ 22810 22870
= 22874 22860
= 22870 1
* 1 22805
+ 52 22877
* 5 22809
+ 16750 22879
= 22880 1
+ 1 22877
+ 5 22879
= 22883 8
= 22879 1
* 1 22804
+ 3122 22886
* 5 22808
+ 917 22888
= 22889 926
spec 6631 3122 6633
refl 22887
law 22892
subst 22890 22886 22626 22891 22893
spec 6631 22804 6633
subst 22885 22887 22627 22894 22895
refl 22882
law 22897
subst 22884 22877 22627 22896 22898
+ 1 22879
= 22880 22900
refl 22878
law 22902
subst 22901 52 1 16755 22903
subst 22881 22882 22813 22899 22904
spec 19575 22805 19576
subst 22876 22878 22813 22905 22906
refl 22873
law 22908
subst 22875 22867 22813 22907 22909
+ 1 22870
= 22871 22911
= 22869 1
* 51 22805
+ 905 22914
* 51 22809
+ 905 22916
= 22917 1
+ 51 22914
+ 51 22916
= 22920 246
= 22916 1
* 51 22804
+ 55 22923
* 51 22808
+ 2686 22925
= 22926 1
+ 1 22923
+ 5 22925
= 22929 8
= 22925 1
* 51 3122
+ 55 22932
* 51 917
+ 2686 22934
= 22935 1
+ 1 22932
+ 5 22934
= 22938 8
spec 56 3122 2508
refl 22937
law 22941
subst 22939 22932 3122 22940 22942
+ 1 22934
= 22935 22944
refl 22933
law 22946
subst 22945 55 1 6674 22947
subst 22936 22937 22804 22943 22948
spec 2689 1 2690
spec 2688 3122 22950
subst 22931 22933 22804 22949 22951
refl 22928
law 22953
subst 22930 22923 22804 22952 22954
+ 1 22925
= 22926 22956
refl 22924
law 22958
subst 22957 55 1 6674 22959
subst 22927 22928 22805 22955 22960
spec 2688 22804 22950
subst 22922 22924 22805 22961 22962
refl 22919
law 22964
subst 22921 22914 22805 22963 22965
+ 1 22916
= 22917 22967
refl 22915
law 22969
subst 22968 905 51 2672 22970
subst 22918 22919 22806 22966 22971
spec 2684 22805 2691
subst 22913 22915 22806 22972 22973
refl 22868
law 22975
subst 22912 22866 22806 22974 22976
subst 22872 22873 22814 22910 22977
spec 3352 1 3353
spec 3351 22806 22979
subst 22812 22868 22814 22978 22980
subst 22812 22814 22632 22865 22981
* 246 22634
* 3299 920
= 22984 3349
= 920 1
* 246 246
* 3299 3299
= 22988 1
+ 246 22804
spec 3302 22804 21894
* 1 246
+ 2682 22992
* 51 3299
* 5 3299
+ 22994 22995
= 22996 1
+ 246 22992
+ 3299 22995
= 22999 3300
= 22995 1
+ 52 3122
+ 16750 917
= 23003 4062
refl 23002
law 23005
subst 23004 52 1 16755 23006
spec 19575 1 19576
subst 23001 23002 22804 23007 23008
refl 22998
law 23010
subst 23000 22992 22804 23009 23011
+ 1 22995
= 22996 23013
= 22994 1
+ 905 2686
= 23016 1
+ 51 55
+ 51 2686
= 23019 246
refl 23018
law 23021
subst 23020 55 1 6674 23022
= 23016 6678
refl 2683
law 23025
subst 23024 905 51 2672 23026
subst 23017 23018 246 23023 23027
spec 2684 1 2691
subst 23015 2683 246 23028 23029
refl 22993
law 23031
subst 23014 2682 246 23030 23032
subst 22997 22998 22990 23012 23033
spec 3351 246 22979
subst 22989 22993 22990 23034 23035
subst 22989 22990 22806 22991 23036
* 246 208
* 3299 6
= 23039 3349
refl 23038
law 23041
subst 23040 208 246 21913 23042
* 1 6
= 920 23044
refl 22634
law 23046
subst 23045 208 246 21913 23047
subst 22986 23038 22987 23043 23048
subst 22986 22987 22806 23037 23049
refl 22983
law 23051
subst 22985 22634 22806 23050 23052
* 1 920
= 22637 23054
refl 22635
law 23056
subst 23055 208 246 21913 23057
subst 22803 22983 22807 23053 23058
subst 22803 22807 22632 22982 23059
refl 22636
law 23061
subst 22802 22635 22632 23060 23062
subst 22640 22784 22641 22801 23063
subst 22640 22641 22633 22783 23064
subst 22639 22636 22633 23065 23062
+ 51 22804
* 6720 23067
+ 51 3299
+ 51 22808
* 23069 23070
= 23071 1
+ 1 22813
+ 51 23073
+ 23067 23074
+ 5 22815
+ 51 23076
+ 23070 23077
= 23078 1
+ 22804 23074
+ 51 23080
+ 22808 23077
+ 51 23082
= 23083 246
= 23082 1
+ 3122 23074
+ 1 23086
+ 917 23077
+ 5 23088
= 23089 8
= 23088 1
+ 3122 23073
+ 51 23092
+ 917 23076
+ 51 23094
= 23095 246
= 23094 1
spec 22837 22813 22838
subst 23097 22831 22630 22842 23098
refl 23093
law 23100
subst 23096 23092 22630 23099 23101
spec 4031 23073 4037
subst 23091 23093 22657 23102 23103
refl 23087
law 23105
subst 23090 23086 22657 23104 23106
spec 22844 23074 22845
subst 23085 23087 22658 23107 23108
subst 23085 22658 22632 22659 23109
refl 23081
law 23111
subst 23084 23080 22632 23110 23112
+ 23070 1
+ 51 22843
= 23114 23115
spec 3303 22804 3304
spec 23116 23074 23117
subst 23079 23081 22633 23113 23118
* 51 23067
* 246 23067
+ 23120 23121
* 51 23070
* 3299 23070
+ 23123 23124
= 23125 1
+ 23067 23121
+ 23070 23124
= 23128 23114
= 23124 1
+ 1 22626
+ 23067 23131
+ 5 22642
+ 23070 23133
= 23134 1
+ 22804 23131
+ 51 23136
+ 22808 23133
+ 51 23138
= 23139 246
= 23138 1
+ 3122 23131
+ 1 23142
+ 917 23133
+ 5 23144
= 23145 8
spec 22837 22626 22838
refl 23143
law 23148
subst 23146 23142 22813 23147 23149
spec 22844 23131 22845
subst 23141 23143 23073 23150 23151
refl 23137
law 23153
subst 23140 23136 23073 23152 23154
spec 23116 23131 23117
subst 23135 23137 23074 23155 23156
* 1 23067
+ 23120 23158
* 5 23070
+ 23123 23160
= 23161 1
+ 23067 23158
+ 23070 23160
= 23164 23114
= 23160 1
+ 52 22886
+ 16750 22888
= 23168 1
+ 1 22886
+ 5 22888
= 23171 8
refl 23170
law 23173
subst 23172 22886 22626 22891 23174
+ 1 22888
= 23168 23176
refl 23167
law 23178
subst 23177 52 1 16755 23179
subst 23169 23170 23131 23175 23180
spec 19575 22804 19576
subst 23166 23167 23131 23181 23182
refl 23163
law 23184
subst 23165 23158 23131 23183 23185
+ 1 23160
= 23161 23187
= 23123 1
+ 905 22923
+ 905 22925
= 23191 1
+ 51 22923
+ 51 22925
= 23194 246
refl 23193
law 23196
subst 23195 22923 22804 22952 23197
= 23191 22956
refl 23190
law 23200
subst 23199 905 51 2672 23201
subst 23192 23193 23067 23198 23202
spec 2684 22804 2691
subst 23189 23190 23067 23203 23204
refl 23159
law 23206
subst 23188 23120 23067 23205 23207
subst 23162 23163 23132 23186 23208
spec 3351 23067 22979
subst 23130 23159 23132 23209 23210
subst 23130 23132 23074 23157 23211
refl 23127
law 23213
subst 23129 23121 23074 23212 23214
+ 1 23124
= 23125 23216
refl 23122
law 23218
subst 23217 23120 23067 23205 23219
subst 23126 23127 23075 23215 23220
* 23069 1
+ 55 3349
= 23222 23223
spec 3352 246 3353
spec 23224 23067 23225
subst 23072 23122 23075 23221 23226
subst 23072 23075 22633 23119 23227
* 208 1
s 23229
* 6720 23230
* 23069 22623
= 23232 23222
= 22623 1
+ 22804 51
+ 22808 51
= 23236 1
+ 1 4045
spec 4300 3122 4302
+ 1 4017
+ 5 4020
= 23241 8
refl 23240
law 23243
subst 23242 4017 4045 4065 23244
spec 22844 51 22845
subst 23237 23240 23238 23245 23246
subst 23237 23238 23067 23239 23247
s 22804
= 1 23236
+ 22804 0
s 23251
+ 22808 0
s 23253
= 23254 208
add0 22804
law 23256
refl 23252
law 23258
subst 23255 23251 22804 23257 23259
addS 22804 0
law 23261
subst 23237 23252 23249 23260 23262
refl 23235
law 23264
subst 23250 23235 23249 23263 23265
= 22623 208
= 22622 1
* 246 1
* 3299 5
= 23270 1
+ 55 3122
+ 2686 917
= 23273 4062
refl 23272
law 23275
subst 23274 55 1 6674 23276
spec 3351 1 22979
subst 23271 23272 22804 23277 23278
= 22622 64
refl 23229
law 23281
subst 23280 208 246 21913 23282
subst 23268 23269 22804 23279 23283
refl 23230
law 23285
subst 23267 23229 22804 23284 23286
subst 23234 23249 23235 23266 23287
subst 23234 23235 23067 23248 23288
refl 23231
law 23290
subst 23233 23230 23067 23289 23291
* 1 22623
= 22624 23293
s 208
= 22621 1
+ 246 51
+ 3299 51
= 23298 1
+ 51 2700
+ 51 21869
= 23301 246
refl 23300
law 23303
subst 23302 2700 246 21899 23304
spec 3302 51 21894
subst 23299 23300 6720 23305 23306
s 246
= 1 23298
+ 246 0
s 23310
+ 3299 0
s 23312
= 23313 208
add0 246
law 23315
refl 23311
law 23317
subst 23314 23310 246 23316 23318
addS 246 0
law 23320
subst 23299 23311 23308 23319 23321
refl 23297
law 23323
subst 23309 23297 23308 23322 23324
= 22621 208
refl 23295
law 23327
subst 23326 208 246 21913 23328
subst 23296 23308 23297 23325 23329
subst 23296 23297 6720 23307 23330
* 23295 23230
refl 23332
law 23333
subst 23294 23295 6720 23331 23334
subst 22625 23231 23068 23292 23335
subst 22625 23068 22633 23228 23336
subst 22625 22633 22636 23066 23337
subst 22619 208 5 22620 23338
mp 22613 22614 23339
intro 23340
mp 22610 2508 23341
intro 23342
gen 23343
mp 211 22603 23344
intro 23345
dne 23346
intro 23347
gen 23348
mp 1218 22601 23349
intro 23350
imp 1190 89
all 23352
= 18496 17
imp 23354 89
all 23355
imp 23356 89
imp 23357 89
imp 1439 23358
imp 23359 89
imp 23360 89
all 23361
imp 23362 89
* 208 5
spec 275 23364 2508
spec 23363 17 23365
imp 1447 89
all 23367
imp 23368 89
spec 23367 1 2508
imp 18503 1447
* 1246 1
+ 23372 5
= 23373 758
imp 23374 89
all 23375
imp 23376 89
imp 23377 89
imp 3664 23378
imp 23379 89
imp 23380 3673
all 23381
= 1183 1367
imp 23383 89
all 23384
imp 23385 89
imp 23386 89
imp 1181 23387
imp 23388 89
= 1367 1192
imp 23390 89
all 23391
imp 23392 89
imp 23393 89
imp 1181 23394
imp 23395 89
imp 23389 23396
all 23397
all 23398
spec 1203 127 2508
spec 23399 17 23400
spec 23382 5 23401
spec 23371 1 23402
mp 1190 23403 2508
mp 1199 23370 23404
intro 23405
mp 23369 2508 23406
intro 23407
gen 23408
mp 23353 23366 23409
intro 23410
dne 23411
gen 23412
gen 23413
gen 23414
mp 1210 23351 23415
intro 23416
mp 1189 2508 18630
intro 23418
dne 23419
mp 1181 2508 23420
mp 1187 2508 2508
intro 23422
intro 23423
mp 1189 2508 23424
intro 23425
dne 23426
spec 1321 1 2508
= 1 18643
subst 23429 1183 142 2508 18651
subst 3749 1183 1192 18652 23430
mp 1193 23428 23431
intro 23432
mp 1323 2508 23433
intro 23434
gen 23435
mp 1186 23427 23436
intro 23437
dne 23438
mp 1196 23421 23439
intro 23440
intro 23441
gen 23442
gen 23443
gen 23444
gen 23445
mp 1204 23417 23446
intro 23447
= 8 258
imp 23449 89
all 23450
imp 23451 89
imp 23452 979
imp 250 23453
all 23454
imp 23455 1165
imp 23456 89
imp 23457 89
imp 250 23458
imp 23459 89
imp 23460 89
all 23461
imp 23462 89
imp 1173 23463
all 23464
imp 431 979
imp 250 23466
all 23467
imp 23468 215
imp 23469 89
imp 23470 89
imp 250 23471
imp 23472 89
imp 23473 89
all 23474
imp 23475 89
ind 1173
= 59 183
imp 23478 89
all 23479
imp 23480 89
imp 431 23481
imp 250 23482
all 23483
imp 117 89
imp 23484 23485
imp 23486 89
imp 23487 89
imp 256 23488
imp 23489 89
spec 23474 208 2508
mp 256 2508 21843
= 246 0
imp 23493 89
all 23494
imp 23495 89
spec 196 0 2508
spec 2968 1 2969
spec 2967 0 23498
mp 250 23499 2508
mp 431 23500 2508
mp 23496 23497 23501
intro 23502
dne 23503
intro 23504
intro 23505
gen 23506
mp 23484 2508 23507
mp 117 23508 16366
intro 23509
mp 23487 23492 23510
intro 23511
mp 23490 23491 23512
intro 23513
mp 23476 23477 23514
= 8 499
imp 23516 89
all 23517
imp 23518 89
imp 23519 979
imp 250 23520
all 23521
imp 1458 89
imp 23522 23523
imp 23524 89
imp 23525 89
imp 250 23526
imp 23527 89
imp 23528 89
all 23529
imp 23530 89
* 5 183
= 246 23532
imp 23533 89
all 23534
imp 23535 89
* 17 258
= 59 23537
imp 23538 89
all 23539
imp 23540 89
imp 23452 23541
imp 250 23542
all 23543
= 128 23532
imp 23545 89
all 23546
imp 23547 89
imp 23548 89
imp 23544 23549
imp 23550 89
imp 23551 89
imp 23536 23552
imp 23553 89
spec 23529 23044 2508
= 246 183
imp 23556 89
all 23557
imp 23558 89
spec 1148 1 2508
spec 1147 6 23560
mp 250 23561 2508
spec 256 5 2508
mp 23559 23562 23563
mp 23536 2508 23564
= 1 183
imp 23566 89
spec 11365 183 11367
imp 1233 1107
imp 250 23569
spec 23570 1 2508
mp 250 23571 2508
spec 381 17 12215
spec 224 183 21189
mp 23452 23574 2508
mp 23567 23575 2508
mp 262 23573 23576
mp 1161 23572 23577
mp 979 23568 23578
mp 23541 2508 23579
intro 23580
= 64 23532
spec 23539 5 2508
= 2578 23537
subst 386 1 183 2508 2627
= 263 3390
spec 66 183 2508
spec 23586 5 23587
subst 23584 183 1 23585 23588
mp 23582 23583 23589
intro 23590
mp 23541 2508 23591
intro 23592
mp 23567 23581 23593
intro 23594
dne 23595
intro 23596
intro 23597
gen 23598
mp 23544 2508 23599
= 8 23532
imp 23601 89
all 23602
imp 23603 89
spec 17797 1 17798
spec 19000 23044 23605
mp 136 23606 2508
spec 585 1 2508
spec 584 6 23608
mp 23559 23609 23563
mp 23604 23607 23610
mp 23548 23600 23611
intro 23612
mp 23551 23565 23613
intro 23614
mp 23554 23555 23615
intro 23616
intro 23617
mp 136 2508 2508
intro 23619
intro 23620
mp 1166 2508 23621
intro 23622
dne 23623
mp 136 23618 23624
intro 23625
mp 1164 2508 2508
intro 23627
intro 23628
mp 1166 2508 23629
intro 23630
dne 23631
mp 1164 23626 23632
intro 23633
mp 1167 2508 2508
intro 23635
intro 23636
mp 1169 2508 23637
intro 23638
dne 23639
mp 1167 23634 23640
intro 23641
mp 1169 2508 17954
intro 23643
dne 23644
mp 250 23642 23645
intro 23646
mp 1170 23647 2508
mp 23531 2508 23648
intro 23649
gen 23650
mp 1172 2508 23651
intro 23652
dne 23653
intro 23654
gen 23655
mp 23465 23515 23656
gen 23657
mp 1175 23448 23658
intro 23659
= 474 306
imp 23661 89
all 23662
imp 23663 89
* 127 64
= 23665 69
spec 23662 64 2508
* 142 6855
= 23668 1
* 340 5
* 472 17
= 23671 2578
refl 23670
law 23673
subst 23672 340 17 2508 23674
= 1 23671
spec 11987 5 11988
subst 23676 23670 23665 23677 23674
subst 23669 23670 69 23675 23678
mp 23666 23667 23679
intro 23680
mp 23664 2508 23681
intro 23682
gen 23683
mp 436 2508 23684
intro 23685
dne 23686
intro 23687
gen 23688
gen 23689
gen 23690
mp 1157 23660 23691
intro 23692
+ 905 1
= 23694 69
imp 23695 89
all 23696
imp 23697 89
= 23694 5
imp 23699 89
all 23700
imp 23701 89
imp 23702 250
imp 909 23703
spec 2968 905 2969
spec 23704 59 23705
= 51 905
= 51 1
imp 23708 250
spec 125 51 2508
spec 23709 905 23710
= 1 905
refl 905
law 23713
subst 23712 905 51 2672 23714
mp 23707 23711 23715
mp 909 23706 23716
= 23694 163
imp 23718 89
all 23719
imp 23720 89
imp 250 23721
imp 301 23722
= 19068 472
imp 23724 89
all 23725
imp 23726 89
imp 123 23727
imp 1229 23728
all 23729
spec 19083 5 19084
spec 23730 51 23731
spec 23723 1 23732
mp 328 23733 2508
mp 250 23734 2508
mp 23698 23717 23735
intro 23736
intro 23737
gen 23738
gen 23739
mp 1149 23693 23740
intro 23741
spec 897 1 2508
mp 893 2508 2508
intro 23744
intro 23745
mp 896 23743 23746
intro 23747
dne 23748
= 384 51
imp 23750 89
mp 983 2508 2508
intro 23752
intro 23753
mp 985 2508 23754
intro 23755
dne 23756
spec 982 384 23757
spec 427 1 2508
mp 423 2508 2508
intro 23760
intro 23761
mp 426 23759 23762
intro 23763
dne 23764
mp 418 23765 2508
mp 422 23758 23766
= 51 384
imp 23708 89
imp 975 23769
spec 204 51 2508
spec 23770 384 23771
mp 1126 2508 2508
intro 23773
intro 23774
mp 1136 2508 23775
intro 23776
dne 23777
mp 1126 23772 23778
subst 1131 384 51 2508 2561
mp 23768 23779 23780
intro 23781
mp 23751 23767 23782
subst 1131 384 1 23783 2561
mp 1131 2508 23784
intro 23785
mp 864 23749 23786
intro 23787
intro 23788
gen 23789
mp 1141 23742 23790
intro 23791
= 8 51
imp 23793 89
all 23794
imp 23795 89
imp 1130 89
imp 23796 23797
imp 975 23798
all 23799
* 384 384
= 2462 23801
imp 23802 89
all 23803
imp 23804 89
= 2462 920
imp 23806 89
all 23807
imp 23808 89
imp 219 23797
imp 975 23810
all 23811
imp 23812 1137
imp 23809 23813
imp 1126 23814
spec 1121 384 2508
spec 23815 51 23816
mp 1126 23817 2659
+ 2461 51
= 23819 23801
spec 23803 51 2508
= 23819 1
= 1 23801
= 23801 1
* 2633 2633
= 23825 1
+ 2633 2633
spec 6721 2633 6722
+ 2666 2666
= 23829 1
+ 2633 2666
= 23831 6719
refl 23831
law 23833
subst 23832 2666 2633 2693 23834
+ 1 2666
= 23829 23836
refl 23829
law 23838
subst 23837 2666 2633 2693 23839
subst 23830 23831 23827 23835 23840
spec 3348 2633 3354
subst 23826 23829 23827 23841 23842
subst 23826 23827 6648 23828 23843
* 2633 384
= 23845 3346
refl 23845
law 23847
subst 23846 384 2633 2646 23848
* 1 384
= 23801 23850
refl 23801
law 23852
subst 23851 384 2633 2646 23853
subst 23824 23845 23825 23849 23854
subst 23824 23825 6648 23844 23855
subst 23823 23801 6648 23856 23853
= 23819 2700
refl 23819
law 23859
subst 23858 2461 6647 6770 23860
subst 23822 6714 6648 6732 23861
subst 23822 6648 23801 23857 23862
mp 23820 23821 23863
intro 23864
mp 23805 23818 23865
= 971 51
imp 23867 89
all 23868
imp 23869 89
spec 196 51 2508
imp 123 975
imp 996 23872
all 23873
spec 140 384 2508
spec 23874 1 23875
spec 23873 51 23876
mp 975 23877 2508
mp 23796 23878 2508
mp 23870 23871 23879
intro 23880
intro 23881
intro 23882
gen 23883
mp 23800 23866 23884
mp 1137 23792 23885
intro 23886
= 926 142
imp 23888 89
all 23889
imp 23890 89
= 500 920
imp 23892 89
all 23893
imp 23894 89
imp 23895 89
imp 23891 23896
imp 23897 89
imp 23898 123
all 23899
imp 23900 1108
imp 975 23901
all 23902
imp 23903 89
imp 996 23904
imp 23905 89
imp 1117 23906
imp 23906 1117
imp 23908 89
imp 23907 23909
spec 1102 5 2508
mp 23908 2508 2508
intro 23912
intro 23913
mp 23910 23911 23914
intro 23915
dne 23916
imp 1350 89
imp 1161 23918
imp 975 23919
spec 23920 1 2508
mp 975 23921 2508
spec 5658 1 5659
imp 23898 89
all 23924
spec 967 17 2508
* 258 258
+ 23927 1
= 23928 142
imp 23929 89
all 23930
imp 23931 89
= 500 23927
imp 23933 89
all 23934
imp 23935 89
* 499 499
= 2755 23937
imp 23938 89
all 23939
imp 23940 89
+ 23937 1
= 23942 5
imp 23943 89
all 23944
imp 23945 89
imp 23946 3028
imp 23941 23947
* 183 183
spec 3245 23949 3246
spec 23948 127 23950
mp 23936 23951 2508
= 23928 917
imp 23953 89
all 23954
imp 23955 89
= 23942 1068
imp 23957 89
all 23958
imp 23959 89
= 1069 5
imp 23961 89
all 23962
imp 23963 89
imp 23964 23946
imp 23960 23965
* 502 502
+ 23967 1
= 23968 17
imp 23969 89
all 23970
imp 23971 89
= 23968 5
imp 23973 89
all 23974
imp 23975 89
imp 123 23976
imp 23972 23977
all 23978
spec 140 23949 2508
spec 23979 3122 23980
spec 23966 127 23981
= 23942 69
imp 23983 89
all 23984
imp 23985 89
imp 3032 23986
imp 1594 23987
= 2755 127
imp 23989 89
all 23990
imp 23991 89
+ 18683 1
= 23993 163
imp 23994 89
all 23995
imp 23996 89
imp 123 23997
imp 23992 23998
all 23999
* 1630 17
+ 24001 1
= 24002 163
imp 24003 89
all 24004
imp 24005 89
imp 123 24006
imp 3646 24007
all 24008
all 24009
spec 172 183 2508
spec 24010 1 24011
spec 24000 183 24012
spec 23988 1 24013
imp 136 3032
imp 1005 24015
spec 3037 5 3038
spec 24016 1 24017
mp 2060 24018 2508
= 926 501
imp 24020 89
all 24021
imp 24022 89
= 2755 920
imp 24024 89
all 24025
imp 24026 89
imp 24027 89
imp 24023 24028
imp 24029 89
imp 24030 136
spec 24031 1 2508
mp 23898 24032 2508
mp 123 24019 24033
mp 5656 24014 24034
mp 5656 24035 24034
mp 23956 23982 24036
mp 23891 2508 2508
intro 24038
intro 24039
mp 23897 2508 24040
intro 24041
dne 24042
mp 23891 24037 24043
mp 23932 23952 24044
mp 3215 3216 24045
mp 89 2508 24046
intro 24047
gen 24048
mp 23925 23926 24049
intro 24050
dne 24051
intro 24052
mp 913 23923 24053
mp 219 23922 24054
mp 1107 24055 2508
intro 24056
intro 24057
intro 24058
gen 24059
mp 23903 2552 24060
intro 24061
mp 23906 23917 24062
intro 24063
intro 24064
intro 24065
gen 24066
gen 24067
mp 1122 23887 24068
intro 24069
mp 975 2508 2508
intro 24071
intro 24072
mp 985 2508 24073
intro 24074
dne 24075
mp 975 2508 24076
imp 1084 89
all 24078
spec 967 5 2508
imp 5656 987
imp 2292 24081
imp 445 24082
spec 1000 5 2508
spec 24083 17 24084
mp 818 24085 2508
mp 996 24086 2508
= 522 183
imp 24088 89
all 24089
imp 24090 89
imp 201 5656
imp 24091 24092
spec 15659 208 15660
spec 24093 17 24094
spec 18982 1 18983
imp 23898 136
spec 24097 1 2508
mp 1084 24098 2508
mp 123 24096 24099
mp 188 24095 24100
imp 23898 305
spec 1030 17 2508
mp 2292 24103 3132
spec 24102 1 24104
mp 1084 24105 2508
mp 280 24101 24106
mp 666 24087 24107
mp 2298 24108 2508
mp 89 2508 24109
intro 24110
gen 24111
mp 24079 24080 24112
intro 24113
dne 24114
intro 24115
intro 24116
intro 24117
gen 24118
mp 1094 24077 24119
intro 24120
intro 24121
mp 1098 2508 24122
spec 1066 1 2508
mp 975 24124 2508
mp 987 24125 2508
imp 24030 123
all 24127
imp 24128 23918
imp 975 24129
spec 24130 1 2508
imp 23769 975
imp 250 24132
spec 225 51 2508
spec 24133 1 24134
spec 1054 1 2508
spec 1053 17 24136
= 64 17
spec 1105 5 2508
= 6855 1
= 1 69
refl 59
law 24142
subst 24141 59 64 6877 24143
subst 24140 59 17 2508 24144
mp 24138 24139 24145
intro 24146
mp 1107 24137 24147
spec 4942 17 4943
spec 117 51 2508
mp 391 3125 24150
mp 2292 24151 2508
mp 301 24149 24152
mp 12231 24153 13402
intro 24154
mp 2185 24148 24155
mp 206 24156 5010
intro 24157
mp 4930 4936 24158
mp 250 24135 24159
imp 5656 544
spec 204 5 2508
spec 24161 17 24162
mp 666 24163 2508
subst 386 1 51 2508 2627
subst 12157 51 1 24165 19534
subst 24141 59 5 24166 24143
subst 543 59 17 2508 24167
mp 1850 24164 24168
intro 24169
refl 51
law 24171
subst 409 51 1 2508 24172
mp 409 24170 24173
intro 24174
mp 23769 24160 24175
mp 975 24131 24176
= 1069 142
imp 24178 89
all 24179
imp 24180 89
= 4094 501
imp 24182 89
all 24183
imp 24184 89
imp 24185 24031
= 1069 758
imp 24187 89
all 24188
imp 24189 89
= 926 758
imp 24191 89
all 24192
imp 24193 89
= 1647 920
imp 24195 89
all 24196
imp 24197 89
imp 24198 89
imp 24194 24199
imp 24200 89
imp 24201 123
imp 24190 24202
all 24203
spec 1088 127 2508
spec 24204 5 24205
spec 24186 1 24206
all 309
imp 24208 89
= 1069 306
imp 24210 89
all 24211
imp 24212 89
= 4094 527
imp 24214 89
all 24215
imp 24216 89
+ 527 1
= 24218 5
imp 24219 89
all 24220
imp 24221 89
= 4094 5
imp 24223 89
all 24224
imp 24225 89
imp 24222 24226
imp 24217 24227
= 4778 17
imp 24229 89
all 24230
imp 24231 89
= 4778 5
imp 24233 89
all 24234
imp 24235 89
imp 123 24236
imp 24232 24237
all 24238
spec 140 917 2508
spec 24239 69 24240
spec 24228 127 24241
= 4094 472
imp 24243 89
all 24244
imp 24245 89
imp 136 24246
imp 1845 24247
spec 10006 5 10022
spec 24248 5 24249
imp 132 89
imp 23523 1233
spec 221 17 2508
spec 24252 5 24253
mp 24251 24254 2508
mp 1244 24250 24255
mp 9869 24256 9937
mp 24213 24242 24257
= 69 127
= 306 1
imp 24260 24222
spec 125 69 2508
spec 24261 127 24262
mp 24259 24263 2508
mp 24209 24258 24264
mp 24181 24207 24265
mp 23898 24266 2508
intro 24267
gen 24268
mp 23900 24177 24269
mp 1107 24270 24147
mp 89 2508 24271
intro 24272
all 24097
spec 24130 5 2508
mp 996 24275 2508
= 4094 142
imp 24277 89
all 24278
imp 24279 89
= 4778 501
imp 24281 89
all 24282
imp 24283 89
imp 24030 1458
imp 24284 24285
spec 24204 17 24205
spec 24286 1 24287
= 4094 306
imp 24289 89
all 24290
imp 24291 89
= 4778 527
imp 24293 89
all 24294
imp 24295 89
imp 24222 24236
imp 24296 24297
= 5776 17
imp 24299 89
all 24300
imp 24301 89
= 5776 5
imp 24303 89
all 24304
imp 24305 89
imp 123 24306
imp 24302 24307
all 24308
spec 140 1068 2508
spec 24309 69 24310
spec 24298 127 24311
= 4778 472
imp 24313 89
all 24314
imp 24315 89
imp 1458 24316
imp 19049 24317
= 5292 501
imp 24319 89
all 24320
imp 24321 89
= 10012 592
imp 24323 89
all 24324
imp 24325 89
imp 123 24326
imp 24322 24327
all 24328
= 5522 127
imp 24330 89
all 24331
imp 24332 89
+ 10060 1
= 24334 163
imp 24335 89
all 24336
imp 24337 89
imp 123 24338
imp 24333 24339
all 24340
all 24341
spec 172 17 2508
spec 24342 17 24343
spec 24329 17 24344
spec 24318 5 24345
mp 12108 24346 21075
mp 132 24347 2508
mp 24292 24312 24348
mp 24209 24349 24264
mp 24280 24288 24350
mp 23898 24351 2508
intro 24352
gen 24353
mp 24274 24276 24354
mp 818 24355 2508
mp 89 2508 24356
intro 24357
mp 215 24273 24358
intro 24359
dne 24360
mp 89 2508 24361
intro 24362
gen 24363
mp 978 2508 24364
intro 24365
dne 24366
intro 24367
mp 363 2508 2508
intro 24369
intro 24370
mp 1057 2508 24371
intro 24372
dne 24373
mp 363 24368 24374
intro 24375
mp 1057 2508 24073
intro 24377
dne 24378
mp 975 24376 24379
intro 24380
mp 1058 2508 2508
intro 24382
intro 24383
mp 1060 2508 24384
intro 24385
dne 24386
mp 1058 24381 24387
intro 24388
mp 1060 2508 13153
intro 24390
dne 24391
mp 979 24389 24392
intro 24393
mp 1061 24394 2508
mp 89 2508 24395
intro 24396
gen 24397
mp 1063 24126 24398
intro 24399
dne 24400
intro 24401
dne 24402
intro 24403
mp 1094 2508 2508
intro 24405
intro 24406
mp 1096 2508 24407
intro 24408
dne 24409
mp 1094 24404 24410
intro 24411
mp 1096 2508 24073
intro 24413
dne 24414
mp 975 24412 24415
intro 24416
mp 1097 24417 2508
intro 24418
mp 1099 24123 24419
intro 24420
gen 24421
mp 1103 24070 24422
intro 24423
spec 914 5 2908
+ 920 1
= 24426 127
imp 24427 89
all 24428
imp 24429 89
= 500 23949
imp 24431 89
all 24432
imp 24433 89
+ 23949 1
= 24435 5
imp 24436 89
all 24437
imp 24438 89
imp 24439 3032
imp 24434 24440
spec 3037 22634 3038
spec 24441 17 24442
mp 1081 2508 2508
intro 24444
intro 24445
mp 1083 2508 24446
intro 24447
dne 24448
mp 1081 24443 24449
= 24426 1068
imp 24451 89
all 24452
imp 24453 89
= 24435 1580
imp 24455 89
all 24456
imp 24457 89
imp 24226 24439
imp 24458 24459
= 23928 17
imp 24461 89
all 24462
imp 24463 89
= 23928 5
imp 24465 89
all 24466
imp 24467 89
imp 123 24468
imp 24464 24469
all 24470
spec 140 22634 2508
spec 24471 917 24472
spec 24460 17 24473
= 24435 163
imp 24475 89
all 24476
imp 24477 89
imp 201 24478
imp 666 24479
+ 22121 1
= 24481 472
imp 24482 89
all 24483
imp 24484 89
imp 123 24485
imp 13567 24486
all 24487
+ 13607 1
= 24489 163
imp 24490 89
all 24491
imp 24492 89
imp 123 24493
imp 1005 24494
all 24495
all 24496
spec 172 208 2508
spec 24497 5 24498
spec 24488 208 24499
spec 24480 5 24500
mp 363 24501 2508
mp 363 24502 2508
mp 24454 24474 24503
mp 1073 24504 2508
mp 24430 24450 24505
mp 3023 3024 24506
intro 24507
mp 1056 24425 24508
intro 24509
intro 24510
gen 24511
gen 24512
gen 24513
mp 1089 24424 24514
intro 24515
spec 1043 1 2508
mp 975 24517 2508
mp 987 24518 2508
imp 280 89
imp 975 24520
imp 24521 89
imp 24522 89
imp 1107 24523
imp 24524 89
imp 24525 89
all 24526
imp 24527 89
spec 24526 1 2508
spec 1053 5 24136
mp 979 24530 2508
spec 4942 5 4943
spec 2965 5 2970
mp 391 24533 24150
mp 996 24534 2508
mp 328 24532 24535
mp 16413 24536 11801
intro 24537
mp 1051 24531 24538
mp 206 24539 5010
intro 24540
mp 4930 4936 24541
mp 250 24135 24542
mp 409 2508 24173
intro 24544
mp 23769 24543 24545
mp 975 2508 24546
spec 224 5 21189
spec 589 1 2508
spec 588 5 24549
mp 979 24550 2508
mp 1051 24551 24538
mp 219 24548 24552
mp 1032 24553 2508
mp 363 24547 24554
intro 24555
mp 1058 13151 24556
intro 24557
mp 1061 24529 24558
intro 24559
intro 24560
mp 1032 2508 2508
intro 24562
intro 24563
mp 1034 2508 24564
intro 24565
dne 24566
mp 1032 24561 24567
intro 24568
mp 980 2508 2508
intro 24570
intro 24571
mp 1034 2508 24572
intro 24573
dne 24574
mp 980 24569 24575
intro 24576
mp 1035 2508 2508
intro 24578
intro 24579
mp 1037 2508 24580
intro 24581
dne 24582
mp 1035 24577 24583
intro 24584
mp 1037 2508 13153
intro 24586
dne 24587
mp 979 24585 24588
intro 24589
mp 1038 24590 2508
mp 24528 2508 24591
intro 24592
gen 24593
mp 1040 24519 24594
intro 24595
dne 24596
intro 24597
intro 24598
gen 24599
mp 1067 24516 24600
intro 24601
spec 1049 1 2508
subst 979 5 0 2508 2508
mp 1048 24603 24604
mp 206 2508 24605
intro 24606
intro 24607
intro 24608
gen 24609
gen 24610
mp 1055 24602 24611
intro 24612
spec 49 1 2508
= 1 705
refl 48
law 24616
subst 24615 48 5 2508 24617
subst 543 48 0 24614 24618
mp 296 2508 24619
intro 24620
gen 24621
mp 1047 2508 24622
intro 24623
dne 24624
intro 24625
gen 24626
mp 1050 24613 24627
intro 24628
imp 358 89
imp 24630 89
imp 980 24631
imp 24632 89
imp 24633 89
imp 1107 24634
imp 24635 89
imp 24636 89
all 24637
imp 24638 89
spec 24637 1 2508
mp 1032 24570 2508
intro 24641
mp 1035 13151 24642
intro 24643
mp 1038 24640 24644
intro 24645
mp 24639 2508 24646
intro 24647
dne 24648
intro 24649
intro 24650
gen 24651
mp 983 24071 24652
intro 24653
mp 986 2508 24654
intro 24655
dne 24656
intro 24657
intro 24658
gen 24659
mp 1044 24629 24660
intro 24661
imp 1084 280
imp 2292 24663
spec 1027 5 2508
spec 24664 1 24665
mp 996 24666 2508
mp 945 24667 2508
intro 24668
gen 24669
intro 24670
gen 24671
mp 1031 24662 24672
intro 24673
spec 9946 1 9947
= 1069 17
imp 24676 89
all 24677
imp 24678 89
= 184 1068
imp 24680 89
all 24681
imp 24682 89
= 522 1580
imp 24684 89
all 24685
imp 24686 89
imp 24226 5656
imp 24687 24688
spec 15659 917 15660
spec 24689 5 24690
spec 1023 5 2508
mp 996 24692 2508
mp 24683 24691 24693
= 1069 917
imp 24695 89
all 24696
imp 24697 89
= 4094 1068
imp 24699 89
all 24700
imp 24701 89
imp 23964 24226
imp 24702 24703
spec 24239 3122 24240
spec 24704 5 24705
= 4094 69
imp 24707 89
all 24708
imp 24709 89
imp 136 24710
imp 132 24711
spec 10020 1 10021
spec 170 5 24713
spec 24712 1 24714
mp 123 24715 2508
mp 123 24716 2508
mp 24698 24706 24717
mp 938 2508 2508
intro 24719
intro 24720
mp 944 2508 24721
intro 24722
dne 24723
mp 938 24718 24724
mp 24679 24694 24725
mp 15645 15646 24726
intro 24727
mp 215 24675 24728
intro 24729
intro 24730
gen 24731
gen 24732
mp 1028 24674 24733
intro 24734
s 2686
+ 24736 1
= 24737 917
imp 24738 89
all 24739
imp 24740 89
= 7 24736
imp 24742 89
all 24743
imp 24744 89
= 184 13316
imp 24746 89
all 24747
imp 24748 89
+ 13316 1
= 24750 5
imp 24751 89
all 24752
imp 24753 89
imp 24754 201
imp 24749 24755
s 55
spec 10634 24757 10635
spec 24756 3122 24758
= 208 24757
imp 21897 201
spec 125 208 2508
spec 24761 24757 24762
= 1 24736
= 24736 1
= 24736 208
refl 24757
law 24767
subst 24766 55 1 6674 24768
subst 24765 208 2700 21912 24769
subst 24765 2700 246 21899 24770
subst 24764 24757 246 24771 24768
subst 21897 246 24757 24772 21913
mp 24760 24763 24773
mp 24745 24759 24774
= 24750 1068
imp 24776 89
all 24777
imp 24778 89
imp 23964 24754
imp 24779 24780
+ 13351 1
= 24782 17
imp 24783 89
all 24784
imp 24785 89
= 24782 5
imp 24787 89
all 24788
imp 24789 89
imp 123 24790
imp 24786 24791
all 24792
spec 140 24757 2508
spec 24793 3122 24794
spec 24781 3122 24795
= 24750 69
imp 24797 89
all 24798
imp 24799 89
imp 123 24800
imp 328 24801
imp 996 24802
= 24750 163
imp 24804 89
all 24805
imp 24806 89
imp 123 24807
imp 328 24808
imp 2292 24809
all 24810
all 24811
spec 1017 51 2508
spec 24812 1 24813
spec 24811 1 24814
spec 24803 1 24815
mp 975 24816 2508
spec 2965 1 2970
mp 391 24818 24150
mp 975 24819 2508
mp 250 24817 24820
mp 107 24821 10026
mp 24741 24796 24822
= 3122 3122
= 917 1
imp 24825 23964
spec 125 3122 2508
spec 24826 3122 24827
refl 3122
law 24829
mp 24824 24828 24830
mp 930 24823 24831
mp 24741 24775 24832
intro 24833
gen 24834
mp 1024 24735 24835
intro 24836
= 1007 13607
imp 24838 89
all 24839
imp 24840 89
= 9974 17647
imp 24842 89
all 24843
imp 24844 89
+ 17647 1
= 24846 5
imp 24847 89
all 24848
imp 24849 89
imp 24850 9982
imp 24845 24851
s 16673
+ 24853 1
= 24854 17
imp 24855 89
all 24856
imp 24857 89
= 24854 5
imp 24859 89
all 24860
imp 24861 89
imp 123 24862
imp 24858 24863
all 24864
spec 140 2392 2508
spec 24865 21974 24866
spec 24852 70 24867
+ 161 51
+ 24869 1
= 24870 13607
imp 24871 89
all 24872
imp 24873 89
= 1007 24869
imp 24875 89
all 24876
imp 24877 89
+ 9972 51
= 9974 24879
imp 24880 89
all 24881
imp 24882 89
+ 24879 1
= 24884 5
imp 24885 89
all 24886
imp 24887 89
imp 24888 9982
imp 24883 24889
+ 163 51
spec 24865 24891 24866
spec 24890 21974 24892
= 2392 24891
= 1006 1
imp 24895 9982
spec 125 2392 2508
spec 24896 24891 24897
= 1 24869
= 24869 1
spec 22155 51 22156
= 24869 2700
refl 24891
law 24903
subst 24902 163 11074 11881 24904
subst 24900 21491 21319 24901 24905
subst 24899 24891 21319 24906 24904
s 11074
+ 2217 51
= 1 24909
= 24909 1
+ 2217 0
s 24912
= 24913 208
add0 11074
law 24915
refl 21497
law 24917
subst 24914 21496 11074 24916 24918
addS 11074 0
law 24920
subst 24911 21497 24908 24919 24921
refl 21491
law 24923
subst 24910 21491 24908 24922 24924
= 1006 208
refl 2392
law 24927
subst 24926 163 11074 11881 24928
subst 24895 24908 21491 24925 24929
subst 24895 21491 21319 24901 24930
subst 24895 21319 24891 24907 24931
mp 24894 24898 24932
mp 24878 24893 24933
+ 161 17
+ 24935 1
= 24936 13607
imp 24937 89
all 24938
imp 24939 89
= 24870 24935
imp 24941 89
all 24942
imp 24943 89
+ 9972 127
= 24884 24945
imp 24946 89
all 24947
imp 24948 89
+ 24945 1
= 24950 5
imp 24951 89
all 24952
imp 24953 89
imp 24954 24888
imp 24949 24955
+ 16673 51
+ 24957 1
= 24958 17
imp 24959 89
all 24960
imp 24961 89
= 24958 5
imp 24963 89
all 24964
imp 24965 89
imp 123 24966
imp 24962 24967
all 24968
+ 163 5
spec 140 24891 2508
spec 24969 24970 24971
spec 24956 21974 24972
= 162 161
imp 24974 89
all 24975
imp 24976 89
+ 9972 1
= 24978 9972
imp 24979 89
all 24980
imp 24981 89
+ 9972 5
= 24884 24983
imp 24984 89
all 24985
imp 24986 89
imp 250 24987
imp 24982 24988
+ 16673 1
= 24990 16673
imp 24991 89
all 24992
imp 24993 89
+ 16674 1
+ 16673 5
= 24995 24996
imp 24997 89
all 24998
imp 24999 89
imp 123 25000
imp 24994 25001
all 25002
+ 16592 1
= 25004 127
imp 25005 89
all 25006
imp 25007 89
+ 16593 1
= 25009 150
imp 25010 89
all 25011
imp 25012 89
imp 123 25013
imp 25008 25014
all 25015
all 25016
spec 159 163 2508
spec 25017 163 25018
spec 25003 51 25019
spec 24989 5 25020
spec 107 163 2508
mp 24977 25021 25022
mp 328 25023 2508
mp 24944 24973 25024
= 24970 21974
= 24935 1
imp 25027 24954
spec 125 24970 2508
spec 25028 21974 25029
= 1 13607
subst 25031 21974 22273 22423 22421
+ 11074 5
spec 22155 5 22156
= 24935 42
refl 24970
law 25036
subst 25035 163 11074 11881 25037
subst 25027 25033 22273 25034 25038
subst 25027 22273 21974 25032 25039
mp 25026 25030 25040
mp 24940 25025 25041
mp 24874 24934 25042
mp 24841 24868 25043
= 24846 472
imp 25045 89
all 25046
imp 25047 89
imp 136 25048
imp 3002 25049
= 24002 592
imp 25051 89
all 25052
imp 25053 89
imp 123 25054
imp 16900 25055
all 25056
* 3533 17
+ 25058 1
= 25059 163
imp 25060 89
all 25061
imp 25062 89
imp 123 25063
imp 3732 25064
all 25065
all 25066
spec 172 258 2508
spec 25067 17 25068
spec 25057 5 25069
spec 25050 1 25070
mp 1005 25071 2508
mp 123 25072 2508
mp 24493 25044 25073
intro 25074
intro 25075
intro 25076
gen 25077
gen 25078
gen 25079
gen 25080
mp 1018 24837 25081
intro 25082
= 17 51
imp 25084 89
imp 544 987
imp 25085 25086
imp 445 25087
spec 991 5 2508
spec 25088 1 25089
mp 468 25090 2508
= 51 5
spec 23770 5 23771
mp 996 25093 2508
subst 358 5 51 2508 3757
mp 25092 25094 25095
intro 25096
mp 970 25091 25097
spec 24161 1 24162
mp 201 25099 2508
mp 202 25098 25100
intro 25101
intro 25102
intro 25103
gen 25104
gen 25105
mp 1001 25083 25106
intro 25107
spec 982 5 23757
mp 468 25109 2508
mp 970 25110 2508
mp 119 2508 25111
intro 25112
intro 25113
intro 25114
intro 25115
gen 25116
gen 25117
mp 992 25108 25118
intro 25119
= 926 183
imp 25121 89
all 25122
imp 25123 89
s 183
+ 25125 1
= 25126 920
imp 25127 89
all 25128
imp 25129 89
imp 25130 89
imp 25124 25131
imp 25132 89
imp 25133 89
all 25134
imp 25135 89
imp 967 25136
all 25137
= 926 0
imp 25139 89
all 25140
imp 25141 89
= 246 920
imp 25143 89
all 25144
imp 25145 89
imp 25146 89
imp 25142 25147
imp 25148 89
imp 25149 89
all 25150
imp 25151 89
ind 967
spec 25150 0 2508
mp 912 25154 2508
intro 25155
mp 25152 25153 25156
= 926 499
imp 25158 89
all 25159
imp 25160 89
s 499
+ 25162 1
= 25163 920
imp 25164 89
all 25165
imp 25166 89
imp 25167 89
imp 25161 25168
imp 25169 89
imp 25170 89
all 25171
imp 25172 89
imp 1084 25173
spec 963 5 2508
spec 25174 1 25175
mp 945 25176 2508
mp 961 2508 25177
intro 25178
gen 25179
mp 966 2508 25180
intro 25181
dne 25182
intro 25183
gen 25184
mp 25138 25157 25185
mp 968 25120 25186
intro 25187
= 24426 183
imp 25189 89
all 25190
imp 25191 89
* 22621 22621
= 25126 25193
imp 25194 89
all 25195
imp 25196 89
imp 25197 89
imp 25192 25198
imp 25199 89
spec 959 208 2508
* 25125 25125
= 7 25202
imp 25203 89
all 25204
imp 25205 89
imp 25206 89
imp 24439 25207
imp 25208 89
= 8 23949
imp 25210 89
all 25211
imp 25212 89
imp 25213 22986
imp 24439 25214
spec 229 22634 2508
spec 25215 6 25216
= 951 5
imp 25218 89
all 25219
imp 25220 89
imp 25221 89
imp 25222 23452
spec 915 6 2508
spec 25223 22634 25224
mp 25131 25225 2508
mp 25192 25217 25226
mp 942 2508 2508
intro 25228
intro 25229
mp 944 2508 25230
intro 25231
dne 25232
mp 942 25227 25233
spec 933 208 2508
subst 25209 22634 6 25234 25235
mp 25200 25201 25236
intro 25237
mp 961 2508 25238
intro 25239
spec 959 1 2508
imp 136 23964
imp 1073 25242
= 4094 17
imp 25244 89
all 25245
imp 25246 89
imp 123 24226
imp 25247 25248
all 25249
spec 140 3122 2508
spec 25250 5 25251
spec 25243 6 25252
mp 938 25253 24724
mp 15684 25254 15690
mp 25124 2508 25255
mp 25130 25256 2508
intro 25257
mp 25133 25241 25258
intro 25259
mp 961 2508 25260
intro 25261
mp 25131 25240 25262
intro 25263
dne 25264
intro 25265
gen 25266
gen 25267
mp 964 25188 25268
intro 25269
spec 107 3122 2508
mp 930 2508 25271
spec 924 1 2508
mp 924 25272 25273
intro 25274
gen 25275
mp 934 25270 25276
intro 25277
s 3122
+ 25279 414
= 25280 22634
spec 922 414 2508
+ 918 6613
= 25283 1
= 1 920
subst 25285 22634 22806 23050 23047
+ 4045 414
+ 4047 6613
= 25288 1
+ 3122 414
+ 51 25290
+ 917 6613
+ 51 25292
= 25293 246
= 25292 1
+ 3122 1
+ 1 25296
+ 917 5
+ 5 25298
= 25299 8
spec 4063 1 4064
refl 25297
law 25302
subst 25300 25296 22804 25301 25303
spec 22837 1 22838
subst 25295 25297 22805 25304 25305
refl 25291
law 25307
subst 25294 25290 22805 25306 25308
+ 4047 1
= 25310 4030
spec 3303 3122 3304
spec 25311 414 25312
subst 25289 25291 22806 25309 25313
+ 1 6613
= 25283 25315
= 918 1
= 1 4020
= 4020 1
+ 3122 0
s 25320
+ 917 0
s 25322
= 25323 208
add0 3122
law 25325
refl 25321
law 25327
subst 25324 25320 3122 25326 25328
addS 3122 0
law 25330
subst 25319 25321 25279 25329 25331
refl 4017
law 25333
subst 25318 4017 25279 25332 25334
subst 25317 4017 4045 4065 25335
refl 25280
law 25337
subst 25316 25279 4045 25336 25338
subst 25284 25287 22806 25314 25339
subst 25284 22806 22634 25286 25340
mp 25281 25282 25341
intro 25342
gen 25343
mp 925 25278 25344
intro 25345
imp 219 89
spec 497 1 2508
spec 496 5 25348
mp 25347 25349 2508
mp 201 2508 25350
intro 25351
dne 25352
intro 25353
gen 25354
gen 25355
mp 916 25346 25356
intro 25357
+ 899 0
= 25359 0
spec 902 0 2508
= 25359 1
+ 0 0
add0 0
law 25364
= 25359 2651
refl 25359
law 25367
subst 25366 899 0 2706 25368
subst 25362 25363 0 25365 25369
mp 25360 25361 25370
intro 25371
mp 904 2508 25372
= 2618 905
spec 907 0 2508
= 2618 1
subst 25376 51 905 23715 2622
mp 25374 25375 25377
intro 25378
mp 909 25373 25379
intro 25380
mp 912 25358 25381
intro 25382
imp 385 206
imp 395 9779
imp 25385 89
imp 25386 89
all 25387
imp 25388 89
imp 391 25389
imp 25390 89
imp 25384 25391
imp 25392 89
imp 25393 89
all 25394
spec 336 1 2508
spec 335 384 25396
imp 2516 89
all 25398
imp 25399 89
imp 385 358
= 397 127
imp 25402 89
all 25403
imp 25404 89
imp 25405 89
imp 395 25406
imp 25407 89
imp 391 25408
imp 25409 89
imp 25401 25410
imp 25411 89
imp 25412 89
all 25413
imp 848 89
all 25415
imp 25416 89
spec 379 5 2508
spec 25417 384 25418
= 127 888
imp 25420 89
all 25421
imp 25422 89
= 17 874
spec 25421 5 2508
= 1 2353
= 2353 1
imp 385 296
= 5303 127
imp 25429 89
imp 395 25430
imp 25431 89
imp 25432 89
all 25433
imp 25434 89
imp 391 25435
imp 25436 89
imp 25428 25437
imp 25438 89
imp 385 295
= 5368 142
imp 25441 89
imp 395 25442
imp 25443 89
imp 25444 89
all 25445
imp 25446 89
imp 391 25447
imp 25448 89
imp 25440 25449
imp 25450 89
imp 385 338
= 397 142
imp 25453 89
all 25454
imp 25455 89
imp 25456 89
imp 395 25457
imp 25458 89
imp 391 25459
imp 25460 89
imp 25452 25461
imp 25462 89
imp 25463 25429
imp 25451 25464
= 5303 501
imp 25466 89
imp 395 25467
imp 25468 89
imp 25469 89
all 25470
imp 25471 89
imp 391 25472
imp 25473 89
imp 25428 25474
imp 25475 89
imp 385 1943
= 397 501
imp 25478 89
all 25479
imp 25480 89
imp 25481 89
imp 395 25482
imp 25483 89
imp 391 25484
imp 25485 89
imp 25477 25486
imp 25487 89
= 9777 142
imp 25488 25489
imp 25476 25490
all 25491
= 307 758
imp 25493 89
imp 305 25494
imp 25495 89
imp 25496 89
all 25497
imp 25498 89
imp 301 25499
imp 25500 89
imp 297 25501
imp 25502 89
imp 295 1758
= 341 758
imp 25505 89
all 25506
imp 25507 89
imp 25508 89
imp 280 25509
imp 25510 89
imp 301 25511
imp 25512 89
imp 25504 25513
imp 25514 89
= 281 501
imp 25515 25516
imp 25503 25517
all 25518
all 25519
spec 566 17 2508
spec 25520 384 25521
spec 25492 5 25522
spec 25465 1 25523
mp 25439 25524 2508
mp 25412 25525 2508
= 2353 5303
imp 25463 409
= 127 414
imp 25529 89
all 25530
imp 25531 89
imp 25532 89
all 25528
imp 25533 25534
imp 25534 25533
imp 25536 89
imp 25535 25537
spec 871 17 2508
mp 25535 2508 2508
intro 25540
intro 25541
mp 25538 25539 25542
intro 25543
dne 25544
mp 25533 25545 2508
spec 25528 1 25546
mp 25412 25547 2508
subst 386 1 51 25548 2627
refl 874
law 25550
subst 25527 51 1 25549 25551
subst 25427 9777 17 25526 25552
subst 25426 874 17 25553 25551
mp 25424 25425 25554
intro 25555
mp 25423 2508 25556
intro 25557
gen 25558
mp 25414 25419 25559
intro 25560
dne 25561
mp 25400 2508 25562
intro 25563
gen 25564
mp 25395 25397 25565
intro 25566
dne 25567
intro 25568
mp 893 2508 25569
= 17 414
imp 25571 89
all 25572
imp 25573 89
imp 25574 89
subst 358 5 888 2508 3757
spec 886 1 2508
subst 864 888 5 25576 25577
mp 25575 2508 25578
intro 25579
gen 25580
mp 891 2508 25581
intro 25582
dne 25583
intro 25584
mp 894 25570 25585
intro 25586
gen 25587
mp 898 25383 25588
intro 25589
spec 880 1 2508
imp 885 879
imp 879 885
imp 25593 89
imp 25592 25594
spec 427 888 2508
mp 25592 2508 2508
intro 25597
intro 25598
mp 25595 25596 25599
intro 25600
dne 25601
mp 885 25602 2508
mp 879 25591 25603
intro 25604
gen 25605
mp 887 25590 25606
intro 25607
= 396 2353
imp 25609 89
spec 877 5 2508
spec 25610 1 25611
mp 875 25612 2508
mp 89 2508 25613
intro 25614
gen 25615
mp 877 2508 25616
intro 25617
dne 25618
intro 25619
gen 25620
mp 881 25608 25621
intro 25622
+ 3256 1
= 25624 2353
imp 25625 89
all 25626
imp 25627 89
spec 196 874 2508
+ 2353 1
= 25630 2353
imp 25631 89
all 25632
imp 25633 89
= 3260 2319
imp 25635 89
all 25636
imp 25637 89
+ 2319 1
= 25639 5
imp 25640 89
all 25641
imp 25642 89
= 3260 5
imp 25644 89
all 25645
imp 25646 89
imp 25643 25647
imp 25638 25648
s 10382
+ 25650 1
= 25651 17
imp 25652 89
all 25653
imp 25654 89
= 25651 5
imp 25656 89
all 25657
imp 25658 89
imp 123 25659
imp 25655 25660
all 25661
s 874
spec 140 25663 2508
spec 25662 874 25664
spec 25649 874 25665
+ 2791 1
= 25667 2353
imp 25668 89
all 25669
imp 25670 89
= 25624 2791
imp 25672 89
all 25673
imp 25674 89
all 3262
imp 25676 89
= 3218 5
imp 25678 89
all 25679
imp 25680 89
imp 25681 25647
imp 25677 25682
* 384 6
spec 25662 25684 25664
spec 25683 874 25685
= 25663 25684
= 3256 1
imp 25688 25647
spec 125 25663 2508
spec 25689 25684 25690
+ 51 6613
+ 51 25692
= 1 2791
= 2791 1
* 2633 3299
= 3272 1
+ 3299 3299
= 3276 1
+ 5 3299
+ 51 25700
= 3280 246
spec 4501 5 4507
refl 25701
law 25704
subst 25702 25700 25692 25703 25705
spec 21863 3299 21864
subst 25699 25701 25693 25706 25707
+ 22994 22994
= 3309 1
+ 3299 22994
= 3313 21862
= 3308 1
= 3318 1
= 3322 246
refl 23019
law 25716
subst 25715 2686 5 20824 25717
+ 1 3317
= 3318 25719
refl 23016
law 25721
subst 25720 905 51 2672 25722
subst 25714 23019 3299 25718 25723
spec 2684 5 2691
subst 25713 23016 3299 25724 25725
refl 25711
law 25727
subst 25712 22994 3299 25726 25728
+ 1 3308
= 3309 25730
refl 25709
law 25732
subst 25731 22994 3299 25726 25733
subst 25710 25711 25698 25729 25734
spec 3348 3299 3354
subst 25697 25709 25698 25735 25736
subst 25697 25698 25693 25708 25737
* 2633 6
= 3358 3346
refl 25739
law 25741
subst 25740 6 3299 21887 25742
* 1 183
= 2791 25744
refl 25684
law 25746
subst 25745 384 2633 2646 25747
subst 25695 25739 25696 25743 25748
subst 25695 25696 25693 25738 25749
subst 25694 25684 25693 25750 25747
+ 25692 51
= 3403 1
+ 6613 51
+ 51 25754
= 3409 246
= 3408 1
+ 5 21869
= 3414 25
refl 25758
law 25760
subst 25759 21869 3299 21870 25761
+ 3266 1
= 25763 11053
spec 19429 5 19430
spec 25764 51 25765
subst 25757 25758 25700 25762 25766
subst 25757 25700 25692 25703 25767
refl 25755
law 25769
subst 25756 25754 25692 25768 25770
+ 3267 1
+ 51 25763
= 25772 25773
spec 3303 6613 3304
spec 25774 51 25775
subst 25753 25755 25693 25771 25776
s 25692
= 1 3403
+ 25692 0
s 25780
= 3444 208
add0 25692
law 25783
refl 25781
law 25785
subst 25782 25780 25692 25784 25786
addS 25692 0
law 25788
subst 25753 25781 25778 25787 25789
refl 25752
law 25791
subst 25779 25752 25778 25790 25792
= 3256 208
= 2353 2700
= 2352 1
= 3463 1
= 3466 1
= 3469 25
refl 6672
law 25800
subst 25799 2686 5 20824 25801
= 3466 25719
refl 6669
law 25804
subst 25803 2686 5 20824 25805
subst 25798 6672 6613 25802 25806
spec 3348 5 3354
subst 25797 6669 6613 25807 25808
= 2352 2578
refl 873
law 25811
subst 25810 384 2633 2646 25812
subst 25796 6662 6613 25809 25813
subst 25795 873 6613 25814 25551
subst 25427 25754 25692 25768 25815
refl 25663
law 25817
subst 25794 874 25692 25816 25818
subst 25688 25778 25752 25793 25819
subst 25688 25752 25693 25777 25820
subst 25688 25693 25684 25751 25821
mp 25687 25691 25822
mp 25675 25686 25823
= 9777 2353
imp 25825 89
all 25826
imp 25827 89
= 25667 873
imp 25829 89
all 25830
imp 25831 89
= 3218 2352
imp 25833 89
all 25834
imp 25835 89
imp 9793 25681
imp 25836 25837
= 3232 17
imp 25839 89
all 25840
imp 25841 89
imp 123 3236
imp 25842 25843
all 25844
spec 140 25684 2508
spec 25845 396 25846
spec 25838 874 25847
= 3218 873
imp 25849 89
all 25850
imp 25851 89
imp 5656 25852
imp 1126 25853
spec 5310 6 5320
spec 25854 1 25855
mp 1126 25856 5323
mp 201 25857 25350
mp 25832 25848 25858
= 873 1
imp 25860 9793
spec 125 396 2508
spec 25861 874 25862
mp 875 25863 2508
mp 25828 25859 25864
mp 25671 25824 25865
mp 25628 25666 25866
spec 107 874 2508
mp 25634 25867 25868
mp 25628 25629 25869
mp 89 2508 25870
intro 25871
= 5030 2352
imp 25873 89
all 25874
imp 25875 89
spec 196 873 2508
= 2445 2318
imp 25878 89
all 25879
imp 25880 89
imp 5372 2449
imp 25881 25882
spec 5360 873 5361
spec 25883 873 25884
= 9777 2352
imp 25886 89
all 25887
imp 25888 89
= 5030 873
imp 25890 89
all 25891
imp 25892 89
= 2445 2352
imp 25894 89
all 25895
imp 25896 89
imp 9793 2449
imp 25897 25898
spec 5360 396 5361
spec 25899 873 25900
= 2402 396
= 5029 1
imp 25903 2449
spec 125 2402 2508
spec 25904 396 25905
= 1 873
refl 396
law 25908
subst 25907 396 874 2508 25909
subst 25426 874 25692 25816 25551
s 6613
= 1 3408
+ 6613 0
s 25914
+ 3266 0
s 25916
= 25917 208
add0 6613
law 25919
refl 25915
law 25921
subst 25918 25914 6613 25920 25922
addS 6613 0
law 25924
subst 25757 25915 25912 25923 25925
refl 25754
law 25927
subst 25913 25754 25912 25926 25928
= 5029 208
refl 2402
law 25931
subst 25930 873 6613 25814 25932
subst 25903 25912 25754 25929 25933
subst 25903 25754 25692 25768 25934
subst 25903 25692 874 25911 25935
subst 25903 874 396 25910 25936
mp 25902 25906 25937
mp 25893 25901 25938
spec 5310 1 5320
spec 5309 5 25940
mp 1126 25941 5323
mp 219 25942 2508
mp 25889 25939 25943
mp 25876 25885 25944
spec 107 873 2508
mp 9789 25945 25946
mp 25876 25877 25947
mp 89 2508 25948
intro 25949
mp 25347 25872 25950
intro 25951
dne 25952
intro 25953
gen 25954
gen 25955
mp 878 25623 25956
intro 25957
imp 25412 410
spec 412 5 2508
spec 25959 1 25960
mp 408 25961 2508
= 396 17
imp 25963 89
all 25964
imp 25965 89
imp 25574 25966
imp 25966 25574
imp 25968 89
imp 25967 25969
spec 427 5 2508
mp 25968 2508 2508
intro 25972
intro 25973
mp 25970 25971 25974
intro 25975
dne 25976
imp 206 25966
imp 25966 206
imp 25979 89
imp 25978 25980
= 396 127
imp 25982 89
all 25983
imp 25984 89
imp 206 25985
imp 25985 206
imp 25987 89
imp 25986 25988
imp 25989 89
imp 25412 25990
imp 206 11480
imp 11480 206
imp 25993 89
imp 25992 25994
imp 25995 89
imp 848 25996
all 25997
spec 826 5 2508
spec 25998 384 25999
spec 25991 1 26000
mp 408 26001 2508
mp 25978 2508 2508
intro 26003
intro 26004
mp 25981 26002 26005
intro 26006
dne 26007
mp 206 26008 2508
mp 25966 25977 26009
mp 25574 2508 26010
intro 26011
mp 207 25962 26012
intro 26013
gen 26014
intro 26015
mp 867 2508 26016
imp 408 89
all 26018
spec 378 384 12195
= 0 51
spec 4942 51 4943
spec 256 0 2508
mp 2609 26022 26023
imp 25412 409
spec 26025 1 2508
mp 408 26026 2508
imp 25412 206
all 26028
imp 25574 26029
imp 26029 25574
imp 26031 89
imp 26030 26032
spec 862 5 2508
mp 26030 2508 2508
intro 26035
intro 26036
mp 26033 26034 26037
intro 26038
dne 26039
mp 25574 26040 2508
spec 26028 1 26041
mp 408 26042 2508
subst 386 1 0 26043 2627
subst 4929 1 51 26027 26044
mp 26021 26024 26045
mp 89 2508 26046
intro 26047
gen 26048
mp 26019 26020 26049
intro 26050
dne 26051
intro 26052
intro 26053
mp 868 26017 26054
intro 26055
gen 26056
mp 872 25958 26057
intro 26058
+ 17 873
+ 0 396
= 26060 26061
imp 26062 89
all 26063
imp 26064 89
imp 26065 89
all 26066
imp 26067 89
imp 375 206
all 26069
imp 250 26070
imp 12565 26071
spec 854 1 2508
spec 853 0 26073
spec 26072 384 26074
imp 422 26068
spec 624 384 2508
spec 26076 1 26077
mp 422 26078 23766
mp 26068 26075 26079
= 2633 384
spec 389 51 2508
mp 26081 26082 2647
intro 26083
mp 391 26080 26084
intro 26085
mp 858 2508 26086
mp 424 2508 2508
intro 26088
intro 26089
mp 426 23759 26090
intro 26091
dne 26092
imp 26068 422
spec 470 384 2508
spec 26094 1 26095
+ 127 873
= 26097 26061
imp 26098 89
all 26099
imp 26100 89
imp 26101 89
all 26102
imp 26103 89
+ 142 873
+ 17 396
= 26105 26106
imp 26107 89
all 26108
imp 26109 89
imp 26110 89
all 26111
imp 26112 89
spec 26028 1 2508
mp 408 26114 2508
+ 127 396
= 26060 26116
imp 26117 89
all 26118
imp 26119 89
imp 26120 89
all 26121
imp 26122 89
= 26097 26106
imp 26124 89
all 26125
imp 26126 89
imp 26127 89
all 26128
imp 26129 89
imp 26130 26123
all 26131
spec 494 384 2508
spec 26132 1 26133
spec 26131 5 26134
+ 142 396
= 26060 26136
imp 26137 89
all 26138
imp 26139 89
imp 26140 89
all 26141
imp 26142 89
imp 25412 26143
imp 848 12637
all 26145
spec 578 5 2508
spec 26146 384 26147
spec 26144 1 26148
mp 408 26149 2508
mp 26123 26135 26150
subst 26113 1 0 26115 26151
mp 26104 2508 26152
intro 26153
gen 26154
mp 26019 26020 26155
intro 26156
dne 26157
mp 26068 26096 26158
mp 422 26093 26159
intro 26160
mp 859 26087 26161
intro 26162
gen 26163
mp 863 26059 26164
intro 26165
imp 305 119
imp 2135 26167
imp 681 26168
all 26169
spec 671 5 2508
spec 26170 1 26171
spec 669 17 26172
= 12592 568
imp 26174 89
all 26175
imp 26176 89
imp 26177 89
all 26178
imp 26179 89
+ 758 474
= 473 26181
imp 26182 89
all 26183
imp 26184 89
imp 26185 89
all 26186
imp 26187 89
+ 758 472
= 26189 475
imp 26190 89
all 26191
imp 26192 89
imp 26193 89
all 26194
imp 26195 89
imp 26196 482
imp 26188 26197
+ 127 759
= 26199 1582
imp 26200 89
all 26201
imp 26202 89
imp 26203 89
all 26204
imp 26205 89
= 10074 1582
imp 26207 89
all 26208
imp 26209 89
imp 26210 89
all 26211
imp 26212 89
imp 26206 26213
imp 12860 26214
all 26215
all 26216
spec 693 5 2508
spec 26217 1 26218
spec 691 127 26219
spec 26198 17 26220
imp 295 1943
= 341 501
imp 26223 89
all 26224
imp 26225 89
imp 26226 89
imp 280 26227
imp 26228 89
imp 301 26229
imp 26230 89
imp 26222 26231
imp 26232 89
= 483 26181
imp 26234 89
all 26235
imp 26236 89
imp 26237 89
all 26238
imp 26239 89
imp 26233 26240
imp 296 1758
= 364 758
imp 26243 89
all 26244
imp 26245 89
imp 26246 89
imp 363 26247
imp 26248 89
imp 328 26249
imp 26250 89
imp 26242 26251
imp 26252 89
+ 1367 340
= 456 26254
imp 26255 89
all 26256
imp 26257 89
imp 26258 89
all 26259
imp 26260 89
imp 26253 26261
all 26262
spec 578 127 2508
spec 26263 5 26264
spec 26241 1 26265
mp 848 26266 2508
mp 12637 26221 26267
mp 26180 26268 2508
mp 575 26173 26269
mp 845 2508 2508
intro 26271
intro 26272
mp 847 2508 26273
intro 26274
dne 26275
imp 3032 250
imp 19057 26277
spec 2968 183 2969
spec 26278 5 26279
spec 2976 17 2977
mp 12236 26281 12238
mp 19053 26280 26282
mp 2060 26283 2508
mp 328 26276 26284
mp 843 26285 24371
intro 26286
dne 26287
mp 363 26270 26288
mp 2060 26289 2508
intro 26290
gen 26291
intro 26292
intro 26293
gen 26294
gen 26295
gen 26296
mp 855 26166 26297
intro 26298
= 12583 457
imp 26300 89
all 26301
imp 26302 89
imp 26303 89
all 26304
imp 26305 89
= 483 1726
imp 26307 89
all 26308
imp 26309 89
imp 26310 89
all 26311
imp 26312 89
imp 26313 445
spec 470 5 2508
spec 26314 17 26315
+ 17 592
= 26317 605
imp 26318 89
all 26319
imp 26320 89
imp 26321 89
all 26322
imp 26323 89
imp 681 26324
all 26325
spec 494 5 2508
spec 26326 1 26327
spec 492 17 26328
+ 501 474
= 483 26330
imp 26331 89
all 26332
imp 26333 89
imp 26334 89
all 26335
imp 26336 89
imp 352 26337
spec 12542 5 12543
spec 26338 1 26339
mp 375 26340 2508
mp 575 26329 26341
subst 12623 1 0 2508 26342
mp 26306 26316 26343
intro 26344
mp 819 2508 26345
imp 295 206
= 341 0
imp 26348 89
all 26349
imp 26350 89
imp 26351 89
imp 280 26352
imp 26353 89
imp 301 26354
imp 26355 89
imp 26347 26356
imp 26357 89
imp 26358 89
all 26359
imp 811 89
all 26361
imp 26362 89
spec 379 0 2508
spec 26363 5 26364
imp 2130 206
+ 474 5
= 26367 0
imp 26368 89
all 26369
imp 26370 89
imp 26371 89
imp 305 26372
imp 26373 89
imp 1229 26374
imp 26375 89
imp 26366 26376
imp 26377 89
imp 26378 206
spec 813 17 2508
spec 26379 1 26380
mp 26358 26381 2508
= 12609 1726
imp 26383 89
all 26384
imp 26385 89
imp 26386 89
all 26387
imp 26388 89
imp 26389 119
imp 119 26389
imp 26391 89
imp 26390 26392
imp 2130 1868
+ 474 127
= 26395 501
imp 26396 89
all 26397
imp 26398 89
imp 26399 89
imp 13567 26400
imp 26401 89
imp 1229 26402
imp 26403 89
imp 26394 26404
imp 26405 89
+ 758 592
= 26407 16333
imp 26408 89
all 26409
imp 26410 89
imp 26411 89
all 26412
imp 26413 89
imp 26414 543
imp 543 26414
imp 26416 89
imp 26415 26417
imp 26418 89
imp 26378 26419
imp 26406 26420
imp 722 13629
= 733 758
imp 26423 89
all 26424
imp 26425 89
imp 26426 89
imp 732 26427
imp 26428 89
imp 728 26429
imp 26430 89
imp 26422 26431
imp 26432 89
imp 722 206
= 746 0
imp 26435 89
all 26436
imp 26437 89
imp 26438 89
imp 536 26439
imp 26440 89
imp 728 26441
imp 26442 89
imp 26434 26443
imp 26444 89
+ 1367 759
= 26446 2805
imp 26447 89
all 26448
imp 26449 89
imp 26450 89
all 26451
imp 26452 89
imp 26453 119
imp 119 26453
imp 26455 89
imp 26454 26456
imp 26457 89
imp 26445 26458
imp 26433 26459
all 26460
imp 11745 1794
= 12296 1367
imp 26463 89
all 26464
imp 26465 89
imp 26466 89
imp 1505 26467
imp 26468 89
imp 12295 26469
imp 26470 89
imp 26462 26471
imp 26472 89
imp 11745 358
+ 761 5
= 26475 127
imp 26476 89
all 26477
imp 26478 89
imp 26479 89
imp 2040 26480
imp 26481 89
imp 12295 26482
imp 26483 89
imp 26474 26484
imp 26485 89
+ 1512 1597
= 26487 12861
imp 26488 89
all 26489
imp 26490 89
imp 26491 89
all 26492
imp 26493 89
imp 26494 119
imp 119 26494
imp 26496 89
imp 26495 26497
imp 26498 89
imp 26486 26499
imp 26473 26500
all 26501
all 26502
imp 12328 723
= 12338 142
imp 26505 89
all 26506
imp 26507 89
imp 26508 89
imp 12337 26509
imp 26510 89
imp 12333 26511
imp 26512 89
imp 26504 26513
imp 26514 89
imp 12328 358
+ 1599 5
= 26517 127
imp 26518 89
all 26519
imp 26520 89
imp 26521 89
imp 1629 26522
imp 26523 89
imp 12333 26524
imp 26525 89
imp 26516 26526
imp 26527 89
+ 501 1635
+ 142 1637
= 26529 26530
imp 26531 89
all 26532
imp 26533 89
imp 26534 89
all 26535
imp 26536 89
imp 26537 119
imp 119 26537
imp 26539 89
imp 26538 26540
imp 26541 89
imp 26528 26542
imp 26515 26543
all 26544
all 26545
all 26546
spec 780 17 2508
spec 26547 127 26548
spec 26503 0 26549
spec 26461 5 26550
spec 26421 1 26551
mp 794 26552 2508
mp 26358 26553 2508
mp 26390 2508 2508
intro 26555
intro 26556
mp 26393 26554 26557
intro 26558
dne 26559
= 26317 16333
imp 26561 89
all 26562
imp 26563 89
imp 26564 89
all 26565
imp 26566 89
imp 11628 26567
spec 624 17 2508
spec 26568 127 26569
mp 2198 26570 2508
mp 26389 26560 26571
subst 543 1 0 26382 26572
mp 296 2508 26573
intro 26574
gen 26575
mp 26360 26365 26576
intro 26577
dne 26578
intro 26579
mp 820 26346 26580
intro 26581
intro 26582
gen 26583
gen 26584
gen 26585
mp 827 26299 26586
intro 26587
= 0 0
imp 296 26589
+ 70 0
= 26591 0
imp 26592 89
all 26593
imp 26594 89
imp 26595 89
imp 328 26596
imp 26597 89
imp 328 26598
imp 26599 89
imp 26590 26600
imp 26601 89
= 783 0
imp 26603 89
all 26604
imp 26605 89
imp 26606 89
imp 666 26607
imp 26608 89
imp 301 26609
imp 26610 89
imp 297 26611
imp 26612 89
imp 26358 119
imp 26613 26614
imp 2130 296
= 2136 0
imp 26617 89
all 26618
imp 26619 89
imp 26620 89
imp 2135 26621
imp 26622 89
imp 1229 26623
imp 26624 89
imp 26616 26625
imp 26626 89
imp 26378 119
imp 26627 26628
all 26629
all 26615
all 26631
spec 799 0 2508
spec 26632 5 26633
spec 26630 1 26634
spec 26615 0 26635
mp 811 26636 2508
intro 5009
mp 26590 2508 26638
mp 328 2508 2508
+ 16737 0
= 26641 0
spec 26593 0 2508
+ 16786 0
= 26644 1
= 26644 2651
mul0 5
law 26647
refl 26641
law 26649
subst 26646 16737 0 26648 26650
subst 26645 25363 0 25365 26651
mp 26642 26643 26652
intro 26653
mp 26595 26640 26654
intro 26655
intro 26656
mp 26599 26639 26657
intro 26658
mp 26602 26637 26659
intro 26660
gen 26661
gen 26662
mp 814 26588 26663
intro 26664
imp 13567 785
imp 26666 89
= 2136 501
imp 26668 89
all 26669
imp 26670 89
imp 26671 89
imp 2135 26672
imp 26673 89
imp 526 26669
imp 26675 89
imp 119 15527
+ 472 127
= 26678 501
imp 26679 89
imp 17443 26680
imp 26681 89
= 2755 758
imp 26683 89
all 26684
imp 26685 89
+ 10011 142
= 26687 758
imp 26688 89
imp 26686 26689
imp 26690 89
+ 592 1
= 26692 758
imp 26693 89
imp 2040 26694
imp 26695 89
imp 37 15027
imp 26697 89
imp 26696 26698
imp 26691 26699
= 1647 1367
imp 26701 89
all 26702
imp 26703 89
* 758 127
+ 26705 501
= 26706 1367
imp 26707 89
imp 26704 26708
imp 26709 89
+ 759 1
= 26711 1367
imp 26712 89
imp 1629 26713
imp 26714 89
imp 542 14955
imp 26716 89
imp 26715 26717
imp 26710 26718
all 26719
= 3155 1512
imp 26721 89
imp 17848 26722
imp 26723 89
+ 1597 1
= 26725 1512
imp 26726 89
imp 2853 26727
imp 26728 89
imp 10533 544
imp 26730 89
imp 26729 26731
imp 26724 26732
all 26733
all 26734
= 3165 1545
imp 26736 89
imp 13783 26737
imp 26738 89
+ 1635 1
= 26740 1545
imp 26741 89
imp 1992 26742
imp 26743 89
imp 26744 546
imp 26739 26745
all 26746
all 26747
all 26748
= 528 1783
imp 26750 89
imp 526 26751
imp 26752 89
= 537 1783
imp 26754 89
imp 536 26755
imp 26756 89
imp 26757 546
imp 26753 26758
all 26759
all 26760
all 26761
all 26762
spec 553 501 2508
spec 26763 142 26764
spec 26749 5 26765
spec 26735 127 26766
spec 26720 1 26767
spec 26700 17 26768
mp 26682 26769 2508
mp 26676 26770 2508
intro 15536
mp 26677 26771 26772
intro 26773
dne 26774
intro 26775
mp 526 2508 2508
mp 26668 26777 2508
intro 26778
mp 26676 26776 26779
mp 3714 2508 26780
intro 26781
gen 26782
mp 26670 2508 26783
intro 26784
dne 26785
intro 26786
mp 26671 2508 2508
intro 26788
intro 26789
mp 26673 2508 26790
intro 26791
dne 26792
mp 26671 26787 26793
intro 26794
mp 2135 2508 2508
intro 26796
intro 26797
mp 26673 2508 26798
intro 26799
dne 26800
mp 2135 26795 26801
intro 26802
imp 2130 1759
imp 1229 26674
imp 26805 89
imp 26804 26806
mp 26805 2508 2508
intro 26808
intro 26809
mp 26807 2508 26810
intro 26811
dne 26812
mp 1229 26813 13384
mp 26674 26803 26814
intro 26815
mp 13567 2508 2508
mp 784 26817 2508
intro 26818
mp 26667 26816 26819
mp 37 2508 26820
intro 26821
gen 26822
mp 786 2508 26823
intro 26824
dne 26825
intro 26826
mp 787 2508 2508
intro 26828
intro 26829
mp 789 2508 26830
intro 26831
dne 26832
mp 787 26827 26833
intro 26834
mp 666 2508 2508
intro 26836
intro 26837
mp 789 2508 26838
intro 26839
dne 26840
mp 666 26835 26841
intro 26842
mp 791 2508 2508
intro 26844
intro 26845
mp 793 2508 26846
intro 26847
dne 26848
mp 301 26849 12243
mp 790 26843 26850
mp 119 2508 26851
intro 26852
mp 339 2508 2508
intro 26854
intro 26855
mp 351 2508 26856
intro 26857
dne 26858
mp 295 26859 2508
subst 386 1 127 26860 2627
mp 782 2508 2508
intro 26862
intro 26863
mp 793 2508 26864
intro 26865
dne 26866
mp 295 26867 2508
subst 543 127 1 26861 26868
mp 119 2508 26869
intro 26870
mp 2185 26853 26871
intro 26872
dne 26873
intro 26874
intro 26875
gen 26876
gen 26877
gen 26878
gen 26879
mp 800 26665 26880
intro 26881
+ 142 1597
= 26883 2746
imp 26884 89
all 26885
imp 26886 89
imp 26887 89
all 26888
imp 26889 89
imp 2040 543
imp 1967 26891
imp 26890 26892
imp 1629 119
imp 12337 26894
imp 10482 26895
all 26896
spec 671 142 2508
spec 26897 5 26898
spec 26893 1 26899
= 26199 12447
imp 26901 89
all 26902
imp 26903 89
imp 26904 89
all 26905
imp 26906 89
= 26883 12818
imp 26908 89
all 26909
imp 26910 89
imp 26911 89
all 26912
imp 26913 89
imp 12817 26890
imp 26914 26915
= 26529 10483
imp 26917 89
all 26918
imp 26919 89
imp 26920 89
all 26921
imp 26922 89
= 26529 1638
imp 26924 89
all 26925
imp 26926 89
imp 26927 89
all 26928
imp 26929 89
imp 10482 26930
imp 26923 26931
all 26932
spec 16499 5 16501
spec 26933 127 26934
spec 26916 1 26935
imp 11745 1943
= 26475 501
imp 26938 89
all 26939
imp 26940 89
imp 26941 89
imp 2040 26942
imp 26943 89
imp 12295 26944
imp 26945 89
imp 26937 26946
imp 26947 89
imp 26948 12825
spec 26263 142 26264
spec 26949 5 26950
mp 744 26951 2508
mp 26907 26936 26952
imp 12797 12817
imp 10284 26954
+ 1367 1635
= 26956 10483
imp 26957 89
all 26958
imp 26959 89
imp 26960 89
all 26961
imp 26962 89
= 26956 1638
imp 26964 89
all 26965
imp 26966 89
imp 26967 89
all 26968
imp 26969 89
imp 10482 26970
imp 26963 26971
all 26972
spec 16499 127 16501
spec 26973 17 26974
spec 26955 1 26975
mp 769 26976 2508
= 12512 762
imp 26978 89
all 26979
imp 26980 89
imp 26981 89
all 26982
imp 26983 89
imp 12666 3147
spec 10492 1 10493
spec 26985 17 26986
imp 11745 338
= 26475 142
imp 26989 89
all 26990
imp 26991 89
imp 26992 89
imp 2040 26993
imp 26994 89
imp 12295 26995
imp 26996 89
imp 26988 26997
imp 26998 89
= 3139 10277
imp 27000 89
all 27001
imp 27002 89
imp 27003 89
all 27004
imp 27005 89
imp 26999 27006
spec 12542 142 12543
spec 27007 1 27008
mp 757 27009 2508
mp 26984 26987 27010
mp 26213 26977 27011
mp 12652 26953 27012
mp 26206 26900 27013
mp 741 2508 2508
intro 27015
intro 27016
mp 743 2508 27017
intro 27018
dne 27019
= 0 142
imp 27021 89
= 2 501
imp 27023 89
all 27024
imp 27025 89
spec 4932 142 4933
spec 112 142 2508
mp 27026 27027 27028
subst 206 0 142 2508 5009
mp 722 2508 27030
intro 27031
mp 27022 27029 27032
mp 728 27020 27033
mp 732 2508 2508
intro 27035
intro 27036
mp 739 27034 27037
intro 27038
dne 27039
mp 732 27014 27040
mp 754 2508 2508
intro 27042
intro 27043
mp 756 2508 27044
intro 27045
dne 27046
mp 728 27047 27033
mp 752 27048 3081
intro 27049
dne 27050
mp 536 27041 27051
mp 119 2508 27052
intro 27053
mp 745 2508 2508
intro 27055
intro 27056
mp 756 2508 27057
intro 27058
dne 27059
mp 722 27060 2508
subst 386 1 17 27061 2627
+ 501 705
+ 142 48
= 27063 27064
imp 27065 89
all 27066
imp 27067 89
imp 27068 89
all 27069
imp 27070 89
imp 27071 3714
imp 3714 27071
imp 27073 89
imp 27072 27074
+ 758 705
= 27076 707
imp 27077 89
all 27078
imp 27079 89
imp 27080 89
all 27081
imp 27082 89
imp 27083 4291
imp 4291 27083
imp 27085 89
imp 27084 27086
imp 27087 89
spec 720 127 2508
spec 27088 17 27089
mp 27072 2508 2508
intro 27091
intro 27092
mp 27075 27090 27093
intro 27094
dne 27095
+ 758 69
= 27097 12778
imp 27098 89
all 27099
imp 27100 89
imp 27101 89
all 27102
imp 27103 89
subst 27104 142 0 2508 2508
mp 27071 27096 27105
subst 4291 17 1 27062 27106
mp 724 2508 2508
intro 27108
intro 27109
mp 743 2508 27110
intro 27111
dne 27112
mp 722 27113 2508
subst 543 127 1 27107 27114
mp 119 2508 27115
intro 27116
mp 11742 27054 27117
intro 27118
dne 27119
intro 27120
mp 770 2508 27121
= 26199 762
imp 27123 89
all 27124
imp 27125 89
imp 27126 89
all 27127
imp 27128 89
= 760 12853
imp 27130 89
all 27131
imp 27132 89
imp 27133 89
all 27134
imp 27135 89
= 10276 12861
imp 27137 89
all 27138
imp 27139 89
imp 27140 89
all 27141
imp 27142 89
imp 26890 12817
imp 27143 27144
spec 26973 5 26974
spec 27145 17 27146
imp 26890 16581
spec 10492 5 10493
spec 27148 127 27149
mp 26907 27150 26952
mp 27136 27147 27151
subst 27006 1 5 3758 27010
mp 27129 27152 27153
intro 27154
mp 771 27122 27155
intro 27156
intro 27157
intro 27158
gen 27159
gen 27160
gen 27161
gen 27162
gen 27163
mp 781 26882 27164
intro 27165
* 0 17
+ 142 27167
= 27168 1
= 706 1
= 706 128
refl 707
law 27172
subst 27171 48 0 24614 27173
subst 27170 3370 17 3376 27174
subst 27169 707 17 27175 2508
= 1 27168
= 27168 143
spec 49 5 2508
refl 706
law 27180
subst 27178 705 0 27179 27181
subst 27169 3372 127 10777 27182
subst 27177 706 127 27183 27181
subst 4291 706 17 27176 27184
mp 3714 2508 27185
intro 27186
gen 27187
mp 710 2508 27188
intro 27189
dne 27190
mp 37 2508 27191
intro 27192
gen 27193
mp 713 2508 27194
intro 27195
dne 27196
intro 27197
mp 715 2508 27198
+ 142 705
= 27200 707
imp 27201 89
all 27202
imp 27203 89
imp 27204 89
all 27205
imp 27206 89
+ 17 705
= 27208 707
imp 27209 89
all 27210
imp 27211 89
imp 27212 89
all 27213
imp 27214 89
spec 703 0 2508
spec 27215 5 27216
subst 27207 5 1 2508 27217
intro 27218
mp 716 27199 27219
intro 27220
gen 27221
gen 27222
mp 721 27166 27223
intro 27224
+ 5 16786
+ 5 70
= 27226 27227
imp 27228 89
all 27229
imp 27230 89
spec 700 0 2508
+ 1 16737
= 27233 27233
spec 27229 0 2508
refl 27233
law 27236
mp 27234 27235 27237
intro 27238
mp 27231 27232 27239
intro 27240
gen 27241
gen 27242
mp 704 27225 27243
intro 27244
= 26956 12870
imp 27246 89
all 27247
imp 27248 89
imp 27249 89
all 27250
imp 27251 89
+ 1512 1652
+ 758 1654
= 27253 27254
imp 27255 89
all 27256
imp 27257 89
imp 27258 89
all 27259
imp 27260 89
* 1512 148
+ 1367 27262
= 27263 12870
imp 27264 89
all 27265
imp 27266 89
spec 27259 150 2508
* 1367 150
+ 758 27269
* 1367 25
+ 142 27271
= 27270 27272
spec 27265 25 2508
= 27263 1
+ 10300 1597
* 1512 142
+ 1367 27277
* 1512 17
+ 27278 27279
= 27280 1
+ 501 13053
+ 27282 1597
+ 758 3164
+ 27284 27279
= 27285 1
+ 12457 13053
+ 758 27279
+ 27288 3164
= 27289 1
+ 12861 13053
+ 26529 3164
= 27292 1
+ 10143 142
+ 12917 27294
* 1512 150
+ 501 27296
= 1 27297
= 27297 1
+ 12917 10143
+ 142 27300
* 5 1512
* 127 1512
+ 27302 27303
+ 501 27304
= 27305 1
+ 142 10143
+ 12917 27307
+ 501 27303
+ 27302 27309
+ 27302 1
= 27310 27311
spec 10184 10143 10185
refl 27308
law 27314
subst 27312 27307 27294 27313 27315
+ 501 27311
+ 27302 5292
= 27317 27318
+ 758 8
+ 5 5522
= 27320 27321
all 27322
spec 34 142 2508
spec 27323 12917 27324
spec 27319 10143 27325
subst 27306 27308 27295 27316 27326
= 27297 5292
= 27296 1
* 1367 42
* 1512 653
= 27331 1
+ 1599 13053
+ 1635 3164
= 27334 1
+ 12917 13053
+ 27302 3164
= 27337 27311
= 1637 4920
spec 66 1367 2508
spec 27339 17 27340
refl 27336
law 27342
subst 27338 13053 10143 27341 27343
+ 1 3164
= 27334 27345
spec 27339 1 27340
refl 27333
law 27348
subst 27346 1599 12917 27347 27349
subst 27335 27336 27300 27344 27350
* 1512 8
+ 1635 1637
= 27352 27353
* 1545 8
+ 1652 1654
= 27355 27356
all 27357
spec 74 1367 2508
spec 27358 1 27359
spec 27354 17 27360
subst 27332 27333 27300 27351 27361
= 27296 1637
refl 27271
law 27364
subst 27363 25 42 10692 27365
subst 27329 27330 27300 27362 27366
refl 27272
law 27368
subst 27328 27271 27300 27367 27369
subst 27299 27301 27295 27327 27370
subst 27298 27272 27295 27371 27369
+ 12917 142
+ 27373 10143
+ 27302 501
+ 27375 27303
= 27376 1
+ 27375 1
= 27378 27318
* 17 1545
+ 27380 5
+ 27381 1
+ 27380 8
= 27382 27383
all 27384
spec 23 12917 2508
spec 27385 142 27386
spec 27379 10143 27387
subst 27377 27308 27295 27316 27388
+ 27373 13053
+ 27375 3164
= 27391 27378
refl 27390
law 27393
subst 27392 13053 10143 27341 27394
= 27292 27345
= 26529 1
+ 142 12917
spec 10184 12917 10185
= 26529 5292
refl 12861
law 27401
subst 27400 1599 12917 27347 27402
subst 27397 27398 27373 27399 27403
refl 27291
law 27405
subst 27396 12861 27373 27404 27406
subst 27293 27390 27374 27395 27407
subst 27293 27374 27295 27389 27408
subst 27293 27295 27272 27372 27409
= 27289 27345
refl 27287
law 27412
subst 27411 12457 12861 2508 27413
subst 27290 27291 27272 27410 27414
+ 10143 501
+ 12925 27416
= 1 27289
+ 12925 501
+ 27419 10143
* 17 1512
+ 27421 758
+ 27422 27303
= 27423 1
+ 501 10143
+ 12925 27425
+ 758 27303
+ 27421 27427
+ 27421 1
= 27428 27429
spec 19613 10143 19614
refl 27426
law 27432
subst 27430 27425 27416 27431 27433
+ 27422 1
+ 27421 5522
= 27435 27436
* 127 1545
+ 27438 5
+ 27439 1
+ 27438 8
= 27440 27441
all 27442
spec 23 12925 2508
spec 27443 501 27444
spec 27437 10143 27445
subst 27424 27426 27417 27434 27446
+ 27419 13053
+ 27422 3164
= 27449 27435
refl 27448
law 27451
subst 27450 13053 10143 27341 27452
= 27288 1
+ 501 12925
spec 19613 12925 19614
= 27288 5522
spec 27339 5 27340
refl 12457
law 27459
subst 27457 1597 12925 27458 27460
subst 27454 27455 27419 27456 27461
subst 27411 12457 27419 27462 27413
subst 27290 27448 27420 27453 27463
subst 27290 27420 27417 27447 27464
subst 27418 27287 27417 27465 27413
+ 27416 12925
+ 27303 758
+ 27468 27421
= 27469 1
+ 10143 27419
+ 27303 27429
+ 27303 1
+ 27421 27473
= 27472 27474
* 142 1545
+ 27476 8
+ 27476 1
+ 5 27478
= 27477 27479
all 27480
spec 34 10143 2508
spec 27481 12925 27482
spec 27475 501 27483
+ 10143 27455
+ 758 27421
+ 27303 27486
= 27487 27473
refl 27485
law 27489
subst 27488 27455 27419 27456 27490
+ 27468 1
+ 27303 5522
= 27492 27493
+ 27476 5
+ 27495 1
= 27496 27477
all 27497
spec 23 10143 2508
spec 27498 501 27499
spec 27494 12925 27500
subst 27470 27485 27471 27491 27501
subst 27470 27471 27417 27484 27502
+ 27416 1597
+ 27468 27279
= 27505 27492
refl 27504
law 27507
subst 27506 1597 12925 27458 27508
+ 1 27279
= 27285 27510
= 27284 1
= 27284 5522
refl 27282
law 27514
subst 27513 13053 10143 27341 27515
subst 27512 27425 27416 27431 27516
refl 27283
law 27518
subst 27511 27282 27416 27517 27519
subst 27286 27504 27467 27509 27520
subst 27286 27467 27417 27503 27521
subst 27286 27417 27287 27466 27522
subst 27286 27287 27272 27415 27523
= 27280 27510
refl 27276
law 27526
subst 27525 10300 27282 2508 27527
subst 27281 27283 27272 27524 27528
+ 10193 758
+ 12925 27530
= 1 27280
+ 27530 12925
* 142 1512
+ 27534 1367
+ 27535 27421
= 27536 1
+ 12925 758
+ 10193 27538
+ 27534 27429
+ 27534 1
+ 27421 27541
= 27540 27542
* 501 1545
+ 27544 8
+ 27544 1
+ 5 27546
= 27545 27547
all 27548
spec 34 10193 2508
spec 27549 12925 27550
spec 27543 758 27551
+ 758 12925
+ 10193 27553
+ 1367 27421
+ 27534 27555
= 27556 27541
spec 5495 12925 5496
refl 27554
law 27559
subst 27557 27553 27538 27558 27560
+ 27535 1
+ 27534 4341
= 27562 27563
+ 27544 5
+ 27565 1
= 27566 27545
all 27567
spec 23 10193 2508
spec 27568 758 27569
spec 27564 12925 27570
subst 27537 27554 27539 27561 27571
subst 27537 27539 27531 27552 27572
+ 27530 1597
+ 27535 27279
= 27575 27562
refl 27574
law 27577
subst 27576 1597 12925 27458 27578
= 27278 1
+ 758 10193
spec 5495 10193 5496
= 27278 4341
spec 27339 127 27340
refl 10300
law 27585
subst 27583 10299 10193 27584 27586
subst 27580 27581 27530 27582 27587
subst 27525 10300 27530 27588 27527
subst 27281 27574 27533 27579 27589
subst 27281 27533 27531 27573 27590
subst 27532 27276 27531 27591 27527
+ 12925 10193
+ 758 27593
+ 27421 27534
+ 1367 27595
= 27596 1
+ 12925 27581
+ 1367 27534
+ 27421 27599
= 27600 27429
refl 27598
law 27602
subst 27601 27581 27530 27582 27603
+ 1367 27429
+ 27421 4341
= 27605 27606
spec 5559 12925 5560
spec 27607 10193 27608
subst 27597 27598 27531 27604 27609
= 27263 4341
= 27262 1
* 1367 653
* 1512 591
= 27614 1
+ 1597 10299
+ 27279 27277
= 27617 1
+ 12925 10299
+ 27421 27277
= 27620 27429
refl 27619
law 27622
subst 27621 10299 10193 27584 27623
+ 1 27277
= 27617 27625
refl 27616
law 27627
subst 27626 1597 12925 27458 27628
subst 27618 27619 27593 27624 27629
* 1512 25
+ 27279 1637
= 27631 27632
spec 27358 5 27359
spec 27633 127 27634
subst 27615 27616 27593 27630 27635
= 27262 1637
spec 10100 5 10101
refl 27269
law 27639
subst 27637 150 653 27638 27640
subst 27612 27613 27593 27636 27641
refl 27270
law 27643
subst 27611 27269 27593 27642 27644
subst 27275 27594 27531 27610 27645
subst 27275 27531 27276 27592 27646
subst 27275 27276 27272 27529 27647
mp 27273 27274 27648
intro 27649
mp 27267 27268 27650
intro 27651
mp 27261 2508 27652
intro 27653
gen 27654
mp 12864 2508 27655
intro 27656
dne 27657
mp 27252 2508 27658
intro 27659
gen 27660
mp 12867 2508 27661
intro 27662
dne 27663
mp 27143 2508 27664
intro 27665
gen 27666
mp 608 2508 27667
intro 27668
dne 27669
mp 27136 2508 27670
intro 27671
gen 27672
mp 611 2508 27673
intro 27674
dne 27675
intro 27676
intro 27677
gen 27678
gen 27679
gen 27680
gen 27681
mp 694 27245 27682
intro 27683
+ 5 142
= 522 27685
imp 27686 89
all 27687
imp 27688 89
imp 27689 136
imp 688 27690
+ 5 501
= 184 27692
imp 27693 89
all 27694
imp 27695 89
imp 27696 123
imp 26206 27697
all 27698
spec 661 17 2508
spec 27699 5 27700
spec 27691 1 27701
mp 482 27702 2508
= 128 653
imp 27704 89
all 27705
imp 27706 89
imp 1458 5656
imp 13567 27708
spec 15659 17 15660
spec 27709 42 27710
mp 666 27711 2508
spec 27705 1 2508
mp 16507 27713 10692
intro 27714
mp 27707 27712 27715
mp 657 27703 27716
mp 123 18694 27717
= 7 594
imp 27719 89
all 27720
imp 27721 89
= 184 27685
imp 27723 89
all 27724
imp 27725 89
imp 27726 123
imp 681 27727
spec 27699 1 27700
spec 27728 5 27729
= 26317 12439
imp 27731 89
all 27732
imp 27733 89
imp 27734 89
all 27735
imp 27736 89
imp 688 27737
imp 26206 16652
all 27739
spec 494 17 2508
spec 27740 5 27741
spec 27738 1 27742
mp 482 27743 2508
mp 491 27730 27744
= 128 594
imp 27746 89
all 27747
imp 27748 89
spec 12222 10704 12223
mp 280 27750 2508
= 18 10704
spec 27747 5 2508
mp 27752 27753 10710
intro 27754
mp 27749 27751 27755
mp 27722 27745 27756
mp 219 27718 27757
intro 27758
intro 27759
intro 27760
gen 27761
gen 27762
gen 27763
mp 672 27684 27764
intro 27765
+ 653 1
= 27767 17
imp 27768 89
all 27769
imp 27770 89
= 522 591
imp 27772 89
all 27773
imp 27774 89
+ 591 1
= 27776 5
imp 27777 89
all 27778
imp 27779 89
imp 27780 5656
imp 27775 27781
spec 15659 42 15660
spec 27782 5 27783
mp 657 27784 2508
imp 201 27780
imp 681 27786
+ 17801 1
= 27788 5
imp 27789 89
all 27790
imp 27791 89
imp 201 27792
imp 26206 27793
all 27794
spec 651 17 2508
spec 27795 1 27796
spec 27787 5 27797
mp 491 27798 27744
mp 215 24675 2508
mp 363 27799 27800
mp 27771 27785 27801
mp 15645 15646 27802
intro 27803
dne 27804
intro 27805
intro 27806
gen 27807
gen 27808
gen 27809
mp 662 27766 27810
intro 27811
= 128 258
imp 27813 89
all 27814
imp 27815 89
imp 5656 136
imp 27816 27817
spec 19001 6 19002
spec 27818 1 27819
mp 15684 27820 15690
mp 201 27821 2508
= 10106 17
imp 27823 89
all 27824
imp 27825 89
= 174 17
imp 27827 89
all 27828
imp 27829 89
= 10106 150
imp 27831 89
all 27832
imp 27833 89
+ 142 501
+ 27835 1
= 27836 148
imp 27837 89
all 27838
imp 27839 89
= 27836 5
imp 27841 89
all 27842
imp 27843 89
imp 10683 27844
imp 27840 27845
+ 501 758
+ 27847 1
= 27848 17
imp 27849 89
all 27850
imp 27851 89
= 27848 5
imp 27853 89
all 27854
imp 27855 89
imp 123 27856
imp 27852 27857
all 27858
spec 140 594 2508
spec 27859 25 27860
spec 27846 5 27861
= 27836 3423
imp 27863 89
all 27864
imp 27865 89
imp 5296 27866
imp 19049 27867
= 17477 1332
imp 27869 89
all 27870
imp 27871 89
imp 123 27872
imp 24322 27873
all 27874
+ 10812 1
= 27876 150
imp 27877 89
all 27878
imp 27879 89
imp 123 27880
imp 24333 27881
all 27882
all 27883
spec 159 17 2508
spec 27884 17 27885
spec 27875 127 27886
spec 27868 1 27887
mp 12108 27888 21075
imp 207 5296
imp 10586 27890
spec 589 127 2508
spec 27891 1 27892
+ 148 595
= 604 27894
imp 27895 89
all 27896
imp 27897 89
imp 27898 89
all 27899
imp 27900 89
imp 27901 11628
imp 11628 27901
imp 27903 89
imp 27902 27904
+ 10801 761
= 760 27906
imp 27907 89
all 27908
imp 27909 89
imp 27910 89
all 27911
imp 27912 89
imp 27913 10586
imp 10586 27913
imp 27915 89
imp 27914 27916
imp 27917 89
+ 626 1599
= 12659 27919
imp 27920 89
all 27921
imp 27922 89
imp 27923 89
all 27924
imp 27925 89
imp 27926 10596
imp 10596 27926
imp 27928 89
imp 27927 27929
imp 27930 89
all 27931
spec 641 127 2508
spec 27932 17 27933
spec 27918 1 27934
mp 27902 2508 2508
intro 27936
intro 27937
mp 27905 27935 27938
intro 27939
dne 27940
subst 12652 5 25 10703 2508
mp 27901 27941 27942
mp 11628 27893 27943
mp 207 27944 2508
mp 1458 27889 27945
mp 27834 27862 27946
= 150 1
imp 27948 10683
spec 125 25 2508
spec 27949 5 27950
mp 120 27951 2508
mp 27830 27947 27952
intro 27953
spec 14477 5 14478
mp 2060 27955 2508
= 3372 1
= 3372 128
subst 27958 0 1 4995 10842
subst 27957 25 5 2508 27959
subst 6129 3370 5 27960 10843
mp 37 27956 27961
intro 27962
mp 207 27954 27963
mp 27826 2508 27964
intro 27965
gen 27966
mp 122 27822 27967
intro 27968
dne 27969
intro 27970
intro 27971
gen 27972
gen 27973
gen 27974
mp 652 27812 27975
intro 27976
imp 26567 11628
spec 470 17 2508
spec 27978 1 27979
+ 626 472
+ 3372 474
= 27981 27982
imp 27983 89
all 27984
imp 27985 89
imp 27986 89
all 27987
imp 27988 89
+ 594 592
+ 3370 595
= 27990 27991
imp 27992 89
all 27993
imp 27994 89
imp 27995 89
all 27996
imp 27997 89
= 673 16333
imp 27999 89
all 28000
imp 28001 89
imp 28002 89
all 28003
imp 28004 89
imp 27998 28005
+ 591 759
+ 594 761
= 28007 28008
imp 28009 89
all 28010
imp 28011 89
imp 28012 89
all 28013
imp 28014 89
imp 28015 12860
all 28016
+ 591 1597
+ 594 1599
= 28018 28019
imp 28020 89
all 28021
imp 28022 89
imp 28023 89
all 28024
imp 28025 89
= 26883 3140
imp 28027 89
all 28028
imp 28029 89
imp 28030 89
all 28031
imp 28032 89
imp 28026 28033
all 28034
all 28035
spec 616 17 2508
spec 28036 1 28037
spec 28017 0 28038
spec 28006 5 28039
+ 10040 592
= 28041 674
imp 28042 89
all 28043
imp 28044 89
imp 28045 89
all 28046
imp 28047 89
= 1 3370
refl 21873
law 28050
subst 28049 21873 5 21877 28051
spec 27738 8 27742
mp 634 28053 2508
subst 27737 8 8 16511 28054
subst 28048 5 21873 28052 28055
mp 27989 28040 28056
mp 26313 27980 28057
intro 28058
mp 635 2508 28059
= 27981 484
imp 28061 89
all 28062
imp 28063 89
imp 28064 89
all 28065
imp 28066 89
+ 10040 595
= 26317 28068
imp 28069 89
all 28070
imp 28071 89
imp 28072 89
all 28073
imp 28074 89
imp 28048 28075
spec 27740 8 27741
spec 28076 5 28077
+ 10773 595
= 26317 28079
imp 28080 89
all 28081
imp 28082 89
imp 28083 89
all 28084
imp 28085 89
imp 28005 27998
imp 12860 28015
all 28088
imp 28033 28026
all 28090
all 28091
spec 621 17 2508
spec 28092 1 28093
spec 28089 0 28094
spec 28087 5 28095
spec 26568 1 26569
mp 445 28097 2508
mp 26313 28096 28098
subst 28086 8 8 16511 28099
subst 28048 21873 5 21877 28100
mp 28067 28078 28101
intro 28102
mp 636 28060 28103
intro 28104
gen 28105
gen 28106
gen 28107
mp 642 27977 28108
intro 28109
= 473 1726
imp 28111 89
all 28112
imp 28113 89
imp 28114 89
all 28115
imp 28116 89
+ 17 16778
= 28118 457
imp 28119 89
all 28120
imp 28121 89
spec 28115 0 2508
= 27226 1714
spec 28120 1 2508
= 28118 1
= 163 1
+ 0 163
= 1 28128
= 28128 1
+ 0 2578
spec 3 2578 2508
= 28128 2
refl 1714
law 28134
subst 28133 70 2578 11176 28135
subst 28130 28131 2578 28132 28136
subst 28129 1714 2578 28137 28135
subst 28127 2578 1714 28138 11176
subst 11466 70 5 2508 11468
subst 543 70 1714 28139 28140
= 28118 25
refl 27226
law 28143
subst 28142 16786 0 16808 28144
subst 28126 21873 5 21877 28145
subst 28126 5 1714 28141 28146
mp 28124 28125 28147
intro 28148
mp 28122 28123 28149
intro 28150
mp 28117 2508 28151
intro 28152
gen 28153
mp 467 2508 28154
intro 28155
dne 28156
intro 28157
gen 28158
gen 28159
mp 625 28110 28160
intro 28161
+ 10216 759
+ 10082 761
= 28163 28164
imp 28165 89
all 28166
imp 28167 89
imp 28168 89
all 28169
imp 28170 89
+ 142 758
+ 28172 1597
+ 27835 1599
= 28173 28174
imp 28175 89
all 28176
imp 28177 89
imp 28178 89
all 28179
imp 28180 89
= 10239 28164
imp 28182 89
all 28183
imp 28184 89
spec 28179 5 2508
spec 28183 1 2508
= 10239 1
= 1 10113
= 10113 1
subst 28190 10081 10077 10112 10120
subst 28189 596 10077 28191 10119
subst 10313 10077 596 28192 10318
subst 10324 604 605 2508 10326
subst 10310 10292 596 28193 28194
= 1 10309
subst 28196 10291 10171 10328 10326
subst 28188 10215 10171 10238 10243
subst 28188 10171 10291 28197 28198
subst 28188 10291 596 28195 28199
mp 597 28187 28200
intro 28201
mp 28185 28186 28202
intro 28203
mp 28181 2508 28204
intro 28205
gen 28206
mp 608 2508 28207
intro 28208
dne 28209
mp 28171 2508 28210
intro 28211
gen 28212
mp 611 2508 28213
intro 28214
dne 28215
intro 28216
gen 28217
gen 28218
gen 28219
gen 28220
mp 622 28162 28221
intro 28222
subst 28190 10077 10292 10319 28191
subst 28188 596 10292 28224 2508
= 1 10239
subst 28226 593 10171 28198 10242
subst 10310 10171 593 28227 10328
subst 10310 593 10292 28225 28228
mp 10293 10308 28229
mp 606 10290 28230
intro 28231
mp 10288 10289 28232
intro 28233
mp 10284 2508 28234
intro 28235
gen 28236
mp 599 2508 28237
intro 28238
dne 28239
mp 769 2508 28240
intro 28241
gen 28242
mp 602 2508 28243
intro 28244
dne 28245
intro 28246
gen 28247
gen 28248
gen 28249
gen 28250
mp 617 28223 28251
intro 28252
= 16307 17
imp 28254 89
all 28255
imp 28256 89
= 128 163
imp 28258 89
all 28259
imp 28260 89
= 143 161
imp 28262 89
all 28263
imp 28264 89
= 162 5
imp 28266 89
all 28267
imp 28268 89
imp 28269 1458
imp 28265 28270
spec 17797 70 17798
spec 28271 5 28272
= 143 472
imp 28274 89
all 28275
imp 28276 89
imp 250 28277
spec 585 17 2508
spec 28278 1 28279
mp 206 2508 5010
intro 28281
mp 4930 4936 28282
mp 250 28280 28283
mp 28261 28273 28284
imp 28127 28269
spec 125 70 2508
spec 28286 5 28287
mp 465 28288 2508
mp 28257 28285 28289
intro 28290
= 163 340
subst 28292 1 0 2508 11468
subst 28127 16786 0 16808 28293
subst 543 70 0 28294 28140
mp 296 2508 28295
intro 28296
mp 207 28291 28297
mp 132 2508 28298
intro 28299
gen 28300
mp 467 2508 28301
intro 28302
dne 28303
intro 28304
intro 28305
gen 28306
gen 28307
mp 590 28253 28308
intro 28309
+ 11380 1
= 28311 69
imp 28312 89
all 28313
imp 28314 89
= 25 11380
imp 28316 89
all 28317
imp 28318 89
= 128 20270
imp 28320 89
all 28321
imp 28322 89
+ 20270 1
= 28324 5
imp 28325 89
all 28326
imp 28327 89
imp 28328 136
imp 28323 28329
spec 19001 16750 19002
spec 28330 59 28331
= 5 16750
imp 543 136
spec 125 5 2508
spec 28334 16750 28335
= 1 11380
refl 16750
law 28338
subst 28337 16750 5 19534 28339
mp 28333 28336 28340
mp 28319 28332 28341
= 28324 163
imp 28343 89
all 28344
imp 28345 89
imp 250 28346
imp 12108 28347
= 162 472
imp 28349 89
all 28350
imp 28351 89
imp 123 28352
imp 19049 28353
all 28354
spec 10020 5 10021
spec 28355 51 28356
spec 28348 1 28357
mp 9869 28358 9937
mp 250 28359 2508
mp 28315 28342 28360
intro 28361
gen 28362
gen 28363
mp 586 28310 28364
intro 28365
= 16307 142
imp 28367 89
imp 305 28368
imp 28369 89
imp 28370 89
all 28371
imp 28372 89
imp 301 28373
imp 28374 89
imp 26347 28375
imp 28376 89
imp 28377 89
all 28378
imp 25516 89
imp 280 28380
imp 28381 89
imp 28382 89
all 28383
imp 28384 89
imp 328 28385
imp 28386 89
imp 324 28387
imp 28388 89
imp 28389 89
all 28390
imp 28391 89
spec 336 17 2508
spec 28392 5 28393
= 473 26330
imp 28395 89
all 28396
imp 28397 89
imp 28398 89
all 28399
imp 28400 89
spec 28399 1 2508
+ 127 16786
= 27227 28403
spec 570 0 2508
= 456 1
+ 163 17
= 28407 1
+ 142 16778
= 1 28409
= 28409 1
= 28409 143
refl 28403
law 28413
subst 28412 16786 0 16808 28414
subst 28411 3372 127 10777 28415
subst 28410 28403 127 28416 28414
= 162 501
imp 28418 89
imp 536 28419
imp 28420 89
imp 28421 89
all 28422
imp 28423 89
imp 1229 28424
imp 28425 89
imp 26616 28426
imp 28427 89
imp 2130 1943
= 26367 501
imp 28430 89
all 28431
imp 28432 89
imp 28433 89
imp 305 28434
imp 28435 89
imp 1229 28436
imp 28437 89
imp 28429 28438
imp 28439 89
imp 28440 28367
imp 28428 28441
imp 722 296
= 10012 758
imp 28444 89
imp 2040 28445
imp 28446 89
imp 28447 89
all 28448
imp 28449 89
imp 728 28450
imp 28451 89
imp 28443 28452
imp 28453 89
imp 722 1758
= 746 758
imp 28456 89
all 28457
imp 28458 89
imp 28459 89
imp 536 28460
imp 28461 89
imp 728 28462
imp 28463 89
imp 28455 28464
imp 28465 89
imp 28466 538
imp 28454 28467
all 28468
= 307 1367
imp 28470 89
imp 305 28471
imp 28472 89
imp 28473 89
all 28474
imp 28475 89
imp 301 28476
imp 28477 89
imp 297 28478
imp 28479 89
imp 295 10375
= 341 1367
imp 28482 89
all 28483
imp 28484 89
imp 28485 89
imp 280 28486
imp 28487 89
imp 301 28488
imp 28489 89
imp 28481 28490
imp 28491 89
= 281 758
imp 28492 28493
imp 28480 28494
all 28495
all 28496
spec 566 127 2508
spec 28497 17 28498
spec 28469 1 28499
spec 28442 5 28500
mp 28377 28501 2508
mp 794 28502 2508
subst 28408 127 28403 28417 28503
+ 2578 5
= 1 28407
= 28407 42
refl 364
law 28508
subst 28507 70 2578 11176 28509
subst 28506 364 28505 28510 28509
+ 5 2578
spec 16507 2578 16508
= 456 25
refl 27227
law 28515
subst 28514 70 2578 11176 28516
subst 28406 28512 28505 28513 28517
subst 28406 28505 364 28511 28518
subst 28406 364 28403 28504 28519
mp 28404 28405 28520
intro 28521
mp 572 28402 28522
intro 28523
mp 28401 2508 28524
intro 28525
gen 28526
mp 28379 28394 28527
intro 28528
dne 28529
intro 28530
gen 28531
gen 28532
gen 28533
mp 579 28366 28534
intro 28535
imp 2130 295
= 24218 501
imp 28538 89
imp 536 28539
imp 28540 89
imp 28541 89
all 28542
imp 28543 89
imp 1229 28544
imp 28545 89
imp 28537 28546
imp 28547 89
imp 28440 311
imp 28548 28549
imp 1229 28550
imp 28466 541
imp 28454 28552
imp 728 28553
all 28554
imp 28493 89
imp 280 28556
imp 28557 89
imp 28492 28558
imp 28480 28559
imp 301 28560
all 28561
all 28562
spec 560 127 2508
spec 28563 17 28564
spec 28555 5 28565
spec 28551 1 28566
mp 301 28567 12243
mp 318 28568 2508
mp 352 28569 2508
mp 282 2508 2508
intro 28571
intro 28572
mp 284 28570 28573
intro 28574
dne 28575
mp 282 2508 28576
intro 28577
= 306 2578
subst 28579 17 0 2508 11359
subst 24260 705 0 27179 28580
subst 16820 69 0 28581 16822
subst 16814 2 1 16390 28582
subst 16814 1 127 26860 28583
mp 282 2508 28584
intro 28585
mp 2185 28578 28586
intro 28587
dne 28588
intro 28589
intro 28590
gen 28591
gen 28592
gen 28593
gen 28594
mp 567 28536 28595
intro 28596
mp 315 2508 2508
intro 28598
intro 28599
mp 317 2508 28600
intro 28601
dne 28602
mp 301 28603 2508
= 1302 142
imp 28605 89
imp 2135 28606
imp 28607 89
+ 11851 1
= 28609 758
imp 28610 89
imp 2040 28611
imp 28612 89
imp 6129 1851
+ 527 5
= 28615 501
imp 28616 89
imp 732 28617
imp 28618 89
+ 11851 17
= 28620 758
imp 28621 89
imp 1967 28622
imp 28623 89
imp 26696 26731
imp 28624 28625
* 758 501
+ 28627 127
= 28628 1367
imp 28629 89
imp 14463 28630
imp 28631 89
imp 15068 14476
imp 28633 89
imp 26715 28634
imp 28632 28635
all 28636
* 1367 758
+ 28638 17
= 28639 1512
imp 28640 89
imp 17848 28641
imp 28642 89
imp 14775 544
imp 28644 89
imp 26729 28645
imp 28643 28646
all 28647
all 28648
spec 26749 127 26765
spec 28649 5 28650
spec 28637 1 28651
spec 28626 17 28652
mp 28619 28653 2508
mp 26676 28654 2508
mp 1850 2508 2508
intro 28656
intro 28657
mp 28614 28655 28658
intro 28659
dne 28660
subst 28613 5 17 28661 2508
intro 28662
mp 26676 28663 26779
mp 532 2508 28664
intro 28665
gen 28666
mp 26670 2508 28667
intro 28668
dne 28669
intro 28670
mp 26671 28671 26793
intro 28672
mp 2135 28673 26801
intro 28674
mp 1229 26813 2508
mp 26674 28675 28676
intro 28677
mp 308 2508 2508
intro 28679
intro 28680
mp 310 2508 28681
intro 28682
dne 28683
mp 308 28678 28684
intro 28685
mp 310 2508 16713
intro 28687
dne 28688
mp 305 28686 28689
intro 28690
mp 311 28691 2508
mp 28608 2508 28692
intro 28693
gen 28694
mp 313 28604 28695
intro 28696
dne 28697
intro 28698
intro 28699
intro 28700
gen 28701
gen 28702
gen 28703
gen 28704
mp 561 28597 28705
intro 28706
= 501 208
imp 28708 89
all 28709
spec 251 142 2508
spec 26278 142 26279
mp 19053 28712 26282
intro 26777
intro 28714
mp 531 2508 28715
intro 28716
dne 28717
mp 526 28713 28718
mp 728 28711 28719
= 142 17
imp 542 89
imp 28721 28722
imp 28723 89
= 500 6
imp 28725 89
all 28726
imp 28727 89
* 208 142
+ 28729 127
= 28730 758
imp 28731 89
imp 28728 28732
imp 28733 89
* 208 17
+ 28735 5
= 28736 758
imp 28737 89
imp 188 28738
imp 28739 89
imp 17691 3749
imp 6077 28741
spec 229 142 2508
spec 28742 17 28743
+ 20976 17
= 28745 1367
+ 58 142
= 28747 1367
imp 28748 1233
imp 28746 28749
imp 24091 28750
= 500 258
imp 28752 89
all 28753
imp 28754 89
+ 22119 127
= 28756 1512
+ 22604 501
= 28758 1512
imp 28759 219
imp 28757 28760
imp 28755 28761
all 28762
= 2755 499
imp 28764 89
all 28765
imp 28766 89
+ 21974 142
= 28768 1545
= 1410 1545
imp 28770 219
imp 28769 28771
imp 28767 28772
all 28773
all 28774
= 508 3800
= 511 3800
imp 28777 219
imp 28776 28778
imp 506 28779
all 28780
all 28781
all 28782
all 28783
spec 520 758 2508
spec 28784 1 28785
spec 18752 5 28786
spec 28775 127 28787
spec 28763 17 28788
spec 28751 142 28789
mp 188 28790 2508
mp 28737 28791 2508
mp 28731 28792 2508
mp 10010 28744 28793
= 2755 183
imp 28795 89
all 28796
imp 28797 89
+ 18886 142
= 28799 1367
+ 58 17
= 28801 1367
imp 28802 17691
imp 28800 28803
imp 28798 28804
= 1647 258
imp 28806 89
all 28807
imp 28808 89
+ 22119 501
= 28810 1512
+ 22604 127
= 28812 1512
imp 28813 219
imp 28811 28814
imp 28809 28815
all 28816
= 3679 499
imp 28818 89
all 28819
imp 28820 89
+ 21974 758
= 28822 1545
imp 28823 28771
imp 28821 28824
all 28825
all 28826
spec 18752 127 28786
spec 28827 5 28828
spec 28817 142 28829
spec 28805 17 28830
mp 28728 28831 2508
mp 28731 28832 2508
mp 28737 28833 2508
mp 18992 28794 28834
mp 28721 2508 28835
+ 28729 5
= 28730 28837
= 10099 42
imp 28839 28721
spec 18679 5 18680
spec 28840 28729 28841
= 28799 1
= 1367 1
= 28745 28801
subst 1758 142 17 28835 10724
refl 28736
law 28847
subst 28845 17 142 28846 28848
= 1 28745
subst 28850 28736 758 2508 28848
subst 28844 28736 28837 28849 28851
subst 28843 758 28837 28852 2508
mp 28838 28842 28853
mp 542 28836 28854
intro 28855
intro 28856
mp 28737 2508 2508
intro 28858
intro 28859
mp 28739 2508 28860
intro 28861
dne 28862
mp 28737 28857 28863
intro 28864
mp 188 2508 2508
intro 28866
intro 28867
mp 28739 2508 28868
intro 28869
dne 28870
mp 188 28865 28871
intro 28872
+ 2491 17
= 28874 1367
imp 28875 89
imp 5656 28876
imp 28877 89
subst 28878 501 208 2508 2508
mp 28740 28873 28879
intro 28880
mp 28731 2508 2508
intro 28882
intro 28883
mp 28733 2508 28884
intro 28885
dne 28886
mp 28731 28881 28887
intro 28888
mp 28728 2508 2508
intro 28890
intro 28891
mp 28733 2508 28892
intro 28893
dne 28894
mp 28728 28889 28895
intro 28896
+ 2517 142
= 28898 1367
imp 28899 89
imp 3028 28900
imp 28901 89
subst 28902 501 208 2508 2508
mp 28734 28897 28903
mp 28724 2508 28904
intro 28905
gen 28906
mp 28710 28720 28907
intro 28908
dne 28909
intro 28910
intro 28911
gen 28912
gen 28913
gen 28914
gen 28915
gen 28916
gen 28917
mp 554 28707 28918
intro 28919
s 18684
+ 28921 1
= 28922 18684
imp 28923 89
all 28924
imp 28925 89
spec 196 508 2508
+ 18695 1
= 28928 18684
imp 28929 89
all 28930
imp 28931 89
= 28922 18695
imp 28933 89
all 28934
imp 28935 89
* 1630 127
+ 28937 501
s 28938
+ 28939 1
+ 24001 142
= 28940 28941
imp 28942 89
all 28943
imp 28944 89
+ 28941 1
= 28946 5
imp 28947 89
all 28948
imp 28949 89
= 28940 5
imp 28951 89
all 28952
imp 28953 89
imp 28950 28954
imp 28945 28955
* 3533 142
+ 28957 758
s 28958
+ 28959 1
= 28960 17
imp 28961 89
all 28962
imp 28963 89
= 28960 5
imp 28965 89
all 28966
imp 28967 89
imp 123 28968
imp 28964 28969
all 28970
s 508
spec 140 28972 2508
spec 28971 511 28973
spec 28956 508 28974
+ 18683 502
+ 28976 1
= 28977 18695
imp 28978 89
all 28979
imp 28980 89
= 28922 28976
imp 28982 89
all 28983
imp 28984 89
+ 28937 1630
= 28940 28986
imp 28987 89
all 28988
imp 28989 89
+ 28986 1
= 28991 5
imp 28992 89
all 28993
imp 28994 89
imp 28995 28954
imp 28990 28996
+ 507 499
spec 28971 28998 28973
spec 28997 511 28999
+ 18683 499
+ 29001 1
= 29002 28976
imp 29003 89
all 29004
imp 29005 89
= 28922 29001
imp 29007 89
all 29008
imp 29009 89
+ 28937 502
= 28940 29011
imp 29012 89
all 29013
imp 29014 89
+ 29011 1
= 29016 5
imp 29017 89
all 29018
imp 29019 89
imp 29020 28954
imp 29015 29021
+ 507 258
spec 28971 29023 28973
spec 29022 28998 29024
= 28972 29023
= 28921 1
imp 29027 28954
spec 125 28972 2508
spec 29028 29023 29029
= 1 29001
addS 507 127
law 29032
refl 29023
law 29034
subst 29031 29023 28972 29033 29035
mp 29026 29030 29036
mp 29010 29025 29037
= 23993 18683
imp 29039 89
all 29040
imp 29041 89
+ 28937 1
= 29043 28937
imp 29044 89
all 29045
imp 29046 89
+ 28937 5
= 29016 29048
imp 29049 89
all 29050
imp 29051 89
imp 3028 29052
imp 29047 29053
+ 28957 1
= 29055 28957
imp 29056 89
all 29057
imp 29058 89
+ 28957 17
+ 29060 1
+ 28957 5
= 29061 29062
imp 29063 89
all 29064
imp 29065 89
imp 123 29066
imp 29059 29067
all 29068
* 3574 501
+ 29070 1
= 29071 127
imp 29072 89
all 29073
imp 29074 89
+ 29070 17
+ 29076 1
= 29077 150
imp 29078 89
all 29079
imp 29080 89
imp 123 29081
imp 29075 29082
all 29083
all 29084
spec 159 507 2508
spec 29085 507 29086
spec 29069 258 29087
spec 29054 499 29088
spec 107 507 2508
mp 29042 29089 29090
mp 506 29091 2508
mp 29006 29038 29092
mp 28985 29000 29093
+ 17507 1
= 29095 18695
imp 29096 89
all 29097
imp 29098 89
= 28977 17507
imp 29100 89
all 29101
imp 29102 89
= 28991 24001
imp 29104 89
all 29105
imp 29106 89
= 24002 5
imp 29108 89
all 29109
imp 29110 89
imp 29111 28995
imp 29107 29112
+ 28957 3533
+ 29114 1
= 29115 17
imp 29116 89
all 29117
imp 29118 89
= 29115 5
imp 29120 89
all 29121
imp 29122 89
imp 123 29123
imp 29119 29124
all 29125
spec 140 28998 2508
spec 29126 510 29127
spec 29113 511 29128
* 502 183
+ 29130 1
= 29131 17507
imp 29132 89
all 29133
imp 29134 89
= 28977 29130
imp 29136 89
all 29137
imp 29138 89
* 1630 258
= 28991 29140
imp 29141 89
all 29142
imp 29143 89
+ 29140 1
= 29145 5
imp 29146 89
all 29147
imp 29148 89
imp 29149 28995
imp 29144 29150
* 499 6
spec 29126 29152 29127
spec 29151 510 29153
= 28998 29152
= 28976 1
imp 29156 28995
spec 125 28998 2508
spec 29157 29152 29158
= 1 29130
mulS 499 5
law 29161
refl 29152
law 29163
subst 29160 29152 28998 29162 29164
mp 29155 29159 29165
mp 29139 29154 29166
= 2755 502
imp 29168 89
all 29169
imp 29170 89
= 29145 15776
imp 29172 89
all 29173
imp 29174 89
imp 5656 29175
imp 14415 29176
= 25059 15803
imp 29178 89
all 29179
imp 29180 89
imp 123 29181
imp 14419 29182
all 29183
= 3753 127
imp 29185 89
all 29186
imp 29187 89
* 3574 17
+ 29189 1
= 29190 163
imp 29191 89
all 29192
imp 29193 89
imp 123 29194
imp 29188 29195
all 29196
all 29197
spec 172 499 2508
spec 29198 499 29199
spec 29184 6 29200
spec 29177 1 29201
spec 107 499 2508
mp 29171 29202 29203
mp 201 29204 2508
mp 29135 29167 29205
mp 29103 29129 29206
= 511 511
spec 29097 17 2508
mp 29208 29209 18802
intro 29210
mp 29099 29207 29211
mp 28981 29094 29212
mp 28936 28975 29213
= 511 508
= 18695 1
imp 29216 28950
spec 125 511 2508
spec 29217 508 29218
= 1 18684
refl 508
law 29221
subst 29220 508 501 2508 29222
subst 29216 501 508 29223 2508
mp 29215 29219 29224
mp 28932 29214 29225
mp 28926 28927 29226
intro 29227
mp 201 29228 25350
intro 29229
dne 29230
intro 29231
intro 29232
intro 29233
gen 29234
gen 29235
gen 29236
gen 29237
gen 29238
gen 29239
mp 521 28920 29240
intro 29241
mp 219 24548 10358
spec 28334 1 28335
subst 386 1 5 2508 2627
mp 119 29244 29245
mp 123 2508 29246
intro 29247
mp 1032 29243 29248
intro 29249
gen 29250
gen 29251
mp 498 29242 29252
intro 29253
spec 12452 1 2508
= 475 473
spec 12441 5 2508
+ 142 10011
= 1 29258
refl 473
law 29260
subst 29259 473 475 2508 29261
mp 29256 29257 29262
intro 29263
mp 12443 29255 29264
intro 29265
mp 12454 2508 29266
intro 29267
gen 29268
mp 478 2508 29269
intro 29270
dne 29271
mp 12446 2508 29272
intro 29273
gen 29274
mp 481 2508 29275
intro 29276
dne 29277
intro 29278
gen 29279
gen 29280
gen 29281
mp 495 29254 29282
intro 29283
+ 127 161
= 474 29285
imp 29286 89
all 29287
imp 29288 89
= 474 161
imp 29290 89
all 29291
imp 29292 89
= 595 3423
imp 29294 89
all 29295
imp 29296 89
= 595 142
imp 29298 89
all 29299
imp 29300 89
imp 29297 29301
imp 10586 29302
= 761 18
imp 29304 89
all 29305
imp 29306 89
imp 29307 10591
imp 10596 29308
all 29309
spec 454 127 2508
spec 29310 17 29311
spec 29303 163 29312
= 163 163
spec 29291 5 2508
refl 163
law 29316
mp 29314 29315 29317
intro 29318
mp 29293 29313 29319
= 340 456
spec 29287 1 2508
= 472 1
= 1 29285
refl 456
law 29325
subst 29324 456 457 2508 29326
+ 0 472
= 1 29328
= 29328 1
+ 0 2491
spec 3 2491 2508
= 29328 2
refl 457
law 29334
subst 29333 340 2491 11981 29335
subst 29330 29331 2491 29332 29336
subst 29329 457 2491 29337 29335
subst 29323 2491 457 29338 11981
subst 29323 457 456 29327 29339
mp 29321 29322 29340
intro 29341
mp 29289 29320 29342
mp 2100 2508 29343
intro 29344
gen 29345
mp 460 2508 29346
intro 29347
dne 29348
mp 437 2508 29349
intro 29350
gen 29351
mp 463 2508 29352
intro 29353
dne 29354
intro 29355
gen 29356
gen 29357
mp 471 29284 29358
intro 29359
= 340 10704
imp 29361 89
all 29362
imp 29363 89
= 474 18
imp 29365 89
all 29366
imp 29367 89
imp 29368 11628
imp 12056 29369
= 595 18
imp 29371 89
all 29372
imp 29373 89
imp 29374 10586
imp 11634 29375
all 29376
spec 449 17 2508
spec 29377 1 29378
spec 29370 5 29379
mp 445 29380 2508
subst 11628 8 13 16509 2508
mp 29364 29381 29382
intro 29383
intro 29384
gen 29385
gen 29386
gen 29387
mp 455 29360 29388
intro 29389
= 474 626
imp 29391 89
all 29392
= 10900 142
imp 29394 89
all 29395
imp 29396 89
spec 102 142 2508
subst 10596 0 17 13402 29398
intro 29399
spec 432 17 2508
+ 0 142
= 10106 29402
imp 29403 89
all 29404
imp 29405 89
+ 0 5
= 3424 29407
imp 29408 89
all 29409
imp 29410 89
imp 29411 13342
= 10749 18
imp 29413 89
all 29414
imp 29415 89
imp 29416 17794
all 29417
spec 181 17 2508
spec 29418 0 29419
spec 29412 127 29420
= 10900 29402
imp 29422 89
all 29423
imp 29424 89
= 10106 10040
imp 29426 89
all 29427
imp 29428 89
= 27836 10051
imp 29430 89
all 29431
imp 29432 89
+ 10051 1
= 29434 5
imp 29435 89
all 29436
imp 29437 89
imp 29438 27844
imp 29433 29439
+ 0 127
spec 27859 626 27860
spec 29440 29441 29442
= 594 626
= 10082 1
imp 29445 27844
spec 125 594 2508
spec 29446 626 29447
= 1 10040
refl 626
law 29450
subst 29449 626 594 10123 29451
mp 29444 29448 29452
mp 29429 29443 29453
= 143 29402
imp 29455 89
all 29456
imp 29457 89
= 29434 501
imp 29459 89
all 29460
imp 29461 89
imp 5296 29438
imp 29462 29463
+ 758 501
+ 29465 1
= 29466 17
imp 29467 89
all 29468
imp 29469 89
= 29466 5
imp 29471 89
all 29472
imp 29473 89
imp 123 29474
imp 29470 29475
all 29476
spec 140 626 2508
spec 29477 127 29478
spec 29464 29441 29479
mp 29397 29480 2508
= 127 29441
spec 19037 29441 19038
= 1 29402
spec 3 127 2508
refl 29441
law 29486
subst 29484 29441 127 29485 29487
mp 29482 29483 29488
mp 29458 29481 29489
mp 29425 29454 29490
mp 29406 29421 29491
mp 13309 29401 29492
mp 295 29400 29493
intro 29494
= 26692 142
imp 29496 89
all 29497
imp 29498 89
= 10900 592
imp 29500 89
all 29501
imp 29502 89
= 29434 10060
imp 29504 89
all 29505
imp 29506 89
= 24334 5
imp 29508 89
all 29509
imp 29510 89
imp 29511 29438
imp 29507 29512
spec 29477 474 29478
spec 29513 127 29514
= 626 474
= 10040 1
imp 29517 29438
spec 125 626 2508
spec 29518 474 29519
= 1 592
refl 474
law 29522
subst 29521 474 626 2508 29523
mp 29516 29520 29524
mp 29503 29515 29525
= 10012 142
imp 29527 89
all 29528
imp 29529 89
= 26692 10011
imp 29531 89
all 29532
imp 29533 89
= 24334 26705
imp 29535 89
all 29536
imp 29537 89
+ 26705 1
= 29539 5
imp 29540 89
all 29541
imp 29542 89
imp 29543 29511
imp 29538 29544
+ 10299 1
= 29546 17
imp 29547 89
all 29548
imp 29549 89
= 29546 5
imp 29551 89
all 29552
imp 29553 89
imp 123 29554
imp 29550 29555
all 29556
spec 140 474 2508
spec 29557 472 29558
spec 29545 127 29559
= 5522 758
imp 29561 89
all 29562
imp 29563 89
= 24334 759
imp 29565 89
all 29566
imp 29567 89
imp 123 29568
imp 29564 29569
= 4341 1367
imp 29571 89
all 29572
imp 29573 89
+ 13053 1
= 29575 1597
imp 29576 89
all 29577
imp 29578 89
imp 123 29579
imp 29574 29580
all 29581
= 4307 127
imp 29583 89
all 29584
imp 29585 89
+ 27279 1
= 29587 163
imp 29588 89
all 29589
imp 29590 89
imp 123 29591
imp 29586 29592
all 29593
all 29594
spec 172 142 2508
spec 29595 142 29596
spec 29582 1 29597
spec 29570 5 29598
spec 107 142 2508
mp 24322 29599 29600
mp 219 29601 10358
mp 29534 29560 29602
= 472 127
= 10011 1
imp 29605 29543
spec 125 472 2508
spec 29606 127 29607
mp 29604 29608 2508
mp 29530 29603 29609
mp 29499 29526 29610
mp 29397 29495 29611
mp 12060 2508 29612
intro 29613
= 761 142
imp 29615 89
all 29616
imp 29617 89
spec 29616 1 2508
= 12439 10040
= 10121 10099
= 759 142
imp 29621 29622
+ 1 13053
= 29624 13
= 13053 5
imp 29625 29626
all 29627
spec 46 595 2508
spec 29628 127 29629
spec 29623 142 29630
= 760 1
+ 10011 595
+ 26705 759
= 29634 1
* 501 25
* 758 150
= 29637 1
= 29637 761
refl 29636
law 29640
subst 29639 25 5 2508 29641
subst 29638 592 10040 2508 29642
= 1 29637
* 758 128
+ 26705 761
= 29645 29646
spec 9296 17 9297
spec 29647 1 29648
subst 29644 29636 29633 29649 29641
subst 29635 29636 10040 29643 29650
= 760 10121
= 1 26705
refl 10011
law 29654
subst 29653 10011 142 2508 29655
refl 12439
law 29657
subst 29652 142 10011 29656 29658
subst 29632 29633 10040 29651 29659
mp 29620 29631 29660
mp 12057 29619 29661
intro 29662
mp 29618 2508 29663
intro 29664
gen 29665
mp 122 2508 29666
intro 29667
dne 29668
mp 12060 2508 29669
intro 29670
mp 215 29614 29671
intro 29672
dne 29673
mp 12060 2508 29674
intro 29675
gen 29676
mp 29393 2508 29677
intro 29678
dne 29679
mp 12056 2508 29680
intro 29681
gen 29682
mp 436 2508 29683
intro 29684
dne 29685
intro 29686
intro 29687
gen 29688
gen 29689
gen 29690
mp 450 29390 29691
intro 29692
mp 431 10890 2508
mp 112 29694 4935
intro 29695
gen 29696
mp 433 29693 29697
intro 29698
spec 25964 1 2508
subst 358 5 414 2508 3757
= 873 64
subst 29702 384 2633 2646 25909
subst 25860 3346 414 6685 29703
subst 25860 414 5 29701 29704
mp 419 29700 29705
intro 29706
mp 25966 2508 29707
intro 29708
gen 29709
mp 417 2508 29710
intro 29711
dne 29712
intro 29713
mp 423 2508 29714
spec 25572 1 2508
subst 25907 396 5 2508 25909
subst 543 396 414 29704 29717
mp 415 29716 29718
intro 29719
mp 25574 2508 29720
intro 29721
gen 29722
mp 421 2508 29723
intro 29724
dne 29725
intro 29726
mp 424 29715 29727
intro 29728
gen 29729
mp 428 29699 29730
intro 29731
spec 228 51 10889
spec 381 51 12215
mp 405 2508 2508
intro 29735
intro 29736
mp 407 2508 29737
intro 29738
dne 29739
spec 256 51 2508
mp 391 29740 29741
mp 395 2508 2508
intro 29743
intro 29744
mp 403 29742 29745
intro 29746
dne 29747
mp 395 29734 29748
mp 23796 29733 29749
mp 250 29750 28283
intro 29751
intro 29752
gen 29753
gen 29754
mp 413 29732 29755
intro 29756
+ 3362 1
= 29758 21869
imp 29759 89
all 29760
imp 29761 89
= 3424 18
imp 29763 89
all 29764
imp 29765 89
imp 29766 18998
all 29767
spec 181 5 2508
spec 29768 1 29769
spec 179 51 29770
= 184 21869
imp 29772 89
all 29773
imp 29774 89
= 29758 183
imp 29776 89
all 29777
imp 29778 89
+ 3367 1
= 29780 258
imp 29781 89
all 29782
imp 29783 89
= 29780 5
imp 29785 89
all 29786
imp 29787 89
imp 5656 29788
imp 29784 29789
+ 3928 1
= 29791 17
imp 29792 89
all 29793
imp 29794 89
= 29791 5
imp 29796 89
all 29797
imp 29798 89
imp 123 29799
imp 29795 29800
all 29801
spec 140 21869 2508
spec 29802 6 29803
spec 29790 2700 29804
= 21869 6
imp 21872 29788
spec 125 21869 2508
spec 29807 6 29808
refl 6
law 29810
subst 23566 6 3299 21887 29811
subst 21872 3299 6 29812 21870
mp 29806 29809 29813
mp 29779 29805 29814
= 7 21869
imp 29816 89
all 29817
imp 29818 89
spec 24093 2700 24094
mp 188 29820 2508
= 208 2700
spec 24761 2700 24762
subst 21900 2700 246 21899 21911
subst 21897 246 2700 29824 21913
mp 29822 29823 29825
mp 29819 29821 29826
mp 29775 29815 29827
mp 29762 29771 29828
intro 29829
gen 29830
gen 29831
mp 383 29757 29832
intro 29833
= 281 142
imp 29835 89
imp 280 29836
imp 29837 89
imp 29838 89
all 29839
imp 29840 89
imp 29841 89
all 29842
imp 29843 89
imp 250 29844
spec 293 5 2508
spec 29845 1 29846
mp 250 29847 28283
imp 352 89
all 29849
imp 29850 89
imp 28440 89
all 29852
imp 29853 89
spec 29852 1 2508
imp 311 28440
imp 541 28466
all 29857
imp 28558 28492
all 29859
all 29860
spec 356 127 2508
spec 29861 17 29862
spec 29858 5 29863
spec 29856 1 29864
mp 285 29865 2508
mp 352 29855 29866
intro 29867
mp 29854 2508 29868
intro 29869
gen 29870
mp 287 2508 29871
intro 29872
dne 29873
mp 29851 2508 29874
intro 29875
gen 29876
mp 290 29848 29877
intro 29878
dne 29879
mp 378 2508 29880
intro 29881
imp 206 15547
+ 59 17
= 29884 17
imp 29885 89
all 29886
imp 29887 89
imp 29888 89
imp 201 29889
imp 29890 89
imp 250 29891
imp 29892 89
imp 29883 29893
imp 29894 89
spec 376 5 2508
mp 29883 2508 15554
spec 4942 1 4943
mp 250 29898 2508
mp 4929 29899 4995
intro 29900
dne 29901
intro 29902
mp 29892 29897 29903
intro 29904
mp 29895 29896 29905
intro 29906
mp 378 2508 29907
intro 29908
mp 207 29882 29909
intro 29910
dne 29911
gen 29912
gen 29913
mp 380 29834 29914
intro 29915
imp 201 250
imp 23559 29917
spec 2968 208 2969
spec 29918 17 29919
spec 2976 1 2977
mp 112 29921 4935
mp 256 29920 29922
mp 284 2508 12247
intro 29924
dne 29925
mp 280 29923 29926
mp 301 24149 29927
mp 12231 29928 13402
intro 29929
dne 29930
intro 29931
mp 339 2508 29932
mp 280 2508 29926
spec 343 5 2508
mp 284 2508 28573
intro 29936
dne 29937
mp 282 29935 29938
intro 29939
mp 345 29934 29940
intro 29941
intro 29942
mp 349 29933 29943
intro 29944
intro 29945
gen 29946
gen 29947
gen 29948
gen 29949
mp 357 29916 29950
intro 29951
imp 28379 89
imp 541 89
all 29954
imp 29955 89
imp 1229 29956
imp 29957 89
imp 26366 29958
imp 29959 89
imp 29960 89
all 29961
imp 29962 89
spec 29961 5 2508
imp 311 28548
imp 541 28454
all 29966
imp 28558 28480
all 29968
all 29969
spec 322 127 2508
spec 29970 17 29971
spec 29967 5 29972
spec 29965 1 29973
mp 285 29974 2508
mp 318 29964 29975
intro 29976
mp 29963 2508 29977
intro 29978
gen 29979
mp 287 2508 29980
intro 29981
dne 29982
mp 29953 2508 29983
intro 29984
gen 29985
mp 290 29848 29986
intro 29987
dne 29988
mp 335 2508 29989
intro 29990
imp 206 26589
+ 16737 1
= 29993 17
imp 29994 89
imp 363 29995
imp 29996 89
imp 29997 89
all 29998
imp 29999 89
imp 250 30000
imp 30001 89
imp 29992 30002
imp 30003 89
spec 333 0 2508
mp 29992 2508 26638
mp 30001 30006 29903
intro 30007
mp 30004 30005 30008
intro 30009
mp 335 2508 30010
intro 30011
mp 207 29991 30012
intro 30013
dne 30014
gen 30015
gen 30016
mp 337 29952 30017
intro 30018
mp 297 2508 29932
spec 312 1 2508
mp 285 30021 2508
intro 30022
intro 30023
mp 315 30020 30024
intro 30025
intro 30026
gen 30027
gen 30028
gen 30029
gen 30030
mp 323 30019 30031
intro 30032
imp 28373 89
all 30034
imp 30035 89
imp 28385 89
all 30037
imp 30038 89
+ 22604 5
= 30040 142
imp 30041 89
all 30042
imp 30043 89
imp 30044 89
imp 2906 30045
imp 30046 89
imp 30047 89
all 30048
spec 275 1 2508
spec 274 17 30050
+ 21974 1
= 30052 501
imp 30053 89
imp 1897 30054
imp 30055 89
imp 30056 89
all 30057
imp 30058 89
imp 30059 89
all 30060
imp 30061 89
+ 507 1
= 30063 758
imp 30064 89
imp 14450 30065
imp 30066 89
imp 30067 89
all 30068
imp 30069 89
imp 30070 89
all 30071
imp 30072 89
spec 30071 1 2508
imp 1409 30042
imp 30075 89
spec 30057 5 2508
mp 30041 18846 2508
intro 30078
mp 30076 30077 30079
intro 30080
mp 30059 30074 30081
intro 30082
mp 30073 2508 30083
intro 30084
gen 30085
mp 30043 2508 30086
intro 30087
dne 30088
intro 30089
mp 30044 2508 2508
intro 30091
intro 30092
mp 30046 2508 30093
intro 30094
dne 30095
mp 30044 30090 30096
intro 30097
mp 2906 2508 2508
intro 30099
intro 30100
mp 30046 2508 30101
intro 30102
dne 30103
mp 2906 30098 30104
intro 30105
mp 30047 30106 2508
mp 30062 2508 30107
intro 30108
gen 30109
mp 30049 30051 30110
intro 30111
dne 30112
subst 30039 208 5 22620 30113
mp 30036 2508 30114
intro 30115
gen 30116
mp 211 22603 30117
intro 30118
dne 30119
intro 30120
gen 30121
gen 30122
mp 294 30033 30123
intro 30124
= 264 183
imp 30126 89
all 30127
imp 30128 89
imp 30129 89
imp 262 30130
imp 30131 89
imp 30132 89
all 30133
imp 30134 89
imp 274 30135
all 30136
= 30040 0
imp 30138 89
all 30139
imp 30140 89
imp 30141 89
imp 2906 30142
imp 30143 89
imp 30144 89
all 30145
imp 30146 89
ind 274
+ 58 0
= 30149 0
imp 30150 89
all 30151
imp 30152 89
imp 30153 89
imp 256 30154
imp 30155 89
spec 30145 0 2508
* 208 0
+ 30158 0
= 30159 0
spec 30151 0 2508
* 6 0
+ 30162 0
= 30163 1
mul0 208
law 30165
add0 30158
law 30167
subst 30164 30158 0 30166 30168
mp 30160 30161 30169
intro 30170
mp 30153 23492 30171
intro 30172
mp 30156 30157 30173
intro 30174
mp 30147 30148 30175
+ 510 5
= 30177 258
imp 30178 89
all 30179
imp 30180 89
imp 30181 89
imp 1897 30182
imp 30183 89
imp 30184 89
all 30185
imp 30186 89
mp 268 2508 2508
intro 30188
intro 30189
mp 270 2508 30190
intro 30191
dne 30192
+ 18687 5
= 30194 499
imp 30195 89
all 30196
imp 30197 89
imp 30198 89
imp 14450 30199
imp 30200 89
imp 30201 89
all 30202
imp 30203 89
= 6 258
imp 30205 89
= 25126 499
imp 30207 89
all 30208
imp 30209 89
+ 510 183
= 30211 258
imp 30212 89
all 30213
imp 30214 89
imp 30215 89
imp 30210 30216
imp 30217 89
spec 30202 6 2508
imp 21868 89
imp 30220 25221
imp 5656 30221
spec 225 6 2508
spec 30222 258 30223
mp 1579 30224 2508
mp 30206 30225 2508
mp 30210 2508 30226
+ 263 6
= 30228 183
spec 30213 1 2508
+ 507 183
= 30231 1
s 264
s 18673
= 30234 208
refl 30233
law 30236
subst 30235 264 17 2508 30237
addS 263 5
law 30239
subst 30232 30233 183 30238 30240
mp 30229 30230 30241
intro 30242
mp 30215 30227 30243
intro 30244
mp 30218 30219 30245
intro 30246
mp 30204 2508 30247
intro 30248
+ 510 0
= 30250 258
imp 30251 89
all 30252
imp 30253 89
imp 30254 89
imp 19057 30255
imp 30256 89
spec 30202 0 2508
spec 256 127 2508
mp 19057 2508 30259
* 258 208
+ 30261 0
= 30262 183
spec 30252 208 2508
+ 29152 0
= 30265 1
+ 263 258
= 28998 1
+ 64 1
+ 64 183
= 30269 30270
= 1 499
subst 23566 6 258 2508 29811
refl 258
law 30274
subst 30272 258 6 30273 30275
+ 58 6
refl 30277
law 30278
subst 30271 6 258 30276 30279
subst 30268 30228 183 30241 30280
mulS 258 1
law 30282
add0 30261
law 30284
subst 30266 30261 30267 30283 30285
subst 30266 30267 183 30281 30286
mp 30263 30264 30287
intro 30288
mp 30254 30260 30289
intro 30290
mp 30257 30258 30291
intro 30292
mp 30204 2508 30293
intro 30294
mp 30206 30249 30295
intro 30296
dne 30297
mp 30204 2508 30298
intro 30299
gen 30300
mp 267 30193 30301
intro 30302
dne 30303
intro 30304
mp 270 2508 18830
intro 30306
dne 30307
mp 262 30305 30308
mp 30187 2508 30309
intro 30310
gen 30311
mp 273 2508 30312
intro 30313
dne 30314
intro 30315
gen 30316
mp 30137 30176 30317
gen 30318
mp 276 30125 30319
intro 30320
gen 29922
mp 257 30321 30322
intro 30323
spec 213 1 2508
mp 207 30325 29901
intro 30326
gen 30327
mp 252 30324 30328
intro 30329
= 236 235
= 235 11834
imp 30332 1866
imp 1845 30333
= 11834 236
imp 30335 542
imp 18998 30336
all 30337
spec 241 5 2508
spec 30338 17 30339
spec 30334 1 30340
mp 1244 30341 24255
* 127 6
= 1 30343
refl 235
law 30345
subst 30344 235 236 2508 30346
mp 30331 30342 30347
subst 358 5 17 30348 3757
mp 37 2508 30349
intro 30350
= 11834 235
imp 30352 3714
imp 147 30353
* 142 208
= 30355 236
imp 30356 10533
imp 17794 30357
all 30358
spec 241 17 2508
spec 30359 5 30360
spec 30354 1 30361
mp 132 30362 2508
mp 237 30363 2508
mp 37 2508 30364
intro 30365
mp 24251 30351 30366
intro 30367
dne 30368
intro 30369
gen 30370
gen 30371
gen 30372
mp 245 30330 30373
intro 30374
= 23044 0
= 142 143
= 1 10773
refl 3372
law 30379
subst 30378 3372 127 10777 30380
subst 30377 0 1 4995 30381
subst 4291 128 17 2508 30382
intro 30383
= 30269 0
= 6857 0
imp 30386 206
spec 233 64 2508
spec 30387 1 30388
+ 6855 5
= 30390 1
= 1 23532
mulS 1 5
law 30393
refl 23044
law 30395
subst 30392 23044 30269 30394 30396
subst 30391 23044 0 2508 30397
mp 30385 30389 30398
mp 206 30384 30399
intro 30400
+ 30343 23044
+ 30343 0
= 30402 30403
+ 1 23532
= 30405 2651
= 23532 0
imp 30406 30407
+ 1 23537
= 30409 13
= 23537 5
imp 30410 30411
all 30412
spec 46 23044 2508
spec 30413 0 30414
spec 30408 30343 30415
* 142 183
+ 30417 23532
= 30418 1
* 128 6
* 3423 183
= 30421 1
* 17 6
* 127 183
= 30424 1
+ 30417 0
= 1 30426
add0 30343
law 30428
refl 30403
law 30430
subst 30427 30403 30343 30429 30431
= 1 30417
refl 30343
law 30434
subst 30433 30343 30423 2508 30435
subst 30425 30343 30403 30432 30436
= 30421 25744
refl 30420
law 30439
subst 30438 128 17 2508 30440
subst 30422 30423 30403 30437 30441
+ 11074 127
+ 64 30443
+ 1 30444
= 1 30421
* 3363 3299
* 27685 3271
= 30448 1
+ 1 64
+ 30450 30443
+ 22132 1
+ 5 6857
= 30452 30453
spec 22 64 19465
spec 30454 30443 30455
* 1 3299
* 127 3299
+ 30457 30458
* 5 3271
* 142 3271
+ 30460 30461
= 30462 1
+ 30450 30458
+ 22132 30461
= 30465 30452
= 30461 1
+ 127 11074
spec 10100 11074 10101
+ 20270 163
+ 11412 161
= 30471 1
+ 127 163
+ 142 161
= 30474 143
refl 30473
law 30476
subst 30475 163 11074 11881 30477
= 30471 22411
spec 53 127 2508
refl 30470
law 30481
subst 30479 20270 127 30480 30482
subst 30472 30473 30468 30478 30483
* 142 246
+ 11412 474
= 30485 30486
spec 8973 51 8974
spec 30487 5 30488
subst 30467 30470 30468 30484 30489
subst 30467 30468 30443 30469 30490
refl 30464
law 30492
subst 30466 30458 30443 30491 30493
+ 1 30461
= 30462 30495
= 30460 1
+ 52 64
+ 16750 6855
= 30499 16791
refl 30498
law 30501
subst 30500 52 1 16755 30502
spec 19575 5 19576
subst 30497 30498 30450 30503 30504
refl 30459
law 30506
subst 30496 30457 30450 30505 30507
subst 30463 30464 30451 30494 30508
* 27685 1
+ 59 474
= 30510 30511
spec 79 127 11196
spec 30512 3299 30513
subst 30449 30459 30451 30509 30514
subst 30449 30451 30445 30456 30515
* 3363 6
* 27685 183
= 30518 30510
refl 30517
law 30520
subst 30519 6 3299 21887 30521
spec 10100 1 10101
subst 30438 128 3363 30523 30440
subst 30422 30517 30447 30522 30524
subst 30422 30447 30445 30516 30525
subst 30446 30420 30445 30526 30440
+ 30443 30450
+ 2217 142
+ 30529 22132
= 30530 1
+ 64 127
+ 1 30532
+ 11074 30533
+ 6855 142
+ 5 30535
+ 2217 30536
= 30537 1
+ 11074 30532
+ 1 30539
+ 2217 30535
+ 5 30541
= 30542 8
+ 2217 6857
+ 6855 21338
= 30544 30545
spec 22303 64 22304
spec 30546 127 30547
refl 30540
law 30549
subst 30543 30539 30444 30548 30550
spec 22303 1 22304
spec 21340 30532 30552
subst 30538 30540 30445 30551 30553
+ 127 30450
+ 11074 30555
+ 142 22132
+ 2217 30557
= 30558 21338
= 30557 1
+ 127 64
+ 1 30561
+ 142 6855
+ 5 30563
= 30564 8
spec 10100 64 10101
refl 30562
law 30567
subst 30565 30561 30532 30566 30568
spec 3289 64 19893
subst 30560 30562 30533 30569 30570
refl 30556
law 30572
subst 30559 30555 30533 30571 30573
+ 30529 1
+ 2217 143
= 30575 30576
+ 11532 5
+ 30578 1
= 30579 22299
all 30580
spec 23 11074 2508
spec 30581 127 30582
spec 30577 30450 30583
subst 30531 30556 30534 30574 30584
subst 30531 30534 30445 30554 30585
+ 30443 23044
+ 30529 23532
= 30588 30575
= 23532 1
= 23532 59
subst 30591 6 3299 21887 30396
subst 30590 30457 30450 30505 30592
refl 30587
law 30594
subst 30589 23044 30450 30593 30595
= 30418 30405
= 30417 1
= 30417 474
subst 30599 6 3299 21887 30435
subst 30598 30458 30443 30491 30600
refl 30402
law 30602
subst 30597 30343 30443 30601 30603
subst 30419 30587 30528 30596 30604
subst 30419 30528 30445 30586 30605
subst 30419 30445 30420 30527 30606
subst 30419 30420 30403 30442 30607
mp 30404 30416 30608
mp 30376 30401 30609
mp 3714 2508 30610
intro 30611
gen 30612
mp 131 2508 30613
intro 30614
dne 30615
intro 30616
intro 30617
gen 30618
gen 30619
gen 30620
mp 242 30375 30621
intro 30622
+ 5 208
= 30624 0
= 208 0
imp 30625 30626
imp 232 30627
all 30628
= 2651 0
imp 30630 26589
ind 232
mp 30631 30632 26638
= 9 0
nz 8
law 30635
= 4270 1
+ 17 6
= 1 30638
addS 5 1
law 30640
refl 30624
law 30642
subst 30639 30624 9 30641 30643
subst 30637 30624 0 2508 30644
mp 30634 30636 30645
intro 30646
dne 30647
intro 30648
intro 30649
gen 30650
mp 30629 30633 30651
gen 30652
mp 234 30623 30653
intro 30654
spec 15659 1 15660
spec 10633 5 30656
spec 15242 1 15243
mp 123 30658 2508
mp 202 30659 2508
mp 201 30657 30660
mp 219 30661 2508
mp 15645 15646 30662
intro 30663
dne 30664
intro 30665
intro 30666
gen 30667
gen 30668
mp 230 30655 30669
intro 30670
mp 207 30325 2508
spec 1003 1 2508
= 13215 1
= 1 148
refl 150
law 30676
subst 30675 150 17 2508 30677
subst 338 17 150 30678 13401
= 13215 143
+ 51 3363
+ 127 208
+ 142 6
= 1 30683
= 30683 1
+ 142 3299
= 30686 1
+ 51 3423
= 30688 246
refl 3285
law 30690
subst 30689 128 3363 30523 30691
spec 10732 1 10738
subst 30687 3285 30681 30692 30693
= 30683 143
refl 30682
law 30696
subst 30695 208 246 21913 30697
subst 30685 3284 30681 30694 30698
subst 30684 30682 30681 30699 30697
+ 10764 5
= 30701 1
spec 10766 1 10767
subst 30702 3285 30681 30692 30703
= 13215 13
refl 522
law 30706
subst 30705 258 3273 10787 30707
subst 30674 3297 30681 30704 30708
subst 30674 30681 30682 30700 30709
subst 30680 208 5 22620 30710
subst 30674 150 17 30679 30711
mp 2057 30673 30712
intro 30713
mp 1005 2508 30714
intro 30715
gen 30716
mp 211 30672 30717
intro 30718
dne 30719
mp 2060 2508 30720
intro 30721
dne 10847
mp 2060 2508 30723
intro 30724
mp 207 30722 30725
intro 30726
dne 30727
mp 2060 2508 30728
intro 30729
gen 30730
mp 122 2508 30731
intro 30732
dne 30733
intro 30734
intro 30735
gen 30736
gen 30737
mp 226 30671 30738
intro 30739
= 8 183
imp 30741 89
all 30742
imp 30743 89
imp 913 30744
all 30745
imp 221 30746
all 30747
imp 112 89
imp 30749 431
all 30750
ind 221
mp 112 2508 4935
intro 30753
dne 30754
intro 30755
gen 30756
mp 30751 30752 30757
spec 189 17 10666
spec 24252 1 2508
imp 1458 28728
spec 190 17 2508
spec 30761 1 30762
mp 136 30763 2508
subst 3032 208 5 22620 30764
mp 2060 2508 30765
intro 30766
mp 1165 30760 30767
mp 1161 30759 30768
subst 23519 208 5 22620 30769
mp 12134 2508 30770
intro 30771
gen 30772
mp 211 30672 30773
intro 30774
dne 30775
mp 30744 2508 30776
intro 30777
spec 112 6 2508
subst 23452 0 1 4995 30779
mp 30744 2508 30780
intro 30781
mp 207 30778 30782
intro 30783
dne 30784
intro 30785
gen 30786
intro 30787
gen 30788
mp 30748 30758 30789
mp 222 30740 30790
intro 30791
imp 30626 89
= 6 208
imp 30794 89
all 30795
imp 30796 89
imp 30793 30797
imp 213 30798
all 30799
imp 26589 89
= 0 208
imp 30802 89
all 30803
imp 30804 89
imp 30801 30805
ind 213
mp 26589 2508 5009
intro 30808
dne 30809
intro 30810
mp 30806 30807 30811
= 208 208
spec 30795 1 2508
refl 208
law 30815
mp 30813 30814 30816
intro 30817
intro 30818
intro 30819
gen 30820
mp 30800 30812 30821
mp 214 30792 30822
intro 30823
mp 201 30657 2508
spec 125 1 2508
spec 124 5 30826
mp 386 30827 3758
mp 219 30825 30828
mp 15645 15646 30829
intro 30830
intro 30831
gen 30832
gen 30833
mp 205 30824 30834
intro 30835
nz 1
law 30837
= 30624 21873
+ 1 6
= 30840 2651
= 6 0
imp 30841 30842
+ 1 183
= 30844 13
= 183 5
imp 30845 30846
all 30847
spec 46 208 2508
spec 30848 0 30849
spec 30843 5 30850
= 30638 1
subst 21854 5 21873 28052 2508
+ 17 3299
= 30854 1
spec 4501 1 4507
subst 30855 3301 21851 21861 30856
= 30638 25
subst 30858 208 246 21913 30643
subst 30852 4299 21851 30857 30859
subst 30852 21851 7 21892 30860
subst 30852 7 21873 30853 30861
mp 30839 30851 30862
mp 30626 30838 30863
mp 89 2508 30864
intro 30865
gen 30866
mp 194 2508 30867
intro 30868
dne 30869
intro 30870
gen 30871
mp 197 30836 30872
intro 30873
spec 24089 1 2508
= 3054 208
+ 51 42
= 1 2051
= 2051 1
+ 42 51
+ 653 51
= 30881 1
+ 1 3271
spec 4300 17 4302
+ 1 3362
+ 5 3367
= 30886 8
refl 30885
law 30888
subst 30887 3362 3271 3366 30889
= 27767 4503
spec 22 17 19465
spec 30891 51 30892
subst 30882 30885 30883 30890 30893
subst 30882 30883 30877 30884 30894
s 42
= 1 30881
+ 42 0
s 30898
+ 653 0
s 30900
= 30901 208
add0 42
law 30903
refl 30899
law 30905
subst 30902 30898 42 30904 30906
addS 42 0
law 30908
subst 30882 30899 30896 30907 30909
refl 30880
law 30911
subst 30897 30880 30896 30910 30912
= 2051 208
refl 13265
law 30915
subst 30914 25 42 10692 30916
subst 30879 30896 30880 30913 30917
subst 30879 30880 30877 30895 30918
subst 30878 13265 30877 30919 30916
+ 3273 5
= 30921 1
+ 51 150
= 30923 246
refl 4500
law 30925
subst 30924 25 42 10692 30926
spec 3298 1 3305
subst 30922 4500 30877 30927 30928
= 3054 13
refl 184
law 30931
subst 30930 183 3271 3386 30932
subst 13270 21862 30877 30929 30933
subst 13270 30877 13265 30920 30934
subst 30876 25 5 11217 30935
mp 185 30875 30936
intro 30937
mp 24091 2508 30938
intro 30939
gen 30940
mp 122 2508 30941
intro 30942
dne 30943
intro 30944
gen 30945
gen 30946
mp 191 30874 30947
intro 30948
spec 145 1 2508
+ 128 5
= 30951 18
= 3424 128
= 3423 127
imp 30953 30954
= 17477 8
= 10801 5
imp 30956 30957
all 30958
spec 40 128 2508
spec 30959 17 30960
spec 30955 5 30961
+ 3423 17
= 30963 1
+ 1 653
+ 148 5
= 1 30966
= 30966 1
+ 591 5
= 30969 1
+ 5 3363
spec 32 127 19756
+ 17 3423
= 30973 25
refl 4503
law 30975
subst 30974 128 3363 30523 30976
+ 17 143
= 27776 30978
spec 19429 127 19430
spec 30979 1 30980
subst 30970 4503 30971 30977 30981
subst 30970 30971 30965 30972 30982
= 30966 13
refl 174
law 30985
subst 30984 150 653 27638 30986
subst 30968 27767 30965 30983 30987
subst 30967 174 30965 30988 30986
+ 3363 5
+ 27685 17
= 30991 1
+ 1 150
+ 5 148
= 30994 8
refl 30993
law 30996
subst 30995 150 653 27638 30997
+ 27685 1
= 30999 3288
spec 22 127 19465
spec 31000 5 31001
subst 30992 30993 30965 30998 31002
= 30963 42
refl 30951
law 31005
subst 31004 128 3363 30523 31006
subst 30964 30990 30965 31003 31007
subst 30964 30965 174 30989 31008
subst 30964 174 18 2508 31009
mp 30952 30962 31010
mp 129 30950 31011
intro 31012
mp 147 2508 31013
intro 31014
gen 31015
mp 177 2508 31016
intro 31017
dne 31018
intro 31019
gen 31020
gen 31021
gen 31022
mp 182 30949 31023
intro 31024
= 24978 161
imp 31026 89
all 31027
imp 31028 89
= 24990 9972
imp 31030 89
all 31031
imp 31032 89
+ 11074 474
+ 9972 31034
= 31035 161
spec 31031 31034 2508
+ 2217 64
+ 16673 31038
= 31039 2491
= 1 10812
refl 1332
law 31042
subst 31041 1332 142 2508 31043
subst 1758 142 1332 31044 10724
* 10812 5
+ 2217 31046
+ 16673 31047
* 10812 1
= 31048 31049
= 1 3423
refl 128
law 31052
subst 31051 128 17 2508 31053
subst 338 17 128 31054 13401
= 31048 1
+ 11074 11532
+ 2517 31057
+ 64 31058
* 1332 128
* 10812 3423
= 1 31061
= 31061 1
* 27692 3363
+ 17 758
* 31065 27685
= 31066 1
+ 64 11074
+ 2517 11532
+ 31068 31069
+ 6855 2217
+ 10083 11542
+ 31071 31072
= 31073 1
+ 11074 31069
+ 64 31075
+ 2217 31072
+ 6855 31077
= 31078 6857
+ 2217 10088
+ 10083 21338
= 31080 31081
spec 22303 2517 22304
spec 31082 11532 31083
refl 31076
law 31085
subst 31079 31075 31058 31084 31086
+ 31071 1
= 31088 30545
spec 20217 11074 20218
spec 31089 31069 31090
subst 31074 31076 31059 31087 31091
* 5 3363
* 501 3363
+ 31093 31094
* 17 27685
* 758 27685
+ 31096 31097
= 31098 1
+ 31068 31094
+ 31071 31097
= 31101 31088
= 31097 1
+ 595 9972
+ 759 16673
= 31105 1
+ 2517 9972
+ 10083 16673
= 31108 10088
spec 10115 127 10116
refl 31107
law 31111
subst 31109 9972 11532 31110 31112
+ 1 16673
= 31105 31114
refl 31104
law 31116
subst 31115 595 2517 10117 31117
subst 31106 31107 31069 31113 31118
spec 9296 1 9297
spec 9211 127 31120
subst 31103 31104 31069 31119 31121
refl 31100
law 31123
subst 31102 31094 31069 31122 31124
+ 1 31097
= 31098 31126
= 31096 1
+ 59 11074
+ 69 2217
= 31130 22154
refl 31129
law 31132
subst 31131 59 64 6877 31133
spec 72 127 6892
subst 31128 31129 31068 31134 31135
refl 31095
law 31137
subst 31127 31093 31068 31136 31138
subst 31099 31100 31070 31125 31139
* 31065 1
+ 70 761
= 31141 31142
* 150 1
+ 340 59
= 31144 31145
all 31146
spec 80 5 2508
spec 31147 501 31148
spec 31143 3363 31149
subst 31067 31095 31070 31140 31150
subst 31067 31070 31059 31092 31151
* 27692 128
* 31065 3423
= 31154 31141
refl 31153
law 31156
subst 31155 128 3363 30523 31157
* 1 3423
= 31061 31159
spec 19613 5 19614
refl 31060
law 31162
subst 31160 1332 27692 31161 31163
subst 31063 31153 31064 31158 31164
subst 31063 31064 31059 31152 31165
subst 31062 31060 31059 31166 31163
+ 2517 11074
+ 64 31168
+ 11532 31169
+ 10083 2217
+ 6855 31171
+ 11542 31172
= 31173 1
+ 11532 31168
+ 64 31175
+ 11542 31171
+ 6855 31177
= 31178 6857
= 31177 1
+ 11532 11074
+ 2517 31181
+ 11542 2217
+ 10083 31183
= 31184 10088
+ 11542 1
+ 1 11542
= 31186 31187
spec 15 11532 2508
spec 31188 11074 31189
refl 31182
law 31191
subst 31185 31181 31057 31190 31192
+ 11542 10088
+ 10083 31186
= 31194 31195
+ 11649 8
+ 11649 1
+ 5 31198
= 31197 31199
all 31200
spec 34 11532 2508
spec 31201 2517 31202
spec 31196 11074 31203
subst 31180 31182 31058 31193 31204
refl 31176
law 31206
subst 31179 31175 31058 31205 31207
+ 11542 6857
+ 6855 31186
= 31209 31210
spec 31201 64 31202
spec 31211 31168 31212
subst 31174 31176 31059 31208 31213
+ 11074 8989
+ 11532 31215
+ 11542 31047
= 31217 31186
= 31047 1
+ 64 2517
+ 11074 31220
+ 6855 10083
+ 2217 31222
= 31223 1
+ 11074 2517
+ 64 31225
+ 2217 10083
+ 6855 31227
= 31228 6857
spec 22155 2517 22156
refl 31226
law 31231
subst 31229 31225 31168 31230 31232
spec 30546 2517 30547
subst 31224 31226 31169 31233 31234
= 31047 21338
= 31046 1
* 27692 1
* 31065 5
= 31239 1
+ 59 595
+ 69 759
= 31242 1
+ 64 595
+ 6855 759
= 31245 6857
refl 31244
law 31247
subst 31246 595 2517 10117 31248
= 31242 10121
refl 31241
law 31251
subst 31250 59 64 6877 31252
subst 31243 31244 31220 31249 31253
spec 31143 1 31149
subst 31240 31241 31220 31254 31255
= 31046 64
refl 8989
law 31258
subst 31257 1332 27692 31161 31259
subst 31237 31238 31220 31256 31260
refl 31215
law 31262
subst 31236 8989 31220 31261 31263
subst 31219 31221 31169 31235 31264
refl 31216
law 31266
subst 31218 31215 31169 31265 31267
+ 1 31047
= 31048 31269
+ 9972 31215
refl 31271
law 31272
subst 31270 9972 11532 31110 31273
subst 31056 31216 31170 31268 31274
subst 31056 31170 31059 31214 31275
subst 31056 31059 31060 31167 31276
subst 31050 128 17 31055 31277
subst 31040 1332 142 31045 31278
mp 31036 31037 31279
intro 31280
mp 31033 2508 31281
intro 31282
gen 31283
mp 131 2508 31284
intro 31285
dne 31286
mp 31029 2508 31287
intro 31288
gen 31289
mp 146 2508 31290
intro 31291
dne 31292
intro 31293
intro 31294
gen 31295
gen 31296
gen 31297
gen 31298
mp 173 31025 31299
intro 31300
+ 10038 1
= 31302 148
imp 31303 89
all 31304
imp 31305 89
+ 10049 1
= 31307 10038
imp 31308 89
all 31309
imp 31310 89
+ 10038 8
= 31312 148
spec 31309 8 2508
+ 10049 18
= 31315 3363
= 31315 27876
= 31315 1
+ 5 10216
+ 1 31319
+ 1332 128
+ 10812 3423
= 1 31322
= 31322 1
+ 27692 3363
+ 31065 27685
= 31326 1
+ 1 10216
+ 5 31328
spec 32 10216 19756
+ 501 3363
+ 5 31331
+ 758 27685
+ 17 31333
= 31334 25
= 31333 1
+ 1 10038
+ 5 10049
= 31338 8
spec 19613 127 19614
refl 31337
law 31341
subst 31339 10038 10216 31340 31342
+ 1367 8
+ 5 4341
= 31344 31345
all 31346
spec 34 501 2508
spec 31347 1 31348
spec 27322 127 31349
subst 31336 31337 31328 31343 31350
refl 31332
law 31352
subst 31335 31331 31328 31351 31353
+ 31065 1
+ 17 5522
= 31355 31356
spec 19429 501 19430
spec 31357 3363 31358
subst 31327 31332 31329 31354 31359
subst 31327 31329 31320 31330 31360
+ 27692 128
+ 31065 3423
= 31363 31355
refl 31362
law 31365
subst 31364 128 3363 30523 31366
+ 1 3423
= 31322 31368
refl 31321
law 31370
subst 31369 1332 27692 31161 31371
subst 31324 31362 31325 31367 31372
subst 31324 31325 31320 31361 31373
subst 31323 31321 31320 31374 31371
+ 10216 13
+ 28172 10704
= 31377 1
+ 1 27692
+ 127 31379
+ 5 31065
+ 142 31381
= 31382 1
+ 127 27692
+ 1 31384
+ 142 31065
+ 5 31386
= 31387 8
+ 142 25
= 31389 30978
spec 10736 5 10737
spec 31390 501 31391
refl 31385
law 31393
subst 31388 31384 31319 31392 31394
spec 3289 27692 19893
subst 31383 31385 31320 31395 31396
+ 501 13
+ 127 31398
+ 758 10704
+ 142 31400
= 31401 143
= 31400 1
+ 1 1332
+ 5 10812
= 31405 8
refl 31404
law 31407
subst 31406 1332 27692 31161 31408
spec 27322 5 31349
subst 31403 31404 31379 31409 31410
refl 31399
law 31412
subst 31402 31398 31379 31411 31413
+ 28172 1
+ 142 5522
= 31415 31416
spec 10751 501 10752
spec 31417 13 31418
subst 31378 31399 31380 31414 31419
subst 31378 31380 31320 31397 31420
+ 10216 8
+ 28172 18
= 31423 31415
refl 31422
law 31425
subst 31424 8 13 16509 31426
+ 1 18
= 31315 31428
refl 31312
law 31430
subst 31429 10038 10216 31340 31431
subst 31318 31422 31376 31427 31432
subst 31318 31376 31320 31421 31433
subst 31318 31320 31321 31375 31434
subst 31317 128 17 31055 31435
subst 31316 1332 142 31045 31436
mp 31313 31314 31437
intro 31438
mp 31311 2508 31439
intro 31440
gen 31441
mp 131 2508 31442
intro 31443
dne 31444
mp 31306 2508 31445
intro 31446
gen 31447
mp 146 2508 31448
intro 31449
dne 31450
intro 31451
intro 31452
gen 31453
gen 31454
gen 31455
gen 31456
mp 160 31301 31457
intro 31458
= 3287 17
spec 10008 8 2508
+ 501 18
= 31462 1
= 31462 13
= 1 10801
subst 31465 3423 127 2508 17616
subst 1943 127 3423 31466 3254
+ 1 27685
+ 10801 5
= 1 31469
= 31469 1
+ 17801 5
= 31472 1
+ 5 10099
spec 32 142 19756
+ 17 1332
= 31476 25
spec 10184 1 10185
refl 3288
law 31479
subst 31477 143 10099 31478 31480
+ 17 5292
= 27788 31482
spec 19429 142 19430
spec 31483 1 31484
subst 31473 3288 31474 31481 31485
subst 31473 31474 31468 31475 31486
= 31469 13
spec 10184 5 10185
refl 3424
law 31490
subst 31488 3423 27685 31489 31491
subst 31471 30999 31468 31487 31492
subst 31470 3424 31468 31493 31491
+ 142 13
+ 501 10704
= 31496 1
+ 5 10801
= 31498 8
refl 31368
law 31500
subst 31499 3423 27685 31489 31501
spec 27323 1 27324
spec 10735 5 31503
subst 31497 31368 31468 31502 31504
= 31462 5292
refl 3287
law 31507
subst 31506 8 13 16509 31508
subst 31463 31495 31468 31505 31509
subst 31463 31468 3424 31494 31510
subst 31464 3423 127 31467 31511
subst 31463 128 17 31055 31512
mp 31460 31461 31513
intro 31514
mp 10010 2508 31515
intro 31516
gen 31517
mp 131 2508 31518
intro 31519
dne 31520
mp 18998 2508 31521
intro 31522
gen 31523
mp 131 2508 31524
intro 31525
dne 31526
intro 31527
intro 31528
gen 31529
gen 31530
gen 31531
mp 141 31459 31532
intro 31533
= 21873 1
spec 121 0 2508
= 3370 1
subst 31537 5 1 2508 21877
mp 31535 31536 31538
intro 31539
intro 31540
gen 31541
gen 31542
mp 126 31534 31543
intro 31544
= 2700 208
spec 115 51 2508
= 1 6
subst 31548 208 246 21913 30816
subst 21901 246 208 31549 21899
mp 31546 31547 31550
intro 31551
gen 31552
mp 118 31545 31553
intro 31554
spec 110 1 2508
mp 3 31556 16390
intro 31557
gen 31558
mp 113 31555 31559
intro 31560
= 2651 1
spec 105 0 2508
mp 31562 31563 16762
intro 31564
gen 31565
mp 108 31561 31566
intro 31567
= 5427 0
spec 100 0 2508
mp 31569 31570 16765
intro 31571
gen 31572
mp 103 31568 31573
intro 31574
spec 95 1 2508
mp 56 31576 6674
intro 31577
gen 31578
mp 98 31575 31579
intro 31580
spec 90 51 2508
mp 53 31582 16755
intro 31583
gen 31584
mp 93 31581 31585
intro 31586
* 69 208
* 17 236
= 31588 31589
imp 84 31590
all 31591
* 59 0
* 5 5427
= 31593 31594
ind 84
* 69 0
= 31597 1
= 16786 70
= 1 16737
refl 5427
law 31601
subst 31600 5427 0 16765 31602
refl 16737
law 31604
subst 31599 0 5427 31603 31605
= 1 16786
subst 31607 16737 0 26648 31605
subst 4929 16737 31594 31606 31608
mul0 59
law 31610
subst 31598 0 31594 31609 31611
mp 31595 31596 31612
* 306 6
= 31614 1
+ 82 69
* 306 5
+ 31617 306
= 31618 1
+ 83 69
+ 22544 306
= 31621 1
+ 59 5
* 17 31623
+ 69 17
* 127 31625
= 31626 340
= 1 30423
mulS 5 1
law 31629
refl 236
law 31631
subst 31628 236 31623 31630 31632
refl 31624
law 31634
subst 31627 31623 236 31633 31635
= 1 31626
* 127 281
+ 22544 340
= 31638 31639
spec 8509 59 8510
spec 31640 5 31641
subst 31637 31624 31620 31642 31635
subst 31622 31624 31589 31636 31643
= 31618 21668
refl 31616
law 31646
subst 31645 82 83 2508 31647
subst 31619 31620 31589 31644 31648
mulS 69 1
law 31650
subst 31615 31616 31589 31649 31651
intro 31652
gen 31653
mp 31592 31613 31654
gen 31655
gen 31656
mp 87 31587 31657
intro 31658
* 626 5
= 31660 1
= 10573 1
+ 2578 64
+ 11074 6855
= 31664 1
+ 70 64
+ 163 6855
= 31667 16307
spec 66 1 2508
spec 65 5 31669
refl 31666
law 31671
subst 31668 64 59 31670 31672
= 31664 16791
spec 65 17 31669
refl 31663
law 31676
subst 31674 2578 70 31675 31677
subst 31665 31666 77 31673 31678
spec 11122 5 11123
subst 31662 31663 77 31679 31680
* 626 1
* 1 626
= 31682 31683
spec 66 18 2508
spec 31684 1 31685
subst 31661 10942 77 31681 31686
gen 31687
gen 31688
gen 31689
mp 81 31659 31690
intro 31691
* 17 30624
+ 69 235
= 31693 31694
imp 72 31695
all 31696
* 5 2651
+ 59 16737
= 31698 31699
ind 72
* 17 21873
= 31702 1
= 69 1
+ 59 0
+ 69 0
= 31706 281
refl 31705
law 31708
subst 31707 0 16737 31608 31709
= 1 31706
add0 59
law 31712
subst 31711 31705 59 31713 31709
subst 31704 31705 31699 31710 31714
= 31702 70
refl 31698
law 31717
subst 31716 2651 1 16762 31718
subst 31703 59 31699 31715 31719
mp 31700 31701 31720
* 127 30638
= 31722 1
* 17 9
* 127 4270
= 31725 1
+ 68 17
* 127 18
+ 31728 127
= 31729 1
+ 71 17
+ 306 163
+ 31732 127
= 31733 1
+ 70 17
+ 69 31735
+ 163 127
+ 306 31737
= 31738 307
mulS 17 1
law 31740
subst 30344 235 31735 31741 30346
refl 31736
law 31743
subst 31739 31735 235 31742 31744
+ 31732 1
+ 306 16307
= 31746 31747
+ 28615 1
+ 527 8
= 31749 31750
all 31751
spec 23 69 2508
spec 31752 70 31753
spec 31748 17 31754
subst 31734 31736 31694 31745 31755
= 31729 3363
refl 31727
law 31758
subst 31757 68 71 2508 31759
subst 31730 31731 31694 31756 31760
mulS 17 8
law 31762
subst 31726 31727 31694 31761 31763
= 31722 340
refl 31693
law 31766
subst 31765 30624 9 30641 31767
subst 31723 31724 31694 31764 31768
intro 31769
gen 31770
mp 31697 31721 31771
gen 31772
gen 31773
mp 75 31692 31774
intro 31775
= 236 23364
imp 65 31777
all 31778
= 5427 48
ind 65
= 16737 1
subst 24615 48 0 24614 24617
subst 31782 0 48 31783 16765
mp 31780 31781 31784
= 30423 1
= 31625 1
+ 64 5
* 6 17
= 1 31789
spec 62 1 2508
spec 61 5 31791
refl 23364
law 31793
subst 31790 23364 31788 31792 31794
= 31625 42
refl 31623
law 31797
subst 31796 59 64 2508 31798
subst 31787 31788 23364 31795 31799
subst 31786 31623 23364 31800 31630
intro 31801
gen 31802
mp 31779 31785 31803
gen 31804
mp 67 31776 31805
intro 31806
* 6 208
+ 236 208
= 31808 31809
imp 61 31810
all 31811
+ 5427 0
= 30158 31813
ind 61
= 30162 1
= 1 26641
add0 5427
law 31818
refl 31813
law 31820
subst 31817 31813 5427 31819 31821
subst 4929 5427 31813 31822 31603
subst 31816 0 31813 31823 30166
mp 31814 31815 31824
* 183 6
= 31826 1
+ 22119 183
= 31828 1
+ 60 6
+ 69 5
+ 31831 183
= 31832 1
+ 60 5
s 31834
+ 31831 17
s 31836
= 31837 1
+ 31623 1
s 31839
+ 31625 5
s 31841
= 31842 1
+ 31623 208
+ 31625 6
= 31845 30840
refl 31844
law 31847
subst 31846 31623 236 31633 31848
= 1 31845
addS 31623 1
law 31851
subst 31850 31844 31840 31852 31848
subst 31843 31844 31809 31849 31853
= 31837 208
+ 31831 1
+ 281 5
= 31856 31857
+ 1302 1
+ 307 5
= 31859 31860
all 31861
spec 29 59 2508
spec 31862 1 31863
spec 31858 5 31864
refl 31835
law 31866
subst 31855 31834 31839 31865 31867
subst 31838 31840 31809 31854 31868
addS 60 5
law 31870
subst 31833 31835 31809 31869 31871
= 31828 30844
subst 31873 58 60 2508 30279
subst 31829 31830 31809 31872 31874
mulS 6 1
law 31876
subst 31827 30277 31809 31875 31877
intro 31878
gen 31879
mp 31812 31825 31880
gen 31881
mp 63 31807 31882
intro 31883
* 51 208
= 31885 208
imp 56 31886
all 31887
* 51 0
= 31889 0
ind 56
mul0 51
law 31892
mp 31890 31891 31893
* 51 6
= 31895 1
+ 55 51
+ 2686 51
= 31898 1
+ 55 0
s 31900
+ 2686 0
s 31902
= 31903 1
subst 24766 55 1 2508 24768
= 31903 208
add0 55
law 31907
refl 31901
law 31909
subst 31906 31900 55 31908 31910
subst 31904 24757 208 31905 31911
addS 55 0
law 31913
subst 31899 31901 208 31912 31914
mulS 51 1
law 31916
subst 31896 31897 208 31915 31917
intro 31918
gen 31919
mp 31888 31894 31920
mp 57 31884 31921
intro 31922
= 16750 1
+ 5427 1
+ 16737 5
= 31926 1
= 31926 13
refl 31925
law 31929
subst 31928 5427 0 16765 31930
subst 31927 2 1 16390 31931
mulS 1 0
law 31933
subst 31924 31925 1 31932 31934
gen 31935
mp 54 31923 31936
intro 31937
* 0 208
= 31939 0
imp 49 31940
all 31941
= 899 0
ind 49
mp 31943 31944 2706
* 0 6
= 31946 1
+ 48 0
+ 705 0
= 31949 1
add0 48
law 31951
subst 31950 48 0 2508 31952
mulS 0 1
law 31954
subst 31947 31948 0 31953 31955
intro 31956
gen 31957
mp 31942 31945 31958
mp 50 31938 31959
intro 31960
= 128 25
imp 31962 3714
= 143 8
imp 31964 10533
all 31965
spec 40 17 2508
spec 31966 5 31967
spec 31963 1 31968
= 653 1
spec 14 5 21898
subst 31970 13 8 31971 2508
subst 27948 42 8 31972 10692
mp 36 31969 31973
intro 31974
gen 31975
gen 31976
gen 31977
mp 47 31961 31978
intro 31979
+ 17 208
= 31981 30624
imp 31982 37
imp 38 31983
all 31984
= 21873 2651
imp 31986 119
ind 38
subst 31537 2651 1 16762 2508
subst 543 21873 1 31989 28052
intro 31990
mp 31987 31988 31991
= 13265 9
inj 25 8
law 31994
+ 127 6
= 31996 1
subst 31997 30624 9 30641 2508
= 1 31996
addS 17 1
law 32000
refl 31981
law 32002
subst 31999 31981 13265 32001 32003
subst 30879 31981 9 31998 32004
mp 31993 31995 32005
mp 36 2508 32006
intro 32007
intro 32008
gen 32009
mp 31985 31992 32010
gen 32011
gen 32012
mp 41 31980 32013
intro 32014
+ 127 18
= 32016 1
+ 626 5
= 32018 1
+ 10704 1
= 643 20135
spec 19429 17 19430
spec 32021 1 32022
= 32018 13
refl 19
law 32025
subst 32024 18 10704 10710 32026
subst 32019 32020 31 32023 32027
= 1 32018
= 10891 20134
spec 3426 5 3427
spec 32030 1 32031
subst 32029 19 20 32032 32026
subst 32017 19 31 32028 32033
gen 32034
gen 32035
gen 32036
mp 35 32015 32037
intro 32038
+ 17 13
+ 150 17
= 1 32041
spec 3426 1 3427
spec 19428 5 32043
refl 26
law 32045
subst 32042 26 32040 32044 32046
= 32016 128
refl 20
law 32049
subst 32048 8 13 16509 32050
subst 32017 32040 26 32047 32051
subst 32019 20 26 32052 32032
gen 32053
gen 32054
gen 32055
mp 30 32039 32056
intro 32057
+ 18 208
+ 17 30624
= 32059 32060
imp 21 32061
all 32062
+ 8 0
+ 5 2651
= 32064 32065
ind 21
+ 18 0
= 32068 1
= 18 25
= 1 21873
refl 2651
law 32072
subst 32071 2651 1 16762 32073
subst 32070 1 2651 32074 16511
add0 8
law 32076
subst 32069 8 32065 32075 32077
mp 32066 32067 32078
+ 626 6
= 32080 1
s 19
s 32018
= 32083 1
s 20
s 32016
= 32086 1
+ 17 9
+ 127 4270
= 32089 128
refl 32088
law 32091
subst 32090 9 30624 30644 32092
= 1 32089
addS 17 8
law 32095
subst 32094 32088 32085 32096 32092
subst 32087 32088 32060 32093 32097
= 32083 208
refl 32082
law 32100
subst 32099 19 20 2508 32101
subst 32084 32085 32060 32098 32102
addS 18 1
law 32104
subst 32081 32082 32060 32103 32105
intro 32106
gen 32107
mp 32063 32079 32108
gen 32109
gen 32110
mp 24 32058 32111
intro 32112
= 30624 21846
imp 14 32114
all 32115
= 2651 2
ind 14
= 1 29407
refl 2
law 32120
subst 32119 2 1 16390 32121
subst 31535 1 2 32122 16762
mp 32117 32118 32123
s 13
= 1 21849
spec 11 1 2508
spec 10 5 32127
subst 32126 21846 32125 32128 21915
= 4270 208
refl 9
law 32131
subst 32130 8 13 2508 32132
subst 30637 32125 21846 32129 32133
subst 30852 9 21846 32134 30641
intro 32135
gen 32136
mp 32116 32124 32137
gen 32138
mp 16 32113 32139
intro 32140
+ 6 208
s 30624
= 32142 32143
imp 10 32144
all 32145
+ 208 0
= 32147 21902
ind 10
+ 6 0
= 32150 1
subst 30794 1 2651 32074 30816
add0 208
law 32153
subst 32151 208 21902 32152 32154
mp 32148 32149 32155
+ 183 6
= 32157 1
s 7
s 21852
= 32160 1
s 9
s 4270
= 32163 208
refl 32162
law 32165
subst 32164 9 30624 30644 32166
= 32160 208
refl 32159
law 32169
subst 32168 7 9 2508 32170
subst 32161 32162 32143 32167 32171
addS 6 1
law 32173
subst 32158 32159 32143 32172 32174
intro 32175
gen 32176
mp 32146 32156 32177
gen 32178
mp 12 32141 32179
intro 32180
+ 0 208
= 32182 208
imp 3 32183
all 32184
= 25363 0
ind 3
mp 32186 32187 25365
+ 0 6
= 32189 1
s 2
s 29407
= 32192 208
refl 32191
law 32194
subst 32193 2 1 2508 32195
addS 0 1
law 32197
subst 32190 32191 208 32196 32198
intro 32199
gen 32200
mp 32185 32188 32201
mp 4 32181 32202"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n3) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → (((((n1 * n1) + (n2 * n2)) + (Nat.succ 0)) = (n3 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n3)) ∧ ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) ∧ ((((n1 * n1) + (n2 * n2)) + (Nat.succ 0)) = (n3 * n0))))))))) :=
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
