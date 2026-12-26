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
v n8
* 2 3
v n7
v n6
+ 5 6
* 7 7
v n5
v n4
+ 9 10
* 11 11
+ 8 12
= 4 13
* 5 6
= 15 0
* 9 10
= 17 0
+ 5 10
v n3
+ 19 20
+ 6 9
= 21 22
bot
imp 23 24
+ 22 20
= 26 19
imp 25 27
+ 5 9
v n2
+ 29 30
+ 6 10
= 31 32
imp 33 24
+ 32 30
= 35 29
imp 34 36
= 2 0
v n1
= 39 0
imp 38 40
v n0
+ 1 42
= 43 2
imp 44 24
all 45
imp 46 24
s 39
+ 48 42
= 49 2
imp 50 24
all 51
imp 52 24
* 2 30
+ 54 42
= 55 10
imp 56 24
imp 53 57
imp 58 24
imp 59 24
all 60
imp 61 24
imp 47 62
imp 63 24
imp 41 64
imp 65 24
= 42 0
imp 38 67
* 2 39
+ 69 42
= 70 20
imp 71 24
imp 53 72
imp 73 24
imp 74 24
all 75
imp 76 24
imp 47 77
imp 78 24
imp 68 79
imp 80 24
= 69 20
* 2 42
= 83 30
* 39 39
* 42 42
+ 85 86
= 3 87
imp 88 24
imp 84 89
imp 90 24
imp 91 24
imp 82 92
imp 93 24
imp 81 94
imp 66 95
imp 37 96
imp 28 97
imp 18 98
imp 16 99
imp 14 100
all 101
all 102
all 103
all 104
all 105
all 106
all 107
all 108
all 109"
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
+ 151 298
+ 495 300
= 919 920
imp 921 89
all 922
imp 923 89
imp 924 89
all 925
imp 926 89
imp 308 927
all 928
all 929
all 930
all 931
* 17 132
+ 933 298
* 17 117
+ 935 300
= 934 936
imp 937 89
all 938
imp 939 89
imp 940 89
all 941
imp 942 89
imp 308 943
all 944
all 945
all 946
all 947
+ 117 749
+ 17 751
= 949 950
imp 951 89
all 952
imp 953 89
imp 954 89
all 955
imp 956 89
* 297 117
+ 958 749
+ 151 751
= 959 960
imp 961 89
all 962
imp 963 89
imp 964 89
all 965
imp 966 89
imp 957 967
imp 759 968
all 969
all 970
all 971
all 972
all 973
imp 462 432
= 473 117
imp 976 89
all 977
imp 978 89
imp 979 89
imp 472 980
imp 981 89
imp 468 982
imp 983 89
imp 975 984
imp 985 89
imp 986 485
all 987
= 1 69
imp 462 989
= 473 495
imp 991 89
all 992
imp 993 89
imp 994 89
imp 472 995
imp 996 89
imp 468 997
imp 998 89
imp 990 999
imp 1000 89
imp 1001 485
all 1002
imp 856 1003
imp 988 1004
all 1005
all 1006
= 69 236
imp 1008 89
all 1009
imp 1010 89
imp 876 89
imp 1012 240
imp 1011 1013
imp 1013 1011
imp 1015 89
imp 1014 1016
imp 1017 89
all 1018
all 1019
* 5 5
= 1021 236
imp 1022 89
all 1023
imp 1024 89
imp 1025 240
imp 240 1025
imp 1027 89
imp 1026 1028
imp 1029 89
all 1030
* 17 17
+ 1032 1021
= 1033 236
imp 1034 89
all 1035
imp 1036 89
imp 872 89
imp 911 1038
imp 1039 89
imp 1037 1040
all 1041
all 1042
+ 132 863
+ 117 242
= 1044 1045
imp 1046 89
all 1047
imp 1048 89
imp 1049 89
all 1050
imp 1051 89
imp 111 206
imp 1053 240
imp 1052 1054
all 1055
all 1056
all 1057
imp 407 196
+ 153 1
= 1060 132
imp 1061 89
imp 494 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
imp 413 1067
imp 1068 89
imp 1059 1069
imp 1070 89
imp 1071 109
imp 507 1072
all 1073
all 1074
all 1075
all 1076
= 1060 17
imp 1078 89
imp 494 1079
imp 1080 89
imp 1081 89
all 1082
imp 1083 89
imp 413 1084
imp 1085 89
imp 1059 1086
imp 1087 89
imp 1088 290
imp 262 1089
all 1090
all 1091
all 1092
imp 462 196
+ 863 1
= 1095 17
imp 1096 89
imp 472 1097
imp 1098 89
imp 1099 89
all 1100
imp 1101 89
imp 468 1102
imp 1103 89
imp 1094 1104
imp 1105 89
imp 1106 243
all 1107
imp 240 1108
all 1109
* 1 1
* 241 69
+ 1111 1112
= 1033 1113
imp 110 1114
all 1115
all 1116
all 1117
imp 1053 1114
all 1119
all 1120
all 1121
* 297 132
= 1123 0
= 495 0
+ 297 17
+ 1126 5
+ 132 117
= 1127 1128
imp 1129 89
+ 1128 5
= 1131 1126
imp 1130 1132
+ 297 117
+ 1134 1
= 1135 138
imp 1136 89
= 139 1134
imp 1137 1138
+ 1021 1111
+ 297 132
* 1141 1141
* 638 638
+ 1142 1143
* 241 1144
= 1140 1145
imp 1139 1146
imp 1133 1147
imp 1125 1148
imp 1124 1149
all 1150
all 1151
all 1152
all 1153
all 1154
all 1155
v n8
v n7
+ 1157 1158
+ 748 297
+ 1159 1160
= 1161 236
imp 1162 89
all 1163
imp 1164 89
= 132 236
imp 1166 89
all 1167
imp 1168 89
= 117 236
imp 1170 89
all 1171
imp 1172 89
= 863 117
= 242 17
= 1157 1140
imp 1176 89
imp 1175 1177
imp 1178 89
hyp
mp 1174 1180 1180
mp 1175 1180 1180
s 241
s 1183
= 1184 198
imp 1185 89
all 1186
= 1184 0
imp 1188 89
spec 203 1184 1180
= 0 1184
= 358 1184
imp 1192 89
all 1193
imp 1194 89
= 0 1
imp 1196 89
imp 362 1197
spec 194 0 1180
spec 1198 1184 1199
+ 51 1183
= 1201 1184
spec 1193 1183 1180
= 1201 1
+ 51 51
+ 51 1205
+ 51 1206
= 1 1184
= 1184 1
+ 1206 51
= 1210 1
+ 1205 51
+ 51 1212
= 1213 358
+ 1205 1
+ 51 358
= 1215 1216
+ 51 5
+ 1218 1
+ 51 8
= 1219 1220
all 1221
spec 23 51 1180
spec 1222 51 1223
spec 1217 51 1224
refl 1213
law 1226
subst 1214 1212 1206 1225 1227
+ 1206 1
+ 51 1215
= 1229 1230
spec 1222 1205 1223
spec 1231 51 1232
subst 1211 1213 1207 1228 1233
s 1206
= 1 1210
+ 1206 0
s 1237
= 1238 198
add0 1206
law 1240
refl 1238
law 1242
subst 1239 1237 1206 1241 1243
addS 1206 0
law 1245
subst 1211 1238 1235 1244 1246
refl 1210
law 1248
subst 1236 1210 1235 1247 1249
= 1183 1
s 1205
= 1 1212
= 1212 1
+ 1205 0
s 1255
= 1256 198
add0 1205
law 1258
refl 1256
law 1260
subst 1257 1255 1205 1259 1261
addS 1205 0
law 1263
subst 1254 1256 1252 1262 1264
refl 1212
law 1266
subst 1253 1212 1252 1265 1267
= 1183 198
= 1 1205
= 1205 1
+ 51 0
s 1272
= 1273 198
add0 51
law 1275
refl 1273
law 1277
subst 1274 1272 51 1276 1278
addS 51 0
law 1280
subst 1271 1273 241 1279 1281
refl 1205
law 1283
subst 1270 1205 241 1282 1284
refl 1183
law 1286
subst 1269 241 1205 1285 1287
subst 1251 1252 1212 1268 1288
subst 1251 1212 1206 1225 1289
refl 1184
law 1291
subst 1185 1183 1206 1290 1292
subst 1209 1235 1210 1250 1293
subst 1209 1210 1207 1234 1294
subst 1208 1184 1207 1295 1292
= 1201 358
refl 1201
law 1298
subst 1297 1183 1206 1290 1299
subst 1204 1207 1184 1296 1300
mp 1202 1203 1301
intro 1302
mp 1195 1200 1303
subst 1208 1184 0 1180 1292
mp 1191 1304 1305
intro 1306
mp 1189 1190 1307
v n9
= 1309 1033
* 1309 198
* 1033 198
= 1311 1312
v n10
* 1314 198
* 117 117
+ 1316 1032
* 1317 198
= 1315 1318
= 1314 1317
imp 1319 1320
v n11
* 1322 198
= 1323 226
= 1322 5
imp 1324 1325
all 1326
spec 234 1309 1180
spec 1327 1033 1328
spec 1321 1 1329
* 1314 1
* 1317 1
= 1331 1332
* 1314 1184
= 1334 1
* 241 1309
* 241 1336
* 1033 1184
* 241 1314
* 241 1339
= 1340 1
* 1159 1159
* 1160 1160
+ 1342 1343
* 241 1344
+ 1309 1157
* 1346 1346
+ 1158 748
* 1348 1348
+ 1347 1349
* 241 1350
= 1351 1
* 132 132
+ 1353 1316
* 297 297
+ 1355 1353
= 1356 1
* 241 17
* 1358 1358
* 863 863
+ 1359 1360
* 241 117
* 1362 1362
+ 1363 1359
= 1364 1
+ 1032 1032
+ 1032 1366
+ 1032 1367
+ 1021 1368
+ 1021 1369
+ 1021 1370
+ 1021 1371
* 1317 1184
= 1 1373
= 1373 1
+ 1021 1032
* 1376 1207
+ 1032 1316
* 1378 1207
= 1379 1
+ 1021 1021
+ 1021 1381
+ 1021 1382
+ 1383 1368
+ 1316 1316
+ 1316 1385
+ 1316 1386
+ 1368 1387
= 1388 1
+ 1382 1368
+ 1021 1390
+ 1367 1387
+ 1032 1392
+ 1032 1
= 1393 1394
= 1392 1
+ 1381 1368
+ 1021 1397
+ 1366 1387
+ 1032 1399
= 1400 1394
+ 1366 1
+ 1032 1394
= 1402 1403
+ 1316 5
+ 1405 1
+ 1316 8
= 1406 1407
all 1408
spec 23 1021 1180
spec 1409 1021 1410
spec 1404 1368 1411
refl 1398
law 1413
subst 1401 1397 1370 1412 1414
+ 1367 1
+ 1032 1402
= 1416 1417
spec 1409 1381 1410
spec 1418 1368 1419
subst 1396 1398 1371 1415 1420
refl 1391
law 1422
subst 1395 1390 1371 1421 1423
+ 1368 1
+ 1032 1416
= 1425 1426
spec 1409 1382 1410
spec 1427 1368 1428
subst 1389 1391 1372 1424 1429
* 1021 1207
* 1032 1207
+ 1431 1432
* 1316 1207
+ 1432 1434
= 1435 1
+ 1383 1432
+ 1368 1434
= 1438 1425
= 1434 1
* 1032 51
* 1032 1206
+ 1441 1442
* 1316 51
* 1316 1206
+ 1444 1445
= 1446 1
+ 1032 1442
+ 1316 1445
+ 1316 1
= 1449 1450
= 1445 1
* 1032 1205
+ 1441 1453
* 1316 1205
+ 1444 1455
= 1456 1
+ 1032 1453
+ 1316 1455
= 1459 1450
= 1455 1
+ 1441 1441
+ 1444 1444
= 1463 1
+ 1032 1441
+ 1316 1444
= 1466 1450
spec 53 1032 1180
refl 1465
law 1469
subst 1467 1441 1032 1468 1470
+ 1 1444
= 1463 1472
refl 1462
law 1474
subst 1473 1441 1032 1468 1475
subst 1464 1465 1366 1471 1476
* 1316 358
* 1316 1
+ 1444 1479
= 1478 1480
* 1353 8
* 1353 5
* 1353 1
+ 1483 1484
= 1482 1485
all 1486
spec 74 1032 1180
spec 1487 51 1488
spec 1481 51 1489
subst 1461 1462 1366 1477 1490
refl 1458
law 1492
subst 1460 1453 1366 1491 1493
+ 1 1455
= 1456 1495
refl 1454
law 1497
subst 1496 1441 1032 1468 1498
subst 1457 1458 1367 1494 1499
spec 1481 1205 1489
subst 1452 1454 1367 1500 1501
refl 1448
law 1503
subst 1451 1442 1367 1502 1504
+ 1 1445
= 1446 1506
refl 1443
law 1508
subst 1507 1441 1032 1468 1509
subst 1447 1448 1368 1505 1510
spec 1481 1206 1489
subst 1440 1443 1368 1511 1512
refl 1437
law 1514
subst 1439 1432 1368 1513 1515
+ 1 1434
= 1435 1517
= 1432 1
* 1021 51
* 1021 1206
+ 1520 1521
= 1443 1
+ 1021 1521
= 1448 1394
= 1442 1
* 1021 1205
+ 1520 1527
= 1454 1
+ 1021 1527
= 1458 1394
= 1453 1
+ 1520 1520
= 1462 1
+ 1021 1520
= 1465 1394
spec 53 1021 1180
refl 1535
law 1538
subst 1536 1520 1021 1537 1539
+ 1 1441
= 1462 1541
refl 1533
law 1543
subst 1542 1520 1021 1537 1544
subst 1534 1535 1381 1540 1545
* 1032 358
* 1032 1
+ 1441 1548
= 1547 1549
* 1316 8
* 1316 5
+ 1552 1479
= 1551 1553
all 1554
spec 74 1021 1180
spec 1555 51 1556
spec 1550 51 1557
subst 1532 1533 1381 1546 1558
refl 1530
law 1560
subst 1531 1527 1381 1559 1561
+ 1 1453
= 1454 1563
refl 1528
law 1565
subst 1564 1520 1021 1537 1566
subst 1529 1530 1382 1562 1567
spec 1550 1205 1557
subst 1526 1528 1382 1568 1569
refl 1524
law 1571
subst 1525 1521 1382 1570 1572
+ 1 1442
= 1443 1574
refl 1522
law 1576
subst 1575 1520 1021 1537 1577
subst 1523 1524 1383 1573 1578
spec 1550 1206 1557
subst 1519 1522 1383 1579 1580
refl 1433
law 1582
subst 1518 1431 1383 1581 1583
subst 1436 1437 1384 1516 1584
* 1378 1
+ 1548 1479
= 1586 1587
* 1405 1
+ 1479 59
= 1589 1590
all 1591
spec 80 1021 1180
spec 1592 1032 1593
spec 1588 1207 1594
subst 1380 1433 1384 1585 1595
subst 1380 1384 1372 1430 1596
* 1376 1184
* 1378 1184
= 1599 1586
refl 1598
law 1601
subst 1600 1184 1207 1295 1602
* 1 1184
= 1373 1604
+ 1 1316
= 1450 1606
spec 15 1032 1180
spec 1607 1021 1608
refl 1338
law 1610
subst 1605 1033 1376 1609 1611
subst 1375 1598 1377 1603 1612
subst 1375 1377 1372 1597 1613
subst 1374 1338 1372 1614 1611
+ 1368 1383
+ 1387 1368
= 1617 1
+ 1021 1367
+ 1021 1619
+ 1021 1620
+ 1021 1621
+ 1032 1622
+ 1032 1386
+ 1032 1624
+ 1032 1625
+ 1032 1626
+ 1316 1627
= 1628 1
+ 1032 1621
+ 1021 1630
+ 1316 1626
+ 1032 1632
= 1633 1394
= 1632 1
+ 1032 1620
+ 1021 1636
+ 1316 1625
+ 1032 1638
= 1639 1394
= 1638 1
+ 1032 1619
+ 1021 1642
+ 1316 1624
+ 1032 1644
= 1645 1394
+ 1316 1394
+ 1032 1450
= 1647 1648
+ 1353 8
+ 1353 1
+ 5 1651
= 1650 1652
all 1653
spec 34 1032 1180
spec 1654 1021 1655
spec 1649 1367 1656
refl 1643
law 1658
subst 1646 1642 1369 1657 1659
spec 1649 1619 1656
subst 1641 1643 1370 1660 1661
refl 1637
law 1663
subst 1640 1636 1370 1662 1664
spec 1649 1620 1656
subst 1635 1637 1371 1665 1666
refl 1631
law 1668
subst 1634 1630 1371 1667 1669
spec 1649 1621 1656
subst 1629 1631 1372 1670 1671
+ 1367 1383
+ 1032 1673
+ 1386 1368
+ 1316 1675
= 1676 1450
= 1675 1
+ 1021 1366
+ 1021 1679
+ 1021 1680
+ 1021 1681
+ 1032 1682
+ 1032 1385
+ 1032 1684
+ 1032 1685
+ 1032 1686
+ 1316 1687
= 1688 1
+ 1032 1681
+ 1021 1690
+ 1316 1686
+ 1032 1692
= 1693 1394
= 1692 1
+ 1032 1680
+ 1021 1696
+ 1316 1685
+ 1032 1698
= 1699 1394
= 1698 1
+ 1032 1679
+ 1021 1702
+ 1316 1684
+ 1032 1704
= 1705 1394
spec 1649 1366 1656
refl 1703
law 1708
subst 1706 1702 1619 1707 1709
spec 1649 1679 1656
subst 1701 1703 1620 1710 1711
refl 1697
law 1713
subst 1700 1696 1620 1712 1714
spec 1649 1680 1656
subst 1695 1697 1621 1715 1716
refl 1691
law 1718
subst 1694 1690 1621 1717 1719
spec 1649 1681 1656
subst 1689 1691 1622 1720 1721
+ 1366 1383
+ 1032 1723
+ 1385 1368
+ 1316 1725
= 1726 1450
= 1725 1
+ 1021 1376
+ 1021 1729
+ 1021 1730
+ 1032 1731
+ 1032 1378
+ 1032 1733
+ 1032 1734
+ 1316 1735
= 1736 1
+ 1032 1730
+ 1021 1738
+ 1316 1734
+ 1032 1740
= 1741 1394
= 1740 1
+ 1032 1729
+ 1021 1744
+ 1316 1733
+ 1032 1746
= 1747 1394
= 1746 1
+ 1032 1376
+ 1021 1750
+ 1316 1378
+ 1032 1752
= 1753 1394
spec 1649 1032 1656
refl 1751
law 1756
subst 1754 1750 1679 1755 1757
spec 1649 1376 1656
subst 1749 1751 1680 1758 1759
refl 1745
law 1761
subst 1748 1744 1680 1760 1762
spec 1649 1729 1656
subst 1743 1745 1681 1763 1764
refl 1739
law 1766
subst 1742 1738 1681 1765 1767
spec 1649 1730 1656
subst 1737 1739 1682 1768 1769
+ 1032 1383
+ 1032 1771
+ 1316 1368
+ 1316 1773
= 1774 1450
= 1773 1
+ 1032 1382
+ 1021 1777
+ 1316 1367
+ 1032 1779
= 1780 1394
= 1779 1
+ 1032 1381
+ 1021 1783
+ 1316 1366
+ 1032 1785
= 1786 1394
= 1785 1
+ 1021 1033
+ 1032 1317
= 1790 1394
refl 1789
law 1792
subst 1791 1033 1376 1609 1793
spec 1649 1021 1656
subst 1788 1789 1729 1794 1795
refl 1784
law 1797
subst 1787 1783 1729 1796 1798
spec 1649 1381 1656
subst 1782 1784 1730 1799 1800
refl 1778
law 1802
subst 1781 1777 1730 1801 1803
spec 1649 1382 1656
subst 1776 1778 1731 1804 1805
refl 1772
law 1807
subst 1775 1771 1731 1806 1808
+ 1385 1
+ 1316 1450
= 1810 1811
+ 1353 5
+ 1813 1
= 1814 1650
all 1815
spec 23 1032 1180
spec 1816 1032 1817
spec 1812 1383 1818
subst 1728 1772 1732 1809 1819
subst 1728 1732 1682 1770 1820
refl 1724
law 1822
subst 1727 1723 1682 1821 1823
+ 1386 1
+ 1316 1810
= 1825 1826
spec 1816 1366 1817
spec 1827 1383 1828
subst 1678 1724 1683 1824 1829
subst 1678 1683 1622 1722 1830
refl 1674
law 1832
subst 1677 1673 1622 1831 1833
+ 1387 1
+ 1316 1825
= 1835 1836
spec 1816 1367 1817
spec 1837 1383 1838
subst 1618 1674 1623 1834 1839
subst 1618 1623 1372 1672 1840
+ 1368 1360
+ 1387 1359
= 1843 1835
= 1359 1
+ 5 5
* 1846 1846
+ 17 17
* 1848 1848
= 1849 1
+ 1381 1381
spec 1404 1381 1411
* 5 1846
+ 1853 1853
* 17 1848
+ 1855 1855
= 1856 1
+ 1381 1853
+ 1366 1855
= 1859 1402
* 17 25
+ 1032 70
= 1861 1862
* 117 8
+ 153 258
= 1864 1865
all 1866
spec 74 5 1180
spec 1867 5 1868
spec 1863 5 1869
refl 1858
law 1871
subst 1860 1853 1381 1870 1872
+ 1 1855
= 1856 1874
refl 1854
law 1876
subst 1875 1853 1381 1870 1877
subst 1857 1858 1851 1873 1878
* 1848 1
+ 70 70
= 1880 1881
* 140 1
+ 258 59
= 1883 1884
all 1885
spec 80 5 1180
spec 1886 5 1887
spec 1882 1846 1888
subst 1850 1854 1851 1879 1889
subst 1850 1851 1383 1852 1890
* 1846 863
* 1848 1358
= 1893 1880
= 1358 1
* 1205 5
* 1205 17
= 1897 1
* 51 5
+ 1899 1899
* 51 17
+ 1901 1901
= 1902 1
+ 5 1899
+ 17 1901
= 1905 25
spec 56 5 1180
refl 1904
law 1908
subst 1906 1899 5 1907 1909
+ 1 1901
= 1902 1911
refl 1900
law 1913
subst 1912 1899 5 1907 1914
subst 1903 1904 1846 1910 1915
* 1205 1
+ 55 55
= 1917 1918
* 1218 1
+ 55 59
= 1920 1921
all 1922
spec 80 51 1180
spec 1923 51 1924
spec 1919 5 1925
subst 1898 1900 1846 1916 1926
* 1 17
= 1358 1928
refl 863
law 1930
subst 1929 241 1205 1285 1931
subst 1895 1896 1846 1927 1932
refl 1892
law 1934
subst 1894 863 1846 1933 1935
* 1 1358
= 1359 1937
refl 1360
law 1939
subst 1938 863 1846 1933 1940
subst 1845 1892 1847 1936 1941
subst 1845 1847 1383 1891 1942
refl 1842
law 1944
subst 1844 1360 1383 1943 1945
+ 1 1359
= 1364 1947
= 1363 1
+ 117 117
* 1950 1950
= 1951 1
+ 1366 1366
spec 1812 1366 1818
* 117 1950
+ 1955 1955
= 1956 1
+ 1385 1955
= 1958 1810
* 117 118
+ 1316 258
= 1960 1961
* 132 8
+ 331 333
= 1963 1964
all 1965
spec 74 17 1180
spec 1966 17 1967
spec 1962 17 1968
refl 1859
law 1970
subst 1959 1855 1366 1969 1971
+ 1 1955
= 1956 1973
refl 1856
law 1975
subst 1974 1855 1366 1969 1976
subst 1957 1859 1953 1972 1977
* 1950 1
+ 258 258
= 1979 1980
+ 132 5
* 1982 1
+ 333 59
= 1983 1984
all 1985
spec 80 17 1180
spec 1986 17 1987
spec 1981 1848 1988
subst 1952 1856 1953 1978 1989
subst 1952 1953 1368 1954 1990
* 1950 1362
= 1992 1979
= 1362 1
* 1205 117
= 1995 1
* 51 117
+ 1997 1997
= 1998 1
+ 117 1997
= 2000 118
spec 56 17 1180
refl 1905
law 2003
subst 2001 1901 17 2002 2004
+ 1 1997
= 1998 2006
refl 1902
law 2008
subst 2007 1901 17 2002 2009
subst 1999 1905 1848 2005 2010
spec 1919 17 1925
subst 1996 1902 1848 2011 2012
* 1 117
= 1362 2014
refl 1358
law 2016
subst 2015 241 1205 1285 2017
subst 1994 1897 1848 2013 2018
refl 1893
law 2020
subst 1993 1358 1848 2019 2021
* 1 1362
= 1363 2023
refl 1359
law 2025
subst 2024 1358 1848 2019 2026
subst 1949 1893 1849 2022 2027
subst 1949 1849 1368 1991 2028
refl 1361
law 2030
subst 1948 1359 1368 2029 2031
subst 1365 1842 1616 1946 2032
subst 1365 1616 1372 1841 2033
subst 1365 1372 1338 1615 2034
+ 1111 1353
= 2036 1364
= 1 297
= 1 1362
subst 2039 1358 132 1180 2017
refl 132
law 2041
subst 2038 132 1358 2040 2042
+ 1363 1111
= 2044 1364
= 1 132
= 1 1358
subst 2047 863 117 1180 1931
refl 117
law 2049
subst 2046 117 863 2048 2050
subst 2045 863 117 2051 2031
subst 2037 1358 132 2043 2052
subst 1357 1361 1338 2035 2053
= 1 1356
+ 1157 748
+ 2056 117
+ 1158 297
= 2057 2058
imp 2059 89
+ 2058 117
= 2061 2056
imp 2060 2062
+ 1157 297
+ 2064 132
= 2065 1348
imp 2066 89
+ 1348 132
= 2068 2064
imp 2067 2069
* 748 297
= 2071 0
* 1157 1158
= 2073 0
* 1309 1157
= 2075 0
* 1158 748
= 2077 0
+ 1309 748
+ 2079 297
= 2080 1159
imp 2081 89
+ 1159 297
= 2083 2079
imp 2082 2084
+ 1309 1158
+ 2086 1
= 2087 2056
imp 2088 89
+ 2056 1
= 2090 2086
imp 2089 2091
+ 1355 1111
= 2093 1351
imp 2092 2094
imp 2085 2095
imp 2078 2096
imp 2076 2097
* 1314 1309
= 2099 0
+ 1314 1158
+ 2101 5
= 2102 1346
imp 2103 89
+ 1346 5
= 2105 2101
imp 2104 2106
+ 1314 1157
+ 2108 1
= 2109 2086
imp 2110 89
= 2087 2108
imp 2111 2112
+ 1314 1309
* 2114 2114
+ 2115 1342
* 241 2116
= 1140 2117
imp 2113 2118
imp 2107 2119
imp 2074 2120
imp 2100 2121
all 2122
* 1322 1314
= 2124 0
* 1309 17
= 2126 0
+ 1322 17
+ 2128 5
= 2129 2114
imp 2130 89
+ 2114 5
= 2132 2128
imp 2131 2133
+ 1322 1309
+ 2135 1
+ 1314 17
= 2136 2137
imp 2138 89
+ 2137 1
= 2140 2135
imp 2139 2141
+ 1322 1314
* 2143 2143
+ 1309 17
* 2145 2145
+ 2144 2146
* 241 2147
= 1140 2148
imp 2142 2149
imp 2134 2150
imp 2127 2151
imp 2125 2152
all 2153
all 2154
v n12
* 2156 1322
= 2157 0
+ 2156 17
+ 2159 5
+ 1322 117
= 2160 2161
imp 2162 89
+ 2161 5
= 2164 2159
imp 2163 2165
+ 2156 117
+ 2167 1
= 2168 2128
imp 2169 89
+ 2128 1
= 2171 2167
imp 2170 2172
+ 2156 1322
* 2174 2174
+ 2175 1143
* 241 2176
= 1140 2177
imp 2173 2178
imp 2166 2179
imp 1125 2180
imp 2158 2181
all 2182
all 2183
all 2184
v n13
* 2186 132
= 2187 0
+ 2186 17
+ 2189 5
= 2190 1128
imp 2191 89
= 1131 2189
imp 2192 2193
+ 2186 117
+ 2195 1
= 2196 138
imp 2197 89
= 139 2195
imp 2198 2199
+ 2186 132
* 2201 2201
+ 2202 1143
* 241 2203
= 1140 2204
imp 2200 2205
imp 2194 2206
imp 1125 2207
imp 2188 2208
all 2209
all 2210
all 2211
all 2212
spec 1155 1157 1180
spec 2213 1158 2214
spec 2185 748 2215
spec 2155 297 2216
spec 2123 132 2217
spec 2098 117 2218
mp 2074 2219 1180
mp 2072 2220 1180
mp 2070 2221 1180
mp 2063 2222 1180
refl 1354
law 2224
subst 2055 1354 1345 2223 2225
subst 1352 1354 1338 2054 2226
= 1340 242
refl 1337
law 2229
subst 2228 1336 1344 1180 2230
subst 1341 1345 1338 2227 2231
+ 1309 1309
+ 1309 2233
+ 1309 2234
= 1 1340
* 1205 2233
+ 1314 1314
* 1205 2238
= 2239 1
+ 2233 2233
+ 2238 1
+ 1314 1
+ 1314 2243
= 2242 2244
+ 1322 5
+ 2246 1
+ 1322 8
= 2247 2248
all 2249
spec 23 1309 1180
spec 2250 1309 2251
spec 2245 2233 2252
* 51 2233
+ 2254 2254
* 51 2238
+ 2256 2256
= 2257 1
+ 2233 2254
+ 2238 2256
= 2260 2242
= 2256 1
* 51 1309
+ 2263 2263
* 51 1314
+ 2265 2265
= 2266 1
+ 1309 2263
+ 1314 2265
= 2269 2243
spec 56 1309 1180
refl 2268
law 2272
subst 2270 2263 1309 2271 2273
+ 1 2265
= 2266 2275
refl 2264
law 2277
subst 2276 2263 1309 2271 2278
subst 2267 2268 2233 2274 2279
* 51 2243
+ 2265 55
= 2281 2282
* 51 8
+ 1899 55
= 2284 2285
all 2286
spec 74 51 1180
spec 2287 1309 2288
spec 2283 1309 2289
subst 2262 2264 2233 2280 2290
refl 2259
law 2292
subst 2261 2254 2233 2291 2293
+ 1 2256
= 2257 2295
refl 2255
law 2297
subst 2296 2254 2233 2291 2298
subst 2258 2259 2241 2294 2299
spec 1919 2233 1925
subst 2240 2255 2241 2300 2301
subst 2240 2241 2235 2253 2302
* 1205 1336
* 1205 1339
= 2305 1917
= 1339 1
* 1205 1309
* 1205 1314
= 2309 1
spec 1919 1309 1925
subst 2310 2264 2233 2280 2311
* 1 1314
= 1339 2313
refl 1336
law 2315
subst 2314 241 1205 1285 2316
subst 2307 2308 2233 2312 2317
refl 2304
law 2319
subst 2306 1336 2233 2318 2320
* 1 1339
= 1340 2322
subst 2323 241 1205 1285 2230
subst 1341 2304 2237 2321 2324
subst 1341 2237 2235 2303 2325
subst 2236 1337 2235 2326 2230
* 1309 1207
* 1314 1207
= 2329 1
* 1309 51
* 1309 1206
+ 2331 2332
* 1314 51
* 1314 1206
+ 2334 2335
= 2336 1
+ 1309 2332
+ 1314 2335
= 2339 2243
= 2335 1
* 1309 1205
+ 2331 2342
* 1314 1205
+ 2334 2344
= 2345 1
+ 1309 2342
+ 1314 2344
= 2348 2243
= 2344 1
+ 2331 2331
+ 2334 2334
= 2352 1
+ 1309 2331
+ 1314 2334
= 2355 2243
spec 53 1309 1180
refl 2354
law 2358
subst 2356 2331 1309 2357 2359
+ 1 2334
= 2352 2361
refl 2351
law 2363
subst 2362 2331 1309 2357 2364
subst 2353 2354 2233 2360 2365
* 1314 358
+ 2334 1331
= 2367 2368
* 1322 8
* 1322 5
* 1322 1
+ 2371 2372
= 2370 2373
all 2374
spec 74 1309 1180
spec 2375 51 2376
spec 2369 51 2377
subst 2350 2351 2233 2366 2378
refl 2347
law 2380
subst 2349 2342 2233 2379 2381
+ 1 2344
= 2345 2383
refl 2343
law 2385
subst 2384 2331 1309 2357 2386
subst 2346 2347 2234 2382 2387
spec 2369 1205 2377
subst 2341 2343 2234 2388 2389
refl 2338
law 2391
subst 2340 2332 2234 2390 2392
+ 1 2335
= 2336 2394
refl 2333
law 2396
subst 2395 2331 1309 2357 2397
subst 2337 2338 2235 2393 2398
spec 2369 1206 2377
subst 2330 2333 2235 2399 2400
= 1334 1331
* 1309 1184
refl 2403
law 2404
subst 2402 1184 1207 1295 2405
subst 1335 2328 2235 2401 2406
subst 1335 2235 1337 2327 2407
subst 1335 1337 1338 2232 2408
subst 1333 1184 198 1180 2409
mp 1313 1330 2410
mp 1310 1180 2411
intro 2412
gen 2413
mp 1187 1308 2414
intro 2415
dne 2416
mp 1176 1182 2417
intro 2418
mp 1179 1181 2419
intro 2420
intro 2421
= 1095 117
imp 2423 89
imp 472 2424
imp 2425 89
imp 2426 89
all 2427
imp 2428 89
imp 468 2429
imp 2430 89
imp 1094 2431
imp 2432 89
= 1095 132
imp 2434 89
imp 472 2435
imp 2436 89
imp 2437 89
all 2438
imp 2439 89
imp 468 2440
imp 2441 89
imp 1094 2442
imp 2443 89
= 242 117
imp 2444 2445
spec 1109 17 1180
mp 1173 2447 1180
spec 2446 1 2448
mp 2433 2449 1180
mp 1175 2422 2450
intro 2451
imp 462 431
+ 1358 1
= 2454 132
imp 2455 89
imp 472 2456
imp 2457 89
imp 2458 89
all 2459
imp 2460 89
imp 468 2461
imp 2462 89
imp 2453 2463
imp 2464 89
= 1095 297
imp 2466 89
imp 472 2467
imp 2468 89
imp 2469 89
all 2470
imp 2471 89
imp 468 2472
imp 2473 89
imp 1094 2474
imp 2475 89
= 242 132
imp 2476 2477
spec 1109 117 1180
mp 1169 2479 1180
spec 2478 5 2480
mp 2465 2481 1180
mp 1174 2452 2482
intro 2483
+ 2058 17
+ 748 132
= 2485 2486
imp 2487 89
+ 2486 17
= 2489 2058
imp 2488 2490
+ 2086 863
+ 2056 242
= 2492 2493
imp 2494 89
all 2495
imp 2496 89
imp 2497 89
all 2498
imp 2499 89
+ 2108 863
+ 2086 242
= 2501 2502
imp 2503 89
all 2504
imp 2505 89
imp 2506 89
all 2507
imp 2508 89
= 2090 2058
imp 2510 89
+ 2058 1
= 2512 2056
imp 2511 2513
imp 2514 240
imp 2509 2515
+ 2135 863
= 2517 1045
imp 2518 89
all 2519
imp 2520 89
imp 2521 89
all 2522
imp 2523 89
= 2087 5
imp 2525 89
= 8 2086
imp 2526 2527
imp 2528 240
imp 2524 2529
all 2530
spec 1057 2058 1180
spec 2531 2486 2532
spec 2516 17 2533
= 2056 236
imp 2535 89
all 2536
imp 2537 89
= 2058 236
imp 2539 89
all 2540
imp 2541 89
imp 2538 2542
imp 2542 2538
imp 2544 89
imp 2543 2545
imp 2546 89
imp 2500 2547
imp 2547 2500
imp 2549 89
imp 2548 2550
= 2501 865
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
= 2086 236
imp 2559 89
all 2560
imp 2561 89
imp 2562 240
imp 240 2562
imp 2564 89
imp 2563 2565
imp 2566 89
imp 2558 2567
imp 2567 2558
imp 2569 89
imp 2568 2570
imp 2571 89
spec 887 2058 1180
spec 2572 2486 2573
mp 2549 1180 1180
intro 2575
intro 2576
mp 2551 2574 2577
intro 2578
dne 2579
+ 2056 2058
= 2581 236
imp 2582 89
all 2583
imp 2584 89
imp 2585 2547
imp 2547 2585
imp 2587 89
imp 2586 2588
+ 2086 5
= 2590 236
imp 2591 89
all 2592
imp 2593 89
imp 2594 2567
imp 2567 2594
imp 2596 89
imp 2595 2597
imp 2598 89
spec 917 2058 1180
spec 2599 2486 2600
mp 2586 1180 1180
intro 2602
intro 2603
mp 2589 2601 2604
intro 2605
dne 2606
+ 1348 1141
+ 2058 2486
= 1161 1
+ 748 1158
+ 297 2611
+ 132 2612
= 1 2581
= 2581 1
+ 297 1158
+ 132 748
+ 2616 2617
+ 748 1157
+ 2619 2616
= 2620 1
+ 132 2611
+ 297 2622
+ 297 1
+ 748 2624
+ 748 1
+ 297 2626
= 2625 2627
+ 1158 8
+ 1158 1
+ 5 2630
= 2629 2631
all 2632
spec 34 297 1180
spec 2633 132 2634
spec 2628 2611 2635
+ 1158 2617
+ 297 2637
+ 1157 2616
+ 748 2639
= 2640 2626
= 2639 1
+ 132 1348
+ 297 1159
= 2644 2624
+ 1157 1
+ 1 1157
= 2646 2647
spec 15 1158 1180
spec 2648 748 2649
refl 2643
law 2651
subst 2645 1348 2611 2650 2652
+ 1157 2624
+ 297 2646
= 2654 2655
+ 1309 8
+ 1309 1
+ 5 2658
= 2657 2659
all 2660
spec 34 1158 1180
spec 2661 132 2662
spec 2656 748 2663
subst 2642 2643 2622 2653 2664
refl 2638
law 2666
subst 2641 2637 2622 2665 2667
+ 2619 1
+ 748 2646
= 2669 2670
+ 1158 5
+ 2672 1
= 2673 2629
all 2674
spec 23 297 1180
spec 2675 1158 2676
spec 2671 2617 2677
subst 2621 2638 2623 2668 2678
subst 2621 2623 2613 2636 2679
+ 2616 2486
+ 2619 2058
= 2682 2669
+ 1 1158
= 2630 2684
spec 15 748 1180
spec 2685 132 2686
refl 2681
law 2688
subst 2683 2486 2617 2687 2689
+ 1 2058
= 2581 2691
spec 2648 297 2649
refl 2609
law 2694
subst 2692 2058 2616 2693 2695
subst 2615 2681 2618 2690 2696
subst 2615 2618 2613 2680 2697
subst 2614 2609 2613 2698 2695
+ 132 297
+ 2611 2700
+ 1158 1157
+ 297 748
+ 2702 2703
= 2704 1
+ 132 2616
+ 748 2706
+ 297 2619
+ 1158 2708
= 2709 1
+ 748 2616
+ 132 2711
+ 1158 2619
+ 297 2713
= 2714 2624
+ 1158 2626
+ 748 2630
= 2716 2717
+ 1157 8
+ 5 2646
= 2719 2720
all 2721
spec 34 748 1180
spec 2722 297 2723
spec 2718 1158 2724
refl 2712
law 2726
subst 2715 2711 2612 2725 2727
+ 1158 2624
+ 297 2630
= 2729 2730
spec 2722 132 2723
spec 2731 2616 2732
subst 2710 2712 2613 2728 2733
+ 1158 2700
+ 748 2735
+ 1157 2703
+ 1158 2737
= 2738 2630
= 2737 1
+ 132 2058
+ 297 2056
= 2742 2624
refl 2741
law 2744
subst 2743 2058 2616 2693 2745
spec 2656 297 2663
subst 2740 2741 2706 2746 2747
refl 2736
law 2749
subst 2739 2735 2706 2748 2750
+ 2702 1
+ 1158 2646
= 2752 2753
+ 1157 5
+ 2755 1
= 2756 2719
all 2757
spec 23 748 1180
spec 2758 1158 2759
spec 2754 2700 2760
subst 2705 2736 2707 2751 2761
subst 2705 2707 2613 2734 2762
+ 2611 1141
+ 2702 1160
= 2765 2752
+ 1 748
= 2626 2767
spec 15 297 1180
spec 2768 132 2769
refl 2764
law 2771
subst 2766 1141 2700 2770 2772
+ 1 1160
= 1161 2774
refl 2608
law 2776
subst 2775 1348 2611 2650 2777
subst 2610 2764 2701 2773 2778
subst 2610 2701 2613 2763 2779
subst 2610 2613 2609 2699 2780
subst 240 2608 2609 2781 1180
mp 2585 2607 2782
mp 2547 2580 2783
mp 2500 2534 2784
mp 2491 2785 1180
mp 1173 2484 2786
intro 2787
+ 1158 132
+ 2789 117
= 2790 1160
imp 2791 89
+ 1160 117
= 2793 2789
imp 2792 2794
+ 2079 863
+ 1159 242
= 2796 2797
imp 2798 89
all 2799
imp 2800 89
imp 2801 89
all 2802
imp 2803 89
+ 2101 863
+ 1346 242
= 2805 2806
imp 2807 89
all 2808
imp 2809 89
imp 2810 89
all 2811
imp 2812 89
+ 2064 1
= 2814 1348
imp 2815 89
+ 1348 1
= 2817 2064
imp 2816 2818
imp 2819 240
imp 2813 2820
+ 1322 1157
+ 2822 863
= 2823 1045
imp 2824 89
all 2825
imp 2826 89
imp 2827 89
all 2828
imp 2829 89
+ 2079 1
= 2831 5
imp 2832 89
= 8 2079
imp 2833 2834
imp 2835 240
imp 2830 2836
all 2837
spec 1057 2789 1180
spec 2838 1160 2839
spec 2821 117 2840
= 2064 236
imp 2842 89
all 2843
imp 2844 89
= 1348 236
imp 2846 89
all 2847
imp 2848 89
imp 2845 2849
imp 2849 2845
imp 2851 89
imp 2850 2852
imp 2853 89
imp 2804 2854
imp 2854 2804
imp 2856 89
imp 2855 2857
= 2805 865
imp 2859 89
all 2860
imp 2861 89
imp 2862 89
all 2863
imp 2864 89
= 2079 236
imp 2866 89
all 2867
imp 2868 89
imp 2869 240
imp 240 2869
imp 2871 89
imp 2870 2872
imp 2873 89
imp 2865 2874
imp 2874 2865
imp 2876 89
imp 2875 2877
imp 2878 89
spec 887 2789 1180
spec 2879 1160 2880
mp 2856 1180 1180
intro 2882
intro 2883
mp 2858 2881 2884
intro 2885
dne 2886
+ 2064 1348
= 2888 236
imp 2889 89
all 2890
imp 2891 89
imp 2892 2854
imp 2854 2892
imp 2894 89
imp 2893 2895
+ 2079 5
= 2897 236
imp 2898 89
all 2899
imp 2900 89
imp 2901 2874
imp 2874 2901
imp 2903 89
imp 2902 2904
imp 2905 89
spec 917 2789 1180
spec 2906 1160 2907
mp 2893 1180 1180
intro 2909
intro 2910
mp 2896 2908 2911
intro 2912
dne 2913
+ 2789 1160
= 1 2888
= 2888 1
+ 132 1158
+ 2918 2703
+ 297 1157
+ 2920 2611
= 2921 1
+ 1158 2703
+ 132 2923
+ 1157 2611
+ 297 2925
= 2926 2624
= 2925 1
+ 297 1348
+ 748 1159
= 2930 2626
refl 2929
law 2932
subst 2931 1348 2611 2650 2933
+ 1157 2626
= 2935 2670
spec 2661 297 2662
spec 2936 748 2937
subst 2928 2929 2612 2934 2938
refl 2924
law 2940
subst 2927 2923 2612 2939 2941
+ 2920 1
= 2943 2655
+ 748 5
+ 2945 1
+ 748 8
= 2946 2947
all 2948
spec 23 132 1180
spec 2949 1158 2950
spec 2944 2703 2951
subst 2922 2924 2613 2942 2952
+ 2918 1160
+ 2920 1348
= 2955 2943
spec 2685 297 2686
refl 2954
law 2958
subst 2956 1160 2703 2957 2959
+ 1 1348
= 2888 2961
spec 2648 132 2649
refl 2915
law 2964
subst 2962 2789 2918 2963 2965
subst 2917 2954 2919 2960 2966
subst 2917 2919 2613 2953 2967
subst 2916 2915 2613 2968 2965
subst 2610 2613 2915 2969 2780
subst 240 2608 2915 2970 1180
mp 2892 2914 2971
mp 2854 2887 2972
mp 2804 2841 2973
mp 2795 2974 1180
mp 1169 2788 2975
intro 2976
+ 1346 863
+ 1348 242
= 2978 2979
imp 2980 89
all 2981
imp 2982 89
imp 2983 89
all 2984
imp 2985 89
imp 2986 89
imp 1165 2987
= 1344 236
imp 2989 89
all 2990
imp 2991 89
+ 1347 1021
= 2993 236
imp 2994 89
all 2995
imp 2996 89
= 2105 236
imp 2998 89
all 2999
imp 3000 89
+ 2114 863
= 3002 865
imp 3003 89
all 3004
imp 3005 89
imp 3006 89
all 3007
imp 3008 89
imp 3009 89
imp 3001 3010
imp 3011 89
imp 2997 3012
spec 1042 1348 1180
spec 3013 1141 3014
+ 1349 1142
+ 1157 1157
= 3016 3017
spec 2990 1157 1180
= 1344 1
* 241 1157
= 1336 1
* 1205 1157
= 2308 1
* 51 1157
+ 3025 3025
= 2264 1
+ 1157 3025
= 2268 2658
spec 56 1157 1180
refl 3028
law 3031
subst 3029 3025 1157 3030 3032
+ 1 2263
= 2264 3034
refl 3026
law 3036
subst 3035 3025 1157 3030 3037
subst 3027 3028 3017 3033 3038
spec 1919 1157 1925
subst 3024 3026 3017 3039 3040
* 1 1309
= 1336 3042
refl 3021
law 3044
subst 3043 241 1205 1285 3045
subst 3022 3023 3017 3041 3046
= 1 1336
subst 3048 3021 3016 1180 3045
subst 3020 3021 3017 3047 3049
mp 3018 3019 3050
intro 3051
mp 2992 3015 3052
mp 1165 1180 1180
intro 3054
intro 3055
mp 2988 3053 3056
intro 3057
dne 3058
mp 1165 2977 3059
intro 3060
intro 3061
intro 3062
intro 3063
intro 3064
intro 3065
intro 3066
gen 3067
gen 3068
gen 3069
gen 3070
gen 3071
gen 3072
gen 3073
gen 3074
gen 3075
intro 3076
* 1134 138
* 241 3078
* 1126 1128
* 241 3080
+ 3079 3081
+ 3082 1140
+ 3082 1145
= 3083 3084
+ 1 1033
* 1128 1128
+ 1343 3087
* 241 3088
+ 1 3089
= 3086 3090
= 1033 3089
imp 3091 3092
+ 1 1317
= 3094 13
= 1317 5
imp 3095 3096
all 3097
spec 46 1140 1180
spec 3098 1145 3099
spec 3093 3082 3100
* 2486 1134
* 241 3102
+ 748 117
* 3104 1141
* 241 3105
+ 3103 3106
+ 3107 1033
= 3108 1
+ 1111 3079
+ 1021 3081
+ 3110 3111
+ 1021 3103
+ 1032 3106
+ 3113 3114
= 3115 1
* 1134 1134
* 138 138
+ 3117 3118
* 1126 1126
+ 3120 3087
+ 3119 3121
* 2486 2486
+ 3123 3117
* 3104 3104
+ 3125 1142
+ 3124 3126
= 3127 1
s 1184
s 3129
s 3130
s 3131
+ 1123 495
* 3132 3133
+ 3122 3134
+ 2071 553
* 3132 3136
+ 3127 3137
= 3138 1
* 17 297
* 117 132
* 117 297
* 132 297
+ 1355 1355
+ 3143 3144
+ 3143 3145
+ 3143 3146
+ 3143 3147
+ 3143 3148
+ 3143 3149
+ 3143 3150
+ 3143 3151
+ 1353 3152
+ 1353 3153
+ 3142 3154
+ 3142 3155
+ 3141 3156
+ 3141 3157
+ 1316 3158
+ 1316 3159
+ 3140 3160
+ 3140 3161
+ 933 3162
+ 933 3163
+ 935 3164
+ 935 3165
+ 935 3166
+ 935 3167
+ 935 3168
+ 935 3169
+ 935 3170
+ 935 3171
+ 1032 3172
+ 1032 3173
+ 3107 3089
= 1 3175
= 3175 1
+ 3143 3143
+ 3143 3178
+ 3143 3179
+ 3142 3180
+ 3142 3181
+ 3141 3182
+ 3141 3183
+ 3140 3184
+ 3140 3185
+ 933 3186
+ 933 3187
+ 935 3188
+ 935 3189
+ 935 3190
+ 935 3191
+ 1353 3148
+ 1353 3193
+ 1316 3194
+ 1316 3195
+ 935 3196
+ 935 3197
+ 935 3198
+ 935 3199
+ 1032 3200
+ 1032 3201
+ 3192 3202
* 117 748
* 132 748
* 297 748
+ 3206 3206
+ 3206 3207
+ 3206 3208
+ 3205 3209
+ 3205 3210
+ 3143 3211
+ 3143 3212
+ 3204 3213
+ 3204 3214
+ 3142 3215
+ 3142 3216
+ 3141 3217
+ 3141 3218
+ 3141 3219
+ 3141 3220
* 748 748
+ 3222 3222
+ 3206 3223
+ 3206 3224
+ 3206 3225
+ 3206 3226
+ 1355 3227
+ 1355 3228
+ 1353 3229
+ 1353 3230
+ 3141 3231
+ 3141 3232
+ 3141 3233
+ 3141 3234
+ 1316 3235
+ 1316 3236
+ 3221 3237
= 3238 1
+ 1032 3171
+ 1032 3240
+ 935 3241
+ 3206 3227
+ 3206 3243
+ 3206 3244
+ 3206 3245
+ 1355 3246
+ 1355 3247
+ 3205 3248
+ 3205 3249
+ 3143 3250
+ 3143 3251
+ 1353 3252
+ 1353 3253
+ 3204 3254
+ 3204 3255
+ 3142 3256
+ 3142 3257
+ 3141 3258
+ 3141 3259
+ 3141 3260
+ 3141 3261
+ 3141 3262
+ 3141 3263
+ 3141 3264
+ 1316 3265
+ 1316 3266
+ 3141 3267
= 3268 1
+ 935 3240
+ 1032 3270
+ 3141 3266
+ 1316 3272
= 3273 1450
+ 3141 1450
+ 3141 1
+ 1316 3276
= 3275 3277
+ 3143 8
+ 3143 1
+ 5 3280
= 3279 3281
all 3282
spec 34 935 1180
spec 3283 1032 3284
spec 3278 3171 3285
refl 3271
law 3287
subst 3274 3270 3173 3286 3288
spec 3278 3240 3285
subst 3269 3271 3174 3289 3290
+ 3191 3202
+ 935 3292
+ 3220 3237
+ 3141 3294
= 3295 3276
= 3294 1
+ 1032 3170
+ 1032 3298
+ 935 3299
+ 1316 3264
+ 1316 3301
+ 3141 3302
= 3303 1
+ 935 3298
+ 1032 3305
+ 3141 3301
+ 1316 3307
= 3308 1450
spec 3278 3170 3285
refl 3306
law 3311
subst 3309 3305 3240 3310 3312
spec 3278 3298 3285
subst 3304 3306 3241 3313 3314
+ 3190 3202
+ 935 3316
+ 3219 3237
+ 3141 3318
= 3319 3276
= 3318 1
+ 1032 3169
+ 1032 3322
+ 935 3323
+ 1316 3263
+ 1316 3325
+ 3141 3326
= 3327 1
+ 935 3322
+ 1032 3329
+ 3141 3325
+ 1316 3331
= 3332 1450
spec 3278 3169 3285
refl 3330
law 3335
subst 3333 3329 3298 3334 3336
spec 3278 3322 3285
subst 3328 3330 3299 3337 3338
+ 3189 3202
+ 935 3340
+ 3218 3237
+ 3141 3342
= 3343 3276
= 3342 1
+ 1032 3168
+ 1032 3346
+ 935 3347
+ 1316 3262
+ 1316 3349
+ 3141 3350
= 3351 1
+ 935 3346
+ 1032 3353
+ 3141 3349
+ 1316 3355
= 3356 1450
spec 3278 3168 3285
refl 3354
law 3359
subst 3357 3353 3322 3358 3360
spec 3278 3346 3285
subst 3352 3354 3323 3361 3362
+ 3188 3202
+ 935 3364
+ 3217 3237
+ 3141 3366
= 3367 3276
= 3366 1
+ 935 3163
+ 935 3370
+ 935 3371
+ 935 3372
+ 1032 3373
+ 1032 3374
+ 933 3375
+ 3141 3257
+ 3141 3377
+ 3141 3378
+ 3141 3379
+ 1316 3380
+ 1316 3381
+ 3142 3382
= 3383 1
+ 933 3374
+ 1032 3385
+ 3142 3381
+ 1316 3387
= 3388 1450
= 3387 1
+ 933 3373
+ 1032 3391
+ 3142 3380
+ 1316 3393
= 3394 1450
= 3393 1
+ 933 3372
+ 935 3397
+ 3142 3379
+ 3141 3399
= 3400 3276
= 3399 1
+ 933 3371
+ 935 3403
+ 3142 3378
+ 3141 3405
= 3406 3276
= 3405 1
+ 933 3370
+ 935 3409
+ 3142 3377
+ 3141 3411
= 3412 3276
+ 3142 3276
+ 3142 1
+ 3141 3415
= 3414 3416
+ 3205 8
+ 3205 1
+ 5 3419
= 3418 3420
all 3421
spec 34 933 1180
spec 3422 935 3423
spec 3417 3163 3424
refl 3410
law 3426
subst 3413 3409 3165 3425 3427
spec 3417 3370 3424
subst 3408 3410 3166 3428 3429
refl 3404
law 3431
subst 3407 3403 3166 3430 3432
spec 3417 3371 3424
subst 3402 3404 3167 3433 3434
refl 3398
law 3436
subst 3401 3397 3167 3435 3437
spec 3417 3372 3424
subst 3396 3398 3168 3438 3439
refl 3392
law 3441
subst 3395 3391 3168 3440 3442
+ 3142 1450
+ 1316 3415
= 3444 3445
spec 3422 1032 3423
spec 3446 3373 3447
subst 3390 3392 3346 3443 3448
refl 3386
law 3450
subst 3389 3385 3346 3449 3451
spec 3446 3374 3447
subst 3384 3386 3347 3452 3453
+ 3187 3202
+ 933 3455
+ 3216 3237
+ 3142 3457
= 3458 3415
= 3457 1
+ 935 3162
+ 935 3461
+ 935 3462
+ 935 3463
+ 1032 3464
+ 1032 3465
+ 933 3466
+ 3141 3256
+ 3141 3468
+ 3141 3469
+ 3141 3470
+ 1316 3471
+ 1316 3472
+ 3142 3473
= 3474 1
+ 933 3465
+ 1032 3476
+ 3142 3472
+ 1316 3478
= 3479 1450
= 3478 1
+ 933 3464
+ 1032 3482
+ 3142 3471
+ 1316 3484
= 3485 1450
= 3484 1
+ 933 3463
+ 935 3488
+ 3142 3470
+ 3141 3490
= 3491 3276
= 3490 1
+ 933 3462
+ 935 3494
+ 3142 3469
+ 3141 3496
= 3497 3276
= 3496 1
+ 933 3461
+ 935 3500
+ 3142 3468
+ 3141 3502
= 3503 3276
spec 3417 3162 3424
refl 3501
law 3506
subst 3504 3500 3370 3505 3507
spec 3417 3461 3424
subst 3499 3501 3371 3508 3509
refl 3495
law 3511
subst 3498 3494 3371 3510 3512
spec 3417 3462 3424
subst 3493 3495 3372 3513 3514
refl 3489
law 3516
subst 3492 3488 3372 3515 3517
spec 3417 3463 3424
subst 3487 3489 3373 3518 3519
refl 3483
law 3521
subst 3486 3482 3373 3520 3522
spec 3446 3464 3447
subst 3481 3483 3374 3523 3524
refl 3477
law 3526
subst 3480 3476 3374 3525 3527
spec 3446 3465 3447
subst 3475 3477 3375 3528 3529
+ 3186 3202
+ 933 3531
+ 3215 3237
+ 3142 3533
= 3534 3415
= 3533 1
+ 935 3161
+ 935 3537
+ 935 3538
+ 935 3539
+ 1032 3540
+ 1032 3541
+ 3140 3542
+ 3141 3255
+ 3141 3544
+ 3141 3545
+ 3141 3546
+ 1316 3547
+ 1316 3548
+ 3204 3549
= 3550 1
+ 3140 3541
+ 1032 3552
+ 3204 3548
+ 1316 3554
= 3555 1450
= 3554 1
+ 3140 3540
+ 1032 3558
+ 3204 3547
+ 1316 3560
= 3561 1450
= 3560 1
+ 3140 3539
+ 935 3564
+ 3204 3546
+ 3141 3566
= 3567 3276
= 3566 1
+ 3140 3538
+ 935 3570
+ 3204 3545
+ 3141 3572
= 3573 3276
= 3572 1
+ 3140 3537
+ 935 3576
+ 3204 3544
+ 3141 3578
= 3579 3276
+ 3204 3276
+ 3204 1
+ 3141 3582
= 3581 3583
* 132 1158
+ 3585 8
+ 3585 1
+ 5 3587
= 3586 3588
all 3589
spec 34 3140 1180
spec 3590 935 3591
spec 3584 3161 3592
refl 3577
law 3594
subst 3580 3576 3461 3593 3595
spec 3584 3537 3592
subst 3575 3577 3462 3596 3597
refl 3571
law 3599
subst 3574 3570 3462 3598 3600
spec 3584 3538 3592
subst 3569 3571 3463 3601 3602
refl 3565
law 3604
subst 3568 3564 3463 3603 3605
spec 3584 3539 3592
subst 3563 3565 3464 3606 3607
refl 3559
law 3609
subst 3562 3558 3464 3608 3610
+ 3204 1450
+ 1316 3582
= 3612 3613
spec 3590 1032 3591
spec 3614 3540 3615
subst 3557 3559 3465 3611 3616
refl 3553
law 3618
subst 3556 3552 3465 3617 3619
spec 3614 3541 3615
subst 3551 3553 3466 3620 3621
+ 3185 3202
+ 3140 3623
+ 3214 3237
+ 3204 3625
= 3626 3582
= 3625 1
+ 935 3160
+ 935 3629
+ 935 3630
+ 935 3631
+ 1032 3632
+ 1032 3633
+ 3140 3634
+ 3141 3254
+ 3141 3636
+ 3141 3637
+ 3141 3638
+ 1316 3639
+ 1316 3640
+ 3204 3641
= 3642 1
+ 3140 3633
+ 1032 3644
+ 3204 3640
+ 1316 3646
= 3647 1450
= 3646 1
+ 3140 3632
+ 1032 3650
+ 3204 3639
+ 1316 3652
= 3653 1450
= 3652 1
+ 3140 3631
+ 935 3656
+ 3204 3638
+ 3141 3658
= 3659 3276
= 3658 1
+ 3140 3630
+ 935 3662
+ 3204 3637
+ 3141 3664
= 3665 3276
= 3664 1
+ 3140 3629
+ 935 3668
+ 3204 3636
+ 3141 3670
= 3671 3276
spec 3584 3160 3592
refl 3669
law 3674
subst 3672 3668 3537 3673 3675
spec 3584 3629 3592
subst 3667 3669 3538 3676 3677
refl 3663
law 3679
subst 3666 3662 3538 3678 3680
spec 3584 3630 3592
subst 3661 3663 3539 3681 3682
refl 3657
law 3684
subst 3660 3656 3539 3683 3685
spec 3584 3631 3592
subst 3655 3657 3540 3686 3687
refl 3651
law 3689
subst 3654 3650 3540 3688 3690
spec 3614 3632 3615
subst 3649 3651 3541 3691 3692
refl 3645
law 3694
subst 3648 3644 3541 3693 3695
spec 3614 3633 3615
subst 3643 3645 3542 3696 3697
+ 3184 3202
+ 3140 3699
+ 3213 3237
+ 3204 3701
= 3702 3582
= 3701 1
+ 1316 3157
+ 1316 3705
+ 935 3706
+ 935 3707
+ 935 3708
+ 935 3709
+ 1032 3710
+ 1032 3711
+ 3141 3712
+ 1353 3251
+ 1353 3714
+ 3141 3715
+ 3141 3716
+ 3141 3717
+ 3141 3718
+ 1316 3719
+ 1316 3720
+ 3143 3721
= 3722 1
+ 3141 3711
+ 1032 3724
+ 3143 3720
+ 1316 3726
= 3727 1450
= 3726 1
+ 3141 3710
+ 1032 3730
+ 3143 3719
+ 1316 3732
= 3733 1450
= 3732 1
+ 3141 3709
+ 935 3736
+ 3143 3718
+ 3141 3738
= 3739 3276
= 3738 1
+ 3141 3708
+ 935 3742
+ 3143 3717
+ 3141 3744
= 3745 3276
= 3744 1
+ 3141 3707
+ 935 3748
+ 3143 3716
+ 3141 3750
= 3751 3276
= 3750 1
+ 3141 3706
+ 935 3754
+ 3143 3715
+ 3141 3756
= 3757 3276
= 3756 1
+ 3141 3705
+ 1316 3760
+ 3143 3714
+ 1353 3762
= 3763 1651
+ 3143 1651
+ 1353 3280
= 3765 3766
+ 3206 8
+ 3206 1
+ 5 3769
= 3768 3770
all 3771
spec 34 3141 1180
spec 3772 1316 3773
spec 3767 3157 3774
refl 3761
law 3776
subst 3764 3760 3159 3775 3777
spec 3767 3705 3774
subst 3759 3761 3160 3778 3779
refl 3755
law 3781
subst 3758 3754 3160 3780 3782
+ 3143 3276
+ 3141 3280
= 3784 3785
spec 3772 935 3773
spec 3786 3706 3787
subst 3753 3755 3629 3783 3788
refl 3749
law 3790
subst 3752 3748 3629 3789 3791
spec 3786 3707 3787
subst 3747 3749 3630 3792 3793
refl 3743
law 3795
subst 3746 3742 3630 3794 3796
spec 3786 3708 3787
subst 3741 3743 3631 3797 3798
refl 3737
law 3800
subst 3740 3736 3631 3799 3801
spec 3786 3709 3787
subst 3735 3737 3632 3802 3803
refl 3731
law 3805
subst 3734 3730 3632 3804 3806
+ 3143 1450
+ 1316 3280
= 3808 3809
spec 3772 1032 3773
spec 3810 3710 3811
subst 3729 3731 3633 3807 3812
refl 3725
law 3814
subst 3728 3724 3633 3813 3815
spec 3810 3711 3811
subst 3723 3725 3634 3816 3817
+ 3183 3202
+ 3141 3819
+ 3212 3237
+ 3143 3821
= 3822 3280
= 3821 1
+ 1316 3156
+ 1316 3825
+ 935 3826
+ 935 3827
+ 935 3828
+ 935 3829
+ 1032 3830
+ 1032 3831
+ 3141 3832
+ 1353 3250
+ 1353 3834
+ 3141 3835
+ 3141 3836
+ 3141 3837
+ 3141 3838
+ 1316 3839
+ 1316 3840
+ 3143 3841
= 3842 1
+ 3141 3831
+ 1032 3844
+ 3143 3840
+ 1316 3846
= 3847 1450
= 3846 1
+ 3141 3830
+ 1032 3850
+ 3143 3839
+ 1316 3852
= 3853 1450
= 3852 1
+ 3141 3829
+ 935 3856
+ 3143 3838
+ 3141 3858
= 3859 3276
= 3858 1
+ 3141 3828
+ 935 3862
+ 3143 3837
+ 3141 3864
= 3865 3276
= 3864 1
+ 3141 3827
+ 935 3868
+ 3143 3836
+ 3141 3870
= 3871 3276
= 3870 1
+ 3141 3826
+ 935 3874
+ 3143 3835
+ 3141 3876
= 3877 3276
= 3876 1
+ 3141 3825
+ 1316 3880
+ 3143 3834
+ 1353 3882
= 3883 1651
spec 3767 3156 3774
refl 3881
law 3886
subst 3884 3880 3705 3885 3887
spec 3767 3825 3774
subst 3879 3881 3706 3888 3889
refl 3875
law 3891
subst 3878 3874 3706 3890 3892
spec 3786 3826 3787
subst 3873 3875 3707 3893 3894
refl 3869
law 3896
subst 3872 3868 3707 3895 3897
spec 3786 3827 3787
subst 3867 3869 3708 3898 3899
refl 3863
law 3901
subst 3866 3862 3708 3900 3902
spec 3786 3828 3787
subst 3861 3863 3709 3903 3904
refl 3857
law 3906
subst 3860 3856 3709 3905 3907
spec 3786 3829 3787
subst 3855 3857 3710 3908 3909
refl 3851
law 3911
subst 3854 3850 3710 3910 3912
spec 3810 3830 3811
subst 3849 3851 3711 3913 3914
refl 3845
law 3916
subst 3848 3844 3711 3915 3917
spec 3810 3831 3811
subst 3843 3845 3712 3918 3919
+ 3182 3202
+ 3141 3921
+ 3211 3237
+ 3143 3923
= 3924 3280
= 3923 1
+ 1316 3155
+ 1316 3927
+ 935 3928
+ 935 3929
+ 935 3930
+ 935 3931
+ 1032 3932
+ 1032 3933
+ 3142 3934
+ 1353 3249
+ 1353 3936
+ 3141 3937
+ 3141 3938
+ 3141 3939
+ 3141 3940
+ 1316 3941
+ 1316 3942
+ 3205 3943
= 3944 1
+ 3142 3933
+ 1032 3946
+ 3205 3942
+ 1316 3948
= 3949 1450
= 3948 1
+ 3142 3932
+ 1032 3952
+ 3205 3941
+ 1316 3954
= 3955 1450
= 3954 1
+ 3142 3931
+ 935 3958
+ 3205 3940
+ 3141 3960
= 3961 3276
= 3960 1
+ 3142 3930
+ 935 3964
+ 3205 3939
+ 3141 3966
= 3967 3276
= 3966 1
+ 3142 3929
+ 935 3970
+ 3205 3938
+ 3141 3972
= 3973 3276
= 3972 1
+ 3142 3928
+ 935 3976
+ 3205 3937
+ 3141 3978
= 3979 3276
= 3978 1
+ 3142 3927
+ 1316 3982
+ 3205 3936
+ 1353 3984
= 3985 1651
+ 3205 1651
+ 1353 3419
= 3987 3988
* 297 1158
+ 3990 8
+ 3990 1
+ 5 3992
= 3991 3993
all 3994
spec 34 3142 1180
spec 3995 1316 3996
spec 3989 3155 3997
refl 3983
law 3999
subst 3986 3982 3825 3998 4000
spec 3989 3927 3997
subst 3981 3983 3826 4001 4002
refl 3977
law 4004
subst 3980 3976 3826 4003 4005
+ 3205 3276
+ 3141 3419
= 4007 4008
spec 3995 935 3996
spec 4009 3928 4010
subst 3975 3977 3827 4006 4011
refl 3971
law 4013
subst 3974 3970 3827 4012 4014
spec 4009 3929 4010
subst 3969 3971 3828 4015 4016
refl 3965
law 4018
subst 3968 3964 3828 4017 4019
spec 4009 3930 4010
subst 3963 3965 3829 4020 4021
refl 3959
law 4023
subst 3962 3958 3829 4022 4024
spec 4009 3931 4010
subst 3957 3959 3830 4025 4026
refl 3953
law 4028
subst 3956 3952 3830 4027 4029
+ 3205 1450
+ 1316 3419
= 4031 4032
spec 3995 1032 3996
spec 4033 3932 4034
subst 3951 3953 3831 4030 4035
refl 3947
law 4037
subst 3950 3946 3831 4036 4038
spec 4033 3933 4034
subst 3945 3947 3832 4039 4040
+ 3181 3202
+ 3142 4042
+ 3210 3237
+ 3205 4044
= 4045 3419
= 4044 1
+ 1316 3154
+ 1316 4048
+ 935 4049
+ 935 4050
+ 935 4051
+ 935 4052
+ 1032 4053
+ 1032 4054
+ 3142 4055
+ 1353 3248
+ 1353 4057
+ 3141 4058
+ 3141 4059
+ 3141 4060
+ 3141 4061
+ 1316 4062
+ 1316 4063
+ 3205 4064
= 4065 1
+ 3142 4054
+ 1032 4067
+ 3205 4063
+ 1316 4069
= 4070 1450
= 4069 1
+ 3142 4053
+ 1032 4073
+ 3205 4062
+ 1316 4075
= 4076 1450
= 4075 1
+ 3142 4052
+ 935 4079
+ 3205 4061
+ 3141 4081
= 4082 3276
= 4081 1
+ 3142 4051
+ 935 4085
+ 3205 4060
+ 3141 4087
= 4088 3276
= 4087 1
+ 3142 4050
+ 935 4091
+ 3205 4059
+ 3141 4093
= 4094 3276
= 4093 1
+ 3142 4049
+ 935 4097
+ 3205 4058
+ 3141 4099
= 4100 3276
= 4099 1
+ 3142 4048
+ 1316 4103
+ 3205 4057
+ 1353 4105
= 4106 1651
spec 3989 3154 3997
refl 4104
law 4109
subst 4107 4103 3927 4108 4110
spec 3989 4048 3997
subst 4102 4104 3928 4111 4112
refl 4098
law 4114
subst 4101 4097 3928 4113 4115
spec 4009 4049 4010
subst 4096 4098 3929 4116 4117
refl 4092
law 4119
subst 4095 4091 3929 4118 4120
spec 4009 4050 4010
subst 4090 4092 3930 4121 4122
refl 4086
law 4124
subst 4089 4085 3930 4123 4125
spec 4009 4051 4010
subst 4084 4086 3931 4126 4127
refl 4080
law 4129
subst 4083 4079 3931 4128 4130
spec 4009 4052 4010
subst 4078 4080 3932 4131 4132
refl 4074
law 4134
subst 4077 4073 3932 4133 4135
spec 4033 4053 4034
subst 4072 4074 3933 4136 4137
refl 4068
law 4139
subst 4071 4067 3933 4138 4140
spec 4033 4054 4034
subst 4066 4068 3934 4141 4142
+ 3180 3202
+ 3142 4144
+ 3209 3237
+ 3205 4146
= 4147 3419
= 4146 1
+ 1353 3151
+ 1353 4150
+ 1316 4151
+ 1316 4152
+ 935 4153
+ 935 4154
+ 935 4155
+ 935 4156
+ 1032 4157
+ 1032 4158
+ 3143 4159
+ 1355 3245
+ 1355 4161
+ 1353 4162
+ 1353 4163
+ 3141 4164
+ 3141 4165
+ 3141 4166
+ 3141 4167
+ 1316 4168
+ 1316 4169
+ 3206 4170
= 4171 1
+ 3143 4158
+ 1032 4173
+ 3206 4169
+ 1316 4175
= 4176 1450
= 4175 1
+ 3143 4157
+ 1032 4179
+ 3206 4168
+ 1316 4181
= 4182 1450
= 4181 1
+ 3143 4156
+ 935 4185
+ 3206 4167
+ 3141 4187
= 4188 3276
= 4187 1
+ 3143 4155
+ 935 4191
+ 3206 4166
+ 3141 4193
= 4194 3276
= 4193 1
+ 3143 4154
+ 935 4197
+ 3206 4165
+ 3141 4199
= 4200 3276
= 4199 1
+ 3143 4153
+ 935 4203
+ 3206 4164
+ 3141 4205
= 4206 3276
= 4205 1
+ 3143 4152
+ 1316 4209
+ 3206 4163
+ 1353 4211
= 4212 1651
= 4211 1
+ 3143 4151
+ 1316 4215
+ 3206 4162
+ 1353 4217
= 4218 1651
= 4217 1
+ 3143 4150
+ 1353 4221
+ 3206 4161
+ 1355 4223
+ 1355 1
= 4224 4225
+ 3206 4225
+ 1355 3769
= 4227 4228
* 748 1158
+ 4230 8
+ 4230 1
+ 5 4232
= 4231 4233
all 4234
spec 34 3143 1180
spec 4235 1353 4236
spec 4229 3151 4237
refl 4222
law 4239
subst 4226 4221 3153 4238 4240
spec 4229 4150 4237
subst 4220 4222 3154 4241 4242
refl 4216
law 4244
subst 4219 4215 3154 4243 4245
+ 3206 1651
+ 1353 3769
= 4247 4248
spec 4235 1316 4236
spec 4249 4151 4250
subst 4214 4216 4048 4246 4251
refl 4210
law 4253
subst 4213 4209 4048 4252 4254
spec 4249 4152 4250
subst 4208 4210 4049 4255 4256
refl 4204
law 4258
subst 4207 4203 4049 4257 4259
+ 3206 3276
+ 3141 3769
= 4261 4262
spec 4235 935 4236
spec 4263 4153 4264
subst 4202 4204 4050 4260 4265
refl 4198
law 4267
subst 4201 4197 4050 4266 4268
spec 4263 4154 4264
subst 4196 4198 4051 4269 4270
refl 4192
law 4272
subst 4195 4191 4051 4271 4273
spec 4263 4155 4264
subst 4190 4192 4052 4274 4275
refl 4186
law 4277
subst 4189 4185 4052 4276 4278
spec 4263 4156 4264
subst 4184 4186 4053 4279 4280
refl 4180
law 4282
subst 4183 4179 4053 4281 4283
+ 3206 1450
+ 1316 3769
= 4285 4286
spec 4235 1032 4236
spec 4287 4157 4288
subst 4178 4180 4054 4284 4289
refl 4174
law 4291
subst 4177 4173 4054 4290 4292
spec 4287 4158 4288
subst 4172 4174 4055 4293 4294
+ 3179 3202
+ 3143 4296
+ 3208 3237
+ 3206 4298
= 4299 3769
= 4298 1
+ 1353 3150
+ 1353 4302
+ 1316 4303
+ 1316 4304
+ 935 4305
+ 935 4306
+ 935 4307
+ 935 4308
+ 1032 4309
+ 1032 4310
+ 3143 4311
+ 1355 3244
+ 1355 4313
+ 1353 4314
+ 1353 4315
+ 3141 4316
+ 3141 4317
+ 3141 4318
+ 3141 4319
+ 1316 4320
+ 1316 4321
+ 3206 4322
= 4323 1
+ 3143 4310
+ 1032 4325
+ 3206 4321
+ 1316 4327
= 4328 1450
= 4327 1
+ 3143 4309
+ 1032 4331
+ 3206 4320
+ 1316 4333
= 4334 1450
= 4333 1
+ 3143 4308
+ 935 4337
+ 3206 4319
+ 3141 4339
= 4340 3276
= 4339 1
+ 3143 4307
+ 935 4343
+ 3206 4318
+ 3141 4345
= 4346 3276
= 4345 1
+ 3143 4306
+ 935 4349
+ 3206 4317
+ 3141 4351
= 4352 3276
= 4351 1
+ 3143 4305
+ 935 4355
+ 3206 4316
+ 3141 4357
= 4358 3276
= 4357 1
+ 3143 4304
+ 1316 4361
+ 3206 4315
+ 1353 4363
= 4364 1651
= 4363 1
+ 3143 4303
+ 1316 4367
+ 3206 4314
+ 1353 4369
= 4370 1651
= 4369 1
+ 3143 4302
+ 1353 4373
+ 3206 4313
+ 1355 4375
= 4376 4225
spec 4229 3150 4237
refl 4374
law 4379
subst 4377 4373 4150 4378 4380
spec 4229 4302 4237
subst 4372 4374 4151 4381 4382
refl 4368
law 4384
subst 4371 4367 4151 4383 4385
spec 4249 4303 4250
subst 4366 4368 4152 4386 4387
refl 4362
law 4389
subst 4365 4361 4152 4388 4390
spec 4249 4304 4250
subst 4360 4362 4153 4391 4392
refl 4356
law 4394
subst 4359 4355 4153 4393 4395
spec 4263 4305 4264
subst 4354 4356 4154 4396 4397
refl 4350
law 4399
subst 4353 4349 4154 4398 4400
spec 4263 4306 4264
subst 4348 4350 4155 4401 4402
refl 4344
law 4404
subst 4347 4343 4155 4403 4405
spec 4263 4307 4264
subst 4342 4344 4156 4406 4407
refl 4338
law 4409
subst 4341 4337 4156 4408 4410
spec 4263 4308 4264
subst 4336 4338 4157 4411 4412
refl 4332
law 4414
subst 4335 4331 4157 4413 4415
spec 4287 4309 4288
subst 4330 4332 4158 4416 4417
refl 4326
law 4419
subst 4329 4325 4158 4418 4420
spec 4287 4310 4288
subst 4324 4326 4159 4421 4422
+ 3178 3202
+ 3143 4424
+ 3207 3237
+ 3206 4426
= 4427 3769
= 4426 1
+ 1353 3149
+ 1353 4430
+ 1316 4431
+ 1316 4432
+ 935 4433
+ 935 4434
+ 935 4435
+ 935 4436
+ 1032 4437
+ 1032 4438
+ 3143 4439
+ 1355 3243
+ 1355 4441
+ 1353 4442
+ 1353 4443
+ 3141 4444
+ 3141 4445
+ 3141 4446
+ 3141 4447
+ 1316 4448
+ 1316 4449
+ 3206 4450
= 4451 1
+ 3143 4438
+ 1032 4453
+ 3206 4449
+ 1316 4455
= 4456 1450
= 4455 1
+ 3143 4437
+ 1032 4459
+ 3206 4448
+ 1316 4461
= 4462 1450
= 4461 1
+ 3143 4436
+ 935 4465
+ 3206 4447
+ 3141 4467
= 4468 3276
= 4467 1
+ 3143 4435
+ 935 4471
+ 3206 4446
+ 3141 4473
= 4474 3276
= 4473 1
+ 3143 4434
+ 935 4477
+ 3206 4445
+ 3141 4479
= 4480 3276
= 4479 1
+ 3143 4433
+ 935 4483
+ 3206 4444
+ 3141 4485
= 4486 3276
= 4485 1
+ 3143 4432
+ 1316 4489
+ 3206 4443
+ 1353 4491
= 4492 1651
= 4491 1
+ 3143 4431
+ 1316 4495
+ 3206 4442
+ 1353 4497
= 4498 1651
= 4497 1
+ 3143 4430
+ 1353 4501
+ 3206 4441
+ 1355 4503
= 4504 4225
spec 4229 3149 4237
refl 4502
law 4507
subst 4505 4501 4302 4506 4508
spec 4229 4430 4237
subst 4500 4502 4303 4509 4510
refl 4496
law 4512
subst 4499 4495 4303 4511 4513
spec 4249 4431 4250
subst 4494 4496 4304 4514 4515
refl 4490
law 4517
subst 4493 4489 4304 4516 4518
spec 4249 4432 4250
subst 4488 4490 4305 4519 4520
refl 4484
law 4522
subst 4487 4483 4305 4521 4523
spec 4263 4433 4264
subst 4482 4484 4306 4524 4525
refl 4478
law 4527
subst 4481 4477 4306 4526 4528
spec 4263 4434 4264
subst 4476 4478 4307 4529 4530
refl 4472
law 4532
subst 4475 4471 4307 4531 4533
spec 4263 4435 4264
subst 4470 4472 4308 4534 4535
refl 4466
law 4537
subst 4469 4465 4308 4536 4538
spec 4263 4436 4264
subst 4464 4466 4309 4539 4540
refl 4460
law 4542
subst 4463 4459 4309 4541 4543
spec 4287 4437 4288
subst 4458 4460 4310 4544 4545
refl 4454
law 4547
subst 4457 4453 4310 4546 4548
spec 4287 4438 4288
subst 4452 4454 4311 4549 4550
+ 3143 3202
+ 3143 4552
+ 3206 3237
+ 3206 4554
= 4555 3769
= 4554 1
+ 3143 3201
+ 1032 4558
+ 3206 3236
+ 1316 4560
= 4561 1450
= 4560 1
+ 3143 3200
+ 1032 4564
+ 3206 3235
+ 1316 4566
= 4567 1450
= 4566 1
+ 3143 3199
+ 935 4570
+ 3206 3234
+ 3141 4572
= 4573 3276
= 4572 1
+ 3143 3198
+ 935 4576
+ 3206 3233
+ 3141 4578
= 4579 3276
= 4578 1
+ 3143 3197
+ 935 4582
+ 3206 3232
+ 3141 4584
= 4585 3276
= 4584 1
+ 3143 3196
+ 935 4588
+ 3206 3231
+ 3141 4590
= 4591 3276
= 4590 1
+ 3143 3195
+ 1316 4594
+ 3206 3230
+ 1353 4596
= 4597 1651
= 4596 1
+ 3143 3194
+ 1316 4600
+ 3206 3229
+ 1353 4602
= 4603 1651
= 4602 1
+ 3143 3193
+ 1353 4606
+ 3206 3228
+ 1355 4608
= 4609 4225
spec 4229 3148 4237
refl 4607
law 4612
subst 4610 4606 4430 4611 4613
spec 4229 3193 4237
subst 4605 4607 4431 4614 4615
refl 4601
law 4617
subst 4604 4600 4431 4616 4618
spec 4249 3194 4250
subst 4599 4601 4432 4619 4620
refl 4595
law 4622
subst 4598 4594 4432 4621 4623
spec 4249 3195 4250
subst 4593 4595 4433 4624 4625
refl 4589
law 4627
subst 4592 4588 4433 4626 4628
spec 4263 3196 4264
subst 4587 4589 4434 4629 4630
refl 4583
law 4632
subst 4586 4582 4434 4631 4633
spec 4263 3197 4264
subst 4581 4583 4435 4634 4635
refl 4577
law 4637
subst 4580 4576 4435 4636 4638
spec 4263 3198 4264
subst 4575 4577 4436 4639 4640
refl 4571
law 4642
subst 4574 4570 4436 4641 4643
spec 4263 3199 4264
subst 4569 4571 4437 4644 4645
refl 4565
law 4647
subst 4568 4564 4437 4646 4648
spec 4287 3200 4288
subst 4563 4565 4438 4649 4650
refl 4559
law 4652
subst 4562 4558 4438 4651 4653
spec 4287 3201 4288
subst 4557 4559 4439 4654 4655
refl 4553
law 4657
subst 4556 4552 4439 4656 4658
+ 3207 1
+ 3206 3769
= 4660 4661
+ 4230 5
+ 4663 1
= 4664 4231
all 4665
spec 23 3143 1180
spec 4666 3143 4667
spec 4662 3202 4668
subst 4429 4553 4440 4659 4669
subst 4429 4440 4311 4551 4670
refl 4425
law 4672
subst 4428 4424 4311 4671 4673
+ 3208 1
+ 3206 4660
= 4675 4676
spec 4666 3178 4667
spec 4677 3202 4678
subst 4301 4425 4312 4674 4679
subst 4301 4312 4159 4423 4680
refl 4297
law 4682
subst 4300 4296 4159 4681 4683
+ 3209 1
+ 3206 4675
= 4685 4686
spec 4666 3179 4667
spec 4687 3202 4688
subst 4149 4297 4160 4684 4689
subst 4149 4160 4055 4295 4690
refl 4145
law 4692
subst 4148 4144 4055 4691 4693
+ 3210 1
+ 3205 4685
= 4695 4696
+ 3990 5
+ 4698 1
= 4699 3991
all 4700
spec 23 3142 1180
spec 4701 3180 4702
spec 4697 3202 4703
subst 4047 4145 4056 4694 4704
subst 4047 4056 3934 4143 4705
refl 4043
law 4707
subst 4046 4042 3934 4706 4708
+ 3211 1
+ 3205 4695
= 4710 4711
spec 4701 3181 4702
spec 4712 3202 4713
subst 3926 4043 3935 4709 4714
subst 3926 3935 3832 4041 4715
refl 3922
law 4717
subst 3925 3921 3832 4716 4718
+ 3212 1
+ 3143 4710
= 4720 4721
+ 3206 5
+ 4723 1
= 4724 3768
all 4725
spec 23 3141 1180
spec 4726 3182 4727
spec 4722 3202 4728
subst 3824 3922 3833 4719 4729
subst 3824 3833 3712 3920 4730
refl 3820
law 4732
subst 3823 3819 3712 4731 4733
+ 3213 1
+ 3143 4720
= 4735 4736
spec 4726 3183 4727
spec 4737 3202 4738
subst 3704 3820 3713 4734 4739
subst 3704 3713 3634 3818 4740
refl 3700
law 4742
subst 3703 3699 3634 4741 4743
+ 3214 1
+ 3204 4735
= 4745 4746
+ 3585 5
+ 4748 1
= 4749 3586
all 4750
spec 23 3140 1180
spec 4751 3184 4752
spec 4747 3202 4753
subst 3628 3700 3635 4744 4754
subst 3628 3635 3542 3698 4755
refl 3624
law 4757
subst 3627 3623 3542 4756 4758
+ 3215 1
+ 3204 4745
= 4760 4761
spec 4751 3185 4752
spec 4762 3202 4763
subst 3536 3624 3543 4759 4764
subst 3536 3543 3466 3622 4765
refl 3532
law 4767
subst 3535 3531 3466 4766 4768
+ 3216 1
+ 3142 4760
= 4770 4771
+ 3205 5
+ 4773 1
= 4774 3418
all 4775
spec 23 933 1180
spec 4776 3186 4777
spec 4772 3202 4778
subst 3460 3532 3467 4769 4779
subst 3460 3467 3375 3530 4780
refl 3456
law 4782
subst 3459 3455 3375 4781 4783
+ 3217 1
+ 3142 4770
= 4785 4786
spec 4776 3187 4777
spec 4787 3202 4788
subst 3369 3456 3376 4784 4789
subst 3369 3376 3347 3454 4790
refl 3365
law 4792
subst 3368 3364 3347 4791 4793
+ 3218 1
+ 3141 4785
= 4795 4796
+ 3143 5
+ 4798 1
= 4799 3279
all 4800
spec 23 935 1180
spec 4801 3188 4802
spec 4797 3202 4803
subst 3345 3365 3348 4794 4804
subst 3345 3348 3323 3363 4805
refl 3341
law 4807
subst 3344 3340 3323 4806 4808
+ 3219 1
+ 3141 4795
= 4810 4811
spec 4801 3189 4802
spec 4812 3202 4813
subst 3321 3341 3324 4809 4814
subst 3321 3324 3299 3339 4815
refl 3317
law 4817
subst 3320 3316 3299 4816 4818
+ 3220 1
+ 3141 4810
= 4820 4821
spec 4801 3190 4802
spec 4822 3202 4823
subst 3297 3317 3300 4819 4824
subst 3297 3300 3241 3315 4825
refl 3293
law 4827
subst 3296 3292 3241 4826 4828
+ 3221 1
+ 3141 4820
= 4830 4831
spec 4801 3191 4802
spec 4832 3202 4833
subst 3239 3293 3242 4829 4834
subst 3239 3242 3174 3291 4835
+ 3192 1145
+ 3221 3089
= 4838 4830
= 3089 1
+ 3143 1355
+ 3143 4841
+ 1353 4842
+ 1316 4843
+ 935 4844
+ 935 4845
+ 1032 4846
* 1205 4847
+ 3206 3222
+ 3206 4849
+ 1355 4850
+ 1353 4851
+ 3141 4852
+ 3141 4853
+ 1316 4854
* 1205 4855
= 4856 1
+ 4847 4847
+ 4855 4855
= 4859 1
+ 4846 4847
+ 1032 4861
+ 4854 4855
+ 1316 4863
= 4864 1450
= 4863 1
+ 1032 3199
+ 935 4867
spec 3278 3199 3285
+ 4845 4847
+ 935 4870
+ 4853 4855
+ 3141 4872
= 4873 3276
= 4872 1
+ 1032 3198
+ 935 4876
spec 3278 3198 3285
+ 4844 4847
+ 935 4879
+ 4852 4855
+ 3141 4881
= 4882 3276
= 4881 1
+ 935 3195
+ 935 4885
+ 1032 4886
+ 1316 4887
+ 3141 3230
+ 3141 4889
+ 1316 4890
+ 1353 4891
= 4892 1
+ 1316 4886
+ 1032 4894
+ 1353 4890
+ 1316 4896
= 4897 1450
= 4896 1
+ 1316 4885
+ 935 4900
+ 1353 4889
+ 3141 4902
= 4903 3276
+ 1353 3276
+ 3141 1651
= 4905 4906
+ 1355 8
+ 5 4225
= 4908 4909
all 4910
spec 34 1316 1180
spec 4911 935 4912
spec 4907 3195 4913
refl 4901
law 4915
subst 4904 4900 3197 4914 4916
spec 4907 4885 4913
subst 4899 4901 3198 4917 4918
refl 4895
law 4920
subst 4898 4894 3198 4919 4921
+ 1353 1450
+ 1316 1651
= 4923 4924
spec 4911 1032 4912
spec 4925 4886 4926
subst 4893 4895 4876 4922 4927
+ 4843 4847
+ 1316 4929
+ 4851 4855
+ 1353 4931
= 4932 1651
= 4931 1
+ 1316 3193
+ 935 4935
+ 935 4936
+ 1032 4937
+ 1353 4938
+ 1353 3228
+ 3141 4940
+ 3141 4941
+ 1316 4942
+ 1355 4943
= 4944 1
+ 1353 4937
+ 1032 4946
+ 1355 4942
+ 1316 4948
= 4949 1450
= 4948 1
+ 1353 4936
+ 935 4952
+ 1355 4941
+ 3141 4954
= 4955 3276
= 4954 1
+ 1353 4935
+ 935 4958
+ 1355 4940
+ 3141 4960
= 4961 3276
+ 1355 1651
+ 1353 4225
= 4963 4964
+ 3222 8
+ 3222 1
+ 5 4967
= 4966 4968
all 4969
spec 34 1353 1180
spec 4970 1316 4971
spec 4965 3193 4972
refl 4959
law 4974
subst 4962 4958 3195 4973 4975
+ 1355 3276
+ 3141 4225
= 4977 4978
spec 4970 935 4971
spec 4979 4935 4980
subst 4957 4959 4885 4976 4981
refl 4953
law 4983
subst 4956 4952 4885 4982 4984
spec 4979 4936 4980
subst 4951 4953 4886 4985 4986
refl 4947
law 4988
subst 4950 4946 4886 4987 4989
+ 1355 1450
+ 1316 4225
= 4991 4992
spec 4970 1032 4971
spec 4993 4937 4994
subst 4945 4947 4887 4990 4995
+ 4842 4847
+ 1353 4997
+ 4850 4855
+ 1355 4999
= 5000 4225
= 4999 1
+ 1353 3147
+ 1316 5003
+ 935 5004
+ 935 5005
+ 1032 5006
+ 3143 5007
+ 1355 3226
+ 1353 5009
+ 3141 5010
+ 3141 5011
+ 1316 5012
+ 3206 5013
= 5014 1
+ 3143 5006
+ 1032 5016
+ 3206 5012
+ 1316 5018
= 5019 1450
= 5018 1
+ 3143 5005
+ 935 5022
+ 3206 5011
+ 3141 5024
= 5025 3276
= 5024 1
+ 3143 5004
+ 935 5028
+ 3206 5010
+ 3141 5030
= 5031 3276
= 5030 1
+ 3143 5003
+ 1316 5034
+ 3206 5009
+ 1353 5036
= 5037 1651
spec 4229 3147 4237
refl 5035
law 5040
subst 5038 5034 3193 5039 5041
spec 4249 5003 4250
subst 5033 5035 4935 5042 5043
refl 5029
law 5045
subst 5032 5028 4935 5044 5046
spec 4263 5004 4264
subst 5027 5029 4936 5047 5048
refl 5023
law 5050
subst 5026 5022 4936 5049 5051
spec 4263 5005 4264
subst 5021 5023 4937 5052 5053
refl 5017
law 5055
subst 5020 5016 4937 5054 5056
spec 4287 5006 4288
subst 5015 5017 4938 5057 5058
+ 4841 4847
+ 3143 5060
+ 4849 4855
+ 3206 5062
= 5063 3769
= 5062 1
+ 1353 3146
+ 1316 5066
+ 935 5067
+ 935 5068
+ 1032 5069
+ 3143 5070
+ 1355 3225
+ 1353 5072
+ 3141 5073
+ 3141 5074
+ 1316 5075
+ 3206 5076
= 5077 1
+ 3143 5069
+ 1032 5079
+ 3206 5075
+ 1316 5081
= 5082 1450
= 5081 1
+ 3143 5068
+ 935 5085
+ 3206 5074
+ 3141 5087
= 5088 3276
= 5087 1
+ 3143 5067
+ 935 5091
+ 3206 5073
+ 3141 5093
= 5094 3276
= 5093 1
+ 3143 5066
+ 1316 5097
+ 3206 5072
+ 1353 5099
= 5100 1651
spec 4229 3146 4237
refl 5098
law 5103
subst 5101 5097 5003 5102 5104
spec 4249 5066 4250
subst 5096 5098 5004 5105 5106
refl 5092
law 5108
subst 5095 5091 5004 5107 5109
spec 4263 5067 4264
subst 5090 5092 5005 5110 5111
refl 5086
law 5113
subst 5089 5085 5005 5112 5114
spec 4263 5068 4264
subst 5084 5086 5006 5115 5116
refl 5080
law 5118
subst 5083 5079 5006 5117 5119
spec 4287 5069 4288
subst 5078 5080 5007 5120 5121
+ 1355 4847
+ 3143 5123
+ 3222 4855
+ 3206 5125
= 5126 3769
= 5125 1
+ 1355 4846
+ 1032 5129
+ 3222 4854
+ 1316 5131
= 5132 1450
= 5131 1
+ 1355 4845
+ 935 5135
+ 3222 4853
+ 3141 5137
= 5138 3276
= 5137 1
+ 1355 4844
+ 935 5141
+ 3222 4852
+ 3141 5143
= 5144 3276
= 5143 1
+ 1355 4843
+ 1316 5147
+ 3222 4851
+ 1353 5149
= 5150 1651
= 5149 1
+ 1355 4842
+ 1353 5153
+ 3222 4850
+ 1355 5155
= 5156 4225
= 5155 1
+ 1355 4841
+ 3143 5159
+ 3222 4849
+ 3206 5161
= 5162 3769
+ 3222 3769
+ 3206 4967
= 5164 5165
* 1158 1158
+ 5167 8
+ 5167 1
+ 5 5169
= 5168 5170
all 5171
spec 34 1355 1180
spec 5172 3143 5173
spec 5166 1355 5174
refl 5160
law 5176
subst 5163 5159 3145 5175 5177
spec 5166 4841 5174
subst 5158 5160 3146 5178 5179
refl 5154
law 5181
subst 5157 5153 3146 5180 5182
+ 3222 4225
+ 1355 4967
= 5184 5185
spec 5172 1353 5173
spec 5186 4842 5187
subst 5152 5154 5066 5183 5188
refl 5148
law 5190
subst 5151 5147 5066 5189 5191
+ 3222 1651
+ 1353 4967
= 5193 5194
spec 5172 1316 5173
spec 5195 4843 5196
subst 5146 5148 5067 5192 5197
refl 5142
law 5199
subst 5145 5141 5067 5198 5200
+ 3222 3276
+ 3141 4967
= 5202 5203
spec 5172 935 5173
spec 5204 4844 5205
subst 5140 5142 5068 5201 5206
refl 5136
law 5208
subst 5139 5135 5068 5207 5209
spec 5204 4845 5205
subst 5134 5136 5069 5210 5211
refl 5130
law 5213
subst 5133 5129 5069 5212 5214
+ 3222 1450
+ 1316 4967
= 5216 5217
spec 5172 1032 5173
spec 5218 4846 5219
subst 5128 5130 5070 5215 5220
refl 5124
law 5222
subst 5127 5123 5070 5221 5223
+ 4849 1
= 5225 5165
spec 4666 1355 4667
spec 5226 4847 5227
subst 5065 5124 5071 5224 5228
subst 5065 5071 5007 5122 5229
refl 5061
law 5231
subst 5064 5060 5007 5230 5232
+ 4850 1
+ 3206 5225
= 5234 5235
spec 4666 4841 4667
spec 5236 4847 5237
subst 5002 5061 5008 5233 5238
subst 5002 5008 4938 5059 5239
refl 4998
law 5241
subst 5001 4997 4938 5240 5242
+ 4851 1
+ 1355 5234
= 5244 5245
+ 3222 5
+ 5247 1
= 5248 4966
all 5249
spec 23 1353 1180
spec 5250 4842 5251
spec 5246 4847 5252
subst 4934 4998 4939 5243 5253
subst 4934 4939 4887 4996 5254
refl 4930
law 5256
subst 4933 4929 4887 5255 5257
+ 4852 1
+ 1353 5244
= 5259 5260
+ 1355 5
+ 5262 1
= 5263 4908
all 5264
spec 23 1316 1180
spec 5265 4843 5266
spec 5261 4847 5267
subst 4884 4930 4888 5258 5268
subst 4884 4888 4876 4928 5269
refl 4880
law 5271
subst 4883 4879 4876 5270 5272
+ 4853 1
+ 3141 5259
= 5274 5275
spec 4801 4844 4802
spec 5276 4847 5277
subst 4875 4880 4877 5273 5278
subst 4875 4877 4867 4878 5279
refl 4871
law 5281
subst 4874 4870 4867 5280 5282
+ 4854 1
+ 3141 5274
= 5284 5285
spec 4801 4845 4802
spec 5286 4847 5287
subst 4866 4871 4868 5283 5288
subst 4866 4868 3201 4869 5289
refl 4862
law 5291
subst 4865 4861 3201 5290 5292
+ 4855 1
+ 1316 5284
= 5294 5295
spec 1816 4846 1817
spec 5296 4847 5297
subst 4860 4862 3202 5293 5298
* 51 4847
+ 5300 5300
* 51 4855
+ 5302 5302
= 5303 1
+ 4847 5300
+ 4855 5302
= 5306 5294
= 5302 1
* 51 1032
* 51 4846
+ 5309 5310
* 51 1316
* 51 4854
+ 5312 5313
= 5314 1
+ 1032 5310
+ 1316 5313
= 5317 1450
= 5313 1
* 51 935
* 51 4845
+ 5320 5321
* 51 3141
* 51 4853
+ 5323 5324
= 5325 1
+ 935 5321
+ 3141 5324
= 5328 3276
= 5324 1
* 51 4844
+ 5320 5331
* 51 4852
+ 5323 5333
= 5334 1
+ 935 5331
+ 3141 5333
= 5337 3276
= 5333 1
* 51 4843
+ 5312 5340
* 51 1353
* 51 4851
+ 5342 5343
= 5344 1
+ 1316 5340
+ 1353 5343
= 5347 1651
= 5343 1
* 51 4842
+ 5342 5350
* 51 1355
* 51 4850
+ 5352 5353
= 5354 1
+ 1353 5350
+ 1355 5353
= 5357 4225
= 5353 1
* 51 3143
* 51 4841
+ 5360 5361
* 51 3206
* 51 4849
+ 5363 5364
= 5365 1
+ 3143 5361
+ 3206 5364
= 5368 3769
= 5364 1
+ 5360 5352
* 51 3222
+ 5363 5372
= 5373 1
+ 3143 5352
+ 3206 5372
= 5376 3769
spec 56 1355 1180
refl 5375
law 5379
subst 5377 5352 1355 5378 5380
+ 1 5372
= 5373 5382
spec 56 3143 1180
refl 5371
law 5385
subst 5383 5360 3143 5384 5386
subst 5374 5375 4841 5381 5387
* 51 3769
+ 5363 55
= 5389 5390
spec 2287 3143 2288
spec 5391 1355 5392
subst 5370 5371 4841 5388 5393
refl 5367
law 5395
subst 5369 5361 4841 5394 5396
+ 1 5364
= 5365 5398
refl 5362
law 5400
subst 5399 5360 3143 5384 5401
subst 5366 5367 4842 5397 5402
spec 5391 4841 5392
subst 5359 5362 4842 5403 5404
refl 5356
law 5406
subst 5358 5350 4842 5405 5407
+ 1 5353
= 5354 5409
spec 56 1353 1180
refl 5351
law 5412
subst 5410 5342 1353 5411 5413
subst 5355 5356 4843 5408 5414
* 51 4225
+ 5352 55
= 5416 5417
spec 2287 1353 2288
spec 5418 4842 5419
subst 5349 5351 4843 5415 5420
refl 5346
law 5422
subst 5348 5340 4843 5421 5423
+ 1 5343
= 5344 5425
spec 56 1316 1180
refl 5341
law 5428
subst 5426 5312 1316 5427 5429
subst 5345 5346 4844 5424 5430
* 51 1651
+ 5342 55
= 5432 5433
spec 2287 1316 2288
spec 5434 4843 5435
subst 5339 5341 4844 5431 5436
refl 5336
law 5438
subst 5338 5331 4844 5437 5439
+ 1 5333
= 5334 5441
spec 56 935 1180
refl 5332
law 5444
subst 5442 5320 935 5443 5445
subst 5335 5336 4845 5440 5446
* 51 3276
+ 5323 55
= 5448 5449
spec 2287 935 2288
spec 5450 4844 5451
subst 5330 5332 4845 5447 5452
refl 5327
law 5454
subst 5329 5321 4845 5453 5455
+ 1 5324
= 5325 5457
refl 5322
law 5459
subst 5458 5320 935 5443 5460
subst 5326 5327 4846 5456 5461
spec 5450 4845 5451
subst 5319 5322 4846 5462 5463
refl 5316
law 5465
subst 5318 5310 4846 5464 5466
+ 1 5313
= 5314 5468
spec 56 1032 1180
refl 5311
law 5471
subst 5469 5309 1032 5470 5472
subst 5315 5316 4847 5467 5473
* 51 1450
+ 5312 55
= 5475 5476
spec 2287 1032 2288
spec 5477 4846 5478
subst 5308 5311 4847 5474 5479
refl 5305
law 5481
subst 5307 5300 4847 5480 5482
+ 1 5302
= 5303 5484
refl 5301
law 5486
subst 5485 5300 4847 5480 5487
subst 5304 5305 4858 5483 5488
spec 1919 4847 1925
subst 4857 5301 4858 5489 5490
subst 4857 4858 3202 5299 5491
* 1205 1144
* 1205 3088
= 5494 1917
= 3088 1
+ 935 1316
+ 935 5497
+ 1032 5498
+ 4843 5499
+ 3141 1353
+ 3141 5501
+ 1316 5502
+ 4851 5503
= 5504 1
+ 1316 4842
+ 935 5506
+ 935 5507
+ 1032 5508
+ 1353 5509
+ 1353 4850
+ 3141 5511
+ 3141 5512
+ 1316 5513
+ 1355 5514
= 5515 1
+ 1353 5508
+ 1032 5517
+ 1355 5513
+ 1316 5519
= 5520 1450
= 5519 1
+ 1353 5507
+ 935 5523
+ 1355 5512
+ 3141 5525
= 5526 3276
= 5525 1
+ 1353 5506
+ 935 5529
+ 1355 5511
+ 3141 5531
= 5532 3276
spec 4965 4842 4972
refl 5530
law 5535
subst 5533 5529 4844 5534 5536
spec 4979 5506 4980
subst 5528 5530 4845 5537 5538
refl 5524
law 5540
subst 5527 5523 4845 5539 5541
spec 4979 5507 4980
subst 5522 5524 4846 5542 5543
refl 5518
law 5545
subst 5521 5517 4846 5544 5546
spec 4993 5508 4994
subst 5516 5518 4847 5547 5548
+ 4842 5499
+ 1353 5550
+ 4850 5503
+ 1355 5552
= 5553 4225
= 5552 1
+ 1316 4841
+ 935 5556
+ 935 5557
+ 1032 5558
+ 3143 5559
+ 1353 4849
+ 3141 5561
+ 3141 5562
+ 1316 5563
+ 3206 5564
= 5565 1
+ 3143 5558
+ 1032 5567
+ 3206 5563
+ 1316 5569
= 5570 1450
= 5569 1
+ 3143 5557
+ 935 5573
+ 3206 5562
+ 3141 5575
= 5576 3276
= 5575 1
+ 3143 5556
+ 935 5579
+ 3206 5561
+ 3141 5581
= 5582 3276
spec 4249 4841 4250
refl 5580
law 5585
subst 5583 5579 5506 5584 5586
spec 4263 5556 4264
subst 5578 5580 5507 5587 5588
refl 5574
law 5590
subst 5577 5573 5507 5589 5591
spec 4263 5557 4264
subst 5572 5574 5508 5592 5593
refl 5568
law 5595
subst 5571 5567 5508 5594 5596
spec 4287 5558 4288
subst 5566 5568 5509 5597 5598
+ 4841 5499
+ 3143 5600
+ 4849 5503
+ 3206 5602
= 5603 3769
= 5602 1
+ 1316 1355
+ 935 5606
+ 935 5607
+ 1032 5608
+ 3143 5609
+ 1353 3222
+ 3141 5611
+ 3141 5612
+ 1316 5613
+ 3206 5614
= 5615 1
+ 3143 5608
+ 1032 5617
+ 3206 5613
+ 1316 5619
= 5620 1450
= 5619 1
+ 3143 5607
+ 935 5623
+ 3206 5612
+ 3141 5625
= 5626 3276
= 5625 1
+ 3143 5606
+ 935 5629
+ 3206 5611
+ 3141 5631
= 5632 3276
spec 4249 1355 4250
refl 5630
law 5635
subst 5633 5629 5556 5634 5636
spec 4263 5606 4264
subst 5628 5630 5557 5637 5638
refl 5624
law 5640
subst 5627 5623 5557 5639 5641
spec 4263 5607 4264
subst 5622 5624 5558 5642 5643
refl 5618
law 5645
subst 5621 5617 5558 5644 5646
spec 4287 5608 4288
subst 5616 5618 5559 5647 5648
+ 1355 5499
+ 3143 5650
+ 3222 5503
+ 3206 5652
= 5653 3769
= 5652 1
+ 1355 5498
+ 1032 5656
+ 3222 5502
+ 1316 5658
= 5659 1450
= 5658 1
+ 1355 5497
+ 935 5662
+ 3222 5501
+ 3141 5664
= 5665 3276
= 5664 1
+ 1355 1316
+ 935 5668
+ 3222 1353
+ 3141 5670
= 5671 3276
+ 1 3222
= 4967 5673
spec 15 1355 1180
spec 5674 1316 5675
refl 5669
law 5677
subst 5672 5668 5606 5676 5678
spec 5204 1316 5205
subst 5667 5669 5607 5679 5680
refl 5663
law 5682
subst 5666 5662 5607 5681 5683
spec 5204 5497 5205
subst 5661 5663 5608 5684 5685
refl 5657
law 5687
subst 5660 5656 5608 5686 5688
spec 5218 5498 5219
subst 5655 5657 5609 5689 5690
refl 5651
law 5692
subst 5654 5650 5609 5691 5693
spec 5226 5499 5227
subst 5605 5651 5610 5694 5695
subst 5605 5610 5559 5649 5696
refl 5601
law 5698
subst 5604 5600 5559 5697 5699
spec 5236 5499 5237
subst 5555 5601 5560 5700 5701
subst 5555 5560 5509 5599 5702
refl 5551
law 5704
subst 5554 5550 5509 5703 5705
spec 5246 5499 5252
subst 5505 5551 5510 5706 5707
subst 5505 5510 4847 5549 5708
+ 4843 1143
+ 4851 3087
= 5711 5244
= 3087 1
* 619 619
+ 117 132
* 5715 5715
= 5716 1
+ 1032 935
+ 5718 5497
+ 1316 3141
+ 5720 1
= 5721 3277
spec 1816 935 1817
spec 5722 5497 5723
* 17 619
* 117 619
+ 5725 5726
* 117 5715
* 132 5715
+ 5728 5729
= 5730 1
+ 5718 5726
+ 5720 5729
= 5733 5721
= 5729 1
+ 495 1316
+ 553 1353
+ 1 1353
= 5737 5738
* 1 132
= 333 5740
spec 66 117 1180
spec 5741 17 5742
refl 5736
law 5744
subst 5739 495 935 5743 5745
* 132 118
+ 553 333
= 5747 5748
* 297 8
+ 298 300
= 5750 5751
all 5752
spec 74 117 1180
spec 5753 17 5754
spec 5749 117 5755
subst 5735 5736 5497 5746 5756
refl 5732
law 5758
subst 5734 5726 5497 5757 5759
+ 1 5729
= 5730 5761
spec 1962 117 1968
refl 5727
law 5764
subst 5762 5725 5718 5763 5765
subst 5731 5732 5719 5760 5766
* 5715 1
+ 258 333
= 5768 5769
spec 1986 117 1987
spec 5770 619 5771
subst 5717 5727 5719 5767 5772
subst 5717 5719 5499 5724 5773
* 619 638
* 5715 1128
= 5776 5768
+ 1 132
= 133 5778
spec 15 117 1180
spec 5779 17 5780
refl 5775
law 5782
subst 5777 638 619 5781 5783
* 1 1128
= 3087 5785
refl 1143
law 5787
subst 5786 638 619 5781 5788
subst 5713 5775 5714 5784 5789
subst 5713 5714 5499 5774 5790
refl 5710
law 5792
subst 5712 1143 5499 5791 5793
+ 1 3087
= 3088 5795
= 1343 1
* 2700 2700
* 2703 2703
= 5799 1
+ 1353 3143
+ 5801 4841
+ 1355 3206
+ 5803 1
= 5804 4228
spec 5250 3143 5251
spec 5805 4841 5806
* 132 2700
* 297 2700
+ 5808 5809
* 297 2703
* 748 2703
+ 5811 5812
= 5813 1
+ 5801 5809
+ 5803 5812
= 5816 5804
= 5812 1
+ 1123 1355
+ 2071 3222
= 5820 5673
* 1 748
= 751 5822
spec 66 297 1180
spec 5823 132 5824
refl 5819
law 5826
subst 5821 1123 3143 5825 5827
* 748 2624
+ 2071 751
= 5829 5830
* 1158 8
* 1158 5
* 1158 1
+ 5833 5834
= 5832 5835
all 5836
spec 74 297 1180
spec 5837 132 5838
spec 5831 297 5839
subst 5818 5819 4841 5828 5840
refl 5815
law 5842
subst 5817 5809 4841 5841 5843
+ 1 5812
= 5813 5845
* 297 2624
+ 1355 300
= 5847 5848
* 748 8
+ 749 751
= 5850 5851
all 5852
spec 74 132 1180
spec 5853 132 5854
spec 5849 297 5855
refl 5810
law 5857
subst 5846 5808 5801 5856 5858
subst 5814 5815 5802 5844 5859
* 2703 1
+ 300 751
= 5861 5862
* 2945 1
+ 751 59
= 5864 5865
all 5866
spec 80 132 1180
spec 5867 297 5868
spec 5863 2700 5869
subst 5800 5810 5802 5860 5870
subst 5800 5802 4843 5807 5871
* 2700 1141
* 2703 1160
= 5874 5861
refl 5873
law 5876
subst 5875 1141 2700 2770 5877
* 1 1160
= 1343 5879
refl 1142
law 5881
subst 5880 1141 2700 2770 5882
subst 5797 5873 5798 5878 5883
subst 5797 5798 4843 5872 5884
refl 1144
law 5886
subst 5796 1142 4843 5885 5887
subst 5496 5710 5500 5794 5888
subst 5496 5500 4847 5709 5889
refl 5493
law 5891
subst 5495 1144 4847 5890 5892
* 1 3088
= 3089 5894
refl 1145
law 5896
subst 5895 241 1205 1285 5897
subst 4840 5493 4848 5893 5898
subst 4840 4848 3202 5492 5899
refl 4837
law 5901
subst 4839 1145 3202 5900 5902
= 3175 3090
= 3107 1
+ 3141 3178
+ 3141 5906
+ 3140 5907
+ 3140 5908
+ 935 5909
+ 935 5910
+ 3142 3178
+ 3142 5912
+ 933 5913
+ 933 5914
+ 935 5915
+ 935 5916
+ 5911 5917
+ 3143 3207
+ 3143 5919
+ 3204 5920
+ 3204 5921
+ 3141 5922
+ 3141 5923
+ 3205 3207
+ 3205 5925
+ 3142 5926
+ 3142 5927
+ 3141 5928
+ 3141 5929
+ 5924 5930
= 5931 1
+ 5910 5917
+ 935 5933
+ 5923 5930
+ 3141 5935
= 5936 3276
= 5935 1
+ 5909 5917
+ 935 5939
+ 5922 5930
+ 3141 5941
= 5942 3276
= 5941 1
+ 933 3185
+ 933 5945
+ 935 5946
+ 935 5947
+ 3140 5948
+ 3142 3214
+ 3142 5950
+ 3141 5951
+ 3141 5952
+ 3204 5953
= 5954 1
+ 3140 5947
+ 935 5956
+ 3204 5952
+ 3141 5958
= 5959 3276
= 5958 1
+ 3140 5946
+ 935 5962
+ 3204 5951
+ 3141 5964
= 5965 3276
= 5964 1
+ 3140 5945
+ 933 5968
+ 3204 5950
+ 3142 5970
= 5971 3415
+ 3204 3415
+ 3142 3582
= 5973 5974
spec 3590 933 3591
spec 5975 3185 5976
refl 5969
law 5978
subst 5972 5968 3187 5977 5979
spec 5975 5945 5976
subst 5967 5969 3188 5980 5981
refl 5963
law 5983
subst 5966 5962 3188 5982 5984
spec 3584 5946 3592
subst 5961 5963 3189 5985 5986
refl 5957
law 5988
subst 5960 5956 3189 5987 5989
spec 3584 5947 3592
subst 5955 5957 3190 5990 5991
+ 5908 5917
+ 3140 5993
+ 5921 5930
+ 3204 5995
= 5996 3582
= 5995 1
+ 933 3184
+ 933 5999
+ 935 6000
+ 935 6001
+ 3140 6002
+ 3142 3213
+ 3142 6004
+ 3141 6005
+ 3141 6006
+ 3204 6007
= 6008 1
+ 3140 6001
+ 935 6010
+ 3204 6006
+ 3141 6012
= 6013 3276
= 6012 1
+ 3140 6000
+ 935 6016
+ 3204 6005
+ 3141 6018
= 6019 3276
= 6018 1
+ 3140 5999
+ 933 6022
+ 3204 6004
+ 3142 6024
= 6025 3415
spec 5975 3184 5976
refl 6023
law 6028
subst 6026 6022 5945 6027 6029
spec 5975 5999 5976
subst 6021 6023 5946 6030 6031
refl 6017
law 6033
subst 6020 6016 5946 6032 6034
spec 3584 6000 3592
subst 6015 6017 5947 6035 6036
refl 6011
law 6038
subst 6014 6010 5947 6037 6039
spec 3584 6001 3592
subst 6009 6011 5948 6040 6041
+ 5907 5917
+ 3140 6043
+ 5920 5930
+ 3204 6045
= 6046 3582
= 6045 1
+ 933 3183
+ 933 6049
+ 935 6050
+ 935 6051
+ 3141 6052
+ 3142 3212
+ 3142 6054
+ 3141 6055
+ 3141 6056
+ 3143 6057
= 6058 1
+ 3141 6051
+ 935 6060
+ 3143 6056
+ 3141 6062
= 6063 3276
= 6062 1
+ 3141 6050
+ 935 6066
+ 3143 6055
+ 3141 6068
= 6069 3276
= 6068 1
+ 3141 6049
+ 933 6072
+ 3143 6054
+ 3142 6074
= 6075 3415
+ 3143 3415
+ 3142 3280
= 6077 6078
spec 3772 933 3773
spec 6079 3183 6080
refl 6073
law 6082
subst 6076 6072 5999 6081 6083
spec 6079 6049 6080
subst 6071 6073 6000 6084 6085
refl 6067
law 6087
subst 6070 6066 6000 6086 6088
spec 3786 6050 3787
subst 6065 6067 6001 6089 6090
refl 6061
law 6092
subst 6064 6060 6001 6091 6093
spec 3786 6051 3787
subst 6059 6061 6002 6094 6095
+ 5906 5917
+ 3141 6097
+ 5919 5930
+ 3143 6099
= 6100 3280
= 6099 1
+ 933 3182
+ 933 6103
+ 935 6104
+ 935 6105
+ 3141 6106
+ 3142 3211
+ 3142 6108
+ 3141 6109
+ 3141 6110
+ 3143 6111
= 6112 1
+ 3141 6105
+ 935 6114
+ 3143 6110
+ 3141 6116
= 6117 3276
= 6116 1
+ 3141 6104
+ 935 6120
+ 3143 6109
+ 3141 6122
= 6123 3276
= 6122 1
+ 3141 6103
+ 933 6126
+ 3143 6108
+ 3142 6128
= 6129 3415
spec 6079 3182 6080
refl 6127
law 6132
subst 6130 6126 6049 6131 6133
spec 6079 6103 6080
subst 6125 6127 6050 6134 6135
refl 6121
law 6137
subst 6124 6120 6050 6136 6138
spec 3786 6104 3787
subst 6119 6121 6051 6139 6140
refl 6115
law 6142
subst 6118 6114 6051 6141 6143
spec 3786 6105 3787
subst 6113 6115 6052 6144 6145
+ 3178 5917
+ 3141 6147
+ 3207 5930
+ 3143 6149
= 6150 3280
= 6149 1
+ 3142 3179
+ 3142 6153
+ 933 6154
+ 933 6155
+ 935 6156
+ 935 6157
+ 3143 6158
+ 3205 3208
+ 3205 6160
+ 3142 6161
+ 3142 6162
+ 3141 6163
+ 3141 6164
+ 3206 6165
= 6166 1
+ 3143 6157
+ 935 6168
+ 3206 6164
+ 3141 6170
= 6171 3276
= 6170 1
+ 3143 6156
+ 935 6174
+ 3206 6163
+ 3141 6176
= 6177 3276
= 6176 1
+ 3143 6155
+ 933 6180
+ 3206 6162
+ 3142 6182
= 6183 3415
= 6182 1
+ 3143 6154
+ 933 6186
+ 3206 6161
+ 3142 6188
= 6189 3415
= 6188 1
+ 3143 6153
+ 3142 6192
+ 3206 6160
+ 3205 6194
= 6195 3419
+ 3206 3419
+ 3205 3769
= 6197 6198
spec 4235 3142 4236
spec 6199 3179 6200
refl 6193
law 6202
subst 6196 6192 3181 6201 6203
spec 6199 6153 6200
subst 6191 6193 3182 6204 6205
refl 6187
law 6207
subst 6190 6186 3182 6206 6208
+ 3206 3415
+ 3142 3769
= 6210 6211
spec 4235 933 4236
spec 6212 6154 6213
subst 6185 6187 6103 6209 6214
refl 6181
law 6216
subst 6184 6180 6103 6215 6217
spec 6212 6155 6213
subst 6179 6181 6104 6218 6219
refl 6175
law 6221
subst 6178 6174 6104 6220 6222
spec 4263 6156 4264
subst 6173 6175 6105 6223 6224
refl 6169
law 6226
subst 6172 6168 6105 6225 6227
spec 4263 6157 4264
subst 6167 6169 6106 6228 6229
+ 3143 5917
+ 3143 6231
+ 3206 5930
+ 3206 6233
= 6234 3769
= 6233 1
+ 3143 5916
+ 935 6237
+ 3206 5929
+ 3141 6239
= 6240 3276
= 6239 1
+ 3143 5915
+ 935 6243
+ 3206 5928
+ 3141 6245
= 6246 3276
= 6245 1
+ 3143 5914
+ 933 6249
+ 3206 5927
+ 3142 6251
= 6252 3415
= 6251 1
+ 3143 5913
+ 933 6255
+ 3206 5926
+ 3142 6257
= 6258 3415
= 6257 1
+ 3143 5912
+ 3142 6261
+ 3206 5925
+ 3205 6263
= 6264 3419
spec 6199 3178 6200
refl 6262
law 6267
subst 6265 6261 6153 6266 6268
spec 6199 5912 6200
subst 6260 6262 6154 6269 6270
refl 6256
law 6272
subst 6259 6255 6154 6271 6273
spec 6212 5913 6213
subst 6254 6256 6155 6274 6275
refl 6250
law 6277
subst 6253 6249 6155 6276 6278
spec 6212 5914 6213
subst 6248 6250 6156 6279 6280
refl 6244
law 6282
subst 6247 6243 6156 6281 6283
spec 4263 5915 4264
subst 6242 6244 6157 6284 6285
refl 6238
law 6287
subst 6241 6237 6157 6286 6288
spec 4263 5916 4264
subst 6236 6238 6158 6289 6290
refl 6232
law 6292
subst 6235 6231 6158 6291 6293
spec 4662 5917 4668
subst 6152 6232 6159 6294 6295
subst 6152 6159 6106 6230 6296
refl 6148
law 6298
subst 6151 6147 6106 6297 6299
+ 5919 1
+ 3143 4660
= 6301 6302
spec 4726 3178 4727
spec 6303 5917 6304
subst 6102 6148 6107 6300 6305
subst 6102 6107 6052 6146 6306
refl 6098
law 6308
subst 6101 6097 6052 6307 6309
+ 5920 1
+ 3143 6301
= 6311 6312
spec 4726 5906 4727
spec 6313 5917 6314
subst 6048 6098 6053 6310 6315
subst 6048 6053 6002 6096 6316
refl 6044
law 6318
subst 6047 6043 6002 6317 6319
+ 5921 1
+ 3204 6311
= 6321 6322
spec 4751 5907 4752
spec 6323 5917 6324
subst 5998 6044 6003 6320 6325
subst 5998 6003 5948 6042 6326
refl 5994
law 6328
subst 5997 5993 5948 6327 6329
+ 5922 1
+ 3204 6321
= 6331 6332
spec 4751 5908 4752
spec 6333 5917 6334
subst 5944 5994 5949 6330 6335
subst 5944 5949 3190 5992 6336
refl 5940
law 6338
subst 5943 5939 3190 6337 6339
+ 5923 1
+ 3141 6331
= 6341 6342
spec 4801 5909 4802
spec 6343 5917 6344
subst 5938 5940 3191 6340 6345
refl 5934
law 6347
subst 5937 5933 3191 6346 6348
+ 5924 1
+ 3141 6341
= 6350 6351
spec 4801 5910 4802
spec 6352 5917 6353
subst 5932 5934 3192 6349 6354
+ 5911 3081
+ 5924 3106
= 6357 6350
= 3106 1
+ 3142 3143
+ 933 6360
+ 935 6361
* 1205 6362
+ 3205 3206
+ 3142 6364
+ 3141 6365
* 1205 6366
= 6367 1
+ 6362 6362
+ 6366 6366
= 6370 1
+ 6361 6362
+ 935 6372
+ 6365 6366
+ 3141 6374
= 6375 3276
= 6374 1
+ 935 5914
+ 933 6378
spec 3417 5914 3424
+ 6360 6362
+ 933 6381
+ 6364 6366
+ 3142 6383
= 6384 3415
= 6383 1
+ 933 5912
+ 935 6387
+ 3142 6388
+ 3142 5925
+ 3141 6390
+ 3205 6391
= 6392 1
+ 3142 6387
+ 935 6394
+ 3205 6390
+ 3141 6396
= 6397 3276
+ 3205 3415
+ 3142 3419
= 6399 6400
spec 3995 933 3996
spec 6401 5912 6402
refl 6395
law 6404
subst 6398 6394 5914 6403 6405
spec 4009 6387 4010
subst 6393 6395 6378 6406 6407
+ 3143 6362
+ 3142 6409
+ 3206 6366
+ 3205 6411
= 6412 3419
= 6411 1
+ 3143 6361
+ 935 6415
+ 3206 6365
+ 3141 6417
= 6418 3276
= 6417 1
+ 3143 6360
+ 933 6421
+ 3206 6364
+ 3142 6423
= 6424 3415
spec 6199 3143 6200
refl 6422
law 6427
subst 6425 6421 5912 6426 6428
spec 6212 6360 6213
subst 6420 6422 6387 6429 6430
refl 6416
law 6432
subst 6419 6415 6387 6431 6433
spec 4263 6361 4264
subst 6414 6416 6388 6434 6435
refl 6410
law 6437
subst 6413 6409 6388 6436 6438
+ 6364 1
= 6440 6198
spec 4701 3143 4702
spec 6441 6362 6442
subst 6386 6410 6389 6439 6443
subst 6386 6389 6378 6408 6444
refl 6382
law 6446
subst 6385 6381 6378 6445 6447
+ 6365 1
+ 3142 6440
= 6449 6450
spec 4776 6360 4777
spec 6451 6362 6452
subst 6377 6382 6379 6448 6453
subst 6377 6379 5916 6380 6454
refl 6373
law 6456
subst 6376 6372 5916 6455 6457
+ 6366 1
+ 3141 6449
= 6459 6460
spec 4801 6361 4802
spec 6461 6362 6462
subst 6371 6373 5917 6458 6463
* 51 6362
+ 6465 6465
* 51 6366
+ 6467 6467
= 6468 1
+ 6362 6465
+ 6366 6467
= 6471 6459
= 6467 1
* 51 6361
+ 5320 6474
* 51 6365
+ 5323 6476
= 6477 1
+ 935 6474
+ 3141 6476
= 6480 3276
= 6476 1
* 51 933
* 51 6360
+ 6483 6484
* 51 3142
* 51 6364
+ 6486 6487
= 6488 1
+ 933 6484
+ 3142 6487
= 6491 3415
= 6487 1
+ 6486 5360
* 51 3205
+ 6495 5363
= 6496 1
+ 3142 5360
+ 3205 5363
= 6499 3419
refl 6498
law 6501
subst 6500 5360 3143 5384 6502
+ 1 5363
= 6496 6504
spec 56 3142 1180
refl 6494
law 6507
subst 6505 6486 3142 6506 6508
subst 6497 6498 6360 6503 6509
* 51 3419
+ 6495 55
= 6511 6512
spec 2287 3142 2288
spec 6513 3143 6514
subst 6493 6494 6360 6510 6515
refl 6490
law 6517
subst 6492 6484 6360 6516 6518
+ 1 6487
= 6488 6520
spec 56 933 1180
refl 6485
law 6523
subst 6521 6483 933 6522 6524
subst 6489 6490 6361 6519 6525
* 51 3415
+ 6486 55
= 6527 6528
spec 2287 933 2288
spec 6529 6360 6530
subst 6482 6485 6361 6526 6531
refl 6479
law 6533
subst 6481 6474 6361 6532 6534
+ 1 6476
= 6477 6536
refl 6475
law 6538
subst 6537 5320 935 5443 6539
subst 6478 6479 6362 6535 6540
spec 5450 6361 5451
subst 6473 6475 6362 6541 6542
refl 6470
law 6544
subst 6472 6465 6362 6543 6545
+ 1 6467
= 6468 6547
refl 6466
law 6549
subst 6548 6465 6362 6543 6550
subst 6469 6470 6369 6546 6551
spec 1919 6362 1925
subst 6368 6466 6369 6552 6553
subst 6368 6369 5917 6464 6554
* 1205 3080
* 1205 3105
= 6557 1917
= 3105 1
+ 17 297
* 6560 5715
+ 117 748
* 6562 2700
= 6563 1
+ 935 933
+ 6565 6360
+ 3141 3142
+ 6567 1
= 6568 3416
spec 4801 933 4802
spec 6569 6360 6570
* 17 5715
* 297 5715
+ 6572 6573
* 117 2700
* 748 2700
+ 6575 6576
= 6577 1
+ 6565 6573
+ 6567 6576
= 6580 6568
= 6576 1
+ 958 1123
* 748 132
+ 6584 2071
= 6585 1
+ 3142 1123
+ 3205 2071
= 6588 3419
refl 6587
law 6590
subst 6589 1123 3143 5825 6591
+ 1 2071
= 6585 6593
spec 5823 117 5824
refl 6583
law 6596
subst 6594 958 3142 6595 6597
subst 6586 6587 6360 6592 6598
* 748 133
+ 6584 751
= 6600 6601
spec 5837 117 5838
spec 6602 132 6603
subst 6582 6583 6360 6599 6604
refl 6579
law 6606
subst 6581 6573 6360 6605 6607
+ 1 6576
= 6577 6609
* 117 133
+ 3141 258
= 6611 6612
spec 1966 117 1967
spec 6613 132 6614
refl 6574
law 6616
subst 6610 6572 6565 6615 6617
subst 6578 6579 6566 6608 6618
* 6562 1
+ 258 751
= 6620 6621
spec 1986 297 1987
spec 6622 5715 6623
subst 6564 6574 6566 6619 6624
subst 6564 6566 6362 6571 6625
* 6560 1128
* 6562 1141
= 6628 6620
+ 1 297
= 2624 6630
spec 15 132 1180
spec 6631 117 6632
refl 6627
law 6634
subst 6629 1128 5715 6633 6635
* 1 1141
= 3105 6637
spec 2768 17 2769
refl 3080
law 6640
subst 6638 1126 6560 6639 6641
subst 6559 6627 6561 6636 6642
subst 6559 6561 6362 6626 6643
refl 6556
law 6645
subst 6558 3080 6362 6644 6646
* 1 3105
= 3106 6648
refl 3081
law 6650
subst 6649 241 1205 1285 6651
subst 6359 6556 6363 6647 6652
subst 6359 6363 5917 6555 6653
refl 6356
law 6655
subst 6358 3081 5917 6654 6656
+ 1 3106
= 3107 6658
= 3103 1
+ 3141 3143
+ 3140 6661
+ 935 6662
* 1205 6663
+ 3143 3206
+ 3204 6665
+ 3141 6666
* 1205 6667
= 6668 1
+ 6663 6663
+ 6667 6667
= 6671 1
+ 6662 6663
+ 935 6673
+ 6666 6667
+ 3141 6675
= 6676 3276
= 6675 1
+ 935 5908
+ 3140 6679
spec 3584 5908 3592
+ 6661 6663
+ 3140 6682
+ 6665 6667
+ 3204 6684
= 6685 3582
= 6684 1
+ 3140 5906
+ 935 6688
+ 3141 6689
+ 3204 5919
+ 3141 6691
+ 3143 6692
= 6693 1
+ 3141 6688
+ 935 6695
+ 3143 6691
+ 3141 6697
= 6698 3276
+ 3143 3582
+ 3204 3280
= 6700 6701
spec 3772 3140 3773
spec 6702 5906 6703
refl 6696
law 6705
subst 6699 6695 5908 6704 6706
spec 3786 6688 3787
subst 6694 6696 6679 6707 6708
+ 3143 6663
+ 3141 6710
+ 3206 6667
+ 3143 6712
= 6713 3280
= 6712 1
+ 3143 6662
+ 935 6716
+ 3206 6666
+ 3141 6718
= 6719 3276
= 6718 1
+ 3143 6661
+ 3140 6722
+ 3206 6665
+ 3204 6724
= 6725 3582
+ 3206 3280
+ 3143 3769
= 6727 6728
spec 4235 3141 4236
spec 6729 3143 6730
refl 6723
law 6732
subst 6726 6722 5906 6731 6733
+ 3206 3582
+ 3204 3769
= 6735 6736
spec 4235 3140 4236
spec 6737 6661 6738
subst 6721 6723 6688 6734 6739
refl 6717
law 6741
subst 6720 6716 6688 6740 6742
spec 4263 6662 4264
subst 6715 6717 6689 6743 6744
refl 6711
law 6746
subst 6714 6710 6689 6745 6747
+ 6665 1
= 6749 6728
spec 4726 3143 4727
spec 6750 6663 6751
subst 6687 6711 6690 6748 6752
subst 6687 6690 6679 6709 6753
refl 6683
law 6755
subst 6686 6682 6679 6754 6756
+ 6666 1
+ 3204 6749
= 6758 6759
spec 4751 6661 4752
spec 6760 6663 6761
subst 6678 6683 6680 6757 6762
subst 6678 6680 5910 6681 6763
refl 6674
law 6765
subst 6677 6673 5910 6764 6766
+ 6667 1
+ 3141 6758
= 6768 6769
spec 4801 6662 4802
spec 6770 6663 6771
subst 6672 6674 5911 6767 6772
* 51 6663
+ 6774 6774
* 51 6667
+ 6776 6776
= 6777 1
+ 6663 6774
+ 6667 6776
= 6780 6768
= 6776 1
* 51 6662
+ 5320 6783
* 51 6666
+ 5323 6785
= 6786 1
+ 935 6783
+ 3141 6785
= 6789 3276
= 6785 1
* 51 3140
* 51 6661
+ 6792 6793
* 51 3204
* 51 6665
+ 6795 6796
= 6797 1
+ 3140 6793
+ 3204 6796
= 6800 3582
= 6796 1
+ 5323 5360
+ 5360 5363
= 6804 1
+ 3141 5360
+ 3143 5363
= 6807 3280
refl 6806
law 6809
subst 6808 5360 3143 5384 6810
= 6804 6504
spec 56 3141 1180
refl 6803
law 6814
subst 6812 5323 3141 6813 6815
subst 6805 6806 6661 6811 6816
* 51 3280
+ 5360 55
= 6818 6819
spec 2287 3141 2288
spec 6820 3143 6821
subst 6802 6803 6661 6817 6822
refl 6799
law 6824
subst 6801 6793 6661 6823 6825
+ 1 6796
= 6797 6827
spec 56 3140 1180
refl 6794
law 6830
subst 6828 6792 3140 6829 6831
subst 6798 6799 6662 6826 6832
* 51 3582
+ 6795 55
= 6834 6835
spec 2287 3140 2288
spec 6836 6661 6837
subst 6791 6794 6662 6833 6838
refl 6788
law 6840
subst 6790 6783 6662 6839 6841
+ 1 6785
= 6786 6843
refl 6784
law 6845
subst 6844 5320 935 5443 6846
subst 6787 6788 6663 6842 6847
spec 5450 6662 5451
subst 6782 6784 6663 6848 6849
refl 6779
law 6851
subst 6781 6774 6663 6850 6852
+ 1 6776
= 6777 6854
refl 6775
law 6856
subst 6855 6774 6663 6850 6857
subst 6778 6779 6670 6853 6858
spec 1919 6663 1925
subst 6669 6775 6670 6859 6860
subst 6669 6670 5911 6773 6861
* 1205 3078
* 1205 3102
= 6864 1917
= 3102 1
+ 117 297
* 6867 617
* 2617 6867
= 6869 1
+ 935 3141
+ 3140 3143
+ 6871 6872
+ 3204 3206
+ 6661 6874
= 6875 1
+ 3141 6872
+ 935 6877
+ 3143 6874
+ 3141 6879
= 6880 3276
spec 6702 3143 6703
refl 6878
law 6883
subst 6881 6877 6662 6882 6884
+ 6661 1
= 6886 3785
spec 4801 3141 4802
spec 6887 6872 6888
subst 6876 6878 6663 6885 6889
* 117 617
* 297 617
+ 6891 6892
* 132 6867
* 748 6867
+ 6894 6895
= 6896 1
+ 6871 6892
+ 6661 6895
= 6899 6886
= 6895 1
* 297 17
+ 6902 1123
* 748 117
+ 6904 2071
= 6905 1
+ 3140 1123
+ 3204 2071
= 6908 3582
refl 6907
law 6910
subst 6909 1123 3143 5825 6911
= 6905 6593
spec 5823 17 5824
refl 6903
law 6915
subst 6913 6902 3140 6914 6916
subst 6906 6907 6872 6912 6917
* 748 118
+ 6904 751
= 6919 6920
spec 5837 17 5838
spec 6921 132 6922
subst 6901 6903 6872 6918 6923
refl 6898
law 6925
subst 6900 6892 6872 6924 6926
+ 1 6895
= 6896 6928
= 6894 1
+ 495 3141
+ 553 3143
+ 1 3143
= 6932 6933
refl 6931
law 6935
subst 6934 495 935 5743 6936
spec 5749 132 5755
subst 6930 6931 6871 6937 6938
refl 6893
law 6940
subst 6929 6891 6871 6939 6941
subst 6897 6898 6873 6927 6942
* 2617 1
+ 333 751
= 6944 6945
+ 297 5
* 6947 1
+ 300 59
= 6948 6949
all 6950
spec 80 117 1180
spec 6951 297 6952
spec 6946 617 6953
subst 6870 6893 6873 6943 6954
subst 6870 6873 6663 6890 6955
* 6867 138
* 2617 1134
= 6958 6944
spec 6631 17 6632
refl 6957
law 6961
subst 6959 138 617 6960 6962
* 1 1134
= 3102 6964
spec 2768 117 2769
refl 3078
law 6967
subst 6965 1134 6867 6966 6968
subst 6866 6957 6868 6963 6969
subst 6866 6868 6663 6956 6970
refl 6863
law 6972
subst 6865 3078 6663 6971 6973
* 1 3102
= 3103 6975
refl 3079
law 6977
subst 6976 241 1205 1285 6978
subst 6660 6863 6664 6974 6979
subst 6660 6664 5911 6862 6980
refl 3082
law 6982
subst 6659 3079 5911 6981 6983
subst 5905 6356 5918 6657 6984
subst 5905 5918 3192 6355 6985
refl 3084
law 6987
subst 5904 3082 3192 6986 6988
subst 3177 4837 3203 5903 6989
subst 3177 3203 3174 4836 6990
subst 3176 3084 3174 6991 6988
+ 1353 3144
+ 1353 6993
+ 3142 6994
+ 3142 6995
+ 3141 6996
+ 3141 6997
+ 1316 6998
+ 1316 6999
+ 3140 7000
+ 3140 7001
+ 933 7002
+ 933 7003
+ 1032 7004
+ 1032 7005
+ 3143 3180
+ 3143 7007
+ 3143 7008
+ 3143 7009
+ 935 7010
+ 935 7011
+ 935 7012
+ 935 7013
+ 935 7014
+ 935 7015
+ 935 7016
+ 935 7017
+ 7006 7018
+ 1355 3223
+ 1355 7020
+ 3205 7021
+ 3205 7022
+ 3143 7023
+ 3143 7024
+ 1353 7025
+ 1353 7026
+ 3204 7027
+ 3204 7028
+ 3142 7029
+ 3142 7030
+ 1316 7031
+ 1316 7032
+ 3206 3209
+ 3206 7034
+ 3206 7035
+ 3206 7036
+ 3141 7037
+ 3141 7038
+ 3141 7039
+ 3141 7040
+ 3141 7041
+ 3141 7042
+ 3141 7043
+ 3141 7044
+ 7033 7045
= 7046 1
+ 7005 7018
+ 1032 7048
+ 7032 7045
+ 1316 7050
= 7051 1450
= 7050 1
+ 7004 7018
+ 1032 7054
+ 7031 7045
+ 1316 7056
= 7057 1450
= 7056 1
+ 935 3373
+ 935 7060
+ 935 7061
+ 935 7062
+ 933 7063
+ 3141 3380
+ 3141 7065
+ 3141 7066
+ 3141 7067
+ 3142 7068
= 7069 1
+ 933 7062
+ 935 7071
+ 3142 7067
+ 3141 7073
= 7074 3276
= 7073 1
+ 933 7061
+ 935 7077
+ 3142 7066
+ 3141 7079
= 7080 3276
= 7079 1
+ 933 7060
+ 935 7083
+ 3142 7065
+ 3141 7085
= 7086 3276
= 7085 1
+ 935 3391
+ 3141 3393
= 7090 3276
refl 7089
law 7092
subst 7091 3391 3168 3440 7093
spec 3417 3373 3424
subst 7088 7089 3169 7094 7095
refl 7084
law 7097
subst 7087 7083 3169 7096 7098
spec 3417 7060 3424
subst 7082 7084 3170 7099 7100
refl 7078
law 7102
subst 7081 7077 3170 7101 7103
spec 3417 7061 3424
subst 7076 7078 3171 7104 7105
refl 7072
law 7107
subst 7075 7071 3171 7106 7108
spec 3417 7062 3424
subst 7070 7072 3172 7109 7110
+ 7003 7018
+ 933 7112
+ 7030 7045
+ 3142 7114
= 7115 3415
= 7114 1
+ 935 3464
+ 935 7118
+ 935 7119
+ 935 7120
+ 933 7121
+ 3141 3471
+ 3141 7123
+ 3141 7124
+ 3141 7125
+ 3142 7126
= 7127 1
+ 933 7120
+ 935 7129
+ 3142 7125
+ 3141 7131
= 7132 3276
= 7131 1
+ 933 7119
+ 935 7135
+ 3142 7124
+ 3141 7137
= 7138 3276
= 7137 1
+ 933 7118
+ 935 7141
+ 3142 7123
+ 3141 7143
= 7144 3276
= 7143 1
+ 935 3482
+ 3141 3484
= 7148 3276
refl 7147
law 7150
subst 7149 3482 3373 3520 7151
spec 3417 3464 3424
subst 7146 7147 7060 7152 7153
refl 7142
law 7155
subst 7145 7141 7060 7154 7156
spec 3417 7118 3424
subst 7140 7142 7061 7157 7158
refl 7136
law 7160
subst 7139 7135 7061 7159 7161
spec 3417 7119 3424
subst 7134 7136 7062 7162 7163
refl 7130
law 7165
subst 7133 7129 7062 7164 7166
spec 3417 7120 3424
subst 7128 7130 7063 7167 7168
+ 7002 7018
+ 933 7170
+ 7029 7045
+ 3142 7172
= 7173 3415
= 7172 1
+ 935 3540
+ 935 7176
+ 935 7177
+ 935 7178
+ 3140 7179
+ 3141 3547
+ 3141 7181
+ 3141 7182
+ 3141 7183
+ 3204 7184
= 7185 1
+ 3140 7178
+ 935 7187
+ 3204 7183
+ 3141 7189
= 7190 3276
= 7189 1
+ 3140 7177
+ 935 7193
+ 3204 7182
+ 3141 7195
= 7196 3276
= 7195 1
+ 3140 7176
+ 935 7199
+ 3204 7181
+ 3141 7201
= 7202 3276
= 7201 1
+ 935 3558
+ 3141 3560
= 7206 3276
refl 7205
law 7208
subst 7207 3558 3464 3608 7209
spec 3584 3540 3592
subst 7204 7205 7118 7210 7211
refl 7200
law 7213
subst 7203 7199 7118 7212 7214
spec 3584 7176 3592
subst 7198 7200 7119 7215 7216
refl 7194
law 7218
subst 7197 7193 7119 7217 7219
spec 3584 7177 3592
subst 7192 7194 7120 7220 7221
refl 7188
law 7223
subst 7191 7187 7120 7222 7224
spec 3584 7178 3592
subst 7186 7188 7121 7225 7226
+ 7001 7018
+ 3140 7228
+ 7028 7045
+ 3204 7230
= 7231 3582
= 7230 1
+ 935 3632
+ 935 7234
+ 935 7235
+ 935 7236
+ 3140 7237
+ 3141 3639
+ 3141 7239
+ 3141 7240
+ 3141 7241
+ 3204 7242
= 7243 1
+ 3140 7236
+ 935 7245
+ 3204 7241
+ 3141 7247
= 7248 3276
= 7247 1
+ 3140 7235
+ 935 7251
+ 3204 7240
+ 3141 7253
= 7254 3276
= 7253 1
+ 3140 7234
+ 935 7257
+ 3204 7239
+ 3141 7259
= 7260 3276
= 7259 1
+ 935 3650
+ 3141 3652
= 7264 3276
refl 7263
law 7266
subst 7265 3650 3540 3688 7267
spec 3584 3632 3592
subst 7262 7263 7176 7268 7269
refl 7258
law 7271
subst 7261 7257 7176 7270 7272
spec 3584 7234 3592
subst 7256 7258 7177 7273 7274
refl 7252
law 7276
subst 7255 7251 7177 7275 7277
spec 3584 7235 3592
subst 7250 7252 7178 7278 7279
refl 7246
law 7281
subst 7249 7245 7178 7280 7282
spec 3584 7236 3592
subst 7244 7246 7179 7283 7284
+ 7000 7018
+ 3140 7286
+ 7027 7045
+ 3204 7288
= 7289 3582
= 7288 1
+ 935 3159
+ 935 7292
+ 935 7293
+ 935 7294
+ 935 7295
+ 935 7296
+ 935 7297
+ 935 7298
+ 1316 7299
+ 3141 3253
+ 3141 7301
+ 3141 7302
+ 3141 7303
+ 3141 7304
+ 3141 7305
+ 3141 7306
+ 3141 7307
+ 1353 7308
= 7309 1
+ 1316 7298
+ 935 7311
+ 1353 7307
+ 3141 7313
= 7314 3276
= 7313 1
+ 1316 7297
+ 935 7317
+ 1353 7306
+ 3141 7319
= 7320 3276
= 7319 1
+ 1316 7296
+ 935 7323
+ 1353 7305
+ 3141 7325
= 7326 3276
= 7325 1
+ 1316 7295
+ 935 7329
+ 1353 7304
+ 3141 7331
= 7332 3276
= 7331 1
+ 1316 7294
+ 935 7335
+ 1353 7303
+ 3141 7337
= 7338 3276
= 7337 1
+ 1316 7293
+ 935 7341
+ 1353 7302
+ 3141 7343
= 7344 3276
= 7343 1
+ 1316 7292
+ 935 7347
+ 1353 7301
+ 3141 7349
= 7350 3276
spec 4907 3159 4913
refl 7348
law 7353
subst 7351 7347 3629 7352 7354
spec 4907 7292 4913
subst 7346 7348 3630 7355 7356
refl 7342
law 7358
subst 7345 7341 3630 7357 7359
spec 4907 7293 4913
subst 7340 7342 3631 7360 7361
refl 7336
law 7363
subst 7339 7335 3631 7362 7364
spec 4907 7294 4913
subst 7334 7336 3632 7365 7366
refl 7330
law 7368
subst 7333 7329 3632 7367 7369
spec 4907 7295 4913
subst 7328 7330 7234 7370 7371
refl 7324
law 7373
subst 7327 7323 7234 7372 7374
spec 4907 7296 4913
subst 7322 7324 7235 7375 7376
refl 7318
law 7378
subst 7321 7317 7235 7377 7379
spec 4907 7297 4913
subst 7316 7318 7236 7380 7381
refl 7312
law 7383
subst 7315 7311 7236 7382 7384
spec 4907 7298 4913
subst 7310 7312 7237 7385 7386
+ 6999 7018
+ 1316 7388
+ 7026 7045
+ 1353 7390
= 7391 1651
= 7390 1
+ 935 3158
+ 935 7394
+ 935 7395
+ 935 7396
+ 935 7397
+ 935 7398
+ 935 7399
+ 935 7400
+ 1316 7401
+ 3141 3252
+ 3141 7403
+ 3141 7404
+ 3141 7405
+ 3141 7406
+ 3141 7407
+ 3141 7408
+ 3141 7409
+ 1353 7410
= 7411 1
+ 1316 7400
+ 935 7413
+ 1353 7409
+ 3141 7415
= 7416 3276
= 7415 1
+ 1316 7399
+ 935 7419
+ 1353 7408
+ 3141 7421
= 7422 3276
= 7421 1
+ 1316 7398
+ 935 7425
+ 1353 7407
+ 3141 7427
= 7428 3276
= 7427 1
+ 1316 7397
+ 935 7431
+ 1353 7406
+ 3141 7433
= 7434 3276
= 7433 1
+ 1316 7396
+ 935 7437
+ 1353 7405
+ 3141 7439
= 7440 3276
= 7439 1
+ 1316 7395
+ 935 7443
+ 1353 7404
+ 3141 7445
= 7446 3276
= 7445 1
+ 1316 7394
+ 935 7449
+ 1353 7403
+ 3141 7451
= 7452 3276
spec 4907 3158 4913
refl 7450
law 7455
subst 7453 7449 7292 7454 7456
spec 4907 7394 4913
subst 7448 7450 7293 7457 7458
refl 7444
law 7460
subst 7447 7443 7293 7459 7461
spec 4907 7395 4913
subst 7442 7444 7294 7462 7463
refl 7438
law 7465
subst 7441 7437 7294 7464 7466
spec 4907 7396 4913
subst 7436 7438 7295 7467 7468
refl 7432
law 7470
subst 7435 7431 7295 7469 7471
spec 4907 7397 4913
subst 7430 7432 7296 7472 7473
refl 7426
law 7475
subst 7429 7425 7296 7474 7476
spec 4907 7398 4913
subst 7424 7426 7297 7477 7478
refl 7420
law 7480
subst 7423 7419 7297 7479 7481
spec 4907 7399 4913
subst 7418 7420 7298 7482 7483
refl 7414
law 7485
subst 7417 7413 7298 7484 7486
spec 4907 7400 4913
subst 7412 7414 7299 7487 7488
+ 6998 7018
+ 1316 7490
+ 7025 7045
+ 1353 7492
= 7493 1651
= 7492 1
+ 935 3157
+ 935 7496
+ 935 7497
+ 935 7498
+ 935 7499
+ 935 7500
+ 935 7501
+ 935 7502
+ 3141 7503
+ 3141 3251
+ 3141 7505
+ 3141 7506
+ 3141 7507
+ 3141 7508
+ 3141 7509
+ 3141 7510
+ 3141 7511
+ 3143 7512
= 7513 1
+ 3141 7502
+ 935 7515
+ 3143 7511
+ 3141 7517
= 7518 3276
= 7517 1
+ 3141 7501
+ 935 7521
+ 3143 7510
+ 3141 7523
= 7524 3276
= 7523 1
+ 3141 7500
+ 935 7527
+ 3143 7509
+ 3141 7529
= 7530 3276
= 7529 1
+ 3141 7499
+ 935 7533
+ 3143 7508
+ 3141 7535
= 7536 3276
= 7535 1
+ 3141 7498
+ 935 7539
+ 3143 7507
+ 3141 7541
= 7542 3276
= 7541 1
+ 3141 7497
+ 935 7545
+ 3143 7506
+ 3141 7547
= 7548 3276
= 7547 1
+ 3141 7496
+ 935 7551
+ 3143 7505
+ 3141 7553
= 7554 3276
spec 3786 3157 3787
refl 7552
law 7557
subst 7555 7551 7394 7556 7558
spec 3786 7496 3787
subst 7550 7552 7395 7559 7560
refl 7546
law 7562
subst 7549 7545 7395 7561 7563
spec 3786 7497 3787
subst 7544 7546 7396 7564 7565
refl 7540
law 7567
subst 7543 7539 7396 7566 7568
spec 3786 7498 3787
subst 7538 7540 7397 7569 7570
refl 7534
law 7572
subst 7537 7533 7397 7571 7573
spec 3786 7499 3787
subst 7532 7534 7398 7574 7575
refl 7528
law 7577
subst 7531 7527 7398 7576 7578
spec 3786 7500 3787
subst 7526 7528 7399 7579 7580
refl 7522
law 7582
subst 7525 7521 7399 7581 7583
spec 3786 7501 3787
subst 7520 7522 7400 7584 7585
refl 7516
law 7587
subst 7519 7515 7400 7586 7588
spec 3786 7502 3787
subst 7514 7516 7401 7589 7590
+ 6997 7018
+ 3141 7592
+ 7024 7045
+ 3143 7594
= 7595 3280
= 7594 1
+ 935 3156
+ 935 7598
+ 935 7599
+ 935 7600
+ 935 7601
+ 935 7602
+ 935 7603
+ 935 7604
+ 3141 7605
+ 3141 3250
+ 3141 7607
+ 3141 7608
+ 3141 7609
+ 3141 7610
+ 3141 7611
+ 3141 7612
+ 3141 7613
+ 3143 7614
= 7615 1
+ 3141 7604
+ 935 7617
+ 3143 7613
+ 3141 7619
= 7620 3276
= 7619 1
+ 3141 7603
+ 935 7623
+ 3143 7612
+ 3141 7625
= 7626 3276
= 7625 1
+ 3141 7602
+ 935 7629
+ 3143 7611
+ 3141 7631
= 7632 3276
= 7631 1
+ 3141 7601
+ 935 7635
+ 3143 7610
+ 3141 7637
= 7638 3276
= 7637 1
+ 3141 7600
+ 935 7641
+ 3143 7609
+ 3141 7643
= 7644 3276
= 7643 1
+ 3141 7599
+ 935 7647
+ 3143 7608
+ 3141 7649
= 7650 3276
= 7649 1
+ 3141 7598
+ 935 7653
+ 3143 7607
+ 3141 7655
= 7656 3276
spec 3786 3156 3787
refl 7654
law 7659
subst 7657 7653 7496 7658 7660
spec 3786 7598 3787
subst 7652 7654 7497 7661 7662
refl 7648
law 7664
subst 7651 7647 7497 7663 7665
spec 3786 7599 3787
subst 7646 7648 7498 7666 7667
refl 7642
law 7669
subst 7645 7641 7498 7668 7670
spec 3786 7600 3787
subst 7640 7642 7499 7671 7672
refl 7636
law 7674
subst 7639 7635 7499 7673 7675
spec 3786 7601 3787
subst 7634 7636 7500 7676 7677
refl 7630
law 7679
subst 7633 7629 7500 7678 7680
spec 3786 7602 3787
subst 7628 7630 7501 7681 7682
refl 7624
law 7684
subst 7627 7623 7501 7683 7685
spec 3786 7603 3787
subst 7622 7624 7502 7686 7687
refl 7618
law 7689
subst 7621 7617 7502 7688 7690
spec 3786 7604 3787
subst 7616 7618 7503 7691 7692
+ 6996 7018
+ 3141 7694
+ 7023 7045
+ 3143 7696
= 7697 3280
= 7696 1
+ 935 3155
+ 935 7700
+ 935 7701
+ 935 7702
+ 935 7703
+ 935 7704
+ 935 7705
+ 935 7706
+ 3142 7707
+ 3141 3249
+ 3141 7709
+ 3141 7710
+ 3141 7711
+ 3141 7712
+ 3141 7713
+ 3141 7714
+ 3141 7715
+ 3205 7716
= 7717 1
+ 3142 7706
+ 935 7719
+ 3205 7715
+ 3141 7721
= 7722 3276
= 7721 1
+ 3142 7705
+ 935 7725
+ 3205 7714
+ 3141 7727
= 7728 3276
= 7727 1
+ 3142 7704
+ 935 7731
+ 3205 7713
+ 3141 7733
= 7734 3276
= 7733 1
+ 3142 7703
+ 935 7737
+ 3205 7712
+ 3141 7739
= 7740 3276
= 7739 1
+ 3142 7702
+ 935 7743
+ 3205 7711
+ 3141 7745
= 7746 3276
= 7745 1
+ 3142 7701
+ 935 7749
+ 3205 7710
+ 3141 7751
= 7752 3276
= 7751 1
+ 3142 7700
+ 935 7755
+ 3205 7709
+ 3141 7757
= 7758 3276
spec 4009 3155 4010
refl 7756
law 7761
subst 7759 7755 7598 7760 7762
spec 4009 7700 4010
subst 7754 7756 7599 7763 7764
refl 7750
law 7766
subst 7753 7749 7599 7765 7767
spec 4009 7701 4010
subst 7748 7750 7600 7768 7769
refl 7744
law 7771
subst 7747 7743 7600 7770 7772
spec 4009 7702 4010
subst 7742 7744 7601 7773 7774
refl 7738
law 7776
subst 7741 7737 7601 7775 7777
spec 4009 7703 4010
subst 7736 7738 7602 7778 7779
refl 7732
law 7781
subst 7735 7731 7602 7780 7782
spec 4009 7704 4010
subst 7730 7732 7603 7783 7784
refl 7726
law 7786
subst 7729 7725 7603 7785 7787
spec 4009 7705 4010
subst 7724 7726 7604 7788 7789
refl 7720
law 7791
subst 7723 7719 7604 7790 7792
spec 4009 7706 4010
subst 7718 7720 7605 7793 7794
+ 6995 7018
+ 3142 7796
+ 7022 7045
+ 3205 7798
= 7799 3419
= 7798 1
+ 935 3154
+ 935 7802
+ 935 7803
+ 935 7804
+ 935 7805
+ 935 7806
+ 935 7807
+ 935 7808
+ 3142 7809
+ 3141 3248
+ 3141 7811
+ 3141 7812
+ 3141 7813
+ 3141 7814
+ 3141 7815
+ 3141 7816
+ 3141 7817
+ 3205 7818
= 7819 1
+ 3142 7808
+ 935 7821
+ 3205 7817
+ 3141 7823
= 7824 3276
= 7823 1
+ 3142 7807
+ 935 7827
+ 3205 7816
+ 3141 7829
= 7830 3276
= 7829 1
+ 3142 7806
+ 935 7833
+ 3205 7815
+ 3141 7835
= 7836 3276
= 7835 1
+ 3142 7805
+ 935 7839
+ 3205 7814
+ 3141 7841
= 7842 3276
= 7841 1
+ 3142 7804
+ 935 7845
+ 3205 7813
+ 3141 7847
= 7848 3276
= 7847 1
+ 3142 7803
+ 935 7851
+ 3205 7812
+ 3141 7853
= 7854 3276
= 7853 1
+ 3142 7802
+ 935 7857
+ 3205 7811
+ 3141 7859
= 7860 3276
spec 4009 3154 4010
refl 7858
law 7863
subst 7861 7857 7700 7862 7864
spec 4009 7802 4010
subst 7856 7858 7701 7865 7866
refl 7852
law 7868
subst 7855 7851 7701 7867 7869
spec 4009 7803 4010
subst 7850 7852 7702 7870 7871
refl 7846
law 7873
subst 7849 7845 7702 7872 7874
spec 4009 7804 4010
subst 7844 7846 7703 7875 7876
refl 7840
law 7878
subst 7843 7839 7703 7877 7879
spec 4009 7805 4010
subst 7838 7840 7704 7880 7881
refl 7834
law 7883
subst 7837 7833 7704 7882 7884
spec 4009 7806 4010
subst 7832 7834 7705 7885 7886
refl 7828
law 7888
subst 7831 7827 7705 7887 7889
spec 4009 7807 4010
subst 7826 7828 7706 7890 7891
refl 7822
law 7893
subst 7825 7821 7706 7892 7894
spec 4009 7808 4010
subst 7820 7822 7707 7895 7896
+ 6994 7018
+ 3142 7898
+ 7021 7045
+ 3205 7900
= 7901 3419
= 7900 1
+ 935 3153
+ 935 7904
+ 935 7905
+ 935 7906
+ 935 7907
+ 935 7908
+ 935 7909
+ 935 7910
+ 1353 7911
+ 3141 3247
+ 3141 7913
+ 3141 7914
+ 3141 7915
+ 3141 7916
+ 3141 7917
+ 3141 7918
+ 3141 7919
+ 1355 7920
= 7921 1
+ 1353 7910
+ 935 7923
+ 1355 7919
+ 3141 7925
= 7926 3276
= 7925 1
+ 1353 7909
+ 935 7929
+ 1355 7918
+ 3141 7931
= 7932 3276
= 7931 1
+ 1353 7908
+ 935 7935
+ 1355 7917
+ 3141 7937
= 7938 3276
= 7937 1
+ 1353 7907
+ 935 7941
+ 1355 7916
+ 3141 7943
= 7944 3276
= 7943 1
+ 1353 7906
+ 935 7947
+ 1355 7915
+ 3141 7949
= 7950 3276
= 7949 1
+ 1353 7905
+ 935 7953
+ 1355 7914
+ 3141 7955
= 7956 3276
= 7955 1
+ 1353 7904
+ 935 7959
+ 1355 7913
+ 3141 7961
= 7962 3276
spec 4979 3153 4980
refl 7960
law 7965
subst 7963 7959 7802 7964 7966
spec 4979 7904 4980
subst 7958 7960 7803 7967 7968
refl 7954
law 7970
subst 7957 7953 7803 7969 7971
spec 4979 7905 4980
subst 7952 7954 7804 7972 7973
refl 7948
law 7975
subst 7951 7947 7804 7974 7976
spec 4979 7906 4980
subst 7946 7948 7805 7977 7978
refl 7942
law 7980
subst 7945 7941 7805 7979 7981
spec 4979 7907 4980
subst 7940 7942 7806 7982 7983
refl 7936
law 7985
subst 7939 7935 7806 7984 7986
spec 4979 7908 4980
subst 7934 7936 7807 7987 7988
refl 7930
law 7990
subst 7933 7929 7807 7989 7991
spec 4979 7909 4980
subst 7928 7930 7808 7992 7993
refl 7924
law 7995
subst 7927 7923 7808 7994 7996
spec 4979 7910 4980
subst 7922 7924 7809 7997 7998
+ 6993 7018
+ 1353 8000
+ 7020 7045
+ 1355 8002
= 8003 4225
= 8002 1
+ 935 3152
+ 935 8006
+ 935 8007
+ 935 8008
+ 935 8009
+ 935 8010
+ 935 8011
+ 935 8012
+ 1353 8013
+ 3141 3246
+ 3141 8015
+ 3141 8016
+ 3141 8017
+ 3141 8018
+ 3141 8019
+ 3141 8020
+ 3141 8021
+ 1355 8022
= 8023 1
+ 1353 8012
+ 935 8025
+ 1355 8021
+ 3141 8027
= 8028 3276
= 8027 1
+ 1353 8011
+ 935 8031
+ 1355 8020
+ 3141 8033
= 8034 3276
= 8033 1
+ 1353 8010
+ 935 8037
+ 1355 8019
+ 3141 8039
= 8040 3276
= 8039 1
+ 1353 8009
+ 935 8043
+ 1355 8018
+ 3141 8045
= 8046 3276
= 8045 1
+ 1353 8008
+ 935 8049
+ 1355 8017
+ 3141 8051
= 8052 3276
= 8051 1
+ 1353 8007
+ 935 8055
+ 1355 8016
+ 3141 8057
= 8058 3276
= 8057 1
+ 1353 8006
+ 935 8061
+ 1355 8015
+ 3141 8063
= 8064 3276
spec 4979 3152 4980
refl 8062
law 8067
subst 8065 8061 7904 8066 8068
spec 4979 8006 4980
subst 8060 8062 7905 8069 8070
refl 8056
law 8072
subst 8059 8055 7905 8071 8073
spec 4979 8007 4980
subst 8054 8056 7906 8074 8075
refl 8050
law 8077
subst 8053 8049 7906 8076 8078
spec 4979 8008 4980
subst 8048 8050 7907 8079 8080
refl 8044
law 8082
subst 8047 8043 7907 8081 8083
spec 4979 8009 4980
subst 8042 8044 7908 8084 8085
refl 8038
law 8087
subst 8041 8037 7908 8086 8088
spec 4979 8010 4980
subst 8036 8038 7909 8089 8090
refl 8032
law 8092
subst 8035 8031 7909 8091 8093
spec 4979 8011 4980
subst 8030 8032 7910 8094 8095
refl 8026
law 8097
subst 8029 8025 7910 8096 8098
spec 4979 8012 4980
subst 8024 8026 7911 8099 8100
+ 3144 7018
+ 1353 8102
+ 3223 7045
+ 1355 8104
= 8105 4225
= 8104 1
+ 3143 4842
+ 3143 8108
+ 3143 8109
+ 3143 8110
+ 3143 8111
+ 3143 8112
+ 935 8113
+ 935 8114
+ 935 8115
+ 935 8116
+ 935 8117
+ 935 8118
+ 935 8119
+ 935 8120
+ 1355 8121
+ 3206 4850
+ 3206 8123
+ 3206 8124
+ 3206 8125
+ 3206 8126
+ 3206 8127
+ 3141 8128
+ 3141 8129
+ 3141 8130
+ 3141 8131
+ 3141 8132
+ 3141 8133
+ 3141 8134
+ 3141 8135
+ 3222 8136
= 8137 1
+ 1355 8120
+ 935 8139
+ 3222 8135
+ 3141 8141
= 8142 3276
= 8141 1
+ 1355 8119
+ 935 8145
+ 3222 8134
+ 3141 8147
= 8148 3276
= 8147 1
+ 1355 8118
+ 935 8151
+ 3222 8133
+ 3141 8153
= 8154 3276
= 8153 1
+ 1355 8117
+ 935 8157
+ 3222 8132
+ 3141 8159
= 8160 3276
= 8159 1
+ 1355 8116
+ 935 8163
+ 3222 8131
+ 3141 8165
= 8166 3276
= 8165 1
+ 1355 8115
+ 935 8169
+ 3222 8130
+ 3141 8171
= 8172 3276
= 8171 1
+ 1355 8114
+ 935 8175
+ 3222 8129
+ 3141 8177
= 8178 3276
= 8177 1
+ 1355 8113
+ 935 8181
+ 3222 8128
+ 3141 8183
= 8184 3276
= 8183 1
+ 1355 8112
+ 3143 8187
+ 3222 8127
+ 3206 8189
= 8190 3769
= 8189 1
+ 1355 8111
+ 3143 8193
+ 3222 8126
+ 3206 8195
= 8196 3769
= 8195 1
+ 1355 8110
+ 3143 8199
+ 3222 8125
+ 3206 8201
= 8202 3769
= 8201 1
+ 1355 8109
+ 3143 8205
+ 3222 8124
+ 3206 8207
= 8208 3769
= 8207 1
+ 1355 8108
+ 3143 8211
+ 3222 8123
+ 3206 8213
= 8214 3769
= 8213 1
+ 3143 5153
+ 3206 5155
= 8218 3769
refl 8217
law 8220
subst 8219 5153 3146 5180 8221
spec 5166 4842 5174
subst 8216 8217 3147 8222 8223
refl 8212
law 8225
subst 8215 8211 3147 8224 8226
spec 5166 8108 5174
subst 8210 8212 3148 8227 8228
refl 8206
law 8230
subst 8209 8205 3148 8229 8231
spec 5166 8109 5174
subst 8204 8206 3149 8232 8233
refl 8200
law 8235
subst 8203 8199 3149 8234 8236
spec 5166 8110 5174
subst 8198 8200 3150 8237 8238
refl 8194
law 8240
subst 8197 8193 3150 8239 8241
spec 5166 8111 5174
subst 8192 8194 3151 8242 8243
refl 8188
law 8245
subst 8191 8187 3151 8244 8246
spec 5166 8112 5174
subst 8186 8188 3152 8247 8248
refl 8182
law 8250
subst 8185 8181 3152 8249 8251
spec 5204 8113 5205
subst 8180 8182 8006 8252 8253
refl 8176
law 8255
subst 8179 8175 8006 8254 8256
spec 5204 8114 5205
subst 8174 8176 8007 8257 8258
refl 8170
law 8260
subst 8173 8169 8007 8259 8261
spec 5204 8115 5205
subst 8168 8170 8008 8262 8263
refl 8164
law 8265
subst 8167 8163 8008 8264 8266
spec 5204 8116 5205
subst 8162 8164 8009 8267 8268
refl 8158
law 8270
subst 8161 8157 8009 8269 8271
spec 5204 8117 5205
subst 8156 8158 8010 8272 8273
refl 8152
law 8275
subst 8155 8151 8010 8274 8276
spec 5204 8118 5205
subst 8150 8152 8011 8277 8278
refl 8146
law 8280
subst 8149 8145 8011 8279 8281
spec 5204 8119 5205
subst 8144 8146 8012 8282 8283
refl 8140
law 8285
subst 8143 8139 8012 8284 8286
spec 5204 8120 5205
subst 8138 8140 8013 8287 8288
+ 1355 7018
+ 1355 8290
+ 3222 7045
+ 3222 8292
= 8293 4967
= 8292 1
+ 1355 7017
+ 935 8296
+ 3222 7044
+ 3141 8298
= 8299 3276
= 8298 1
+ 1355 7016
+ 935 8302
+ 3222 7043
+ 3141 8304
= 8305 3276
= 8304 1
+ 1355 7015
+ 935 8308
+ 3222 7042
+ 3141 8310
= 8311 3276
= 8310 1
+ 1355 7014
+ 935 8314
+ 3222 7041
+ 3141 8316
= 8317 3276
= 8316 1
+ 1355 7013
+ 935 8320
+ 3222 7040
+ 3141 8322
= 8323 3276
= 8322 1
+ 1355 7012
+ 935 8326
+ 3222 7039
+ 3141 8328
= 8329 3276
= 8328 1
+ 1355 7011
+ 935 8332
+ 3222 7038
+ 3141 8334
= 8335 3276
= 8334 1
+ 1355 7010
+ 935 8338
+ 3222 7037
+ 3141 8340
= 8341 3276
= 8340 1
+ 1355 7009
+ 3143 8344
+ 3222 7036
+ 3206 8346
= 8347 3769
= 8346 1
+ 1355 7008
+ 3143 8350
+ 3222 7035
+ 3206 8352
= 8353 3769
= 8352 1
+ 1355 7007
+ 3143 8356
+ 3222 7034
+ 3206 8358
= 8359 3769
= 8358 1
+ 1355 3180
+ 3143 8362
+ 3222 3209
+ 3206 8364
= 8365 3769
= 8364 1
+ 1355 3179
+ 3143 8368
+ 3222 3208
+ 3206 8370
= 8371 3769
= 8370 1
+ 1355 3178
+ 3143 8374
+ 3222 3207
+ 3206 8376
= 8377 3769
= 8376 1
+ 1355 3143
+ 3143 8380
+ 3222 3206
+ 3206 8382
= 8383 3769
spec 5674 3143 5675
refl 8381
law 8386
subst 8384 8380 4841 8385 8387
spec 5166 3143 5174
subst 8379 8381 4842 8388 8389
refl 8375
law 8391
subst 8378 8374 4842 8390 8392
spec 5166 3178 5174
subst 8373 8375 8108 8393 8394
refl 8369
law 8396
subst 8372 8368 8108 8395 8397
spec 5166 3179 5174
subst 8367 8369 8109 8398 8399
refl 8363
law 8401
subst 8366 8362 8109 8400 8402
spec 5166 3180 5174
subst 8361 8363 8110 8403 8404
refl 8357
law 8406
subst 8360 8356 8110 8405 8407
spec 5166 7007 5174
subst 8355 8357 8111 8408 8409
refl 8351
law 8411
subst 8354 8350 8111 8410 8412
spec 5166 7008 5174
subst 8349 8351 8112 8413 8414
refl 8345
law 8416
subst 8348 8344 8112 8415 8417
spec 5166 7009 5174
subst 8343 8345 8113 8418 8419
refl 8339
law 8421
subst 8342 8338 8113 8420 8422
spec 5204 7010 5205
subst 8337 8339 8114 8423 8424
refl 8333
law 8426
subst 8336 8332 8114 8425 8427
spec 5204 7011 5205
subst 8331 8333 8115 8428 8429
refl 8327
law 8431
subst 8330 8326 8115 8430 8432
spec 5204 7012 5205
subst 8325 8327 8116 8433 8434
refl 8321
law 8436
subst 8324 8320 8116 8435 8437
spec 5204 7013 5205
subst 8319 8321 8117 8438 8439
refl 8315
law 8441
subst 8318 8314 8117 8440 8442
spec 5204 7014 5205
subst 8313 8315 8118 8443 8444
refl 8309
law 8446
subst 8312 8308 8118 8445 8447
spec 5204 7015 5205
subst 8307 8309 8119 8448 8449
refl 8303
law 8451
subst 8306 8302 8119 8450 8452
spec 5204 7016 5205
subst 8301 8303 8120 8453 8454
refl 8297
law 8456
subst 8300 8296 8120 8455 8457
spec 5204 7017 5205
subst 8295 8297 8121 8458 8459
refl 8291
law 8461
subst 8294 8290 8121 8460 8462
+ 3223 1
+ 3222 4967
= 8464 8465
+ 5167 5
+ 8467 1
= 8468 5168
all 8469
spec 23 1355 1180
spec 8470 1355 8471
spec 8466 7018 8472
subst 8107 8291 8122 8463 8473
subst 8107 8122 8013 8289 8474
refl 8103
law 8476
subst 8106 8102 8013 8475 8477
+ 7020 1
+ 1355 8464
= 8479 8480
spec 5250 3144 5251
spec 8481 7018 8482
subst 8005 8103 8014 8478 8483
subst 8005 8014 7911 8101 8484
refl 8001
law 8486
subst 8004 8000 7911 8485 8487
+ 7021 1
+ 1355 8479
= 8489 8490
spec 5250 6993 5251
spec 8491 7018 8492
subst 7903 8001 7912 8488 8493
subst 7903 7912 7809 7999 8494
refl 7899
law 8496
subst 7902 7898 7809 8495 8497
+ 7022 1
+ 3205 8489
= 8499 8500
spec 4701 6994 4702
spec 8501 7018 8502
subst 7801 7899 7810 8498 8503
subst 7801 7810 7707 7897 8504
refl 7797
law 8506
subst 7800 7796 7707 8505 8507
+ 7023 1
+ 3205 8499
= 8509 8510
spec 4701 6995 4702
spec 8511 7018 8512
subst 7699 7797 7708 8508 8513
subst 7699 7708 7605 7795 8514
refl 7695
law 8516
subst 7698 7694 7605 8515 8517
+ 7024 1
+ 3143 8509
= 8519 8520
spec 4726 6996 4727
spec 8521 7018 8522
subst 7597 7695 7606 8518 8523
subst 7597 7606 7503 7693 8524
refl 7593
law 8526
subst 7596 7592 7503 8525 8527
+ 7025 1
+ 3143 8519
= 8529 8530
spec 4726 6997 4727
spec 8531 7018 8532
subst 7495 7593 7504 8528 8533
subst 7495 7504 7401 7591 8534
refl 7491
law 8536
subst 7494 7490 7401 8535 8537
+ 7026 1
+ 1353 8529
= 8539 8540
spec 5265 6998 5266
spec 8541 7018 8542
subst 7393 7491 7402 8538 8543
subst 7393 7402 7299 7489 8544
refl 7389
law 8546
subst 7392 7388 7299 8545 8547
+ 7027 1
+ 1353 8539
= 8549 8550
spec 5265 6999 5266
spec 8551 7018 8552
subst 7291 7389 7300 8548 8553
subst 7291 7300 7237 7387 8554
refl 7287
law 8556
subst 7290 7286 7237 8555 8557
+ 7028 1
+ 3204 8549
= 8559 8560
spec 4751 7000 4752
spec 8561 7018 8562
subst 7233 7287 7238 8558 8563
subst 7233 7238 7179 7285 8564
refl 7229
law 8566
subst 7232 7228 7179 8565 8567
+ 7029 1
+ 3204 8559
= 8569 8570
spec 4751 7001 4752
spec 8571 7018 8572
subst 7175 7229 7180 8568 8573
subst 7175 7180 7121 7227 8574
refl 7171
law 8576
subst 7174 7170 7121 8575 8577
+ 7030 1
+ 3142 8569
= 8579 8580
spec 4776 7002 4777
spec 8581 7018 8582
subst 7117 7171 7122 8578 8583
subst 7117 7122 7063 7169 8584
refl 7113
law 8586
subst 7116 7112 7063 8585 8587
+ 7031 1
+ 3142 8579
= 8589 8590
spec 4776 7003 4777
spec 8591 7018 8592
subst 7059 7113 7064 8588 8593
subst 7059 7064 3172 7111 8594
refl 7055
law 8596
subst 7058 7054 3172 8595 8597
+ 7032 1
+ 1316 8589
= 8599 8600
spec 1816 7004 1817
spec 8601 7018 8602
subst 7053 7055 3173 8598 8603
refl 7049
law 8605
subst 7052 7048 3173 8604 8606
+ 7033 1
+ 1316 8599
= 8608 8609
spec 1816 7005 1817
spec 8610 7018 8611
subst 7047 7049 3174 8607 8612
+ 7006 3134
+ 7033 3137
= 8615 8608
= 3137 1
+ 51 1207
+ 51 8618
+ 51 8619
+ 51 8620
+ 935 3143
* 8621 8622
+ 3141 3206
* 8621 8624
= 8625 1
+ 935 7009
+ 935 8627
+ 935 8628
+ 935 8629
+ 935 8630
+ 935 8631
+ 935 8632
+ 8622 8633
+ 3141 7036
+ 3141 8635
+ 3141 8636
+ 3141 8637
+ 3141 8638
+ 3141 8639
+ 3141 8640
+ 8624 8641
= 8642 1
+ 3143 8633
+ 935 8644
+ 3206 8641
+ 3141 8646
= 8647 3276
= 8646 1
+ 3143 8632
+ 935 8650
+ 3206 8640
+ 3141 8652
= 8653 3276
= 8652 1
+ 3143 8631
+ 935 8656
+ 3206 8639
+ 3141 8658
= 8659 3276
= 8658 1
+ 3143 8630
+ 935 8662
+ 3206 8638
+ 3141 8664
= 8665 3276
= 8664 1
+ 3143 8629
+ 935 8668
+ 3206 8637
+ 3141 8670
= 8671 3276
= 8670 1
+ 3143 8628
+ 935 8674
+ 3206 8636
+ 3141 8676
= 8677 3276
= 8676 1
+ 3143 8627
+ 935 8680
+ 3206 8635
+ 3141 8682
= 8683 3276
spec 4263 7009 4264
refl 8681
law 8686
subst 8684 8680 7011 8685 8687
spec 4263 8627 4264
subst 8679 8681 7012 8688 8689
refl 8675
law 8691
subst 8678 8674 7012 8690 8692
spec 4263 8628 4264
subst 8673 8675 7013 8693 8694
refl 8669
law 8696
subst 8672 8668 7013 8695 8697
spec 4263 8629 4264
subst 8667 8669 7014 8698 8699
refl 8663
law 8701
subst 8666 8662 7014 8700 8702
spec 4263 8630 4264
subst 8661 8663 7015 8703 8704
refl 8657
law 8706
subst 8660 8656 7015 8705 8707
spec 4263 8631 4264
subst 8655 8657 7016 8708 8709
refl 8651
law 8711
subst 8654 8650 7016 8710 8712
spec 4263 8632 4264
subst 8649 8651 7017 8713 8714
refl 8645
law 8716
subst 8648 8644 7017 8715 8717
+ 8624 1
= 8719 4262
spec 4801 3143 4802
spec 8720 8633 8721
subst 8643 8645 7018 8718 8722
* 51 8622
* 8620 8622
+ 8724 8725
* 51 8624
* 8620 8624
+ 8727 8728
= 8729 1
+ 8622 8725
+ 8624 8728
= 8732 8719
= 8728 1
+ 935 7008
+ 935 8735
+ 935 8736
+ 935 8737
+ 935 8738
+ 935 8739
+ 8622 8740
+ 3141 7035
+ 3141 8742
+ 3141 8743
+ 3141 8744
+ 3141 8745
+ 3141 8746
+ 8624 8747
= 8748 1
+ 3143 8740
+ 935 8750
+ 3206 8747
+ 3141 8752
= 8753 3276
= 8752 1
+ 3143 8739
+ 935 8756
+ 3206 8746
+ 3141 8758
= 8759 3276
= 8758 1
+ 3143 8738
+ 935 8762
+ 3206 8745
+ 3141 8764
= 8765 3276
= 8764 1
+ 3143 8737
+ 935 8768
+ 3206 8744
+ 3141 8770
= 8771 3276
= 8770 1
+ 3143 8736
+ 935 8774
+ 3206 8743
+ 3141 8776
= 8777 3276
= 8776 1
+ 3143 8735
+ 935 8780
+ 3206 8742
+ 3141 8782
= 8783 3276
spec 4263 7008 4264
refl 8781
law 8786
subst 8784 8780 8627 8785 8787
spec 4263 8735 4264
subst 8779 8781 8628 8788 8789
refl 8775
law 8791
subst 8778 8774 8628 8790 8792
spec 4263 8736 4264
subst 8773 8775 8629 8793 8794
refl 8769
law 8796
subst 8772 8768 8629 8795 8797
spec 4263 8737 4264
subst 8767 8769 8630 8798 8799
refl 8763
law 8801
subst 8766 8762 8630 8800 8802
spec 4263 8738 4264
subst 8761 8763 8631 8803 8804
refl 8757
law 8806
subst 8760 8756 8631 8805 8807
spec 4263 8739 4264
subst 8755 8757 8632 8808 8809
refl 8751
law 8811
subst 8754 8750 8632 8810 8812
spec 8720 8740 8721
subst 8749 8751 8633 8813 8814
* 8619 8622
+ 8724 8816
* 8619 8624
+ 8727 8818
= 8819 1
+ 8622 8816
+ 8624 8818
= 8822 8719
= 8818 1
+ 935 7007
+ 935 8825
+ 935 8826
+ 935 8827
+ 935 8828
+ 8622 8829
+ 3141 7034
+ 3141 8831
+ 3141 8832
+ 3141 8833
+ 3141 8834
+ 8624 8835
= 8836 1
+ 3143 8829
+ 935 8838
+ 3206 8835
+ 3141 8840
= 8841 3276
= 8840 1
+ 3143 8828
+ 935 8844
+ 3206 8834
+ 3141 8846
= 8847 3276
= 8846 1
+ 3143 8827
+ 935 8850
+ 3206 8833
+ 3141 8852
= 8853 3276
= 8852 1
+ 3143 8826
+ 935 8856
+ 3206 8832
+ 3141 8858
= 8859 3276
= 8858 1
+ 3143 8825
+ 935 8862
+ 3206 8831
+ 3141 8864
= 8865 3276
spec 4263 7007 4264
refl 8863
law 8868
subst 8866 8862 8735 8867 8869
spec 4263 8825 4264
subst 8861 8863 8736 8870 8871
refl 8857
law 8873
subst 8860 8856 8736 8872 8874
spec 4263 8826 4264
subst 8855 8857 8737 8875 8876
refl 8851
law 8878
subst 8854 8850 8737 8877 8879
spec 4263 8827 4264
subst 8849 8851 8738 8880 8881
refl 8845
law 8883
subst 8848 8844 8738 8882 8884
spec 4263 8828 4264
subst 8843 8845 8739 8885 8886
refl 8839
law 8888
subst 8842 8838 8739 8887 8889
spec 8720 8829 8721
subst 8837 8839 8740 8890 8891
* 8618 8622
+ 8724 8893
* 8618 8624
+ 8727 8895
= 8896 1
+ 8622 8893
+ 8624 8895
= 8899 8719
= 8895 1
+ 935 3180
+ 935 8902
+ 935 8903
+ 935 8904
+ 8622 8905
+ 3141 3209
+ 3141 8907
+ 3141 8908
+ 3141 8909
+ 8624 8910
= 8911 1
+ 3143 8905
+ 935 8913
+ 3206 8910
+ 3141 8915
= 8916 3276
= 8915 1
+ 3143 8904
+ 935 8919
+ 3206 8909
+ 3141 8921
= 8922 3276
= 8921 1
+ 3143 8903
+ 935 8925
+ 3206 8908
+ 3141 8927
= 8928 3276
= 8927 1
+ 3143 8902
+ 935 8931
+ 3206 8907
+ 3141 8933
= 8934 3276
spec 4263 3180 4264
refl 8932
law 8937
subst 8935 8931 8825 8936 8938
spec 4263 8902 4264
subst 8930 8932 8826 8939 8940
refl 8926
law 8942
subst 8929 8925 8826 8941 8943
spec 4263 8903 4264
subst 8924 8926 8827 8944 8945
refl 8920
law 8947
subst 8923 8919 8827 8946 8948
spec 4263 8904 4264
subst 8918 8920 8828 8949 8950
refl 8914
law 8952
subst 8917 8913 8828 8951 8953
spec 8720 8905 8721
subst 8912 8914 8829 8954 8955
* 1207 8622
+ 8724 8957
* 1207 8624
+ 8727 8959
= 8960 1
+ 8622 8957
+ 8624 8959
= 8963 8719
= 8959 1
+ 935 3179
+ 935 8966
+ 935 8967
+ 8622 8968
+ 3141 3208
+ 3141 8970
+ 3141 8971
+ 8624 8972
= 8973 1
+ 3143 8968
+ 935 8975
+ 3206 8972
+ 3141 8977
= 8978 3276
= 8977 1
+ 3143 8967
+ 935 8981
+ 3206 8971
+ 3141 8983
= 8984 3276
= 8983 1
+ 3143 8966
+ 935 8987
+ 3206 8970
+ 3141 8989
= 8990 3276
spec 4263 3179 4264
refl 8988
law 8993
subst 8991 8987 8902 8992 8994
spec 4263 8966 4264
subst 8986 8988 8903 8995 8996
refl 8982
law 8998
subst 8985 8981 8903 8997 8999
spec 4263 8967 4264
subst 8980 8982 8904 9000 9001
refl 8976
law 9003
subst 8979 8975 8904 9002 9004
spec 8720 8968 8721
subst 8974 8976 8905 9005 9006
* 1206 8622
+ 8724 9008
* 1206 8624
+ 8727 9010
= 9011 1
+ 8622 9008
+ 8624 9010
= 9014 8719
= 9010 1
+ 935 3178
+ 935 9017
+ 8622 9018
+ 3141 3207
+ 3141 9020
+ 8624 9021
= 9022 1
+ 3143 9018
+ 935 9024
+ 3206 9021
+ 3141 9026
= 9027 3276
= 9026 1
+ 3143 9017
+ 935 9030
+ 3206 9020
+ 3141 9032
= 9033 3276
spec 4263 3178 4264
refl 9031
law 9036
subst 9034 9030 8966 9035 9037
spec 4263 9017 4264
subst 9029 9031 8967 9038 9039
refl 9025
law 9041
subst 9028 9024 8967 9040 9042
spec 8720 9018 8721
subst 9023 9025 8968 9043 9044
* 1205 8622
+ 8724 9046
* 1205 8624
+ 8727 9048
= 9049 1
+ 8622 9046
+ 8624 9048
= 9052 8719
= 9048 1
+ 8622 8622
+ 8624 8624
= 9056 1
+ 3143 8622
+ 935 9058
+ 3206 8624
+ 3141 9060
= 9061 3276
spec 4263 3143 4264
refl 9059
law 9064
subst 9062 9058 9017 9063 9065
spec 8720 8622 8721
subst 9057 9059 9018 9066 9067
+ 8724 8724
+ 8727 8727
= 9070 1
+ 8622 8724
+ 8624 8727
= 9073 8719
= 8727 1
+ 5320 5360
+ 5323 5363
= 9077 1
+ 935 5360
+ 3141 5363
= 9080 3276
refl 9079
law 9082
subst 9081 5360 3143 5384 9083
= 9077 6504
refl 9076
law 9086
subst 9085 5320 935 5443 9087
subst 9078 9079 8622 9084 9088
spec 5450 3143 5451
subst 9075 9076 8622 9089 9090
refl 9072
law 9092
subst 9074 8724 8622 9091 9093
+ 1 8727
= 9070 9095
refl 9069
law 9097
subst 9096 8724 8622 9091 9098
subst 9071 9072 9055 9094 9099
spec 1919 8622 1925
subst 9054 9069 9055 9100 9101
subst 9054 9055 9018 9068 9102
refl 9051
law 9104
subst 9053 9046 9018 9103 9105
+ 1 9048
= 9049 9107
refl 9047
law 9109
subst 9108 8724 8622 9091 9110
subst 9050 9051 9019 9106 9111
* 1206 1
+ 55 1917
= 9113 9114
spec 1923 1205 1924
spec 9115 8622 9116
subst 9016 9047 9019 9112 9117
subst 9016 9019 8968 9045 9118
refl 9013
law 9120
subst 9015 9008 8968 9119 9121
+ 1 9010
= 9011 9123
refl 9009
law 9125
subst 9124 8724 8622 9091 9126
subst 9012 9013 8969 9122 9127
* 1207 1
+ 55 9113
= 9129 9130
spec 1923 1206 1924
spec 9131 8622 9132
subst 8965 9009 8969 9128 9133
subst 8965 8969 8905 9007 9134
refl 8962
law 9136
subst 8964 8957 8905 9135 9137
+ 1 8959
= 8960 9139
refl 8958
law 9141
subst 9140 8724 8622 9091 9142
subst 8961 8962 8906 9138 9143
* 8618 1
+ 55 9129
= 9145 9146
spec 1923 1207 1924
spec 9147 8622 9148
subst 8901 8958 8906 9144 9149
subst 8901 8906 8829 8956 9150
refl 8898
law 9152
subst 8900 8893 8829 9151 9153
+ 1 8895
= 8896 9155
refl 8894
law 9157
subst 9156 8724 8622 9091 9158
subst 8897 8898 8830 9154 9159
* 8619 1
+ 55 9145
= 9161 9162
spec 1923 8618 1924
spec 9163 8622 9164
subst 8824 8894 8830 9160 9165
subst 8824 8830 8740 8892 9166
refl 8821
law 9168
subst 8823 8816 8740 9167 9169
+ 1 8818
= 8819 9171
refl 8817
law 9173
subst 9172 8724 8622 9091 9174
subst 8820 8821 8741 9170 9175
* 8620 1
+ 55 9161
= 9177 9178
spec 1923 8619 1924
spec 9179 8622 9180
subst 8734 8817 8741 9176 9181
subst 8734 8741 8633 8815 9182
refl 8731
law 9184
subst 8733 8725 8633 9183 9185
+ 1 8728
= 8729 9187
refl 8726
law 9189
subst 9188 8724 8622 9091 9190
subst 8730 8731 8634 9186 9191
* 8621 1
+ 55 9177
= 9193 9194
spec 1923 8620 1924
spec 9195 8622 9196
subst 8626 8726 8634 9192 9197
subst 8626 8634 7018 8723 9198
* 8621 3133
* 8621 3136
= 9201 9193
= 3136 1
+ 3143 935
+ 1 3206
= 3769 9205
spec 15 3143 1180
spec 9206 935 9207
+ 3143 495
+ 3206 553
= 9210 3769
refl 9209
law 9212
subst 9211 495 935 5743 9213
+ 1 553
= 3136 9215
refl 3133
law 9217
subst 9216 1123 3143 5825 9218
subst 9203 9209 9204 9214 9219
subst 9203 9204 8622 9208 9220
refl 9200
law 9222
subst 9202 3133 8622 9221 9223
* 1 3136
= 3137 9225
= 3132 1
+ 8620 51
= 9228 1
+ 8619 51
+ 51 9230
= 9231 358
= 9230 1
+ 8618 51
+ 51 9234
= 9235 358
= 9234 1
+ 1207 51
+ 51 9238
= 9239 358
= 9238 1
+ 51 1210
= 9242 358
refl 9242
law 9244
subst 9243 1210 1207 1234 9245
+ 1207 1
+ 51 1229
= 9247 9248
spec 1222 1206 1223
spec 9249 51 9250
subst 9241 9242 8618 9246 9251
refl 9239
law 9253
subst 9240 9238 8618 9252 9254
+ 8618 1
+ 51 9247
= 9256 9257
spec 1222 1207 1223
spec 9258 51 9259
subst 9237 9239 8619 9255 9260
refl 9235
law 9262
subst 9236 9234 8619 9261 9263
+ 8619 1
+ 51 9256
= 9265 9266
spec 1222 8618 1223
spec 9267 51 9268
subst 9233 9235 8620 9264 9269
refl 9231
law 9271
subst 9232 9230 8620 9270 9272
+ 8620 1
+ 51 9265
= 9274 9275
spec 1222 8619 1223
spec 9276 51 9277
subst 9229 9231 8621 9273 9278
s 8620
= 1 9228
+ 8620 0
s 9282
= 9283 198
add0 8620
law 9285
refl 9283
law 9287
subst 9284 9282 8620 9286 9288
addS 8620 0
law 9290
subst 9229 9283 9280 9289 9291
refl 9228
law 9293
subst 9281 9228 9280 9292 9294
= 3132 198
= 3131 1
s 8619
= 1 9230
+ 8619 0
s 9300
= 9301 198
add0 8619
law 9303
refl 9301
law 9305
subst 9302 9300 8619 9304 9306
addS 8619 0
law 9308
subst 9233 9301 9298 9307 9309
refl 9230
law 9311
subst 9299 9230 9298 9310 9312
= 3131 198
= 3130 1
s 8618
= 1 9234
+ 8618 0
s 9318
= 9319 198
add0 8618
law 9321
refl 9319
law 9323
subst 9320 9318 8618 9322 9324
addS 8618 0
law 9326
subst 9237 9319 9316 9325 9327
refl 9234
law 9329
subst 9317 9234 9316 9328 9330
= 3130 198
= 3129 1
s 1207
= 1 9238
+ 1207 0
s 9336
= 9337 198
add0 1207
law 9339
refl 9337
law 9341
subst 9338 9336 1207 9340 9342
addS 1207 0
law 9344
subst 9241 9337 9334 9343 9345
refl 9238
law 9347
subst 9335 9238 9334 9346 9348
= 3129 198
refl 3129
law 9351
subst 9350 1184 1207 1295 9352
subst 9333 9334 9238 9349 9353
subst 9333 9238 8618 9252 9354
refl 3130
law 9356
subst 9332 3129 8618 9355 9357
subst 9315 9316 9234 9331 9358
subst 9315 9234 8619 9261 9359
refl 3131
law 9361
subst 9314 3130 8619 9360 9362
subst 9297 9298 9230 9313 9363
subst 9297 9230 8620 9270 9364
refl 3132
law 9366
subst 9296 3131 8620 9365 9367
subst 9227 9280 9228 9295 9368
subst 9227 9228 8621 9279 9369
refl 3134
law 9371
subst 9226 3132 8621 9370 9372
subst 8617 9200 8623 9224 9373
subst 8617 8623 7018 9199 9374
refl 8614
law 9376
subst 8616 3134 7018 9375 9377
+ 1 3137
= 3138 9379
+ 1353 1355
+ 3142 9381
+ 3142 9382
+ 1316 9383
+ 933 9384
+ 933 9385
+ 1032 9386
+ 3141 9381
+ 3141 9388
+ 1316 9389
+ 3140 9390
+ 3140 9391
+ 1032 9392
+ 9387 9393
+ 1355 3222
+ 3205 9395
+ 3205 9396
+ 1353 9397
+ 3142 9398
+ 3142 9399
+ 1316 9400
+ 3143 9395
+ 3143 9402
+ 1353 9403
+ 3204 9404
+ 3204 9405
+ 1316 9406
+ 9401 9407
= 9408 1
+ 9386 9393
+ 1032 9410
+ 9400 9407
+ 1316 9412
= 9413 1450
= 9412 1
+ 1032 7003
+ 933 9416
spec 3446 7003 3447
+ 9385 9393
+ 933 9419
+ 9399 9407
+ 3142 9421
= 9422 3415
= 9421 1
+ 1032 7002
+ 933 9425
spec 3446 7002 3447
+ 9384 9393
+ 933 9428
+ 9398 9407
+ 3142 9430
= 9431 3415
= 9430 1
+ 3140 6999
+ 3140 9434
+ 1032 9435
+ 1316 9436
+ 3204 7026
+ 3204 9438
+ 1316 9439
+ 1353 9440
= 9441 1
+ 1316 9435
+ 1032 9443
+ 1353 9439
+ 1316 9445
= 9446 1450
= 9445 1
+ 1316 9434
+ 3140 9449
+ 1353 9438
+ 3204 9451
= 9452 3582
+ 1353 3582
+ 3204 1651
= 9454 9455
spec 4911 3140 4912
spec 9456 6999 9457
refl 9450
law 9459
subst 9453 9449 7001 9458 9460
spec 9456 9434 9457
subst 9448 9450 7002 9461 9462
refl 9444
law 9464
subst 9447 9443 7002 9463 9465
spec 4925 9435 4926
subst 9442 9444 9425 9466 9467
+ 9383 9393
+ 1316 9469
+ 9397 9407
+ 1353 9471
= 9472 1651
= 9471 1
+ 3141 6995
+ 3141 9475
+ 1316 9476
+ 3140 9477
+ 3140 9478
+ 1032 9479
+ 3142 9480
+ 3143 7022
+ 3143 9482
+ 1353 9483
+ 3204 9484
+ 3204 9485
+ 1316 9486
+ 3205 9487
= 9488 1
+ 3142 9479
+ 1032 9490
+ 3205 9486
+ 1316 9492
= 9493 1450
= 9492 1
+ 3142 9478
+ 3140 9496
+ 3205 9485
+ 3204 9498
= 9499 3582
= 9498 1
+ 3142 9477
+ 3140 9502
+ 3205 9484
+ 3204 9504
= 9505 3582
= 9504 1
+ 3142 9476
+ 1316 9508
+ 3205 9483
+ 1353 9510
= 9511 1651
= 9510 1
+ 3142 9475
+ 3141 9514
+ 3205 9482
+ 3143 9516
= 9517 3280
+ 3205 3280
+ 3143 3419
= 9519 9520
spec 3995 3141 3996
spec 9521 6995 9522
refl 9515
law 9524
subst 9518 9514 6997 9523 9525
spec 9521 9475 9522
subst 9513 9515 6998 9526 9527
refl 9509
law 9529
subst 9512 9508 6998 9528 9530
spec 3989 9476 3997
subst 9507 9509 6999 9531 9532
refl 9503
law 9534
subst 9506 9502 6999 9533 9535
+ 3205 3582
+ 3204 3419
= 9537 9538
spec 3995 3140 3996
spec 9539 9477 9540
subst 9501 9503 9434 9536 9541
refl 9497
law 9543
subst 9500 9496 9434 9542 9544
spec 9539 9478 9540
subst 9495 9497 9435 9545 9546
refl 9491
law 9548
subst 9494 9490 9435 9547 9549
spec 4033 9479 4034
subst 9489 9491 9436 9550 9551
+ 9382 9393
+ 3142 9553
+ 9396 9407
+ 3205 9555
= 9556 3419
= 9555 1
+ 3141 6994
+ 3141 9559
+ 1316 9560
+ 3140 9561
+ 3140 9562
+ 1032 9563
+ 3142 9564
+ 3143 7021
+ 3143 9566
+ 1353 9567
+ 3204 9568
+ 3204 9569
+ 1316 9570
+ 3205 9571
= 9572 1
+ 3142 9563
+ 1032 9574
+ 3205 9570
+ 1316 9576
= 9577 1450
= 9576 1
+ 3142 9562
+ 3140 9580
+ 3205 9569
+ 3204 9582
= 9583 3582
= 9582 1
+ 3142 9561
+ 3140 9586
+ 3205 9568
+ 3204 9588
= 9589 3582
= 9588 1
+ 3142 9560
+ 1316 9592
+ 3205 9567
+ 1353 9594
= 9595 1651
= 9594 1
+ 3142 9559
+ 3141 9598
+ 3205 9566
+ 3143 9600
= 9601 3280
spec 9521 6994 9522
refl 9599
law 9604
subst 9602 9598 9475 9603 9605
spec 9521 9559 9522
subst 9597 9599 9476 9606 9607
refl 9593
law 9609
subst 9596 9592 9476 9608 9610
spec 3989 9560 3997
subst 9591 9593 9477 9611 9612
refl 9587
law 9614
subst 9590 9586 9477 9613 9615
spec 9539 9561 9540
subst 9585 9587 9478 9616 9617
refl 9581
law 9619
subst 9584 9580 9478 9618 9620
spec 9539 9562 9540
subst 9579 9581 9479 9621 9622
refl 9575
law 9624
subst 9578 9574 9479 9623 9625
spec 4033 9563 4034
subst 9573 9575 9480 9626 9627
+ 9381 9393
+ 3142 9629
+ 9395 9407
+ 3205 9631
= 9632 3419
= 9631 1
+ 3141 6993
+ 3141 9635
+ 1316 9636
+ 3140 9637
+ 3140 9638
+ 1032 9639
+ 1353 9640
+ 3143 7020
+ 3143 9642
+ 1353 9643
+ 3204 9644
+ 3204 9645
+ 1316 9646
+ 1355 9647
= 9648 1
+ 1353 9639
+ 1032 9650
+ 1355 9646
+ 1316 9652
= 9653 1450
= 9652 1
+ 1353 9638
+ 3140 9656
+ 1355 9645
+ 3204 9658
= 9659 3582
= 9658 1
+ 1353 9637
+ 3140 9662
+ 1355 9644
+ 3204 9664
= 9665 3582
= 9664 1
+ 1353 9636
+ 1316 9668
+ 1355 9643
+ 1353 9670
= 9671 1651
= 9670 1
+ 1353 9635
+ 3141 9674
+ 1355 9642
+ 3143 9676
= 9677 3280
+ 1355 3280
+ 3143 4225
= 9679 9680
spec 4970 3141 4971
spec 9681 6993 9682
refl 9675
law 9684
subst 9678 9674 9559 9683 9685
spec 9681 9635 9682
subst 9673 9675 9560 9686 9687
refl 9669
law 9689
subst 9672 9668 9560 9688 9690
spec 4965 9636 4972
subst 9667 9669 9561 9691 9692
refl 9663
law 9694
subst 9666 9662 9561 9693 9695
+ 1355 3582
+ 3204 4225
= 9697 9698
spec 4970 3140 4971
spec 9699 9637 9700
subst 9661 9663 9562 9696 9701
refl 9657
law 9703
subst 9660 9656 9562 9702 9704
spec 9699 9638 9700
subst 9655 9657 9563 9705 9706
refl 9651
law 9708
subst 9654 9650 9563 9707 9709
spec 4993 9639 4994
subst 9649 9651 9564 9710 9711
+ 1355 9393
+ 1353 9713
+ 3222 9407
+ 1355 9715
= 9716 4225
= 9715 1
+ 1355 9392
+ 1032 9719
+ 3222 9406
+ 1316 9721
= 9722 1450
= 9721 1
+ 1355 9391
+ 3140 9725
+ 3222 9405
+ 3204 9727
= 9728 3582
= 9727 1
+ 1355 9390
+ 3140 9731
+ 3222 9404
+ 3204 9733
= 9734 3582
= 9733 1
+ 1355 9389
+ 1316 9737
+ 3222 9403
+ 1353 9739
= 9740 1651
= 9739 1
+ 1355 9388
+ 3141 9743
+ 3222 9402
+ 3143 9745
= 9746 3280
= 9745 1
+ 1355 9381
+ 3141 9749
+ 3222 9395
+ 3143 9751
= 9752 3280
spec 5186 1355 5187
refl 9750
law 9755
subst 9753 9749 6993 9754 9756
+ 3222 3280
+ 3143 4967
= 9758 9759
spec 5172 3141 5173
spec 9760 9381 9761
subst 9748 9750 9635 9757 9762
refl 9744
law 9764
subst 9747 9743 9635 9763 9765
spec 9760 9388 9761
subst 9742 9744 9636 9766 9767
refl 9738
law 9769
subst 9741 9737 9636 9768 9770
spec 5195 9389 5196
subst 9736 9738 9637 9771 9772
refl 9732
law 9774
subst 9735 9731 9637 9773 9775
+ 3222 3582
+ 3204 4967
= 9777 9778
spec 5172 3140 5173
spec 9779 9390 9780
subst 9730 9732 9638 9776 9781
refl 9726
law 9783
subst 9729 9725 9638 9782 9784
spec 9779 9391 9780
subst 9724 9726 9639 9785 9786
refl 9720
law 9788
subst 9723 9719 9639 9787 9789
spec 5218 9392 5219
subst 9718 9720 9640 9790 9791
refl 9714
law 9793
subst 9717 9713 9640 9792 9794
+ 9395 1
= 9796 5185
spec 5250 1355 5251
spec 9797 9393 9798
subst 9634 9714 9641 9795 9799
subst 9634 9641 9564 9712 9800
refl 9630
law 9802
subst 9633 9629 9564 9801 9803
+ 9396 1
+ 3205 9796
= 9805 9806
spec 4701 9381 4702
spec 9807 9393 9808
subst 9558 9630 9565 9804 9809
subst 9558 9565 9480 9628 9810
refl 9554
law 9812
subst 9557 9553 9480 9811 9813
+ 9397 1
+ 3205 9805
= 9815 9816
spec 4701 9382 4702
spec 9817 9393 9818
subst 9474 9554 9481 9814 9819
subst 9474 9481 9436 9552 9820
refl 9470
law 9822
subst 9473 9469 9436 9821 9823
+ 9398 1
+ 1353 9815
= 9825 9826
spec 5265 9383 5266
spec 9827 9393 9828
subst 9433 9470 9437 9824 9829
subst 9433 9437 9425 9468 9830
refl 9429
law 9832
subst 9432 9428 9425 9831 9833
+ 9399 1
+ 3142 9825
= 9835 9836
spec 4776 9384 4777
spec 9837 9393 9838
subst 9424 9429 9426 9834 9839
subst 9424 9426 9416 9427 9840
refl 9420
law 9842
subst 9423 9419 9416 9841 9843
+ 9400 1
+ 3142 9835
= 9845 9846
spec 4776 9385 4777
spec 9847 9393 9848
subst 9415 9420 9417 9844 9849
subst 9415 9417 7005 9418 9850
refl 9411
law 9852
subst 9414 9410 7005 9851 9853
+ 9401 1
+ 1316 9845
= 9855 9856
spec 1816 9386 1817
spec 9857 9393 9858
subst 9409 9411 7006 9854 9859
+ 9387 3121
+ 9401 3126
= 9862 9855
= 3126 1
+ 3140 1355
+ 3140 9865
+ 1032 9866
+ 9867 5503
+ 3204 3222
+ 3204 9869
+ 1316 9870
+ 9871 4843
= 9872 1
+ 9866 5503
+ 1032 9874
+ 9870 4843
+ 1316 9876
= 9877 1450
= 9876 1
+ 9865 5503
+ 3140 9880
+ 9869 4843
+ 3204 9882
= 9883 3582
= 9882 1
+ 1355 5503
+ 3140 9886
+ 3222 4843
+ 3204 9888
= 9889 3582
= 9888 1
+ 1355 5502
+ 1316 9892
+ 3222 4842
+ 1353 9894
= 9895 1651
= 9894 1
+ 1355 5501
+ 3141 9898
+ 3222 4841
+ 3143 9900
= 9901 3280
= 9900 1
+ 3141 1356
+ 3222 1355
+ 3143 9905
= 9906 3280
spec 5674 1353 5675
refl 9904
law 9909
subst 9907 1356 9381 9908 9910
spec 9760 1353 9761
subst 9903 9904 9388 9911 9912
refl 9899
law 9914
subst 9902 9898 9388 9913 9915
spec 9760 5501 9761
subst 9897 9899 9389 9916 9917
refl 9893
law 9919
subst 9896 9892 9389 9918 9920
spec 5195 5502 5196
subst 9891 9893 9390 9921 9922
refl 9887
law 9924
subst 9890 9886 9390 9923 9925
+ 9869 1
= 9927 9778
spec 4751 1355 4752
spec 9928 5503 9929
subst 9885 9887 9391 9926 9930
refl 9881
law 9932
subst 9884 9880 9391 9931 9933
+ 9870 1
+ 3204 9927
= 9935 9936
spec 4751 9865 4752
spec 9937 5503 9938
subst 9879 9881 9392 9934 9939
refl 9875
law 9941
subst 9878 9874 9392 9940 9942
+ 9871 1
+ 1316 9935
= 9944 9945
spec 1816 9866 1817
spec 9946 5503 9947
subst 9873 9875 9393 9943 9948
+ 9867 3087
+ 9871 1142
= 9951 9944
= 1142 1
= 5798 1
+ 5720 5501
+ 5801 1
= 9956 3766
spec 5265 3141 5266
spec 9957 5501 9958
= 5810 1
= 5815 9956
= 5809 1
+ 1 1355
= 5819 9963
* 1 297
= 300 9965
spec 66 132 1180
spec 9966 117 9967
refl 5737
law 9969
subst 9964 553 3141 9968 9970
* 297 133
+ 1123 300
= 9972 9973
spec 5853 117 5854
spec 9974 132 9975
subst 9962 5737 5501 9971 9976
refl 5733
law 9978
subst 9961 5729 5501 9977 9979
+ 1 5809
= 5810 9981
* 132 133
+ 1353 333
= 9983 9984
spec 5753 117 5754
spec 9985 132 9986
refl 5730
law 9988
subst 9982 5728 5720 9987 9989
subst 9960 5733 9955 9980 9990
* 2700 1
+ 333 300
= 9992 9993
spec 6951 132 6952
spec 9994 5715 9995
subst 9954 5730 9955 9991 9996
subst 9954 9955 5503 9959 9997
= 5873 9992
refl 5776
law 10000
subst 9999 1128 5715 6633 10001
= 1142 6637
refl 3087
law 10004
subst 10003 1128 5715 6633 10005
subst 9953 5776 5716 10002 10006
subst 9953 5716 5503 9998 10007
refl 9950
law 10009
subst 9952 3087 5503 10008 10010
+ 1 1142
= 3126 10012
= 3125 1
* 6560 6560
* 6562 6562
= 10016 1
+ 1032 3140
+ 10018 9865
+ 1316 3204
+ 10020 1
= 10021 3613
spec 1816 3140 1817
spec 10022 9865 10023
* 17 6560
* 297 6560
+ 10025 10026
* 117 6562
* 748 6562
+ 10028 10029
= 10030 1
+ 10018 10026
+ 10020 10029
= 10033 10021
= 10029 1
+ 6902 1355
+ 6904 3222
= 10037 5673
refl 10036
law 10039
subst 10038 6902 3140 6914 10040
spec 6921 297 6922
subst 10035 10036 9865 10041 10042
refl 10032
law 10044
subst 10034 10026 9865 10043 10045
+ 1 10029
= 10030 10047
spec 1962 297 1968
refl 10027
law 10050
subst 10048 10025 10018 10049 10051
subst 10031 10032 10019 10046 10052
spec 6622 6560 6623
subst 10017 10027 10019 10053 10054
subst 10017 10019 9867 10024 10055
* 6560 1126
* 6562 3104
= 10058 6620
refl 10057
law 10060
subst 10059 1126 6560 6639 10061
* 1 3104
= 3125 10063
refl 3120
law 10065
subst 10064 1126 6560 6639 10066
subst 10014 10057 10015 10062 10067
subst 10014 10015 9867 10056 10068
refl 3121
law 10070
subst 10013 3120 9867 10069 10071
subst 9864 9950 9868 10011 10072
subst 9864 9868 9393 9949 10073
refl 9861
law 10075
subst 9863 3121 9393 10074 10076
+ 1 3126
= 3127 10078
= 3124 1
+ 3142 1355
+ 3142 10081
+ 1316 10082
+ 933 1353
+ 933 10084
+ 1032 10085
+ 10083 10086
+ 3205 3222
+ 3205 10088
+ 1353 10089
+ 10090 10083
= 10091 1
+ 933 9383
+ 933 10093
+ 1032 10094
+ 1316 10095
+ 3142 9397
+ 3142 10097
+ 1316 10098
+ 1353 10099
= 10100 1
+ 1316 10094
+ 1032 10102
+ 1353 10098
+ 1316 10104
= 10105 1450
= 10104 1
+ 1316 10093
+ 933 10108
+ 1353 10097
+ 3142 10110
= 10111 3415
+ 1353 3415
+ 3142 1651
= 10113 10114
spec 4911 933 4912
spec 10115 9383 10116
refl 10109
law 10118
subst 10112 10108 9385 10117 10119
spec 10115 10093 10116
subst 10107 10109 9386 10120 10121
refl 10103
law 10123
subst 10106 10102 9386 10122 10124
spec 4925 10094 4926
subst 10101 10103 9387 10125 10126
+ 10082 10086
+ 1316 10128
+ 10089 10083
+ 1353 10130
= 10131 1651
= 10130 1
+ 933 9382
+ 933 10134
+ 1032 10135
+ 3142 10136
+ 3142 9396
+ 3142 10138
+ 1316 10139
+ 3205 10140
= 10141 1
+ 3142 10135
+ 1032 10143
+ 3205 10139
+ 1316 10145
= 10146 1450
= 10145 1
+ 3142 10134
+ 933 10149
+ 3205 10138
+ 3142 10151
= 10152 3415
spec 6401 9382 6402
refl 10150
law 10155
subst 10153 10149 10093 10154 10156
spec 6401 10134 6402
subst 10148 10150 10094 10157 10158
refl 10144
law 10160
subst 10147 10143 10094 10159 10161
spec 4033 10135 4034
subst 10142 10144 10095 10162 10163
+ 10081 10086
+ 3142 10165
+ 10088 10083
+ 3205 10167
= 10168 3419
= 10167 1
+ 933 9381
+ 933 10171
+ 1032 10172
+ 3142 10173
+ 3142 9395
+ 3142 10175
+ 1316 10176
+ 3205 10177
= 10178 1
+ 3142 10172
+ 1032 10180
+ 3205 10176
+ 1316 10182
= 10183 1450
= 10182 1
+ 3142 10171
+ 933 10186
+ 3205 10175
+ 3142 10188
= 10189 3415
spec 6401 9381 6402
refl 10187
law 10192
subst 10190 10186 10134 10191 10193
spec 6401 10171 6402
subst 10185 10187 10135 10194 10195
refl 10181
law 10197
subst 10184 10180 10135 10196 10198
spec 4033 10172 4034
subst 10179 10181 10136 10199 10200
+ 1355 10086
+ 3142 10202
+ 3222 10083
+ 3205 10204
= 10205 3419
= 10204 1
+ 1355 10085
+ 1032 10208
+ 3222 10082
+ 1316 10210
= 10211 1450
= 10210 1
+ 1355 10084
+ 933 10214
+ 3222 10081
+ 3142 10216
= 10217 3415
= 10216 1
+ 933 1356
+ 3142 9905
= 10221 3415
refl 10220
law 10223
subst 10222 1356 9381 9908 10224
+ 3222 3415
+ 3142 4967
= 10226 10227
spec 5172 933 5173
spec 10228 1353 10229
subst 10219 10220 10171 10225 10230
refl 10215
law 10232
subst 10218 10214 10171 10231 10233
spec 10228 10084 10229
subst 10213 10215 10172 10234 10235
refl 10209
law 10237
subst 10212 10208 10172 10236 10238
spec 5218 10085 5219
subst 10207 10209 10173 10239 10240
refl 10203
law 10242
subst 10206 10202 10173 10241 10243
+ 10088 1
+ 3205 4967
= 10245 10246
spec 4701 1355 4702
spec 10247 10086 10248
subst 10170 10203 10174 10244 10249
subst 10170 10174 10136 10201 10250
refl 10166
law 10252
subst 10169 10165 10136 10251 10253
+ 10089 1
+ 3205 10245
= 10255 10256
spec 4701 10081 4702
spec 10257 10086 10258
subst 10133 10166 10137 10254 10259
subst 10133 10137 10095 10164 10260
refl 10129
law 10262
subst 10132 10128 10095 10261 10263
+ 10090 1
+ 1353 10255
= 10265 10266
spec 5265 10082 5266
spec 10267 10086 10268
subst 10092 10129 10096 10264 10269
subst 10092 10096 9387 10127 10270
+ 10083 3118
+ 10090 3117
= 10273 10265
= 3117 1
* 617 617
* 6867 6867
= 10277 1
+ 1032 933
+ 10279 10084
+ 1316 3142
+ 10281 1
= 10282 3445
spec 1816 933 1817
spec 10283 10084 10284
* 17 617
* 132 617
+ 10286 10287
* 117 6867
* 297 6867
+ 10289 10290
= 10291 1
+ 10279 10287
+ 10281 10290
= 10294 10282
= 10290 1
+ 151 1353
+ 958 1355
= 10298 9963
spec 9966 17 9967
refl 10297
law 10301
subst 10299 151 933 10300 10302
* 297 118
+ 958 300
= 10304 10305
spec 5853 17 5854
spec 10306 132 10307
subst 10296 10297 10084 10303 10308
refl 10293
law 10310
subst 10295 10287 10084 10309 10311
+ 1 10290
= 10291 10313
spec 1962 132 1968
refl 10288
law 10316
subst 10314 10286 10279 10315 10317
subst 10292 10293 10280 10312 10318
* 6867 1
+ 258 300
= 10320 10321
spec 1986 132 1987
spec 10322 617 10323
subst 10278 10288 10280 10319 10324
subst 10278 10280 10086 10285 10325
* 617 138
* 6867 1134
= 10328 10320
refl 10327
law 10330
subst 10329 138 617 6960 10331
= 3117 6964
refl 3118
law 10334
subst 10333 138 617 6960 10335
subst 10275 10327 10276 10332 10336
subst 10275 10276 10086 10326 10337
refl 10272
law 10339
subst 10274 3118 10086 10338 10340
+ 1 3117
= 3124 10342
= 3123 1
* 2617 2617
= 10345 1
+ 10281 10081
+ 1353 3205
+ 10348 1
= 10349 3988
spec 5265 3142 5266
spec 10350 10081 10351
* 132 2617
* 748 2617
+ 10353 10354
= 10355 1
+ 10348 10354
= 10357 10349
= 10354 1
+ 6584 3222
= 10360 5673
refl 10298
law 10362
subst 10361 958 3142 6595 10363
spec 6602 297 6603
subst 10359 10298 10081 10364 10365
refl 10294
law 10367
subst 10358 10290 10081 10366 10368
+ 1 10354
= 10355 10370
spec 9985 297 9986
refl 10291
law 10373
subst 10371 10289 10281 10372 10374
subst 10356 10294 10347 10369 10375
spec 6946 6867 6953
subst 10346 10291 10347 10376 10377
subst 10346 10347 10083 10352 10378
* 2617 2486
= 10380 6944
refl 10328
law 10382
subst 10381 1134 6867 6966 10383
* 1 2486
= 3123 10385
refl 3117
law 10387
subst 10386 1134 6867 6966 10388
subst 10344 10328 10277 10384 10389
subst 10344 10277 10083 10379 10390
refl 3119
law 10392
subst 10343 3117 10083 10391 10393
subst 10080 10272 10087 10341 10394
subst 10080 10087 9387 10271 10395
refl 3122
law 10397
subst 10079 3119 9387 10396 10398
subst 3128 9861 9394 10077 10399
subst 3128 9394 7006 9860 10400
refl 3135
law 10402
subst 9380 3122 7006 10401 10403
subst 3139 8614 7019 9378 10404
subst 3139 7019 3174 8613 10405
subst 3139 3174 3084 6992 10406
+ 3127 1
= 3127 10408
= 1 3137
* 3132 9215
= 10411 0
= 1 2071
refl 1123
law 10414
subst 10413 1123 0 1180 10415
* 3132 2
= 10417 0
= 1 553
refl 495
law 10420
subst 10419 495 0 1180 10421
+ 0 0
* 3132 10423
= 10424 1
* 8621 0
mul0 8621
law 10427
* 8621 10423
= 10429 9193
add0 0
law 10431
refl 10429
law 10433
subst 10430 10423 0 10432 10434
* 1 10423
= 10424 10436
refl 10424
law 10438
subst 10437 3132 8621 9370 10439
subst 10425 10429 10426 10435 10440
subst 10425 10426 0 10428 10441
subst 10418 0 495 10422 10442
subst 10412 0 1123 10416 10443
subst 10410 3134 0 10444 9372
+ 3122 0
+ 3127 0
= 1 10447
= 10447 1
+ 7006 0
add0 7006
law 10451
+ 1 0
= 10447 10453
refl 10446
law 10455
subst 10454 3122 7006 10401 10456
subst 10449 10450 7006 10452 10457
subst 10448 10446 7006 10458 10456
subst 3128 7006 10446 10459 10401
subst 10409 0 3134 10445 10460
subst 3128 3135 3084 10407 10461
+ 1 3114
= 10463 3127
= 1 3113
= 1 3124
+ 2486 1
= 10467 1134
imp 10468 89
= 1135 2486
imp 10469 10470
+ 1111 3103
= 3124 10472
imp 10471 10473
= 2512 5
imp 10475 89
= 8 2058
imp 10476 10477
* 2058 2058
+ 10479 1021
* 2058 5
* 241 10481
+ 1111 10482
= 10480 10483
imp 10478 10484
all 10485
spec 1121 1134 1180
spec 10486 138 10487
spec 10474 1 10488
mp 1139 10489 1180
subst 10466 3119 3110 10490 10393
refl 3110
law 10492
subst 10465 3110 3119 10491 10493
+ 3124 1
= 10495 3127
= 1 3114
= 1 3126
+ 3104 1
= 10499 1141
imp 10500 89
+ 1141 1
= 10502 3104
imp 10501 10503
+ 1111 3106
= 3126 10505
imp 10504 10506
+ 2789 1
= 10508 5
imp 10509 89
= 8 2789
imp 10510 10511
* 2789 2789
+ 10513 1021
* 2789 5
* 241 10515
+ 1111 10516
= 10514 10517
imp 10512 10518
all 10519
spec 1121 1126 1180
spec 10520 1128 10521
spec 10507 5 10522
mp 1133 10523 1180
subst 10498 3121 3111 10524 10071
refl 3111
law 10526
subst 10497 3111 3121 10525 10527
subst 10496 3121 3111 10528 10398
subst 10464 3119 3110 10494 10529
subst 3116 3122 3084 10462 10530
+ 1021 3192
+ 1111 10532
= 1 3115
+ 1111 5911
+ 1021 5917
+ 10535 10536
+ 1021 5924
+ 1032 5930
+ 10538 10539
= 10540 1
+ 5911 10536
+ 1111 10542
+ 5924 10539
+ 1021 10544
+ 1021 1
= 10545 10546
= 10544 1
+ 1021 3191
+ 935 10549
+ 3141 1394
+ 1032 3276
= 10551 10552
spec 3283 1021 3284
spec 10553 3191 10554
+ 5910 10536
+ 935 10556
+ 5923 10539
+ 3141 10558
= 10559 3276
= 10558 1
+ 1021 3190
+ 935 10562
spec 10553 3190 10554
+ 5909 10536
+ 935 10565
+ 5922 10539
+ 3141 10567
= 10568 3276
= 10567 1
+ 1021 5948
+ 3140 10571
+ 1032 5953
+ 3204 10573
= 10574 1
+ 1021 5949
+ 1032 5954
= 10577 1394
refl 10576
law 10579
subst 10578 5949 3190 5992 10580
+ 3204 1394
+ 1032 3582
= 10582 10583
spec 3590 1021 3591
spec 10584 5948 10585
subst 10575 10576 10562 10581 10586
+ 5908 10536
+ 3140 10588
+ 5921 10539
+ 3204 10590
= 10591 3582
= 10590 1
+ 1021 6002
+ 3140 10594
+ 1032 6007
+ 3204 10596
= 10597 1
+ 1021 6003
+ 1032 6008
= 10600 1394
refl 10599
law 10602
subst 10601 6003 5948 6042 10603
spec 10584 6002 10585
subst 10598 10599 10571 10604 10605
+ 5907 10536
+ 3140 10607
+ 5920 10539
+ 3204 10609
= 10610 3582
= 10609 1
+ 1021 6052
+ 3141 10613
+ 1032 6057
+ 3143 10615
= 10616 1
+ 1021 6053
+ 1032 6058
= 10619 1394
refl 10618
law 10621
subst 10620 6053 6002 6096 10622
+ 3143 1394
+ 1032 3280
= 10624 10625
spec 3772 1021 3773
spec 10626 6052 10627
subst 10617 10618 10594 10623 10628
+ 5906 10536
+ 3141 10630
+ 5919 10539
+ 3143 10632
= 10633 3280
= 10632 1
+ 1021 6106
+ 3141 10636
+ 1032 6111
+ 3143 10638
= 10639 1
+ 1021 6107
+ 1032 6112
= 10642 1394
refl 10641
law 10644
subst 10643 6107 6052 6146 10645
spec 10626 6106 10627
subst 10640 10641 10613 10646 10647
+ 3178 10536
+ 3141 10649
+ 3207 10539
+ 3143 10651
= 10652 3280
= 10651 1
+ 1021 6158
+ 3143 10655
+ 1032 6165
+ 3206 10657
= 10658 1
+ 1021 6159
+ 1032 6166
= 10661 1394
refl 10660
law 10663
subst 10662 6159 6106 6230 10664
+ 3206 1394
+ 1032 3769
= 10666 10667
spec 4235 1021 4236
spec 10668 6158 10669
subst 10659 10660 10636 10665 10670
+ 3143 10536
+ 3143 10672
+ 3206 10539
+ 3206 10674
= 10675 3769
= 10674 1
+ 1021 6231
+ 1032 6233
= 10679 1394
refl 10678
law 10681
subst 10680 6231 6158 6291 10682
spec 10668 5917 10669
subst 10677 10678 10655 10683 10684
refl 10673
law 10686
subst 10676 10672 10655 10685 10687
spec 4662 10536 4668
subst 10654 10673 10656 10688 10689
subst 10654 10656 10636 10671 10690
refl 10650
law 10692
subst 10653 10649 10636 10691 10693
spec 6303 10536 6304
subst 10635 10650 10637 10694 10695
subst 10635 10637 10613 10648 10696
refl 10631
law 10698
subst 10634 10630 10613 10697 10699
spec 6313 10536 6314
subst 10612 10631 10614 10700 10701
subst 10612 10614 10594 10629 10702
refl 10608
law 10704
subst 10611 10607 10594 10703 10705
spec 6323 10536 6324
subst 10593 10608 10595 10706 10707
subst 10593 10595 10571 10606 10708
refl 10589
law 10710
subst 10592 10588 10571 10709 10711
spec 6333 10536 6334
subst 10570 10589 10572 10712 10713
subst 10570 10572 10562 10587 10714
refl 10566
law 10716
subst 10569 10565 10562 10715 10717
spec 6343 10536 6344
subst 10561 10566 10563 10718 10719
subst 10561 10563 10549 10564 10720
refl 10557
law 10722
subst 10560 10556 10549 10721 10723
spec 6352 10536 6353
subst 10548 10557 10550 10724 10725
subst 10548 10550 10532 10555 10726
refl 10543
law 10728
subst 10547 10542 10532 10727 10729
+ 10538 1
+ 1021 6350
= 10731 10732
+ 1032 5
+ 10734 1
+ 1032 8
= 10735 10736
all 10737
spec 23 1111 1180
spec 10738 5911 10739
spec 10733 10536 10740
subst 10541 10543 10533 10730 10741
+ 10535 3111
+ 10538 3114
= 10744 10731
= 3114 1394
subst 10746 3081 5917 6654 10527
refl 10743
law 10748
subst 10745 3111 10536 10747 10749
= 3115 10463
= 3113 10546
subst 10752 3079 5911 6981 10493
refl 3112
law 10754
subst 10751 3110 10535 10753 10755
subst 3116 10743 10537 10750 10756
subst 3116 10537 10533 10742 10757
subst 10534 3112 10533 10758 10755
+ 1111 1021
+ 3192 10760
+ 3221 1376
= 10762 1
+ 1111 10549
+ 935 10764
+ 1032 3220
+ 1021 10766
+ 3141 10767
= 10768 1
+ 1111 10550
+ 3141 10766
+ 1021 10771
= 10772 10546
refl 10770
law 10774
subst 10773 10550 10532 10555 10775
+ 3141 10546
+ 1021 3276
= 10777 10778
spec 3283 1111 3284
spec 10779 10549 10780
subst 10769 10770 10533 10776 10781
+ 3191 10760
+ 935 10783
+ 3220 1376
+ 3141 10785
= 10786 3276
= 10785 1
+ 1111 10562
+ 935 10789
+ 1032 3219
+ 1021 10791
+ 3141 10792
= 10793 1
+ 1111 10563
+ 3141 10791
+ 1021 10796
= 10797 10546
refl 10795
law 10799
subst 10798 10563 10549 10564 10800
spec 10779 10562 10780
subst 10794 10795 10764 10801 10802
+ 3190 10760
+ 935 10804
+ 3219 1376
+ 3141 10806
= 10807 3276
= 10806 1
+ 1021 3189
+ 1111 10810
+ 935 10811
+ 1032 3218
+ 1021 10813
+ 3141 10814
= 10815 1
+ 935 10810
+ 1111 10817
+ 3141 10813
+ 1021 10819
= 10820 10546
spec 10553 3189 10554
refl 10818
law 10823
subst 10821 10817 10562 10822 10824
spec 10779 10810 10780
subst 10816 10818 10789 10825 10826
+ 3189 10760
+ 935 10828
+ 3218 1376
+ 3141 10830
= 10831 3276
= 10830 1
+ 1021 3188
+ 1111 10834
+ 935 10835
+ 1032 3217
+ 1021 10837
+ 3141 10838
= 10839 1
+ 935 10834
+ 1111 10841
+ 3141 10837
+ 1021 10843
= 10844 10546
spec 10553 3188 10554
refl 10842
law 10847
subst 10845 10841 10810 10846 10848
spec 10779 10834 10780
subst 10840 10842 10811 10849 10850
+ 3188 10760
+ 935 10852
+ 3217 1376
+ 3141 10854
= 10855 3276
= 10854 1
+ 1021 3187
+ 1111 10858
+ 933 10859
+ 1032 3216
+ 1021 10861
+ 3142 10862
= 10863 1
+ 933 10858
+ 1111 10865
+ 3142 10861
+ 1021 10867
= 10868 10546
+ 3142 1394
+ 1032 3415
= 10870 10871
spec 3422 1021 3423
spec 10872 3187 10873
refl 10866
law 10875
subst 10869 10865 10834 10874 10876
+ 3142 10546
+ 1021 3415
= 10878 10879
spec 3422 1111 3423
spec 10880 10858 10881
subst 10864 10866 10835 10877 10882
+ 3187 10760
+ 933 10884
+ 3216 1376
+ 3142 10886
= 10887 3415
= 10886 1
+ 1021 3186
+ 1111 10890
+ 933 10891
+ 1032 3215
+ 1021 10893
+ 3142 10894
= 10895 1
+ 933 10890
+ 1111 10897
+ 3142 10893
+ 1021 10899
= 10900 10546
spec 10872 3186 10873
refl 10898
law 10903
subst 10901 10897 10858 10902 10904
spec 10880 10890 10881
subst 10896 10898 10859 10905 10906
+ 3186 10760
+ 933 10908
+ 3215 1376
+ 3142 10910
= 10911 3415
= 10910 1
+ 1021 3185
+ 1111 10914
+ 3140 10915
+ 1032 3214
+ 1021 10917
+ 3204 10918
= 10919 1
+ 3140 10914
+ 1111 10921
+ 3204 10917
+ 1021 10923
= 10924 10546
spec 10584 3185 10585
refl 10922
law 10927
subst 10925 10921 10890 10926 10928
+ 3204 10546
+ 1021 3582
= 10930 10931
spec 3590 1111 3591
spec 10932 10914 10933
subst 10920 10922 10891 10929 10934
+ 3185 10760
+ 3140 10936
+ 3214 1376
+ 3204 10938
= 10939 3582
= 10938 1
+ 1021 3184
+ 1111 10942
+ 3140 10943
+ 1032 3213
+ 1021 10945
+ 3204 10946
= 10947 1
+ 3140 10942
+ 1111 10949
+ 3204 10945
+ 1021 10951
= 10952 10546
spec 10584 3184 10585
refl 10950
law 10955
subst 10953 10949 10914 10954 10956
spec 10932 10942 10933
subst 10948 10950 10915 10957 10958
+ 3184 10760
+ 3140 10960
+ 3213 1376
+ 3204 10962
= 10963 3582
= 10962 1
+ 1021 3183
+ 1111 10966
+ 3141 10967
+ 1032 3212
+ 1021 10969
+ 3143 10970
= 10971 1
+ 3141 10966
+ 1111 10973
+ 3143 10969
+ 1021 10975
= 10976 10546
spec 10626 3183 10627
refl 10974
law 10979
subst 10977 10973 10942 10978 10980
+ 3143 10546
+ 1021 3280
= 10982 10983
spec 3772 1111 3773
spec 10984 10966 10985
subst 10972 10974 10943 10981 10986
+ 3183 10760
+ 3141 10988
+ 3212 1376
+ 3143 10990
= 10991 3280
= 10990 1
+ 1021 3182
+ 1111 10994
+ 3141 10995
+ 1032 3211
+ 1021 10997
+ 3143 10998
= 10999 1
+ 3141 10994
+ 1111 11001
+ 3143 10997
+ 1021 11003
= 11004 10546
spec 10626 3182 10627
refl 11002
law 11007
subst 11005 11001 10966 11006 11008
spec 10984 10994 10985
subst 11000 11002 10967 11009 11010
+ 3182 10760
+ 3141 11012
+ 3211 1376
+ 3143 11014
= 11015 3280
= 11014 1
+ 1021 3181
+ 1111 11018
+ 3142 11019
+ 1032 3210
+ 1021 11021
+ 3205 11022
= 11023 1
+ 3142 11018
+ 1111 11025
+ 3205 11021
+ 1021 11027
= 11028 10546
+ 3205 1394
+ 1032 3419
= 11030 11031
spec 3995 1021 3996
spec 11032 3181 11033
refl 11026
law 11035
subst 11029 11025 10994 11034 11036
+ 3205 10546
+ 1021 3419
= 11038 11039
spec 3995 1111 3996
spec 11040 11018 11041
subst 11024 11026 10995 11037 11042
+ 3181 10760
+ 3142 11044
+ 3210 1376
+ 3205 11046
= 11047 3419
= 11046 1
+ 1021 3180
+ 1111 11050
+ 3142 11051
+ 1032 3209
+ 1021 11053
+ 3205 11054
= 11055 1
+ 3142 11050
+ 1111 11057
+ 3205 11053
+ 1021 11059
= 11060 10546
spec 11032 3180 11033
refl 11058
law 11063
subst 11061 11057 11018 11062 11064
spec 11040 11050 11041
subst 11056 11058 11019 11065 11066
+ 3180 10760
+ 3142 11068
+ 3209 1376
+ 3205 11070
= 11071 3419
= 11070 1
+ 1021 3179
+ 1111 11074
+ 3143 11075
+ 1032 3208
+ 1021 11077
+ 3206 11078
= 11079 1
+ 3143 11074
+ 1111 11081
+ 3206 11077
+ 1021 11083
= 11084 10546
spec 10668 3179 10669
refl 11082
law 11087
subst 11085 11081 11050 11086 11088
+ 3206 10546
+ 1021 3769
= 11090 11091
spec 4235 1111 4236
spec 11092 11074 11093
subst 11080 11082 11051 11089 11094
+ 3179 10760
+ 3143 11096
+ 3208 1376
+ 3206 11098
= 11099 3769
= 11098 1
+ 1021 3178
+ 1111 11102
+ 3143 11103
+ 1032 3207
+ 1021 11105
+ 3206 11106
= 11107 1
+ 3143 11102
+ 1111 11109
+ 3206 11105
+ 1021 11111
= 11112 10546
spec 10668 3178 10669
refl 11110
law 11115
subst 11113 11109 11074 11114 11116
spec 11092 11102 11093
subst 11108 11110 11075 11117 11118
+ 3178 10760
+ 3143 11120
+ 3207 1376
+ 3206 11122
= 11123 3769
= 11122 1
+ 1021 3143
+ 1111 11126
+ 3143 11127
+ 1032 3206
+ 1021 11129
+ 3206 11130
= 11131 1
+ 3143 11126
+ 1111 11133
+ 3206 11129
+ 1021 11135
= 11136 10546
spec 10668 3143 10669
refl 11134
law 11139
subst 11137 11133 11102 11138 11140
spec 11092 11126 11093
subst 11132 11134 11103 11141 11142
+ 3143 10760
+ 3143 11144
+ 3206 1376
+ 3206 11146
= 11147 3769
= 11146 1
+ 3143 1021
+ 1111 11150
+ 3206 1032
+ 1021 11152
= 11153 10546
spec 9206 1021 9207
refl 11151
law 11156
subst 11154 11150 11126 11155 11157
spec 11092 1021 11093
subst 11149 11151 11127 11158 11159
refl 11145
law 11161
subst 11148 11144 11127 11160 11162
spec 4662 10760 4668
subst 11125 11145 11128 11163 11164
subst 11125 11128 11103 11143 11165
refl 11121
law 11167
subst 11124 11120 11103 11166 11168
spec 4677 10760 4678
subst 11101 11121 11104 11169 11170
subst 11101 11104 11075 11119 11171
refl 11097
law 11173
subst 11100 11096 11075 11172 11174
spec 4687 10760 4688
subst 11073 11097 11076 11175 11176
subst 11073 11076 11051 11095 11177
refl 11069
law 11179
subst 11072 11068 11051 11178 11180
spec 4697 10760 4703
subst 11049 11069 11052 11181 11182
subst 11049 11052 11019 11067 11183
refl 11045
law 11185
subst 11048 11044 11019 11184 11186
spec 4712 10760 4713
subst 11017 11045 11020 11187 11188
subst 11017 11020 10995 11043 11189
refl 11013
law 11191
subst 11016 11012 10995 11190 11192
spec 4722 10760 4728
subst 10993 11013 10996 11193 11194
subst 10993 10996 10967 11011 11195
refl 10989
law 11197
subst 10992 10988 10967 11196 11198
spec 4737 10760 4738
subst 10965 10989 10968 11199 11200
subst 10965 10968 10943 10987 11201
refl 10961
law 11203
subst 10964 10960 10943 11202 11204
spec 4747 10760 4753
subst 10941 10961 10944 11205 11206
subst 10941 10944 10915 10959 11207
refl 10937
law 11209
subst 10940 10936 10915 11208 11210
spec 4762 10760 4763
subst 10913 10937 10916 11211 11212
subst 10913 10916 10891 10935 11213
refl 10909
law 11215
subst 10912 10908 10891 11214 11216
spec 4772 10760 4778
subst 10889 10909 10892 11217 11218
subst 10889 10892 10859 10907 11219
refl 10885
law 11221
subst 10888 10884 10859 11220 11222
spec 4787 10760 4788
subst 10857 10885 10860 11223 11224
subst 10857 10860 10835 10883 11225
refl 10853
law 11227
subst 10856 10852 10835 11226 11228
spec 4797 10760 4803
subst 10833 10853 10836 11229 11230
subst 10833 10836 10811 10851 11231
refl 10829
law 11233
subst 10832 10828 10811 11232 11234
spec 4812 10760 4813
subst 10809 10829 10812 11235 11236
subst 10809 10812 10789 10827 11237
refl 10805
law 11239
subst 10808 10804 10789 11238 11240
spec 4822 10760 4823
subst 10788 10805 10790 11241 11242
subst 10788 10790 10764 10803 11243
refl 10784
law 11245
subst 10787 10783 10764 11244 11246
spec 4832 10760 4833
subst 10763 10784 10765 11247 11248
subst 10763 10765 10533 10782 11249
+ 3192 1140
+ 3221 1033
= 11252 4830
+ 1 1032
= 1394 11254
spec 15 1021 1180
spec 11255 1111 11256
refl 11251
law 11258
subst 11253 1140 10760 11257 11259
= 3108 3086
refl 3083
law 11262
subst 11261 3082 3192 6986 11263
subst 3109 11251 10761 11260 11264
subst 3109 10761 10533 11250 11265
subst 3109 10533 3112 10759 11266
subst 3109 3112 3084 10531 11267
mp 3085 3101 11268
intro 11269
intro 11270
intro 11271
intro 11272
gen 11273
gen 11274
gen 11275
gen 11276
gen 11277
gen 11278
mp 1156 3077 11279
intro 11280
= 1317 1
= 1378 1
* 5 17
* 241 11284
+ 1111 11285
* 241 935
+ 1021 11287
= 11288 1
+ 11284 11284
+ 1111 11290
* 241 495
+ 1021 11292
= 1 11293
= 11293 10546
= 11292 1
* 1205 11284
* 1205 935
= 11298 1
* 51 11284
+ 11300 11300
+ 5320 5320
= 11302 1
+ 11284 11300
+ 935 5320
+ 935 1
= 11305 11306
spec 56 11284 1180
refl 11304
law 11309
subst 11307 11300 11284 11308 11310
+ 1 5320
= 11302 11312
refl 11301
law 11314
subst 11313 11300 11284 11308 11315
subst 11303 11304 11290 11311 11316
spec 1919 11284 1925
subst 11299 11301 11290 11317 11318
* 1205 69
* 1205 495
= 11321 1917
= 258 2014
spec 66 17 1180
spec 11323 5 11324
refl 11320
law 11326
subst 11322 69 11284 11325 11327
* 1 495
= 11292 11329
refl 1112
law 11331
subst 11330 241 1205 1285 11332
subst 11296 11320 11297 11328 11333
subst 11296 11297 11290 11319 11334
refl 1113
law 11336
subst 11295 1112 11290 11335 11337
subst 11294 1113 11291 11338 11337
= 11288 10546
= 11287 1
* 1 935
= 11287 11342
refl 11285
law 11344
subst 11343 241 1205 1285 11345
subst 11341 11297 11290 11319 11346
refl 11286
law 11348
subst 11340 11285 11290 11347 11349
subst 11289 11291 1113 11339 11350
= 25 117
+ 1111 11287
= 1378 11353
imp 11352 11354
+ 1316 1021
* 241 153
+ 1111 11357
= 11356 11358
imp 123 11359
all 11360
spec 1117 5 1180
spec 11361 17 11362
spec 11355 1 11363
mp 111 1180 1180
mp 206 11364 11365
subst 11283 11286 1113 11351 11366
subst 11282 1376 1113 11367 1609
mp 1114 1180 11368
intro 11369
+ 1111 11292
= 1317 11371
imp 119 11372
= 133 5
+ 1353 1021
* 241 331
+ 1111 11376
= 11375 11377
imp 11374 11378
all 11379
spec 1117 17 1180
spec 11380 5 11381
spec 11373 1 11382
mp 110 11383 1180
mp 1114 1180 11384
intro 11385
mp 111 11370 11386
intro 11387
dne 11388
intro 11389
gen 11390
gen 11391
gen 11392
mp 1122 11281 11393
intro 11394
* 25 25
+ 1032 11396
* 140 140
+ 1316 11398
= 11399 1
* 241 1861
+ 1111 11401
* 241 258
+ 1021 11403
= 11404 11293
= 1 140
refl 25
law 11407
subst 11406 25 5 1180 11408
subst 11405 5 25 11409 11337
+ 1928 1366
+ 1928 11411
+ 1111 11412
* 117 140
* 241 11414
+ 1021 11415
= 1 11416
= 11416 10546
= 11415 1
+ 1928 1032
* 1205 11420
* 5 117
+ 11422 1316
* 1205 11423
= 11424 1
+ 11420 11420
+ 11423 11423
= 11427 1
+ 1032 11420
+ 1928 11429
+ 1316 11423
+ 11422 11431
+ 11422 1
= 11432 11433
+ 1316 11433
+ 11422 1450
= 11435 11436
spec 1654 1928 1655
spec 11437 1032 11438
refl 11430
law 11440
subst 11434 11429 11411 11439 11441
+ 11423 1
= 11443 11436
+ 933 5
+ 11445 1
+ 933 8
= 11446 11447
all 11448
spec 23 1928 1180
spec 11449 1032 11450
spec 11444 11420 11451
subst 11428 11430 11412 11442 11452
* 51 11420
+ 11454 11454
* 51 11423
+ 11456 11456
= 11457 1
+ 11420 11454
+ 11423 11456
= 11460 11443
= 11456 1
* 51 1928
+ 11463 5309
* 51 11422
+ 11465 5312
= 11466 1
+ 1928 5309
+ 11422 5312
= 11469 11433
refl 11468
law 11471
subst 11470 5309 1032 5470 11472
+ 1 5312
= 11466 11474
spec 56 1928 1180
refl 11464
law 11477
subst 11475 11463 1928 11476 11478
subst 11467 11468 11420 11473 11479
* 51 11433
+ 11465 55
= 11481 11482
spec 2287 1928 2288
spec 11483 1032 11484
subst 11462 11464 11420 11480 11485
refl 11459
law 11487
subst 11461 11454 11420 11486 11488
+ 1 11456
= 11457 11490
refl 11455
law 11492
subst 11491 11454 11420 11486 11493
subst 11458 11459 11426 11489 11494
spec 1919 11420 1925
subst 11425 11455 11426 11495 11496
subst 11425 11426 11412 11453 11497
* 1205 1861
* 1205 11414
= 11500 1917
= 11414 1
* 17 42
* 117 665
= 11504 1
+ 70 1032
+ 153 1316
= 11507 1606
spec 11323 1 11324
refl 11506
law 11510
subst 11508 70 1928 11509 11511
spec 1966 1 1967
spec 1866 17 11513
subst 11505 11506 11420 11512 11514
= 11414 258
+ 1 117
= 118 11517
spec 15 17 1180
spec 11518 1 11519
refl 1861
law 11521
subst 11516 25 42 11520 11522
subst 11502 11503 11420 11515 11523
refl 11499
law 11525
subst 11501 1861 11420 11524 11526
* 1 11414
= 11415 11528
refl 11401
law 11530
subst 11529 241 1205 1285 11531
subst 11419 11499 11421 11527 11532
subst 11419 11421 11412 11498 11533
refl 11402
law 11535
subst 11418 11401 11412 11534 11536
subst 11417 11402 11413 11537 11536
+ 1928 11420
+ 1111 11539
+ 1032 11540
+ 11422 11423
+ 1021 11542
+ 1316 11543
= 11544 1
+ 1032 11539
+ 1111 11546
+ 1316 11542
+ 1021 11548
= 11549 10546
= 11548 1
spec 11437 11420 11438
subst 11551 11430 11412 11442 11552
refl 11547
law 11554
subst 11550 11546 11412 11553 11555
+ 1316 10546
+ 1021 1450
= 11557 11558
spec 1654 1111 1655
spec 11559 11539 11560
subst 11545 11547 11413 11556 11561
= 11399 1450
= 11398 1
* 42 42
* 665 665
= 11566 1
+ 1111 1928
+ 11568 11420
+ 1021 11422
+ 11570 1
+ 1021 11433
= 11571 11572
spec 10738 1928 10739
spec 11573 11420 11574
* 1 42
+ 11576 11503
* 5 665
+ 11578 11504
= 11579 1
+ 11568 11503
+ 11570 11504
= 11582 11571
refl 11581
law 11584
subst 11583 11503 11420 11515 11585
+ 1 11504
= 11579 11587
* 5 8
+ 1021 59
= 11589 11590
spec 74 1 1180
spec 73 1 11592
spec 11591 17 11593
refl 11577
law 11595
subst 11588 11576 11568 11594 11596
subst 11580 11581 11569 11586 11597
* 665 1
+ 59 258
= 11599 11600
spec 80 1 1180
spec 79 17 11602
spec 11601 42 11603
subst 11567 11577 11569 11598 11604
subst 11567 11569 11540 11575 11605
* 42 25
* 665 140
= 11608 11599
refl 11607
law 11610
subst 11609 25 42 11520 11611
* 1 140
= 11398 11613
refl 11396
law 11615
subst 11614 25 42 11520 11616
subst 11564 11607 11565 11612 11617
subst 11564 11565 11540 11606 11618
refl 11397
law 11620
subst 11563 11396 11540 11619 11621
subst 11400 11541 11413 11562 11622
subst 11400 11413 11402 11538 11623
subst 11400 11402 1113 11410 11624
+ 1316 1111
= 11626 11399
refl 5
law 11628
subst 432 5 25 11409 11629
subst 11627 25 5 11630 11621
subst 11282 11397 1113 11625 11631
intro 11632
gen 11633
gen 11634
gen 11635
mp 1118 11395 11636
intro 11637
imp 1175 89
all 11639
imp 11640 89
imp 2445 89
all 11642
imp 11643 89
imp 2433 1175
imp 11644 11645
imp 11641 1107
all 11647
spec 1092 241 1180
spec 11648 5 11649
spec 11646 1 11650
imp 876 11641
imp 11641 876
imp 11653 89
imp 11652 11654
spec 251 5 1180
mp 11652 1180 1180
intro 11657
intro 11658
mp 11655 11656 11659
intro 11660
dne 11661
mp 876 11662 1180
mp 11641 11651 11663
mp 1106 11664 1180
intro 11665
gen 11666
intro 11667
gen 11668
mp 1110 11638 11669
intro 11670
= 153 17
= 117 0
imp 11673 89
= 151 1
= 151 333
imp 11673 196
= 358 132
imp 11678 89
all 11679
imp 11680 89
= 563 117
imp 11682 89
imp 562 11683
imp 11684 89
imp 11685 89
all 11686
imp 11687 89
imp 11681 11688
imp 11689 89
imp 11677 11690
imp 11691 89
imp 11673 431
= 152 117
imp 11694 89
imp 562 11695
imp 11696 89
imp 11697 89
all 11698
imp 11699 89
imp 11681 11700
imp 11701 89
imp 11693 11702
imp 11703 89
imp 712 407
= 7 748
imp 11706 89
all 11707
imp 11708 89
+ 958 1
= 11710 132
imp 11711 89
imp 11709 11712
imp 11713 89
imp 11714 89
all 11715
imp 11716 89
imp 718 11717
imp 11718 89
imp 11705 11719
imp 11720 89
imp 712 196
+ 298 1
= 11723 132
imp 11724 89
imp 11709 11725
imp 11726 89
imp 11727 89
all 11728
imp 11729 89
imp 718 11730
imp 11731 89
imp 11722 11732
imp 11733 89
imp 11734 569
imp 11721 11735
= 297 0
imp 11737 431
= 358 748
imp 11739 89
all 11740
imp 11741 89
= 7 1158
imp 11743 89
all 11744
imp 11745 89
* 748 17
+ 11747 1
= 11748 297
imp 11749 89
imp 11746 11750
imp 11751 89
imp 11752 89
all 11753
imp 11754 89
imp 11742 11755
imp 11756 89
imp 11738 11757
imp 11758 89
imp 11737 196
+ 749 1
= 11761 297
imp 11762 89
imp 11746 11763
imp 11764 89
imp 11765 89
all 11766
imp 11767 89
imp 11742 11768
imp 11769 89
imp 11760 11770
imp 11771 89
imp 11772 109
imp 11759 11773
all 11774
= 496 748
imp 11776 89
imp 494 11777
imp 11778 89
imp 11779 89
all 11780
imp 11781 89
imp 413 11782
imp 11783 89
imp 490 11784
imp 11785 89
= 1060 748
imp 11787 89
imp 494 11788
imp 11789 89
imp 11790 89
all 11791
imp 11792 89
imp 413 11793
imp 11794 89
imp 1059 11795
imp 11796 89
imp 11797 109
imp 11786 11798
all 11799
all 11800
spec 1076 17 1180
spec 11801 117 11802
spec 11775 5 11803
spec 11736 1 11804
mp 11704 11805 1180
+ 258 0
= 11807 17
imp 11808 89
imp 11681 11809
imp 11810 89
imp 712 431
+ 6902 1
= 11813 132
imp 11814 89
imp 11709 11815
imp 11816 89
imp 11817 89
all 11818
imp 11819 89
imp 718 11820
imp 11821 89
imp 11812 11822
imp 11823 89
imp 11685 11824
imp 11727 11759
all 11826
= 393 297
imp 11828 89
imp 392 11829
imp 11830 89
imp 11831 11786
all 11832
all 11833
spec 511 17 1180
spec 11834 117 11835
spec 11827 1 11836
spec 11825 0 11837
= 0 117
imp 11839 89
= 2 132
imp 11841 89
all 11842
imp 11843 89
imp 1197 362
imp 102 11845
spec 215 0 1180
spec 11846 117 11847
spec 102 117 1180
mp 11844 11848 11849
refl 0
law 11851
subst 196 0 117 1180 11852
mp 11673 1180 11853
intro 11854
mp 11840 11850 11855
mp 11681 1180 11856
+ 331 0
= 11858 1
= 1 331
spec 5741 1 5742
refl 258
law 11862
subst 11860 258 2014 11861 11863
+ 2014 0
add0 2014
law 11866
= 11858 10453
refl 11807
law 11869
subst 11868 258 2014 11861 11870
subst 11859 11865 2014 11867 11871
subst 11859 2014 258 11864 11872
subst 11859 258 17 1180 11873
mp 11808 11857 11874
intro 11875
mp 11811 11838 11876
mp 11692 11806 11877
refl 153
law 11879
subst 11676 5 1 11878 11880
subst 11675 258 17 1180 11881
mp 11672 1180 11882
intro 11883
* 0 17
= 11885 1
= 695 1
= 695 64
subst 2046 117 0 1180 2050
refl 48
law 11890
subst 11888 0 117 11889 11891
subst 11887 258 17 1180 11892
= 1 695
spec 49 1 1180
subst 11894 48 0 11895 11891
spec 49 5 1180
subst 11886 0 48 11896 11897
subst 11886 48 17 11893 11898
= 151 1928
subst 11900 117 0 1180 11880
subst 11675 695 17 11899 11901
mp 11672 1180 11902
intro 11903
mp 11674 11884 11904
intro 11905
dne 11906
mp 11672 1180 11907
intro 11908
gen 11909
mp 261 1180 11910
intro 11911
dne 11912
intro 11913
intro 11914
gen 11915
gen 11916
gen 11917
mp 1093 11671 11918
intro 11919
imp 407 89
mp 504 1180 1180
intro 11922
intro 11923
mp 506 1180 11924
intro 11925
dne 11926
= 0 17
imp 11928 89
= 2 117
imp 11930 89
all 11931
imp 11932 89
spec 11846 17 11847
spec 102 17 1180
mp 11933 11934 11935
subst 196 0 17 1180 11852
mp 407 1180 11937
intro 11938
mp 11929 11936 11939
mp 413 11927 11940
= 152 297
imp 11942 89
imp 562 11943
imp 11944 89
imp 11945 89
all 11946
imp 11947 89
imp 11681 11948
imp 11949 89
imp 11693 11950
mp 11949 1180 1180
intro 11952
intro 11953
mp 11951 1180 11954
intro 11955
dne 11956
mp 11681 11957 11856
= 117 17
imp 11959 192
+ 553 5
= 11961 297
imp 11962 89
imp 722 11963
imp 11964 89
= 548 748
imp 11966 89
all 11967
imp 11968 89
+ 1123 17
= 11970 748
imp 11971 89
imp 11969 11972
imp 11973 89
= 11710 748
imp 11975 89
imp 11709 11976
imp 11977 89
= 132 117
imp 11979 570
imp 11980 89
imp 11978 11981
imp 11974 11982
= 527 1158
imp 11984 89
all 11985
imp 11986 89
+ 2071 117
= 11988 1158
imp 11989 89
imp 11987 11990
imp 11991 89
= 11761 1158
imp 11993 89
imp 11746 11994
imp 11995 89
= 297 5
= 117 1
imp 11998 89
imp 11997 11999
imp 12000 89
imp 11996 12001
imp 11992 12002
all 12003
= 548 1157
imp 12005 89
all 12006
imp 12007 89
+ 2077 17
= 12009 1157
imp 12010 89
imp 12008 12011
imp 12012 89
= 7 1157
imp 12014 89
all 12015
imp 12016 89
+ 5833 1
= 12018 1157
imp 12019 89
imp 12017 12020
imp 12021 89
= 748 5
imp 12023 570
imp 12024 89
imp 12022 12025
imp 12013 12026
all 12027
all 12028
= 548 1309
imp 12030 89
all 12031
imp 12032 89
* 1157 117
+ 12034 17
= 12035 1309
imp 12036 89
imp 12033 12037
imp 12038 89
= 7 1309
imp 12040 89
all 12041
imp 12042 89
* 1157 5
+ 12044 1
= 12045 1309
imp 12046 89
imp 12043 12047
imp 12048 89
imp 12049 572
imp 12039 12050
all 12051
all 12052
all 12053
= 554 1314
imp 12055 89
imp 552 12056
imp 12057 89
= 563 1314
imp 12059 89
imp 562 12060
imp 12061 89
imp 12062 572
imp 12058 12063
all 12064
all 12065
all 12066
all 12067
spec 579 297 1180
spec 12068 132 12069
spec 12054 117 12070
spec 12029 5 12071
spec 12004 17 12072
spec 11983 1 12073
mp 11965 12074 1180
mp 11945 12075 1180
mp 11959 1180 1180
intro 12077
intro 12078
mp 11960 12076 12079
intro 12080
dne 12081
intro 12082
mp 11942 1180 1180
intro 12084
intro 12085
mp 11944 1180 12086
intro 12087
dne 12088
mp 11942 12083 12089
intro 12090
mp 562 1180 1180
intro 12092
intro 12093
mp 11944 1180 12094
intro 12095
dne 12096
mp 562 12091 12097
intro 12098
mp 11945 12099 1180
mp 11959 1180 12100
intro 12101
gen 12102
mp 11947 11958 12103
intro 12104
dne 12105
intro 12106
mp 497 1180 1180
intro 12108
intro 12109
mp 499 1180 12110
intro 12111
dne 12112
mp 497 12107 12113
intro 12114
mp 494 1180 1180
intro 12116
intro 12117
mp 499 1180 12118
intro 12119
dne 12120
mp 494 12115 12121
intro 12122
mp 500 12123 1180
mp 37 1180 12124
intro 12125
gen 12126
mp 502 11941 12127
intro 12128
dne 12129
mp 109 1180 12130
intro 12131
mp 1059 1180 1180
intro 12133
intro 12134
mp 1070 1180 12135
intro 12136
dne 12137
mp 407 12138 1180
refl 1
law 12140
subst 463 1 0 12139 12141
mp 490 1180 1180
intro 12143
intro 12144
mp 506 1180 12145
intro 12146
dne 12147
mp 407 12148 1180
subst 569 0 1 12142 12149
mp 109 1180 12150
intro 12151
mp 11921 12132 12152
intro 12153
dne 12154
intro 12155
intro 12156
gen 12157
gen 12158
gen 12159
gen 12160
mp 1077 11920 12161
intro 12162
spec 251 1 1180
mp 248 1180 1180
intro 12165
intro 12166
mp 250 12164 12167
intro 12168
dne 12169
+ 17 863
+ 0 242
= 12171 12172
imp 12173 89
all 12174
imp 12175 89
imp 12176 89
all 12177
imp 12178 89
imp 12179 246
spec 295 241 1180
spec 12180 1 12181
+ 0 863
= 12183 865
imp 12184 89
all 12185
imp 12186 89
imp 12187 89
all 12188
imp 12189 89
imp 12190 12179
= 12171 1045
imp 12192 89
all 12193
imp 12194 89
imp 12195 89
all 12196
imp 12197 89
imp 872 12198
all 12199
spec 353 241 1180
spec 12200 0 12201
spec 12191 1 12202
+ 117 0
+ 12204 863
+ 638 242
= 12205 12206
imp 12207 89
all 12208
imp 12209 89
imp 12210 89
all 12211
imp 12212 89
+ 17 0
+ 12214 863
+ 619 242
= 12215 12216
imp 12217 89
all 12218
imp 12219 89
imp 12220 89
all 12221
imp 12222 89
= 12183 1045
imp 12224 89
all 12225
imp 12226 89
imp 12227 89
all 12228
imp 12229 89
imp 12223 12230
all 12231
+ 617 863
= 12233 12216
imp 12234 89
all 12235
imp 12236 89
imp 12237 89
all 12238
imp 12239 89
imp 12240 1052
all 12241
all 12242
spec 631 241 1180
spec 12243 0 12244
spec 12232 1 12245
spec 12231 5 12246
+ 132 0
+ 12248 863
= 12249 865
imp 12250 89
all 12251
imp 12252 89
imp 12253 89
all 12254
imp 12255 89
= 1 18
refl 8
law 12258
subst 12257 8 17 11365 12259
+ 297 242
= 12171 12261
imp 12262 89
all 12263
imp 12264 89
imp 12265 89
all 12266
imp 12267 89
+ 5 0
= 1 12214
add0 5
law 12271
refl 12269
law 12273
subst 12270 12269 5 12272 12274
+ 297 863
= 12276 865
imp 12277 89
all 12278
imp 12279 89
imp 12280 89
all 12281
imp 12282 89
imp 12283 12268
spec 12200 17 12201
spec 12284 5 12285
mp 1052 12286 1180
subst 12268 5 12269 12275 12287
subst 12256 17 8 12260 12288
mp 12213 12247 12289
mp 12190 12203 12290
mp 12179 12182 12291
mp 246 12170 12292
mp 240 1180 12293
intro 12294
+ 138 242
= 12249 12296
imp 12297 89
all 12298
imp 12299 89
imp 12300 89
all 12301
imp 12302 89
spec 12231 17 12246
+ 297 0
+ 12305 863
= 12306 865
imp 12307 89
all 12308
imp 12309 89
imp 12310 89
all 12311
imp 12312 89
+ 132 242
= 12171 12314
imp 12315 89
all 12316
imp 12317 89
imp 12318 89
all 12319
imp 12320 89
= 1 12204
add0 17
law 12323
refl 12214
law 12325
subst 12322 12214 17 12324 12326
subst 12321 17 12214 12327 1180
subst 12313 5 25 11409 12328
mp 12303 12304 12329
mp 12190 12203 12330
mp 12179 12182 12331
mp 246 12170 12332
mp 240 1180 12333
intro 12334
mp 111 12295 12335
intro 12336
dne 12337
intro 12338
intro 12339
gen 12340
gen 12341
gen 12342
mp 1058 12163 12343
intro 12344
= 140 236
imp 12346 89
all 12347
imp 12348 89
imp 1173 240
imp 240 1173
imp 12351 89
imp 12350 12352
imp 12353 89
imp 12349 12354
imp 12354 12349
imp 12356 89
imp 12355 12357
imp 12358 89
spec 917 5 1180
spec 12359 1 12360
mp 913 1180 1180
intro 12362
intro 12363
mp 915 12361 12364
intro 12365
dne 12366
spec 1030 1 1180
mp 1026 1180 1180
intro 12369
intro 12370
mp 1029 12368 12371
intro 12372
dne 12373
= 1032 236
imp 12375 89
all 12376
imp 12377 89
imp 12378 1025
imp 1025 12378
imp 12380 89
imp 12379 12381
imp 12382 89
imp 1037 12383
imp 12383 1037
imp 12385 89
imp 12384 12386
= 1405 236
imp 12388 89
all 12389
imp 12390 89
= 1316 236
imp 12392 89
all 12393
imp 12394 89
imp 12395 240
imp 240 12395
imp 12397 89
imp 12396 12398
imp 12399 89
imp 12391 12400
imp 12400 12391
imp 12402 89
imp 12401 12403
imp 12404 89
spec 917 1021 1180
spec 12405 1111 12406
mp 12384 1180 1180
intro 12408
intro 12409
mp 12387 12407 12410
intro 12411
dne 12412
mp 1037 12413 1180
mp 12379 1180 1180
intro 12415
intro 12416
mp 12382 12414 12417
intro 12418
dne 12419
imp 12378 876
imp 876 12378
imp 12422 89
imp 12421 12423
spec 1030 5 1180
mp 12422 1180 1180
intro 12426
intro 12427
mp 12424 12425 12428
intro 12429
dne 12430
mp 876 12431 1180
mp 12378 12420 12432
mp 1025 12374 12433
intro 12434
mp 877 1180 12435
mp 12421 1180 1180
intro 12437
intro 12438
mp 12424 12425 12439
intro 12440
dne 12441
mp 12380 1180 1180
intro 12443
intro 12444
mp 12382 12414 12445
intro 12446
dne 12447
mp 1027 1180 1180
intro 12449
intro 12450
mp 1029 12368 12451
intro 12452
dne 12453
mp 240 12454 1180
mp 1025 12448 12455
mp 12378 12442 12456
intro 12457
mp 878 12436 12458
intro 12459
mp 881 12367 12460
mp 911 1180 12461
= 1044 865
imp 12463 89
all 12464
imp 12465 89
imp 12466 89
all 12467
imp 12468 89
imp 12469 12354
imp 12354 12469
imp 12471 89
imp 12470 12472
imp 12473 89
spec 887 5 1180
spec 12474 1 12475
mp 883 1180 1180
intro 12477
intro 12478
mp 885 12476 12479
intro 12480
dne 12481
mp 881 12482 12460
mp 872 12462 12483
intro 12484
intro 12485
gen 12486
gen 12487
mp 1043 12345 12488
intro 12489
imp 854 240
imp 1025 12491
imp 12491 1025
imp 12493 89
imp 12492 12494
spec 1019 1 1180
spec 1018 1 12496
mp 12492 1180 1180
intro 12498
intro 12499
mp 12495 12497 12500
intro 12501
dne 12502
mp 1025 12503 1180
mp 854 12504 1180
mp 240 1180 12505
intro 12506
dne 12507
intro 12508
mp 1026 1180 12509
mp 12493 1180 1180
intro 12511
intro 12512
mp 12495 12497 12513
intro 12514
dne 12515
intro 1180
mp 12491 12516 12517
intro 12518
mp 1027 12510 12519
intro 12520
gen 12521
mp 1031 12490 12522
intro 12523
imp 1011 89
imp 12525 1003
imp 1003 12525
imp 12527 89
imp 12526 12528
spec 861 59 1180
mp 12527 1180 1180
intro 12531
intro 12532
mp 12529 12530 12533
intro 12534
dne 12535
imp 462 408
= 473 132
imp 12538 89
all 12539
imp 12540 89
imp 12541 89
imp 472 12542
imp 12543 89
imp 468 12544
imp 12545 89
imp 12537 12546
imp 12547 89
imp 12548 485
all 12549
= 1 153
imp 462 12551
= 473 151
imp 12553 89
all 12554
imp 12555 89
imp 12556 89
imp 472 12557
imp 12558 89
imp 468 12559
imp 12560 89
imp 12552 12561
imp 12562 89
imp 12563 485
all 12564
imp 856 12565
imp 12550 12566
spec 1006 5 1180
spec 12567 1 12568
imp 1012 988
imp 988 1012
imp 12571 89
imp 12570 12572
spec 861 5 1180
mp 12570 1180 1180
intro 12575
intro 12576
mp 12573 12574 12577
intro 12578
dne 12579
mp 1012 12580 1180
mp 988 12569 12581
spec 861 1 1180
mp 857 1180 1180
intro 12584
intro 12585
mp 860 12583 12586
intro 12587
dne 12588
mp 854 12589 1180
mp 856 12582 12590
mp 1003 12536 12591
mp 1011 12592 1180
intro 12593
dne 12594
intro 12595
intro 12596
mp 1014 1180 12597
mp 247 1180 1180
intro 12599
intro 12600
mp 250 12164 12601
intro 12602
dne 12603
mp 240 12604 1180
= 495 236
imp 12606 89
all 12607
imp 12608 89
= 242 495
imp 12610 89
all 12611
imp 12612 89
imp 12609 12613
imp 12613 12609
imp 12615 89
imp 12614 12616
spec 251 69 1180
mp 12615 1180 1180
intro 12619
intro 12620
mp 12617 12618 12621
intro 12622
dne 12623
* 241 1928
= 12625 69
spec 12611 1928 1180
* 241 11422
= 12628 1
* 17 242
* 117 863
= 12631 258
refl 12630
law 12633
subst 12632 242 5 1180 12634
+ 1928 1928
= 1 12631
= 12631 1
* 17 236
* 117 1846
= 12640 1
+ 153 153
= 12642 1
+ 1928 70
+ 11422 153
= 12645 11433
refl 12644
law 12647
subst 12646 70 1928 11509 12648
+ 1 153
= 12642 12650
refl 1881
law 12652
subst 12651 70 1928 11509 12653
subst 12643 12644 12636 12649 12654
spec 1866 1 11513
subst 12641 1881 12636 12655 12656
= 863 1
= 1896 1
= 1900 1
+ 1 55
= 1904 8
spec 56 1 1180
refl 12661
law 12664
subst 12662 55 1 12663 12665
+ 1 1899
= 1900 12667
refl 1918
law 12669
subst 12668 55 1 12663 12670
subst 12660 12661 236 12666 12671
spec 1919 1 1925
subst 12659 1918 236 12672 12673
= 863 64
refl 242
law 12676
subst 12675 241 1205 1285 12677
subst 12658 1917 236 12674 12678
subst 12632 242 236 12679 12634
subst 12638 12639 12636 12657 12680
subst 12637 12630 12636 12681 12634
* 1205 1928
* 1205 11422
= 12684 1
+ 11463 11463
+ 11465 11465
= 12687 1
+ 1928 11463
+ 11422 11465
= 12690 11433
refl 12689
law 12692
subst 12691 11463 1928 11476 12693
+ 1 11465
= 12687 12695
refl 12686
law 12697
subst 12696 11463 1928 11476 12698
subst 12688 12689 12636 12694 12699
spec 1919 1928 1925
subst 12685 12686 12636 12700 12701
* 1 11422
= 12628 12703
refl 12625
law 12705
subst 12704 241 1205 1285 12706
subst 12629 12683 12636 12702 12707
subst 12629 12636 12630 12682 12708
subst 12629 12630 69 12635 12709
mp 12626 12627 12710
intro 12711
mp 12613 12624 12712
mp 12609 1180 12713
intro 12714
gen 12715
mp 245 12605 12716
intro 12717
dne 12718
intro 12719
mp 1012 1180 1180
mp 240 12720 12721
mp 1011 1180 12722
intro 12723
* 241 64
= 12725 69
spec 12611 64 1180
= 11285 1
* 242 5
* 863 17
= 12730 1928
refl 12729
law 12732
subst 12731 242 17 1180 12733
+ 64 64
= 1 12730
= 12730 1
* 236 5
* 1846 1
+ 59 59
= 12739 12740
spec 79 1 11602
spec 12741 5 12742
subst 12731 242 236 12679 12733
subst 12737 12738 12735 12743 12744
subst 12736 12729 12735 12745 12733
* 1205 64
= 11297 1
* 51 64
+ 12749 12749
= 11301 1
+ 64 12749
+ 11284 1
= 11304 12753
spec 56 64 1180
refl 12752
law 12756
subst 12754 12749 64 12755 12757
+ 1 11300
= 11301 12759
refl 12750
law 12761
subst 12760 12749 64 12755 12762
subst 12751 12752 12735 12758 12763
spec 1919 64 1925
subst 12748 12750 12735 12764 12765
* 1 11284
= 11285 12767
refl 12725
law 12769
subst 12768 241 1205 1285 12770
subst 12728 12747 12735 12766 12771
subst 12728 12735 12729 12746 12772
subst 12728 12729 69 12734 12773
mp 12726 12727 12774
intro 12775
mp 12613 12624 12776
mp 12609 1180 12777
intro 12778
gen 12779
mp 11640 11663 12780
intro 12781
dne 12782
mp 1011 1180 12783
intro 12784
mp 1012 12724 12785
intro 12786
dne 12787
intro 12788
mp 1015 12598 12789
intro 12790
gen 12791
gen 12792
mp 1020 12524 12793
intro 12794
+ 241 1
= 12796 241
imp 12797 89
all 12798
imp 12799 89
+ 495 863
+ 51 242
= 12801 12802
imp 12803 89
all 12804
imp 12805 89
imp 12806 89
all 12807
imp 12808 89
+ 553 69
+ 51 70
= 12810 12811
imp 12812 89
all 12813
imp 12814 89
imp 12815 89
all 12816
imp 12817 89
= 12796 5
imp 12819 89
all 12820
imp 12821 89
= 1 495
imp 431 12823
= 442 553
imp 12825 89
all 12826
imp 12827 89
imp 12828 89
imp 441 12829
imp 12830 89
imp 437 12831
imp 12832 89
imp 12824 12833
imp 12834 89
imp 12835 485
all 12836
imp 12822 12837
imp 12818 12838
+ 1123 69
= 12840 819
imp 12841 89
all 12842
imp 12843 89
imp 12844 89
all 12845
imp 12846 89
imp 431 10419
= 442 1123
imp 12849 89
all 12850
imp 12851 89
imp 12852 89
imp 441 12853
imp 12854 89
imp 437 12855
imp 12856 89
imp 12848 12857
imp 12858 89
imp 12859 432
all 12860
imp 191 12861
imp 12847 12862
all 12863
spec 844 59 1180
spec 12864 51 12865
spec 12839 241 12866
+ 553 863
= 12868 865
imp 12869 89
all 12870
imp 12871 89
imp 12872 89
all 12873
imp 12874 89
* 51 51
spec 56 51 1180
+ 12876 242
= 12171 12878
imp 12879 89
all 12880
imp 12881 89
imp 12882 89
all 12883
imp 12884 89
refl 59
law 12886
= 12171 12802
imp 12888 89
all 12889
imp 12890 89
imp 12891 89
all 12892
imp 12893 89
= 864 12802
imp 12895 89
all 12896
imp 12897 89
imp 12898 89
all 12899
imp 12900 89
= 1044 12802
imp 12902 89
all 12903
imp 12904 89
imp 12905 89
all 12906
imp 12907 89
+ 1901 242
= 12868 12909
imp 12910 89
all 12911
imp 12912 89
imp 12913 89
all 12914
imp 12915 89
imp 872 12916
imp 12908 12917
= 12276 12802
imp 12919 89
all 12920
imp 12921 89
imp 12922 89
all 12923
imp 12924 89
+ 958 863
= 12926 12909
imp 12927 89
all 12928
imp 12929 89
imp 12930 89
all 12931
imp 12932 89
imp 872 12933
imp 12925 12934
all 12935
+ 748 863
= 12937 12314
imp 12938 89
all 12939
imp 12940 89
imp 12941 89
all 12942
imp 12943 89
+ 6904 863
+ 151 242
= 12945 12946
imp 12947 89
all 12948
imp 12949 89
imp 12950 89
all 12951
imp 12952 89
imp 872 12953
imp 12944 12954
all 12955
all 12956
= 12276 12314
imp 12958 89
all 12959
imp 12960 89
imp 12961 89
all 12962
imp 12963 89
= 12926 12946
imp 12965 89
all 12966
imp 12967 89
imp 12968 89
all 12969
imp 12970 89
imp 872 12971
imp 12964 12972
all 12973
all 12974
all 12975
spec 973 241 1180
spec 12976 5 12977
spec 12957 51 12978
spec 12936 1 12979
spec 12918 51 12980
imp 986 89
all 12982
imp 838 89
all 12984
imp 12985 89
spec 457 5 1180
spec 12986 241 12987
spec 12549 1 1180
mp 986 12989 1180
spec 12200 1 12201
spec 12199 17 12991
imp 12548 12268
imp 431 2046
= 442 297
imp 12995 89
all 12996
imp 12997 89
imp 12998 89
imp 441 12999
imp 13000 89
imp 437 13001
imp 13002 89
imp 12994 13003
imp 13004 89
+ 748 258
= 281 13006
imp 13007 89
all 13008
imp 13009 89
imp 13010 89
all 13011
imp 13012 89
imp 13005 13013
all 13014
spec 604 17 1180
spec 13015 241 13016
spec 12993 1 13017
mp 986 13018 1180
mp 12321 12992 13019
subst 12283 1 51 12990 13020
mp 12908 1180 13021
intro 13022
gen 13023
mp 12983 12988 13024
intro 13025
dne 13026
mp 12901 12981 13027
imp 484 89
all 13029
spec 457 1 1180
spec 456 241 13031
spec 987 1 1180
mp 484 13033 1180
spec 12199 5 12991
imp 986 12321
+ 297 258
= 281 13037
imp 13038 89
all 13039
imp 13040 89
imp 13041 89
all 13042
imp 13043 89
imp 838 13044
all 13045
spec 604 5 1180
spec 13046 241 13047
spec 13036 1 13048
mp 484 13049 1180
mp 12198 13035 13050
subst 12469 1 51 13034 13051
mp 12901 1180 13052
intro 13053
gen 13054
mp 13030 13032 13055
intro 13056
dne 13057
mp 12894 13028 13058
subst 12885 59 59 12887 13059
subst 12875 12876 51 12877 13060
mp 12809 12867 13061
+ 241 0
= 13063 241
spec 12798 0 1180
= 13063 1
= 1 241
refl 241
law 13068
subst 13067 241 1205 1285 13069
= 13063 10453
refl 13063
law 13072
subst 13071 241 1205 1285 13073
subst 13066 1255 1205 1259 13074
subst 13066 1205 241 13070 13075
mp 13064 13065 13076
intro 13077
mp 12800 13062 13078
intro 13079
intro 13080
gen 13081
gen 13082
mp 1007 12795 13083
intro 13084
+ 553 749
= 13086 960
imp 13087 89
all 13088
imp 13089 89
imp 13090 89
all 13091
imp 13092 89
+ 553 751
= 959 13094
imp 13095 89
all 13096
imp 13097 89
imp 13098 89
all 13099
imp 13100 89
+ 6584 5833
+ 1123 5834
= 13102 13103
imp 13104 89
all 13105
imp 13106 89
imp 13107 89
all 13108
imp 13109 89
+ 1123 5833
+ 17 5834
= 13111 13112
imp 13113 89
all 13114
imp 13115 89
imp 13116 89
all 13117
imp 13118 89
= 13102 13112
imp 13120 89
all 13121
imp 13122 89
imp 13123 89
all 13124
imp 13125 89
imp 13119 13126
imp 13110 13127
* 1158 297
+ 13129 12044
* 1157 1
+ 117 13131
= 13130 13132
imp 13133 89
all 13134
imp 13135 89
imp 13136 89
all 13137
imp 13138 89
+ 117 12044
+ 17 13131
= 13140 13141
imp 13142 89
all 13143
imp 13144 89
imp 13145 89
all 13146
imp 13147 89
= 13130 13141
imp 13149 89
all 13150
imp 13151 89
imp 13152 89
all 13153
imp 13154 89
imp 13148 13155
imp 13139 13156
all 13157
* 1309 5
+ 132 13159
* 1309 1
+ 117 13161
= 13160 13162
imp 13163 89
all 13164
imp 13165 89
imp 13166 89
all 13167
imp 13168 89
+ 117 13159
+ 17 13161
= 13170 13171
imp 13172 89
all 13173
imp 13174 89
imp 13175 89
all 13176
imp 13177 89
= 13160 13171
imp 13179 89
all 13180
imp 13181 89
imp 13182 89
all 13183
imp 13184 89
imp 13178 13185
imp 13169 13186
all 13187
all 13188
spec 329 132 1180
spec 13189 153 13190
spec 13158 69 13191
spec 13128 70 13192
+ 748 5833
+ 297 5834
= 13194 13195
imp 13196 89
all 13197
imp 13198 89
imp 13199 89
all 13200
imp 13201 89
+ 11747 5833
+ 6902 5834
= 13203 13204
imp 13205 89
all 13206
imp 13207 89
imp 13208 89
all 13209
imp 13210 89
imp 13202 13211
+ 1158 12044
= 13213 13132
imp 13214 89
all 13215
imp 13216 89
imp 13217 89
all 13218
imp 13219 89
* 1158 17
+ 13221 12044
+ 495 13131
= 13222 13223
imp 13224 89
all 13225
imp 13226 89
imp 13227 89
all 13228
imp 13229 89
imp 13220 13230
all 13231
+ 151 13159
+ 495 13161
= 13233 13234
imp 13235 89
all 13236
imp 13237 89
imp 13238 89
all 13239
imp 13240 89
imp 13169 13241
all 13242
all 13243
spec 931 132 1180
spec 13244 117 13245
spec 13232 17 13246
spec 13212 5 13247
mp 759 13248 1180
mp 13101 13193 13249
+ 132 5833
+ 117 5834
= 13251 13252
imp 13253 89
all 13254
imp 13255 89
imp 13256 89
all 13257
imp 13258 89
+ 933 5833
+ 935 5834
= 13260 13261
imp 13262 89
all 13263
imp 13264 89
imp 13265 89
all 13266
imp 13267 89
imp 13259 13268
+ 297 12044
= 13270 13132
imp 13271 89
all 13272
imp 13273 89
imp 13274 89
all 13275
imp 13276 89
+ 3140 12044
+ 935 13131
= 13278 13279
imp 13280 89
all 13281
imp 13282 89
imp 13283 89
all 13284
imp 13285 89
imp 13277 13286
all 13287
+ 933 13159
+ 935 13161
= 13289 13290
imp 13291 89
all 13292
imp 13293 89
imp 13294 89
all 13295
imp 13296 89
imp 13169 13297
all 13298
all 13299
spec 947 132 1180
spec 13300 5 13301
spec 13288 1 13302
spec 13269 17 13303
mp 957 13304 1180
mp 13093 13250 13305
intro 13306
intro 13307
gen 13308
gen 13309
gen 13310
gen 13311
gen 13312
mp 974 13085 13313
intro 13314
+ 3142 749
+ 3141 751
= 13316 13317
imp 13318 89
all 13319
imp 13320 89
imp 13321 89
all 13322
imp 13323 89
+ 3205 5833
+ 3143 5834
= 13325 13326
imp 13327 89
all 13328
imp 13329 89
imp 13330 89
all 13331
imp 13332 89
* 748 495
+ 3142 13334
= 13335 13317
imp 13336 89
all 13337
imp 13338 89
spec 13331 69 1180
* 297 69
+ 933 13341
* 297 70
+ 935 13343
= 13342 13344
spec 13337 70 1180
= 13335 1
* 17 299
+ 297 11747
* 117 13349
= 13350 1
* 17 301
+ 132 749
* 117 13353
= 13354 1
* 1 3140
+ 13356 935
* 748 153
+ 3141 13358
= 1 13359
= 13359 1
+ 935 13356
+ 1 3141
= 3276 13363
spec 15 935 1180
spec 13364 13356 13365
= 13359 3276
= 13358 1
* 297 1928
* 748 11422
= 13370 1
* 1 6902
* 5 6904
= 13373 59
refl 13372
law 13375
subst 13374 6902 3140 6914 13376
* 9965 17
* 5 748
* 13379 1
* 5 751
= 13380 13381
spec 86 1 1180
spec 85 297 13383
spec 13382 17 13384
* 300 17
* 749 117
= 13387 2014
spec 5823 1 5824
refl 13386
law 13390
subst 13388 300 9965 13389 13391
= 1 13387
* 749 1
* 748 59
= 13394 13395
* 5833 1
* 1158 59
= 13397 13398
all 13399
spec 86 297 1180
spec 13400 1 13401
spec 13396 17 13402
subst 13393 13386 13369 13403 13391
subst 13371 13386 13378 13392 13404
subst 13371 13378 13372 13385 13405
subst 13371 13372 13356 13377 13406
= 13358 751
refl 13343
law 13409
subst 13408 70 1928 11509 13410
subst 13368 13369 13356 13407 13411
refl 13344
law 13413
subst 13367 13343 13356 13412 13414
subst 13361 13362 13357 13366 13415
subst 13360 13344 13357 13416 13414
+ 9965 117
* 17 13418
+ 13379 132
* 117 13420
= 13421 1
* 17 9965
+ 13423 935
* 117 13379
+ 13425 3141
= 13426 13363
= 13425 1
* 1928 297
* 11422 1
* 5 258
= 13430 13431
spec 85 17 13383
spec 13432 297 13433
* 70 297
* 153 748
= 13436 5822
refl 13435
law 13438
subst 13437 70 1928 11509 13439
= 1 13436
* 153 1
* 117 59
= 13442 13443
* 331 1
* 132 59
= 13445 13446
all 13447
spec 86 17 1180
spec 13448 1 13449
spec 13444 297 13450
subst 13441 13435 13423 13451 13439
subst 13428 13435 13429 13440 13452
subst 13428 13429 13356 13434 13453
refl 13424
law 13455
subst 13427 13423 13356 13454 13456
+ 13379 1
* 117 13458
+ 13425 258
= 13459 13460
spec 1966 9965 1967
spec 13461 117 13462
subst 13422 13424 13357 13457 13463
= 13354 258
= 13353 1
+ 117 9965
spec 5779 9965 5780
= 13353 133
refl 301
law 13470
subst 13469 300 9965 13389 13471
subst 13466 13467 13418 13468 13472
refl 13352
law 13474
subst 13465 301 13418 13473 13475
subst 13355 13419 13357 13464 13476
subst 13355 13357 13344 13417 13477
= 13350 258
refl 13348
law 13480
subst 13479 299 301 1180 13481
subst 13351 13352 13344 13478 13482
* 5 3140
+ 13484 933
= 1 13350
* 5 297
+ 13487 132
* 17 13488
* 17 748
+ 13490 297
* 117 13491
= 13492 1
* 17 13487
+ 13494 933
* 117 13490
+ 13496 3142
+ 1 3142
= 13497 13498
= 13496 1
* 11284 297
* 935 1
* 17 258
= 13502 13503
all 13444
spec 86 5 1180
spec 13505 17 13506
spec 13504 297 13507
* 69 297
* 495 748
= 13510 5822
refl 13509
law 13512
subst 13511 69 11284 11325 13513
= 1 13510
* 495 1
* 117 70
= 13516 13517
spec 13448 5 13449
spec 13518 297 13519
subst 13515 13509 13494 13520 13513
subst 13500 13509 13501 13514 13521
subst 13500 13501 13484 13508 13522
refl 13495
law 13524
subst 13499 13494 13484 13523 13525
+ 13490 1
* 117 13527
+ 13496 258
= 13528 13529
spec 1966 13487 1967
spec 13530 132 13531
subst 13493 13495 13485 13526 13532
= 13349 1
+ 132 13487
spec 6631 13487 6632
= 13349 2624
spec 5823 5 5824
refl 299
law 13539
subst 13537 298 13487 13538 13540
subst 13534 13535 13488 13536 13541
subst 13479 299 13488 13542 13481
subst 13351 13489 13485 13533 13543
subst 13486 13348 13485 13544 13481
+ 933 13484
= 3415 13498
spec 15 933 1180
spec 13547 13484 13548
= 13335 3415
= 13334 1
* 297 11284
* 748 935
= 13553 1
* 5 6902
* 17 6904
= 13556 70
refl 13555
law 13558
subst 13557 6902 3140 6914 13559
* 13487 17
* 13490 1
* 17 751
= 13562 13563
spec 13505 297 13506
spec 13564 17 13565
* 298 17
* 11747 117
= 13568 2014
refl 13567
law 13570
subst 13569 298 13487 13538 13571
= 1 13568
* 11747 1
* 748 70
= 13574 13575
spec 13400 5 13401
spec 13576 17 13577
subst 13573 13567 13552 13578 13571
subst 13554 13567 13561 13572 13579
subst 13554 13561 13555 13566 13580
subst 13554 13555 13484 13560 13581
= 13334 751
refl 13341
law 13584
subst 13583 69 11284 11325 13585
subst 13551 13552 13484 13582 13586
refl 13342
law 13588
subst 13550 13341 13484 13587 13589
subst 13347 13546 13485 13549 13590
subst 13347 13485 13348 13545 13591
subst 13347 13348 13344 13483 13592
mp 13345 13346 13593
intro 13594
mp 13339 13340 13595
intro 13596
mp 13333 1180 13597
intro 13598
gen 13599
mp 304 1180 13600
intro 13601
dne 13602
mp 13324 1180 13603
intro 13604
gen 13605
mp 307 1180 13606
intro 13607
dne 13608
intro 13609
gen 13610
gen 13611
gen 13612
gen 13613
mp 948 13315 13614
intro 13615
+ 958 13334
= 13617 13094
imp 13618 89
all 13619
imp 13620 89
spec 13108 69 1180
+ 151 13341
+ 495 13343
= 13623 13624
spec 13619 70 1180
= 13617 1
* 299 17
* 13349 117
= 13629 1
* 301 17
* 13353 117
= 13632 1
+ 553 13358
= 1 13634
= 13634 1
+ 1 13358
= 13634 13637
refl 13624
law 13639
subst 13638 495 935 5743 13640
subst 13636 13344 13362 13415 13641
subst 13636 13362 13357 13366 13642
subst 13635 13624 13357 13643 13640
* 13418 17
* 13420 117
= 13646 1
+ 13378 495
* 13379 117
+ 13649 553
= 13650 1
+ 13356 495
* 5 3204
+ 13653 553
+ 13653 1
= 13654 13655
refl 13652
law 13657
subst 13656 495 935 5743 13658
= 13650 9215
= 13649 1
subst 13661 13372 13356 13377 13385
refl 13648
law 13663
subst 13660 13378 13356 13662 13664
subst 13651 13652 13357 13659 13665
* 13420 1
+ 13380 333
= 13667 13668
* 17 1158
+ 13670 5
* 13671 1
* 13670 1
+ 13673 59
= 13672 13674
all 13675
spec 80 9965 1180
spec 13676 117 13677
spec 13669 17 13678
subst 13647 13648 13357 13666 13679
= 13632 2014
refl 13631
law 13682
subst 13681 301 13418 13473 13683
subst 13633 13645 13357 13680 13684
subst 13633 13357 13624 13644 13685
= 13629 2014
refl 13628
law 13688
subst 13687 299 301 1180 13689
subst 13630 13631 13624 13686 13690
= 1 13629
* 13488 17
* 13491 117
= 13694 1
+ 13561 151
* 13490 117
+ 13697 958
= 13698 1
+ 13484 151
* 17 3204
+ 13701 958
+ 13701 1
= 13702 13703
refl 13700
law 13705
subst 13704 151 933 10300 13706
+ 1 958
= 13698 13708
= 13697 1
subst 13710 13555 13484 13560 13566
refl 13696
law 13712
subst 13709 13561 13484 13711 13713
subst 13699 13700 13485 13707 13714
* 13491 1
+ 13562 300
= 13716 13717
* 117 1158
+ 13719 5
* 13720 1
* 13719 1
+ 13722 59
= 13721 13723
all 13724
spec 80 13487 1180
spec 13725 132 13726
spec 13718 17 13727
subst 13695 13696 13485 13715 13728
subst 13687 299 13488 13542 13689
subst 13630 13693 13485 13729 13730
subst 13692 13628 13485 13731 13689
+ 1 13334
= 13617 13733
refl 13623
law 13735
subst 13734 151 933 10300 13736
subst 13627 13342 13546 13590 13737
subst 13627 13546 13485 13549 13738
subst 13627 13485 13628 13732 13739
subst 13627 13628 13624 13691 13740
mp 13625 13626 13741
intro 13742
mp 13621 13622 13743
intro 13744
mp 13110 1180 13745
intro 13746
gen 13747
mp 304 1180 13748
intro 13749
dne 13750
mp 13101 1180 13751
intro 13752
gen 13753
mp 307 1180 13754
intro 13755
dne 13756
intro 13757
gen 13758
gen 13759
gen 13760
gen 13761
mp 932 13616 13762
intro 13763
mp 882 1180 1180
intro 13765
intro 13766
mp 885 12476 13767
intro 13768
dne 13769
+ 638 863
+ 1848 242
= 13771 13772
imp 13773 89
all 13774
imp 13775 89
imp 13776 89
all 13777
imp 13778 89
+ 138 863
= 13780 12206
imp 13781 89
all 13782
imp 13783 89
imp 13784 89
all 13785
imp 13786 89
imp 13787 1052
+ 1126 863
= 13789 12206
imp 13790 89
all 13791
imp 13792 89
imp 13793 89
all 13794
imp 13795 89
= 12276 1045
imp 13797 89
all 13798
imp 13799 89
imp 13800 89
all 13801
imp 13802 89
imp 13796 13803
all 13804
all 13788
all 13806
spec 901 241 1180
spec 13807 5 13808
spec 13805 1 13809
spec 13788 1 13810
= 12183 13772
imp 13812 89
all 13813
imp 13814 89
imp 13815 89
all 13816
imp 13817 89
= 13771 12172
imp 13819 89
all 13820
imp 13821 89
imp 13822 89
all 13823
imp 13824 89
+ 1128 863
= 13826 12172
imp 13827 89
all 13828
imp 13829 89
imp 13830 89
all 13831
imp 13832 89
= 13826 865
imp 13834 89
all 13835
imp 13836 89
imp 13837 89
all 13838
imp 13839 89
imp 12190 13840
imp 13833 13841
+ 1141 863
= 13843 1045
imp 13844 89
all 13845
imp 13846 89
imp 13847 89
all 13848
imp 13849 89
= 13843 865
imp 13851 89
all 13852
imp 13853 89
imp 13854 89
all 13855
imp 13856 89
imp 872 13857
imp 13850 13858
all 13859
imp 872 12469
imp 1052 13861
all 13862
all 13863
spec 329 241 1180
spec 13864 8 13865
spec 13860 0 13866
spec 13842 236 13867
= 242 18
imp 13869 89
all 13870
imp 13871 89
imp 246 12179
spec 356 241 1180
spec 13873 8 13874
imp 911 13872
imp 13872 911
imp 13877 89
imp 13876 13878
spec 251 8 1180
mp 13876 1180 1180
intro 13881
intro 13882
mp 13879 13880 13883
intro 13884
dne 13885
mp 911 13886 1180
mp 13872 13875 13887
mp 13825 13868 13888
+ 1848 863
= 13890 12172
imp 13891 89
all 13892
imp 13893 89
imp 13894 89
all 13895
imp 13896 89
+ 1950 863
= 13898 865
imp 13899 89
all 13900
imp 13901 89
imp 13902 89
all 13903
imp 13904 89
+ 1950 242
= 12171 13906
imp 13907 89
all 13908
imp 13909 89
imp 13910 89
all 13911
imp 13912 89
imp 13905 13913
spec 12200 236 12201
spec 13914 0 13915
= 242 1846
imp 13917 89
all 13918
imp 13919 89
spec 13873 236 13874
= 1846 236
imp 13922 89
all 13923
imp 13924 89
imp 13925 13920
imp 13920 13925
imp 13927 89
imp 13926 13928
spec 251 236 1180
mp 13926 1180 1180
intro 13931
intro 13932
mp 13929 13930 13933
intro 13934
dne 13935
= 236 236
spec 13923 1 1180
refl 236
law 13939
mp 13937 13938 13940
intro 13941
mp 13925 13936 13942
mp 13920 13921 13943
mp 13897 13916 13944
mp 13818 13889 13945
mp 13779 13811 13946
mp 872 13770 13947
intro 13948
mp 912 1180 13949
mp 13877 1180 1180
intro 13951
intro 13952
mp 13879 13880 13953
intro 13954
dne 13955
spec 12180 8 12181
= 13826 13906
imp 13958 89
all 13959
imp 13960 89
imp 13961 89
all 13962
imp 13963 89
imp 13905 13840
imp 13964 13965
spec 13860 236 13866
spec 13966 0 13967
imp 1052 13787
imp 13803 13796
all 13970
all 13969
all 13972
spec 906 241 1180
spec 13973 5 13974
spec 13971 1 13975
spec 13969 1 13976
mp 881 12482 1180
mp 872 13977 13978
mp 13779 13968 13979
mp 13897 13980 13944
mp 13825 13957 13981
mp 13872 13956 13982
intro 13983
mp 913 13950 13984
intro 13985
gen 13986
gen 13987
mp 918 13764 13988
intro 13989
+ 1134 749
+ 1128 751
= 13991 13992
imp 13993 89
all 13994
imp 13995 89
imp 13996 89
all 13997
imp 13998 89
+ 2486 5833
+ 1141 5834
= 14000 14001
imp 14002 89
all 14003
imp 14004 89
imp 14005 89
all 14006
imp 14007 89
+ 1134 11747
= 14009 13992
imp 14010 89
all 14011
imp 14012 89
spec 14006 5 1180
spec 14011 1 1180
= 14009 1
+ 299 17
+ 13349 117
= 14018 1
+ 301 17
+ 13353 117
= 14021 1
+ 9965 619
+ 1128 749
= 1 14024
= 14024 1
+ 619 9965
+ 5715 13379
= 14028 1
+ 17 13418
+ 117 13458
+ 13379 118
= 14031 14032
+ 132 8
+ 5 133
= 14034 14035
all 14036
spec 34 17 1180
spec 14037 9965 14038
spec 14033 117 14039
+ 17 13467
+ 132 13379
+ 117 14042
= 14043 118
refl 14041
law 14045
subst 14044 13467 13418 13468 14046
+ 5715 1
+ 117 133
= 14048 14049
+ 1982 1
= 14051 14034
all 14052
spec 23 17 1180
spec 14053 117 14054
spec 14050 9965 14055
subst 14029 14041 14030 14047 14056
subst 14029 14030 14023 14040 14057
+ 5715 749
= 14059 14048
refl 620
law 14061
subst 14060 300 9965 13389 14062
+ 1 749
= 14024 14064
refl 890
law 14066
subst 14065 638 619 5781 14067
subst 14026 620 14027 14063 14068
subst 14026 14027 14023 14058 14069
subst 14025 890 14023 14070 14067
+ 13418 17
+ 13420 117
= 14073 1
+ 9965 638
+ 13379 1128
= 14076 13458
refl 14075
law 14078
subst 14077 638 619 5781 14079
+ 13420 1
+ 13379 133
= 14081 14082
+ 13671 1
+ 13670 8
= 14084 14085
all 14086
spec 23 9965 1180
spec 14087 117 14088
spec 14083 17 14089
subst 14074 14075 14023 14080 14090
= 14021 11517
refl 14020
law 14093
subst 14092 301 13418 13473 14094
subst 14022 14072 14023 14091 14095
subst 14022 14023 890 14071 14096
= 14018 11517
refl 14017
law 14099
subst 14098 299 301 1180 14100
subst 14019 14020 890 14097 14101
+ 13487 617
= 1 14018
+ 13488 17
+ 13491 117
= 14106 1
+ 13487 138
+ 13490 1134
= 14109 13527
refl 14108
law 14111
subst 14110 138 617 6960 14112
+ 13491 1
+ 13490 2624
= 14114 14115
+ 13720 1
+ 13719 8
= 14117 14118
all 14119
spec 23 13487 1180
spec 14120 132 14121
spec 14116 17 14122
subst 14107 14108 14103 14113 14123
subst 14098 299 13488 13542 14100
subst 14019 14105 14103 14124 14125
subst 14104 14017 14103 14126 14100
+ 617 13487
+ 6867 13490
= 14129 1
+ 17 13488
+ 117 13527
+ 13490 118
= 14132 14133
spec 14037 13487 14038
spec 14134 132 14135
+ 17 13535
+ 297 13490
+ 117 14138
= 14139 118
refl 14137
law 14141
subst 14140 13535 13488 13536 14142
+ 6867 1
+ 117 2624
= 14144 14145
spec 14053 132 14054
spec 14146 13487 14147
subst 14130 14137 14131 14143 14148
subst 14130 14131 14103 14136 14149
+ 6867 11747
= 14151 14144
refl 618
law 14153
subst 14152 298 13487 13538 14154
+ 1 11747
= 14009 14156
refl 889
law 14158
subst 14157 138 617 6960 14159
subst 14016 618 14128 14155 14160
subst 14016 14128 14103 14150 14161
subst 14016 14103 14017 14127 14162
subst 14016 14017 890 14102 14163
mp 891 14015 14164
intro 14165
mp 14013 14014 14166
intro 14167
mp 14008 1180 14168
intro 14169
gen 14170
mp 304 1180 14171
intro 14172
dne 14173
mp 13999 1180 14174
intro 14175
gen 14176
mp 307 1180 14177
intro 14178
dne 14179
intro 14180
gen 14181
gen 14182
gen 14183
gen 14184
mp 907 13990 14185
intro 14186
= 13349 752
imp 14188 89
all 14189
imp 14190 89
spec 13200 5 1180
spec 14189 1 1180
+ 17 299
+ 17 301
= 14194 14195
+ 1 13349
+ 1 13353
= 14197 14198
= 13349 13353
imp 14199 14200
* 1158 117
+ 748 14202
+ 1 14203
= 14204 13
= 14203 5
imp 14205 14206
all 14207
spec 46 299 1180
spec 14208 301 14209
spec 14201 17 14210
+ 117 13349
= 14212 1
+ 117 13353
= 1 14214
= 14214 1
= 14214 118
refl 14195
law 14218
subst 14217 301 13418 13473 14219
subst 14216 14030 14023 14040 14220
subst 14215 14195 14023 14221 14219
subst 14026 14023 14195 14222 14070
subst 14016 890 14195 14223 1180
= 1 14009
subst 14225 889 14103 14162 14159
= 14212 118
refl 14194
law 14228
subst 14227 299 13488 13542 14229
subst 14213 14131 14103 14136 14230
subst 14213 14103 889 14226 14231
subst 14213 889 14195 14224 14232
mp 14196 14211 14233
mp 302 14193 14234
intro 14235
mp 14191 14192 14236
intro 14237
mp 13202 1180 14238
intro 14239
gen 14240
mp 893 1180 14241
intro 14242
dne 14243
mp 759 1180 14244
intro 14245
gen 14246
mp 896 1180 14247
intro 14248
dne 14249
intro 14250
gen 14251
gen 14252
gen 14253
gen 14254
mp 902 14187 14255
intro 14256
= 864 12172
imp 14258 89
all 14259
imp 14260 89
imp 14261 89
all 14262
imp 14263 89
= 864 12314
imp 14265 89
all 14266
imp 14267 89
imp 14268 89
all 14269
imp 14270 89
imp 12469 872
imp 14271 14272
spec 13864 1 13865
spec 13863 5 14274
spec 14273 0 14275
imp 12469 12321
spec 12200 5 12201
spec 14277 1 14278
mp 872 14279 1180
mp 12198 14276 14280
spec 13873 5 13874
mp 11641 14282 11663
mp 14264 14281 14283
mp 12179 12182 14284
mp 246 12170 14285
intro 14286
mp 877 1180 14287
mp 11653 1180 1180
intro 14289
intro 14290
mp 11655 11656 14291
intro 14292
dne 14293
spec 12180 5 12181
imp 872 12283
imp 13803 14296
all 14297
spec 13864 5 13865
spec 14298 1 14299
spec 13862 0 14300
mp 12198 13035 14280
mp 872 14301 14302
spec 13873 1 13874
mp 246 14304 12605
mp 12179 14303 14305
mp 14264 14295 14306
mp 11641 14294 14307
intro 14308
mp 878 14288 14309
intro 14310
intro 14311
mp 882 1180 14312
+ 51 863
= 14314 865
imp 14315 89
all 14316
imp 14317 89
imp 14318 89
all 14319
imp 14320 89
imp 14321 12469
imp 12908 14322
spec 14298 51 14299
spec 14323 1 14324
imp 1173 89
imp 14326 12550
imp 12550 14326
imp 14328 89
imp 14327 14329
spec 861 17 1180
mp 14327 1180 1180
intro 14332
intro 14333
mp 14330 14331 14334
intro 14335
dne 14336
mp 14326 14337 1180
spec 12549 1 14338
mp 986 14339 1180
subst 12283 1 51 14340 13020
mp 12908 1180 14341
intro 14342
gen 14343
mp 12983 12988 14344
intro 14345
dne 14346
mp 12901 14325 14347
spec 12199 51 12991
imp 1173 876
imp 876 1173
imp 14351 89
imp 14350 14352
mp 14351 1180 1180
intro 14354
intro 14355
mp 14353 1180 14356
intro 14357
dne 14358
mp 876 14359 1180
mp 1173 1180 14360
intro 14361
mp 1012 12580 14362
spec 987 1 14363
mp 484 14364 1180
subst 12469 1 51 14365 13051
mp 12901 1180 14366
intro 14367
gen 14368
mp 13030 13032 14369
intro 14370
dne 14371
mp 12894 14349 14372
mp 14321 14348 14373
mp 872 1180 14374
intro 14375
= 1044 12172
imp 14377 89
all 14378
imp 14379 89
imp 14380 89
all 14381
imp 14382 89
imp 12190 12469
imp 14383 14384
spec 14298 0 14299
spec 14385 1 14386
mp 14264 14387 14283
spec 12199 0 12991
mp 877 1180 1180
intro 14390
intro 14391
mp 880 1180 14392
intro 14393
dne 14394
mp 876 14395 1180
mp 240 12604 14396
mp 246 14304 14397
mp 12179 14389 14398
mp 12190 14388 14399
mp 872 1180 14400
intro 14401
mp 1012 14376 14402
intro 14403
dne 14404
intro 14405
mp 883 14313 14406
intro 14407
gen 14408
gen 14409
mp 888 14257 14410
intro 14411
imp 986 486
spec 488 5 1180
spec 14413 1 14414
mp 484 14415 1180
imp 196 11641
imp 11641 196
imp 14418 89
imp 14417 14419
imp 196 11644
imp 11644 196
imp 14422 89
imp 14421 14423
imp 14424 89
imp 986 14425
= 70 132
imp 14427 89
all 14428
imp 14429 89
imp 196 14430
imp 14430 196
imp 14432 89
imp 14431 14433
imp 14434 89
imp 838 14435
all 14436
spec 816 5 1180
spec 14437 241 14438
spec 14426 1 14439
mp 484 14440 1180
mp 14417 1180 1180
intro 14442
intro 14443
mp 14420 14441 14444
intro 14445
dne 14446
mp 196 14447 1180
mp 11641 14294 14448
mp 876 1180 14449
intro 14450
mp 197 14416 14451
intro 14452
gen 14453
intro 14454
mp 857 1180 14455
= 0 51
= 358 51
imp 14458 89
all 14459
imp 14460 89
spec 1198 51 1199
spec 368 0 1180
mp 14461 14462 14463
imp 986 196
all 14465
imp 876 14466
imp 14466 876
imp 14468 89
imp 14467 14469
spec 852 5 1180
mp 14467 1180 1180
intro 14472
intro 14473
mp 14470 14471 14474
intro 14475
dne 14476
mp 876 14477 1180
spec 14465 1 14478
mp 484 14479 1180
subst 463 1 0 14480 12141
subst 1196 1 51 13034 14481
mp 14457 14464 14482
mp 89 1180 14483
intro 14484
gen 14485
mp 13030 13032 14486
intro 14487
dne 14488
intro 14489
intro 14490
mp 858 14456 14491
intro 14492
gen 14493
mp 862 14412 14494
intro 14495
+ 117 69
+ 0 70
= 14497 14498
imp 14499 89
all 14500
imp 14501 89
imp 14502 89
all 14503
imp 14504 89
imp 453 196
all 14506
imp 362 14507
imp 14505 14508
spec 844 1 1180
spec 843 0 14510
spec 14509 241 14511
mp 12179 14512 14305
= 1205 241
spec 466 51 1180
mp 14514 14515 13070
intro 14516
mp 468 14513 14517
intro 14518
mp 848 1180 14519
spec 14465 1 1180
mp 484 14521 1180
subst 12469 1 0 14522 13051
mp 14264 1180 14523
intro 14524
gen 14525
mp 13030 13032 14526
intro 14527
dne 14528
mp 12179 12182 14529
mp 246 12170 14530
intro 14531
mp 849 14520 14532
intro 14533
gen 14534
mp 853 14496 14535
intro 14536
= 548 17
imp 14538 89
all 14539
imp 14540 89
= 174 132
imp 14542 89
all 14543
imp 14544 89
imp 494 109
imp 14545 14546
imp 317 14547
all 14548
spec 683 5 1180
spec 14549 1 14550
spec 681 17 14551
+ 297 153
= 14553 594
imp 14554 89
all 14555
imp 14556 89
imp 14557 89
all 14558
imp 14559 89
+ 748 333
= 332 14561
imp 14562 89
all 14563
imp 14564 89
imp 14565 89
all 14566
imp 14567 89
+ 748 331
= 14569 334
imp 14570 89
all 14571
imp 14572 89
imp 14573 89
all 14574
imp 14575 89
imp 14576 341
imp 14568 14577
+ 117 751
= 13353 14579
imp 14580 89
all 14581
imp 14582 89
imp 14583 89
all 14584
imp 14585 89
= 13353 950
imp 14587 89
all 14588
imp 14589 89
imp 14590 89
all 14591
imp 14592 89
imp 957 14593
imp 14586 14594
all 14595
all 14596
spec 329 5 1180
spec 14597 1 14598
spec 327 117 14599
spec 14578 17 14600
imp 407 2046
= 414 297
imp 14603 89
all 14604
imp 14605 89
imp 14606 89
imp 392 14607
imp 14608 89
imp 413 14609
imp 14610 89
imp 14602 14611
imp 14612 89
= 342 14561
imp 14614 89
all 14615
imp 14616 89
imp 14617 89
all 14618
imp 14619 89
imp 14613 14620
imp 431 2038
= 442 748
imp 14623 89
all 14624
imp 14625 89
imp 14626 89
imp 441 14627
imp 14628 89
imp 437 14629
imp 14630 89
imp 14622 14631
imp 14632 89
+ 1158 258
= 281 14634
imp 14635 89
all 14636
imp 14637 89
imp 14638 89
all 14639
imp 14640 89
imp 14633 14641
all 14642
spec 604 117 1180
spec 14643 5 14644
spec 14621 1 14645
mp 838 14646 1180
mp 13044 14601 14647
mp 14560 14648 1180
mp 601 14552 14649
mp 835 1180 1180
intro 14651
intro 14652
mp 837 1180 14653
intro 14654
dne 14655
= 358 370
imp 14657 89
all 14658
imp 14659 89
= 358 526
imp 14661 89
all 14662
imp 14663 89
= 527 5
imp 14665 89
all 14666
imp 14667 89
imp 14668 362
imp 14664 14669
imp 113 362
imp 437 14671
all 14672
spec 130 51 1180
spec 14673 173 14674
spec 14670 5 14675
imp 102 368
spec 180 0 1180
spec 14677 17 14678
mp 11933 14679 11935
mp 14660 14676 14680
mp 14541 14681 1180
mp 437 14656 14682
mp 441 1180 1180
intro 14684
intro 14685
mp 833 14683 14686
intro 14687
dne 14688
mp 441 14650 14689
mp 14541 14690 1180
intro 14691
gen 14692
intro 14693
intro 14694
gen 14695
gen 14696
gen 14697
mp 845 14537 14698
intro 14699
+ 132 153
= 14701 282
imp 14702 89
all 14703
imp 14704 89
imp 14705 89
all 14706
imp 14707 89
+ 0 333
= 342 14709
imp 14710 89
all 14711
imp 14712 89
imp 14713 89
all 14714
imp 14715 89
imp 14716 270
spec 295 5 1180
spec 14717 17 14718
+ 297 331
= 14720 334
imp 14721 89
all 14722
imp 14723 89
imp 14724 89
all 14725
imp 14726 89
+ 17 298
= 14728 301
imp 14729 89
all 14730
imp 14731 89
imp 14732 89
all 14733
imp 14734 89
imp 317 14735
all 14736
spec 353 5 1180
spec 14737 1 14738
spec 351 17 14739
+ 297 333
= 342 14741
imp 14742 89
all 14743
imp 14744 89
imp 14745 89
all 14746
imp 14747 89
imp 425 14748
spec 13015 5 13016
spec 14749 1 14750
mp 453 14751 1180
mp 601 14740 14752
subst 14727 1 0 1180 14753
mp 14708 14719 14754
intro 14755
mp 809 1180 14756
= 414 0
imp 14758 89
all 14759
imp 14760 89
imp 14761 89
imp 392 14762
imp 14763 89
imp 413 14764
imp 14765 89
imp 1059 14766
imp 14767 89
imp 14768 89
all 14769
imp 801 89
all 14771
imp 14772 89
spec 457 0 1180
spec 14773 5 14774
+ 333 5
= 14776 0
imp 14777 89
all 14778
imp 14779 89
imp 14780 89
imp 494 14781
imp 14782 89
imp 11681 14783
imp 14784 89
imp 11677 14785
imp 14786 89
imp 14787 196
spec 803 17 1180
spec 14788 1 14789
mp 14768 14790 1180
= 14720 14709
imp 14792 89
all 14793
imp 14794 89
imp 14795 89
all 14796
imp 14797 89
imp 14798 109
imp 109 14798
imp 14800 89
imp 14799 14801
= 17 132
imp 11673 14803
= 548 132
imp 14805 89
all 14806
imp 14807 89
+ 333 117
= 14809 297
imp 14810 89
all 14811
imp 14812 89
imp 14813 89
imp 14808 14814
imp 14815 89
imp 11681 14816
imp 14817 89
imp 14804 14818
imp 14819 89
+ 748 298
+ 0 300
= 14821 14822
imp 14823 89
all 14824
imp 14825 89
imp 14826 89
all 14827
imp 14828 89
imp 14829 569
imp 569 14829
imp 14831 89
imp 14830 14832
imp 14833 89
imp 14787 14834
imp 14820 14835
= 5 297
imp 712 14837
= 723 748
imp 14839 89
all 14840
imp 14841 89
imp 14842 89
imp 722 14843
imp 14844 89
imp 718 14845
imp 14846 89
imp 14838 14847
imp 14848 89
= 736 0
imp 14850 89
all 14851
imp 14852 89
imp 14853 89
imp 562 14854
imp 14855 89
imp 718 14856
imp 14857 89
imp 11722 14858
imp 14859 89
+ 1158 749
+ 0 751
= 14861 14862
imp 14863 89
all 14864
imp 14865 89
imp 14866 89
all 14867
imp 14868 89
imp 14869 109
imp 109 14869
imp 14871 89
imp 14870 14872
imp 14873 89
imp 14860 14874
imp 14849 14875
all 14876
= 5 748
imp 11737 14878
= 174 748
imp 14880 89
all 14881
imp 14882 89
+ 751 17
= 14884 1158
imp 14885 89
all 14886
imp 14887 89
imp 14888 89
imp 14883 14889
imp 14890 89
imp 11742 14891
imp 14892 89
imp 14879 14893
imp 14894 89
imp 11737 432
+ 751 5
= 14897 117
imp 14898 89
all 14899
imp 14900 89
imp 14901 89
imp 11709 14902
imp 14903 89
imp 11742 14904
imp 14905 89
imp 14896 14906
imp 14907 89
+ 1157 5833
+ 132 5834
= 14909 14910
imp 14911 89
all 14912
imp 14913 89
imp 14914 89
all 14915
imp 14916 89
imp 14917 109
imp 109 14917
imp 14919 89
imp 14918 14920
imp 14921 89
imp 14908 14922
imp 14895 14923
all 14924
all 14925
= 748 0
imp 14927 713
= 358 1158
imp 14929 89
all 14930
imp 14931 89
= 174 1158
imp 14933 89
all 14934
imp 14935 89
+ 5834 17
= 14937 132
imp 14938 89
all 14939
imp 14940 89
imp 14941 89
imp 14936 14942
imp 14943 89
imp 14932 14944
imp 14945 89
imp 14928 14946
imp 14947 89
imp 14927 432
+ 5834 5
= 14950 117
imp 14951 89
all 14952
imp 14953 89
imp 14954 89
imp 11746 14955
imp 14956 89
imp 14932 14957
imp 14958 89
imp 14949 14959
imp 14960 89
+ 132 13131
= 13270 14962
imp 14963 89
all 14964
imp 14965 89
imp 14966 89
all 14967
imp 14968 89
imp 14969 109
imp 109 14969
imp 14971 89
imp 14970 14972
imp 14973 89
imp 14961 14974
imp 14948 14975
all 14976
all 14977
all 14978
spec 770 17 1180
spec 14979 117 14980
spec 14926 0 14981
spec 14877 5 14982
spec 14836 1 14983
mp 784 14984 1180
mp 14768 14985 1180
mp 14799 1180 1180
intro 14987
intro 14988
mp 14802 14986 14989
intro 14990
dne 14991
= 258 132
imp 14993 89
all 14994
imp 14995 89
= 333 5
imp 14997 89
all 14998
imp 14999 89
= 14728 14822
imp 15001 89
all 15002
imp 15003 89
imp 15004 89
all 15005
imp 15006 89
imp 15000 15007
spec 356 17 1180
spec 15008 117 15009
mp 14996 15010 1180
mp 14798 14992 15011
subst 569 1 0 14791 15012
mp 431 1180 15013
intro 15014
gen 15015
mp 14770 14775 15016
intro 15017
dne 15018
intro 15019
mp 810 14757 15020
intro 15021
intro 15022
gen 15023
gen 15024
gen 15025
mp 817 14700 15026
intro 15027
= 0 0
imp 431 15029
+ 70 0
= 15031 0
imp 15032 89
all 15033
imp 15034 89
imp 15035 89
imp 437 15036
imp 15037 89
imp 437 15038
imp 15039 89
imp 15030 15040
imp 15041 89
= 773 0
imp 15043 89
all 15044
imp 15045 89
imp 15046 89
imp 678 15047
imp 15048 89
imp 413 15049
imp 15050 89
imp 490 15051
imp 15052 89
imp 14768 109
imp 15053 15054
+ 333 17
= 15056 0
imp 15057 89
all 15058
imp 15059 89
imp 15060 89
imp 14545 15061
imp 15062 89
imp 11681 15063
imp 15064 89
imp 11693 15065
imp 15066 89
imp 14787 109
imp 15067 15068
all 15069
all 15055
all 15071
spec 789 0 1180
spec 15072 5 15073
spec 15070 1 15074
spec 15055 0 15075
mp 801 15076 1180
intro 11852
mp 15030 1180 15078
mp 437 1180 1180
* 5 0
+ 15081 0
= 15082 0
spec 15033 0 1180
* 17 0
+ 15085 0
= 15086 1
= 15086 10453
mul0 5
law 15089
refl 15082
law 15091
subst 15088 15081 0 15090 15092
subst 15087 10423 0 10432 15093
mp 15083 15084 15094
intro 15095
mp 15035 15080 15096
intro 15097
intro 15098
mp 15039 15079 15099
intro 15100
mp 15042 15077 15101
intro 15102
gen 15103
gen 15104
mp 804 15028 15105
intro 15106
imp 14808 775
imp 15108 89
= 15056 297
imp 15110 89
all 15111
imp 15112 89
imp 15113 89
imp 14545 15114
imp 15115 89
imp 552 15111
imp 15117 89
imp 11959 89
imp 109 15119
= 527 297
imp 15121 89
all 15122
imp 15123 89
+ 331 117
= 15125 297
imp 15126 89
imp 15124 15127
imp 15128 89
+ 528 1
= 15130 748
imp 15131 89
all 15132
imp 15133 89
+ 6902 132
= 15135 748
imp 15136 89
imp 15134 15137
imp 15138 89
= 11723 748
imp 15140 89
imp 11709 15141
imp 15142 89
= 132 1
imp 15144 89
imp 37 15145
imp 15146 89
imp 15143 15147
imp 15139 15148
s 748
+ 15150 1
= 15151 1158
imp 15152 89
all 15153
imp 15154 89
+ 6904 297
= 15156 1158
imp 15157 89
imp 15155 15158
imp 15159 89
= 297 1
imp 15161 89
imp 568 15162
imp 15163 89
imp 11996 15164
imp 15160 15165
all 15166
* 1158 132
+ 15168 17
= 15169 1157
imp 15170 89
imp 12008 15171
imp 15172 89
= 132 5
imp 15174 570
imp 15175 89
imp 12022 15176
imp 15173 15177
all 15178
all 15179
spec 12054 5 12070
spec 15180 117 15181
spec 15167 1 15182
spec 15149 17 15183
mp 15129 15184 1180
mp 15118 15185 1180
mp 15120 15186 12079
intro 15187
dne 15188
intro 15189
mp 552 1180 1180
mp 15110 15191 1180
intro 15192
mp 15118 15190 15193
mp 11959 1180 15194
intro 15195
gen 15196
mp 15112 1180 15197
intro 15198
dne 15199
intro 15200
mp 15113 1180 1180
intro 15202
intro 15203
mp 15115 1180 15204
intro 15205
dne 15206
mp 15113 15201 15207
intro 15208
mp 14545 1180 1180
intro 15210
intro 15211
mp 15115 1180 15212
intro 15213
dne 15214
mp 14545 15209 15215
intro 15216
= 5 132
imp 11673 15218
imp 11681 15116
imp 15220 89
imp 15219 15221
mp 15220 1180 1180
intro 15223
intro 15224
mp 15222 1180 15225
intro 15226
dne 15227
mp 11681 15228 11856
mp 15116 15217 15229
intro 15230
mp 14808 1180 1180
mp 774 15232 1180
intro 15233
mp 15109 15231 15234
mp 37 1180 15235
intro 15236
gen 15237
mp 776 1180 15238
intro 15239
dne 15240
intro 15241
mp 777 1180 1180
intro 15243
intro 15244
mp 779 1180 15245
intro 15246
dne 15247
mp 777 15242 15248
intro 15249
mp 678 1180 1180
intro 15251
intro 15252
mp 779 1180 15253
intro 15254
dne 15255
mp 678 15250 15256
intro 15257
mp 781 1180 1180
intro 15259
intro 15260
mp 783 1180 15261
intro 15262
dne 15263
mp 413 15264 11940
mp 780 15258 15265
mp 109 1180 15266
intro 15267
mp 409 1180 1180
intro 15269
intro 15270
mp 424 1180 15271
intro 15272
dne 15273
mp 407 15274 1180
subst 463 1 117 15275 12141
mp 772 1180 1180
intro 15277
intro 15278
mp 783 1180 15279
intro 15280
dne 15281
mp 407 15282 1180
subst 569 117 1 15276 15283
mp 109 1180 15284
intro 15285
mp 11921 15268 15286
intro 15287
dne 15288
intro 15289
intro 15290
gen 15291
gen 15292
gen 15293
gen 15294
mp 790 15107 15295
intro 15296
imp 712 89
= 13251 13112
imp 15299 89
all 15300
imp 15301 89
imp 15302 89
all 15303
imp 15304 89
imp 11709 569
imp 11969 15306
imp 15305 15307
imp 11746 109
imp 14936 15309
imp 13148 15310
all 15311
spec 683 132 1180
spec 15312 5 15313
spec 15308 1 15314
= 750 950
imp 15316 89
all 15317
imp 15318 89
imp 15319 89
all 15320
imp 15321 89
+ 297 751
= 949 15323
imp 15324 89
all 15325
imp 15326 89
imp 15327 89
all 15328
imp 15329 89
+ 748 5834
= 13251 15331
imp 15332 89
all 15333
imp 15334 89
imp 15335 89
all 15336
imp 15337 89
= 13194 13112
imp 15339 89
all 15340
imp 15341 89
imp 15342 89
all 15343
imp 15344 89
imp 15345 15305
imp 15338 15346
= 13270 13141
imp 15348 89
all 15349
imp 15350 89
imp 15351 89
all 15352
imp 15353 89
imp 13148 15354
imp 13277 15355
all 15356
spec 13189 5 13190
spec 15357 117 15358
spec 15347 1 15359
imp 11737 2046
= 14897 297
imp 15362 89
all 15363
imp 15364 89
imp 15365 89
imp 11709 15366
imp 15367 89
imp 11742 15368
imp 15369 89
imp 15361 15370
imp 15371 89
+ 17 5833
= 15373 15331
imp 15374 89
all 15375
imp 15376 89
imp 15377 89
all 15378
imp 15379 89
imp 15372 15380
spec 14643 132 14644
spec 15381 5 15382
mp 734 15383 1180
mp 15330 15360 15384
+ 297 5833
= 15386 13112
imp 15387 89
all 15388
imp 15389 89
imp 15390 89
all 15391
imp 15392 89
imp 15393 15345
imp 13202 15394
= 13213 13141
imp 15396 89
all 15397
imp 15398 89
imp 15399 89
all 15400
imp 15401 89
imp 13148 15402
imp 13220 15403
all 15404
spec 13189 117 13190
spec 15405 17 15406
spec 15395 1 15407
mp 759 15408 1180
+ 17 749
= 15410 752
imp 15411 89
all 15412
imp 15413 89
imp 15414 89
all 15415
imp 15416 89
+ 117 5833
= 15418 13112
imp 15419 89
all 15420
imp 15421 89
imp 15422 89
all 15423
imp 15424 89
= 15373 13252
imp 15426 89
all 15427
imp 15428 89
imp 15429 89
all 15430
imp 15431 89
imp 15425 15432
+ 17 12044
= 15434 13132
imp 15435 89
all 15436
imp 15437 89
imp 15438 89
all 15439
imp 15440 89
imp 13148 15441
all 15442
spec 353 132 1180
spec 15443 1 15444
spec 15433 17 15445
imp 11737 408
= 14897 132
imp 15448 89
all 15449
imp 15450 89
imp 15451 89
imp 11709 15452
imp 15453 89
imp 11742 15454
imp 15455 89
imp 15447 15456
imp 15457 89
= 15373 13195
imp 15459 89
all 15460
imp 15461 89
imp 15462 89
all 15463
imp 15464 89
imp 15458 15465
spec 13015 132 13016
spec 15466 1 15467
mp 747 15468 1180
mp 15417 15446 15469
mp 14593 15409 15470
mp 15322 15385 15471
mp 957 15315 15472
mp 731 1180 1180
intro 15474
intro 15475
mp 733 1180 15476
intro 15477
dne 15478
= 0 132
imp 15480 89
= 2 297
imp 15482 89
all 15483
imp 15484 89
spec 11846 132 11847
spec 102 132 1180
mp 15485 15486 15487
subst 196 0 132 1180 11852
mp 712 1180 15489
intro 15490
mp 15481 15488 15491
mp 718 15479 15492
mp 722 1180 1180
intro 15494
intro 15495
mp 729 15493 15496
intro 15497
dne 15498
mp 722 15473 15499
mp 744 1180 1180
intro 15501
intro 15502
mp 746 1180 15503
intro 15504
dne 15505
mp 718 15506 15492
mp 742 15507 12094
intro 15508
dne 15509
mp 562 15500 15510
mp 109 1180 15511
intro 15512
mp 735 1180 1180
intro 15514
intro 15515
mp 746 1180 15516
intro 15517
dne 15518
mp 712 15519 1180
subst 463 1 17 15520 12141
+ 297 695
+ 132 48
= 15522 15523
imp 15524 89
all 15525
imp 15526 89
imp 15527 89
all 15528
imp 15529 89
imp 15530 11959
imp 11959 15530
imp 15532 89
imp 15531 15533
+ 748 695
= 15535 697
imp 15536 89
all 15537
imp 15538 89
imp 15539 89
all 15540
imp 15541 89
imp 15542 15144
imp 15144 15542
imp 15544 89
imp 15543 15545
imp 15546 89
spec 710 117 1180
spec 15547 17 15548
mp 15531 1180 1180
intro 15550
intro 15551
mp 15534 15549 15552
intro 15553
dne 15554
+ 748 69
+ 297 70
= 15556 15557
imp 15558 89
all 15559
imp 15560 89
imp 15561 89
all 15562
imp 15563 89
subst 15564 132 0 1180 1180
mp 15530 15555 15565
subst 15144 17 1 15521 15566
mp 714 1180 1180
intro 15568
intro 15569
mp 733 1180 15570
intro 15571
dne 15572
mp 712 15573 1180
subst 569 117 1 15567 15574
mp 109 1180 15575
intro 15576
mp 15298 15513 15577
intro 15578
dne 15579
intro 15580
mp 760 1180 15581
= 949 752
imp 15583 89
all 15584
imp 15585 89
imp 15586 89
all 15587
imp 15588 89
= 750 14579
imp 15590 89
all 15591
imp 15592 89
imp 15593 89
all 15594
imp 15595 89
= 13194 14910
imp 15597 89
all 15598
imp 15599 89
imp 15600 89
all 15601
imp 15602 89
imp 15305 15345
imp 15603 15604
spec 15405 5 15406
spec 15605 17 15606
= 15373 14910
imp 15608 89
all 15609
imp 15610 89
imp 15611 89
all 15612
imp 15613 89
imp 15305 15614
spec 15443 5 15444
spec 15615 117 15616
mp 15330 15617 15384
mp 15596 15607 15618
subst 432 5 1 1180 11629
subst 15465 1 5 15620 15469
mp 15589 15619 15621
intro 15622
mp 761 15582 15623
intro 15624
intro 15625
intro 15626
gen 15627
gen 15628
gen 15629
gen 15630
gen 15631
mp 771 15297 15632
intro 15633
+ 132 11885
= 15635 1
= 696 1
= 696 118
refl 697
law 15639
subst 15638 48 0 11895 15640
subst 15637 12214 17 12324 15641
subst 15636 697 17 15642 1180
= 1 15635
add0 117
law 15645
= 15635 133
refl 696
law 15648
subst 15647 695 0 11897 15649
subst 15636 12204 117 15646 15650
subst 15644 696 117 15651 15649
subst 15144 696 17 15643 15652
mp 11959 1180 15653
intro 15654
gen 15655
mp 700 1180 15656
intro 15657
dne 15658
mp 37 1180 15659
intro 15660
gen 15661
mp 703 1180 15662
intro 15663
dne 15664
intro 15665
mp 705 1180 15666
+ 132 695
= 15668 697
imp 15669 89
all 15670
imp 15671 89
imp 15672 89
all 15673
imp 15674 89
+ 17 695
= 15676 697
imp 15677 89
all 15678
imp 15679 89
imp 15680 89
all 15681
imp 15682 89
spec 693 0 1180
spec 15683 5 15684
subst 15675 5 1 1180 15685
intro 15686
mp 706 15667 15687
intro 15688
gen 15689
gen 15690
mp 711 15634 15691
intro 15692
+ 5 15085
+ 5 70
= 15694 15695
imp 15696 89
all 15697
imp 15698 89
spec 690 0 1180
+ 1 15081
= 15701 15701
spec 15697 0 1180
refl 15701
law 15704
mp 15702 15703 15705
intro 15706
mp 15699 15700 15707
intro 15708
gen 15709
gen 15710
mp 694 15693 15711
intro 15712
= 8 117
imp 15714 89
all 15715
imp 15716 89
imp 15717 569
imp 126 15718
spec 219 5 1180
spec 15719 1 15720
+ 5 132
= 548 15722
imp 15723 89
all 15724
imp 15725 89
imp 15726 126
imp 324 15727
+ 5 297
= 174 15729
imp 15730 89
all 15731
imp 15732 89
imp 15733 113
imp 957 15734
all 15735
spec 673 17 1180
spec 15736 5 15737
spec 15728 1 15738
mp 341 15739 1180
= 118 665
imp 15741 89
all 15742
imp 15743 89
imp 11374 89
all 15745
imp 15746 89
= 548 5
imp 15748 89
all 15749
imp 15750 89
imp 15747 15751
imp 14808 15752
= 527 17
imp 15754 89
all 15755
imp 15756 89
imp 113 14668
imp 15757 15758
all 15759
spec 130 6 1180
spec 15760 17 15761
spec 15753 42 15762
mp 678 15763 1180
= 25 42
spec 15742 1 1180
mp 15765 15766 11520
intro 15767
mp 15744 15764 15768
mp 669 15740 15769
mp 113 15721 15770
= 7 619
imp 15772 89
all 15773
imp 15774 89
= 174 15722
imp 15776 89
all 15777
imp 15778 89
imp 15779 113
imp 317 15780
spec 15736 1 15737
spec 15781 5 15782
+ 132 300
= 14728 15784
imp 15785 89
all 15786
imp 15787 89
imp 15788 89
all 15789
imp 15790 89
imp 324 15791
= 15410 14579
imp 15793 89
all 15794
imp 15795 89
imp 15796 89
all 15797
imp 15798 89
imp 957 15799
all 15800
spec 353 17 1180
spec 15801 5 15802
spec 15792 1 15803
mp 341 15804 1180
mp 350 15783 15805
= 118 619
imp 15807 89
all 15808
imp 15809 89
imp 15747 191
imp 14545 15811
+ 5 17
imp 113 15751
imp 14541 15814
all 15815
spec 130 198 1180
spec 15816 17 15817
spec 15812 15813 15818
mp 392 15819 1180
= 18 15813
spec 15808 5 1180
spec 11518 5 11519
mp 15821 15822 15823
intro 15824
mp 15810 15820 15825
mp 15775 15806 15826
mp 209 15771 15827
intro 15828
intro 15829
intro 15830
gen 15831
gen 15832
gen 15833
mp 684 15713 15834
intro 15835
= 174 17
imp 15837 89
all 15838
imp 15839 89
spec 186 5 1180
+ 665 1
= 15842 17
imp 15843 89
all 15844
imp 15845 89
= 548 617
imp 15847 89
all 15848
imp 15849 89
+ 617 1
= 15851 5
imp 15852 89
all 15853
imp 15854 89
imp 15855 15751
imp 15850 15856
spec 15760 42 15761
spec 15857 5 15858
mp 669 15859 1180
imp 191 15855
imp 317 15861
+ 6560 1
= 15863 5
imp 15864 89
all 15865
imp 15866 89
imp 191 15867
imp 957 15868
all 15869
spec 663 17 1180
spec 15870 1 15871
spec 15862 5 15872
mp 350 15873 15805
imp 126 89
imp 15875 392
spec 524 5 1180
spec 15876 1 15877
mp 205 15878 1180
mp 441 15874 15879
mp 15846 15860 15880
mp 15840 15841 15881
intro 15882
dne 15883
intro 15884
intro 15885
gen 15886
gen 15887
gen 15888
mp 674 15836 15889
intro 15890
= 25 173
imp 15892 89
all 15893
imp 15894 89
= 118 370
imp 15896 89
all 15897
imp 15898 89
imp 15751 126
imp 15899 15900
= 133 17
imp 15902 89
all 15903
imp 15904 89
imp 113 15747
imp 15905 15906
all 15907
spec 130 5 1180
spec 15908 6 15909
spec 15901 1 15910
spec 107 5 1180
mp 15895 15911 15912
mp 191 15913 1180
= 14048 17
imp 15915 89
all 15916
imp 15917 89
= 164 17
imp 15919 89
all 15920
imp 15921 89
= 14048 140
imp 15923 89
all 15924
imp 15925 89
+ 2700 1
= 15927 138
imp 15928 89
all 15929
imp 15930 89
= 139 5
imp 15932 89
all 15933
imp 15934 89
= 15927 5
imp 15936 89
all 15937
imp 15938 89
imp 15935 15939
imp 15931 15940
+ 2703 1
= 15942 17
imp 15943 89
all 15944
imp 15945 89
= 15942 5
imp 15947 89
all 15948
imp 15949 89
imp 113 15950
imp 15946 15951
all 15952
spec 130 619 1180
spec 15953 25 15954
spec 15941 5 15955
= 118 117
imp 15957 89
all 15958
imp 15959 89
= 133 132
imp 15961 89
all 15962
imp 15963 89
= 2624 5
imp 15965 89
all 15966
imp 15967 89
= 15927 1982
imp 15969 89
all 15970
imp 15971 89
imp 15968 15972
imp 15964 15973
= 2624 297
imp 15975 89
all 15976
imp 15977 89
+ 1126 1
= 15979 6947
imp 15980 89
all 15981
imp 15982 89
imp 113 15983
imp 15978 15984
all 15985
= 2626 117
imp 15987 89
all 15988
imp 15989 89
+ 748 17
+ 15991 1
= 15992 140
imp 15993 89
all 15994
imp 15995 89
imp 113 15996
imp 15990 15997
all 15998
all 15999
spec 149 17 1180
spec 16000 17 16001
spec 15986 117 16002
spec 15974 1 16003
spec 97 17 1180
mp 15960 16004 16005
= 300 5
imp 16007 89
all 16008
imp 16009 89
imp 197 15968
imp 16010 16011
spec 615 117 1180
spec 16012 1 16013
+ 138 300
= 299 16015
imp 16016 89
all 16017
imp 16018 89
imp 16019 89
all 16020
imp 16021 89
imp 16022 15000
imp 15000 16022
imp 16024 89
imp 16023 16025
+ 1126 751
= 750 16027
imp 16028 89
all 16029
imp 16030 89
imp 16031 89
all 16032
imp 16033 89
imp 16034 16010
imp 16010 16034
imp 16036 89
imp 16035 16037
imp 16038 89
+ 638 5834
= 15418 16040
imp 16041 89
all 16042
imp 16043 89
imp 16044 89
all 16045
imp 16046 89
= 751 5
imp 16048 89
all 16049
imp 16050 89
imp 16047 16051
imp 16051 16047
imp 16053 89
imp 16052 16054
imp 16055 89
all 16056
spec 653 117 1180
spec 16057 17 16058
spec 16039 1 16059
mp 16023 1180 1180
intro 16061
intro 16062
mp 16026 16060 16063
intro 16064
dne 16065
subst 15322 5 25 11409 1180
mp 16022 16066 16067
mp 15000 16014 16068
mp 197 16069 1180
mp 15747 16006 16070
mp 15926 15956 16071
= 140 1
imp 16073 15935
spec 115 25 1180
spec 16074 5 16075
mp 110 16076 1180
mp 15922 16072 16077
intro 16078
imp 14668 11999
spec 194 17 1180
spec 16080 5 16081
mp 14541 16082 1180
= 12204 1
= 12204 118
subst 463 1 0 1180 12141
subst 16085 0 1 16086 12326
subst 16084 25 5 1180 16087
subst 11998 12214 5 16088 12327
mp 37 16083 16089
intro 16090
mp 197 16079 16091
mp 15918 1180 16092
intro 16093
gen 16094
mp 112 15914 16095
intro 16096
dne 16097
intro 16098
intro 16099
gen 16100
gen 16101
gen 16102
mp 664 15891 16103
intro 16104
imp 15007 15000
spec 295 17 1180
spec 16106 1 16107
+ 638 331
+ 12204 333
= 16109 16110
imp 16111 89
all 16112
imp 16113 89
imp 16114 89
all 16115
imp 16116 89
+ 619 298
+ 12214 300
= 16118 16119
imp 16120 89
all 16121
imp 16122 89
imp 16123 89
all 16124
imp 16125 89
= 309 14822
imp 16127 89
all 16128
imp 16129 89
imp 16130 89
all 16131
imp 16132 89
imp 16126 16133
+ 617 749
+ 619 751
= 16135 16136
imp 16137 89
all 16138
imp 16139 89
imp 16140 89
all 16141
imp 16142 89
imp 16143 14586
all 16144
+ 617 5833
+ 619 5834
= 16146 16147
imp 16148 89
all 16149
imp 16150 89
imp 16151 89
all 16152
imp 16153 89
imp 16154 13259
all 16155
all 16156
spec 631 17 1180
spec 16157 1 16158
spec 16145 0 16159
spec 16134 5 16160
+ 1128 298
= 16162 310
imp 16163 89
all 16164
imp 16165 89
imp 16166 89
all 16167
imp 16168 89
spec 15792 8 15803
mp 646 16170 1180
subst 15791 8 8 12259 16171
subst 16169 5 12269 12275 16172
mp 16117 16161 16173
mp 14716 16108 16174
intro 16175
mp 647 1180 16176
= 16109 343
imp 16178 89
all 16179
imp 16180 89
imp 16181 89
all 16182
imp 16183 89
+ 1128 300
= 14728 16185
imp 16186 89
all 16187
imp 16188 89
imp 16189 89
all 16190
imp 16191 89
imp 16169 16192
spec 15801 8 15802
spec 16193 5 16194
+ 12248 300
= 14728 16196
imp 16197 89
all 16198
imp 16199 89
imp 16200 89
all 16201
imp 16202 89
imp 16133 16126
imp 14586 16143
all 16205
imp 13259 16154
all 16207
all 16208
spec 636 17 1180
spec 16209 1 16210
spec 16206 0 16211
spec 16204 5 16212
spec 15008 1 15009
mp 270 16214 1180
mp 14716 16213 16215
subst 16203 8 8 12259 16216
subst 16169 12269 5 12272 16217
mp 16184 16195 16218
intro 16219
mp 648 16177 16220
intro 16221
gen 16222
gen 16223
gen 16224
mp 654 16105 16225
intro 16226
+ 6867 749
+ 5715 751
= 16228 16229
imp 16230 89
all 16231
imp 16232 89
imp 16233 89
all 16234
imp 16235 89
+ 2617 5833
+ 2700 5834
= 16237 16238
imp 16239 89
all 16240
imp 16241 89
imp 16242 89
all 16243
imp 16244 89
= 14151 16229
imp 16246 89
all 16247
imp 16248 89
spec 16243 5 1180
spec 16247 1 1180
= 14151 1
= 1 14059
= 14059 1
subst 16254 14027 14023 14058 14063
subst 16253 620 14023 16255 14062
subst 14216 14023 620 16256 14221
subst 14227 299 301 1180 14229
subst 14213 14195 620 16257 16258
= 1 14212
subst 16260 14194 14103 14231 14229
subst 16252 14128 14103 14150 14155
subst 16252 14103 14194 16261 16262
subst 16252 14194 620 16259 16263
mp 621 16251 16264
intro 16265
mp 16249 16250 16266
intro 16267
mp 16245 1180 16268
intro 16269
gen 16270
mp 304 1180 16271
intro 16272
dne 16273
mp 16236 1180 16274
intro 16275
gen 16276
mp 307 1180 16277
intro 16278
dne 16279
intro 16280
gen 16281
gen 16282
gen 16283
gen 16284
mp 637 16227 16285
intro 16286
subst 16254 14023 14195 14222 16255
subst 16252 620 14195 16288 1180
= 1 14151
subst 16290 618 14103 16262 14154
subst 14213 14103 618 16291 14231
subst 14213 618 14195 16289 16292
mp 14196 14211 16293
mp 302 14193 16294
intro 16295
mp 14191 14192 16296
intro 16297
mp 13202 1180 16298
intro 16299
gen 16300
mp 623 1180 16301
intro 16302
dne 16303
mp 759 1180 16304
intro 16305
gen 16306
mp 626 1180 16307
intro 16308
dne 16309
intro 16310
gen 16311
gen 16312
gen 16313
gen 16314
mp 632 16287 16315
intro 16316
all 1079
imp 16318 89
= 118 153
imp 16320 89
all 16321
imp 16322 89
= 133 151
imp 16324 89
all 16325
imp 16326 89
= 152 5
imp 16328 89
all 16329
imp 16330 89
imp 16331 15747
imp 16327 16332
= 2624 17
imp 16334 89
all 16335
imp 16336 89
imp 113 15968
imp 16337 16338
all 16339
spec 130 17 1180
spec 16340 70 16341
spec 16333 5 16342
= 133 331
imp 16344 89
all 16345
imp 16346 89
imp 362 16347
spec 611 17 1180
spec 16348 1 16349
spec 11846 1 11847
spec 102 1 1180
mp 102 16351 16352
subst 196 0 1 1180 11852
mp 196 1180 16354
intro 16355
mp 1197 16353 16356
mp 362 16350 16357
mp 16323 16343 16358
= 153 1
imp 16360 16331
spec 115 70 1180
spec 16361 5 16362
mp 290 16363 1180
mp 16319 16359 16364
intro 16365
mul0 17
law 16367
= 153 258
refl 70
law 16370
subst 16369 1 0 1180 16371
subst 16360 15085 0 16368 16372
subst 12551 70 5 1180 16371
subst 569 70 0 16373 16374
mp 431 1180 16375
intro 16376
mp 197 16366 16377
mp 122 1180 16378
intro 16379
gen 16380
mp 292 1180 16381
intro 16382
dne 16383
intro 16384
intro 16385
gen 16386
gen 16387
mp 616 16317 16388
intro 16389
* 17 51
+ 16391 1
= 16392 69
imp 16393 89
all 16394
imp 16395 89
= 25 16391
imp 16397 89
all 16398
imp 16399 89
* 117 51
= 118 16401
imp 16402 89
all 16403
imp 16404 89
+ 16401 1
= 16406 5
imp 16407 89
all 16408
imp 16409 89
imp 16410 126
imp 16405 16411
* 5 51
spec 15908 16413 15909
spec 16412 59 16414
= 5 16413
imp 569 126
spec 115 5 1180
spec 16417 16413 16418
= 1 16391
spec 53 5 1180
refl 16413
law 16422
subst 16420 16413 5 16421 16423
mp 16416 16419 16424
mp 16400 16415 16425
= 25 17
imp 16427 89
all 16428
imp 16429 89
= 16406 153
imp 16431 89
all 16432
imp 16433 89
imp 362 16434
imp 15960 16435
= 152 331
imp 16437 89
all 16438
imp 16439 89
imp 113 16440
imp 15964 16441
all 16442
= 2624 117
imp 16444 89
all 16445
imp 16446 89
= 11813 153
imp 16448 89
all 16449
imp 16450 89
imp 113 16451
imp 16447 16452
all 16453
all 16454
spec 162 5 1180
spec 16455 5 16456
spec 16443 51 16457
spec 16436 1 16458
spec 97 5 1180
mp 16430 16459 16460
mp 362 16461 1180
mp 16396 16426 16462
intro 16463
gen 16464
gen 16465
mp 612 16390 16466
intro 16467
imp 1071 89
all 16469
imp 11831 89
all 16471
imp 16472 89
imp 437 16473
imp 16474 89
imp 513 16475
imp 16476 89
imp 16477 89
all 16478
imp 16479 89
spec 521 17 1180
spec 16480 5 16481
= 332 14741
imp 16483 89
all 16484
imp 16485 89
imp 16486 89
all 16487
imp 16488 89
spec 16487 1 1180
+ 117 15085
= 15695 16491
spec 596 0 1180
= 281 1
+ 153 17
= 16495 1
* 117 0
+ 132 16497
= 1 16498
= 16498 1
= 16498 133
refl 16491
law 16502
subst 16501 15085 0 16368 16503
subst 16500 12204 117 15646 16504
subst 16499 16491 117 16505 16503
imp 11951 89
imp 11673 2046
= 14776 297
imp 16509 89
all 16510
imp 16511 89
imp 16512 89
imp 494 16513
imp 16514 89
imp 11681 16515
imp 16516 89
imp 16508 16517
imp 16518 89
imp 16519 1061
imp 16507 16520
= 11813 748
imp 16522 89
imp 11709 16523
imp 16524 89
imp 16525 89
all 16526
imp 16527 89
imp 718 16528
imp 16529 89
imp 11812 16530
imp 16531 89
imp 712 2038
= 736 748
imp 16534 89
all 16535
imp 16536 89
imp 16537 89
imp 562 16538
imp 16539 89
imp 718 16540
imp 16541 89
imp 16533 16542
imp 16543 89
imp 16544 564
imp 16532 16545
all 16546
= 496 1158
imp 16548 89
imp 494 16549
imp 16550 89
imp 16551 89
all 16552
imp 16553 89
imp 413 16554
imp 16555 89
imp 490 16556
imp 16557 89
= 1 748
imp 407 16559
= 414 1158
imp 16561 89
all 16562
imp 16563 89
imp 16564 89
imp 392 16565
imp 16566 89
imp 413 16567
imp 16568 89
imp 16560 16569
imp 16570 89
= 393 748
imp 16571 16572
imp 16558 16573
all 16574
all 16575
spec 592 117 1180
spec 16576 17 16577
spec 16547 1 16578
spec 16521 5 16579
mp 1071 16580 1180
mp 784 16581 1180
subst 16496 117 16491 16506 16582
+ 1928 5
= 1 16495
= 16495 42
refl 442
law 16587
subst 16586 70 1928 11509 16588
subst 16585 442 16584 16589 16588
+ 5 1928
spec 15 5 1180
spec 15765 1928 16592
= 281 25
refl 15695
law 16595
subst 16594 70 1928 11509 16596
subst 16494 16591 16584 16593 16597
subst 16494 16584 442 16590 16598
subst 16494 442 16491 16583 16599
mp 16492 16493 16600
intro 16601
mp 598 16490 16602
intro 16603
mp 16489 1180 16604
intro 16605
gen 16606
mp 16470 16482 16607
intro 16608
dne 16609
intro 16610
gen 16611
gen 16612
gen 16613
mp 605 16468 16614
intro 16615
imp 11673 407
+ 553 1
= 16618 297
imp 16619 89
imp 562 16620
imp 16621 89
imp 16622 89
all 16623
imp 16624 89
imp 11681 16625
imp 16626 89
imp 16617 16627
imp 16628 89
imp 16519 500
imp 16629 16630
imp 11681 16631
imp 16544 567
imp 16532 16633
imp 718 16634
all 16635
imp 16572 89
imp 392 16637
imp 16638 89
imp 16571 16639
imp 16558 16640
imp 413 16641
all 16642
all 16643
spec 586 117 1180
spec 16644 17 16645
spec 16636 5 16646
spec 16632 1 16647
mp 413 16648 11940
mp 507 16649 1180
mp 425 16650 1180
mp 394 1180 1180
intro 16652
intro 16653
mp 396 16651 16654
intro 16655
dne 16656
mp 394 1180 16657
intro 16658
+ 495 5
= 16660 1
spec 3 1 1180
= 16660 13
= 495 1
= 495 1928
refl 69
law 16666
subst 16665 17 0 1180 16667
subst 16664 695 0 11897 16668
refl 393
law 16670
subst 16663 69 0 16669 16671
subst 16661 2 1 16662 16672
subst 16661 1 117 15275 16673
mp 394 1180 16674
intro 16675
mp 11921 16659 16676
intro 16677
dne 16678
intro 16679
intro 16680
gen 16681
gen 16682
gen 16683
gen 16684
mp 593 16616 16685
intro 16686
mp 413 11927 1180
= 16660 132
imp 16689 89
imp 14545 16690
imp 16691 89
+ 1123 1
= 16693 748
imp 16694 89
imp 11709 16695
imp 16696 89
= 5 17
imp 16698 89
imp 11998 16699
imp 15143 15176
imp 11974 16701
spec 12004 1 12072
spec 16702 17 16703
mp 11965 16704 1180
mp 15118 16705 1180
mp 16698 1180 1180
intro 16707
intro 16708
mp 16700 16706 16709
intro 16710
dne 16711
subst 16697 5 17 16712 1180
intro 16713
mp 15118 16714 15193
mp 558 1180 16715
intro 16716
gen 16717
mp 15112 1180 16718
intro 16719
dne 16720
intro 16721
mp 15113 16722 15207
intro 16723
mp 14545 16724 15215
intro 16725
mp 11681 15228 1180
mp 15116 16726 16727
intro 16728
mp 497 16729 12113
intro 16730
mp 494 16731 12121
intro 16732
mp 500 16733 1180
mp 16692 1180 16734
intro 16735
gen 16736
mp 502 16688 16737
intro 16738
dne 16739
intro 16740
intro 16741
intro 16742
gen 16743
gen 16744
gen 16745
gen 16746
mp 587 16687 16747
intro 16748
= 297 198
imp 16750 89
all 16751
spec 363 132 1180
spec 14670 132 14675
mp 14660 16754 14680
intro 15191
intro 16756
mp 557 1180 16757
intro 16758
dne 16759
mp 552 16755 16760
mp 718 16753 16761
= 132 17
imp 568 89
imp 16763 16764
imp 16765 89
= 527 6
imp 16767 89
all 16768
imp 16769 89
* 198 132
+ 16771 117
= 16772 748
imp 16773 89
imp 16770 16774
imp 16775 89
* 198 17
+ 16777 5
= 16778 748
imp 16779 89
imp 178 16780
imp 16781 89
= 118 297
imp 16783 89
all 16784
imp 16785 89
= 2626 5
imp 16787 89
all 16788
imp 16789 89
= 8 748
imp 16791 89
all 16792
imp 16793 89
imp 16794 15161
imp 16790 16795
spec 219 132 1180
spec 16796 17 16797
= 548 173
imp 16799 89
all 16800
imp 16801 89
* 6 117
+ 16803 17
= 16804 1158
+ 58 132
= 16806 1158
= 8 132
imp 16808 89
all 16809
imp 16810 89
imp 16807 16811
imp 16805 16812
imp 16802 16813
= 527 370
imp 16815 89
all 16816
imp 16817 89
* 173 5
+ 16819 117
= 16820 1157
* 173 1
+ 16822 297
= 16823 1157
imp 16824 209
imp 16821 16825
imp 16818 16826
all 16827
= 15130 526
imp 16829 89
all 16830
imp 16831 89
* 370 5
+ 16833 132
= 16834 1309
+ 375 17
= 16836 1309
imp 16837 209
imp 16835 16838
imp 16832 16839
all 16840
all 16841
= 534 1314
= 537 1314
imp 16844 209
imp 16843 16845
imp 532 16846
all 16847
all 16848
all 16849
= 534 1322
= 537 1322
imp 16852 209
imp 16851 16853
imp 532 16854
all 16855
all 16856
all 16857
all 16858
spec 546 748 1180
spec 16859 1 16860
spec 16850 5 16861
spec 16842 117 16862
spec 16828 17 16863
spec 16814 132 16864
mp 178 16865 1180
mp 16779 16866 1180
mp 16773 16867 1180
mp 16447 16798 16868
= 15130 173
imp 16870 89
all 16871
imp 16872 89
* 6 297
+ 16874 132
= 16875 1158
+ 58 17
= 16877 1158
imp 16878 16794
imp 16876 16879
imp 16873 16880
= 15151 370
imp 16882 89
all 16883
imp 16884 89
+ 16819 297
= 16886 1157
+ 16822 117
= 16888 1157
imp 16889 209
imp 16887 16890
imp 16885 16891
all 16892
s 1158
+ 16894 1
= 16895 526
imp 16896 89
all 16897
imp 16898 89
+ 16833 748
= 16900 1309
imp 16901 16838
imp 16899 16902
all 16903
all 16904
spec 16850 117 16861
spec 16905 5 16906
spec 16893 132 16907
spec 16881 17 16908
mp 16770 16909 1180
mp 16773 16910 1180
mp 16779 16911 1180
mp 16786 16869 16912
mp 16763 1180 16913
+ 16771 5
= 16772 16915
= 5778 42
imp 16917 16763
= 6630 13
imp 16919 11997
all 16920
spec 46 117 1180
spec 16921 5 16922
spec 16918 16771 16923
= 16875 1
= 1158 1
= 16804 16877
subst 2038 132 17 16913 2042
refl 16778
law 16929
subst 16927 17 132 16928 16930
= 1 16804
subst 16932 16778 748 1180 16930
subst 16926 16778 16915 16931 16933
subst 16925 748 16915 16934 1180
mp 16916 16924 16935
mp 568 16914 16936
intro 16937
intro 16938
mp 16779 1180 1180
intro 16940
intro 16941
mp 16781 1180 16942
intro 16943
dne 16944
mp 16779 16939 16945
intro 16946
mp 178 1180 1180
intro 16948
intro 16949
mp 16781 1180 16950
intro 16951
dne 16952
mp 178 16947 16953
intro 16954
+ 2014 17
= 16956 1158
imp 16957 89
imp 15751 16958
imp 16959 89
subst 16960 297 198 1180 1180
mp 16782 16955 16961
intro 16962
mp 16773 1180 1180
intro 16964
intro 16965
mp 16775 1180 16966
intro 16967
dne 16968
mp 16773 16963 16969
intro 16970
mp 16770 1180 1180
intro 16972
intro 16973
mp 16775 1180 16974
intro 16975
dne 16976
mp 16770 16971 16977
intro 16978
= 15130 5
imp 16980 89
all 16981
imp 16982 89
+ 9965 132
= 16984 1158
imp 16985 89
imp 16983 16986
imp 16987 89
subst 16988 297 198 1180 1180
mp 16776 16979 16989
mp 16766 1180 16990
intro 16991
gen 16992
mp 16752 16762 16993
intro 16994
dne 16995
intro 16996
intro 16997
gen 16998
gen 16999
gen 17000
gen 17001
gen 17002
gen 17003
mp 580 16749 17004
intro 17005
* 528 17
+ 17007 132
s 17008
+ 17009 1
= 17010 17008
imp 17011 89
all 17012
imp 17013 89
spec 186 534 1180
* 528 5
+ 17016 117
+ 17017 1
= 17018 17008
imp 17019 89
all 17020
imp 17021 89
= 17010 17017
imp 17023 89
all 17024
imp 17025 89
* 15150 117
+ 17027 297
s 17028
+ 17029 1
* 15150 17
+ 17031 132
= 17030 17032
imp 17033 89
all 17034
imp 17035 89
+ 17032 1
= 17037 5
imp 17038 89
all 17039
imp 17040 89
= 17030 5
imp 17042 89
all 17043
imp 17044 89
imp 17041 17045
imp 17036 17046
* 16894 132
+ 17048 748
s 17049
+ 17050 1
= 17051 17
imp 17052 89
all 17053
imp 17054 89
= 17051 5
imp 17056 89
all 17057
imp 17058 89
imp 113 17059
imp 17055 17060
all 17061
s 534
spec 130 17063 1180
spec 17062 537 17064
spec 17047 534 17065
+ 17007 528
+ 17067 1
= 17068 17017
imp 17069 89
all 17070
imp 17071 89
= 17010 17067
imp 17073 89
all 17074
imp 17075 89
+ 17027 15150
= 17030 17077
imp 17078 89
all 17079
imp 17080 89
+ 17077 1
= 17082 5
imp 17083 89
all 17084
imp 17085 89
imp 17086 17045
imp 17081 17087
+ 533 526
spec 17062 17089 17064
spec 17088 537 17090
+ 17007 526
+ 17092 1
= 17093 17067
imp 17094 89
all 17095
imp 17096 89
= 17010 17092
imp 17098 89
all 17099
imp 17100 89
+ 17027 528
= 17030 17102
imp 17103 89
all 17104
imp 17105 89
+ 17102 1
= 17107 5
imp 17108 89
all 17109
imp 17110 89
imp 17111 17045
imp 17106 17112
+ 533 370
spec 17062 17114 17064
spec 17113 17089 17115
= 17063 17114
= 17009 1
imp 17118 17045
spec 115 17063 1180
spec 17119 17114 17120
= 1 17092
addS 533 117
law 17123
refl 17114
law 17125
subst 17122 17114 17063 17124 17126
mp 17117 17121 17127
mp 17101 17116 17128
+ 17007 1
= 17130 17007
imp 17131 89
all 17132
imp 17133 89
+ 17027 1
= 17135 17027
imp 17136 89
all 17137
imp 17138 89
+ 17027 5
= 17107 17140
imp 17141 89
all 17142
imp 17143 89
imp 16983 17144
imp 17139 17145
+ 17048 1
= 17147 17048
imp 17148 89
all 17149
imp 17150 89
+ 17048 17
+ 17152 1
+ 17048 5
= 17153 17154
imp 17155 89
all 17156
imp 17157 89
imp 113 17158
imp 17151 17159
all 17160
s 1157
* 17162 297
+ 17163 1
= 17164 117
imp 17165 89
all 17166
imp 17167 89
+ 17163 17
+ 17169 1
= 17170 140
imp 17171 89
all 17172
imp 17173 89
imp 113 17174
imp 17168 17175
all 17176
all 17177
spec 149 533 1180
spec 17178 533 17179
spec 17161 370 17180
spec 17146 526 17181
spec 97 533 1180
mp 17134 17182 17183
mp 532 17184 1180
mp 17097 17129 17185
mp 17076 17091 17186
+ 17016 1
= 17188 17017
imp 17189 89
all 17190
imp 17191 89
= 17068 17016
imp 17193 89
all 17194
imp 17195 89
= 17082 17031
imp 17197 89
all 17198
imp 17199 89
+ 17031 1
= 17201 5
imp 17202 89
all 17203
imp 17204 89
imp 17205 17086
imp 17200 17206
+ 17048 16894
+ 17208 1
= 17209 17
imp 17210 89
all 17211
imp 17212 89
= 17209 5
imp 17214 89
all 17215
imp 17216 89
imp 113 17217
imp 17213 17218
all 17219
spec 130 17089 1180
spec 17220 536 17221
spec 17207 537 17222
* 528 173
+ 17224 1
= 17225 17016
imp 17226 89
all 17227
imp 17228 89
= 17068 17224
imp 17230 89
all 17231
imp 17232 89
* 15150 370
= 17082 17234
imp 17235 89
all 17236
imp 17237 89
+ 17234 1
= 17239 5
imp 17240 89
all 17241
imp 17242 89
imp 17243 17086
imp 17238 17244
* 526 6
spec 17220 17246 17221
spec 17245 536 17247
= 17089 17246
= 17067 1
imp 17250 17086
spec 115 17089 1180
spec 17251 17246 17252
= 1 17224
mulS 526 5
law 17255
refl 17246
law 17257
subst 17254 17246 17089 17256 17258
mp 17249 17253 17259
mp 17233 17248 17260
= 15130 528
imp 17262 89
all 17263
imp 17264 89
= 15151 15150
imp 17266 89
all 17267
imp 17268 89
* 15150 5
= 17239 17270
imp 17271 89
all 17272
imp 17273 89
imp 15751 17274
imp 17269 17275
= 16895 16894
imp 17277 89
all 17278
imp 17279 89
* 16894 17
+ 17281 1
* 16894 5
= 17282 17283
imp 17284 89
all 17285
imp 17286 89
imp 113 17287
imp 17280 17288
all 17289
+ 17162 1
= 17291 117
imp 17292 89
all 17293
imp 17294 89
* 17162 17
+ 17296 1
= 17297 153
imp 17298 89
all 17299
imp 17300 89
imp 113 17301
imp 17295 17302
all 17303
all 17304
spec 162 526 1180
spec 17305 526 17306
spec 17290 6 17307
spec 17276 1 17308
spec 97 526 1180
mp 17265 17309 17310
mp 191 17311 1180
mp 17229 17261 17312
mp 17196 17223 17313
= 537 537
spec 17190 17 1180
refl 537
law 17317
mp 17315 17316 17318
intro 17319
mp 17192 17314 17320
mp 17072 17187 17321
mp 17026 17066 17322
= 537 534
= 17017 1
imp 17325 17041
spec 115 537 1180
spec 17326 534 17327
= 1 17008
refl 534
law 17330
subst 17329 534 297 1180 17331
subst 17325 297 534 17332 1180
mp 17324 17328 17333
mp 17022 17323 17334
mp 17014 17015 17335
intro 17336
imp 209 89
spec 524 1 1180
spec 523 5 17339
mp 17338 17340 1180
mp 191 17337 17341
intro 17342
dne 17343
intro 17344
intro 17345
intro 17346
gen 17347
gen 17348
gen 17349
gen 17350
gen 17351
gen 17352
mp 547 17006 17353
intro 17354
imp 463 89
spec 215 1 1180
spec 214 5 17357
imp 15875 15717
spec 211 5 1180
spec 17359 1 17360
mp 205 17361 1180
mp 209 17358 17362
spec 16417 1 16418
subst 463 1 5 1180 12141
mp 109 17364 17365
mp 113 1180 17366
intro 17367
mp 17356 17363 17368
intro 17369
gen 17370
gen 17371
mp 525 17355 17372
intro 17373
= 393 132
imp 17375 89
imp 392 17376
imp 17377 89
imp 17378 89
all 17379
imp 17380 89
imp 17381 89
all 17382
imp 17383 89
imp 362 17384
spec 405 5 1180
spec 17385 1 17386
mp 362 17387 16357
imp 16470 89
imp 567 89
all 17390
imp 17391 89
imp 11681 17392
imp 17393 89
imp 11677 17394
imp 17395 89
imp 17396 89
all 17397
imp 17398 89
spec 17397 5 1180
imp 500 16629
imp 567 16532
all 17402
imp 16639 16558
all 17404
all 17405
spec 511 117 1180
spec 17406 17 17407
spec 17403 5 17408
spec 17401 1 17409
mp 397 17410 1180
mp 507 17400 17411
intro 17412
mp 17399 1180 17413
intro 17414
gen 17415
mp 399 1180 17416
intro 17417
dne 17418
mp 17389 1180 17419
intro 17420
gen 17421
mp 402 17388 17422
intro 17423
dne 17424
mp 520 1180 17425
intro 17426
imp 196 15029
+ 15081 1
= 17429 17
imp 17430 89
imp 441 17431
imp 17432 89
imp 17433 89
all 17434
imp 17435 89
imp 362 17436
imp 17437 89
imp 17428 17438
imp 17439 89
spec 518 0 1180
mp 17428 1180 15078
spec 1198 1 1199
mp 362 17443 1180
mp 1196 17444 16086
intro 17445
dne 17446
intro 17447
mp 17437 17442 17448
intro 17449
mp 17440 17441 17450
intro 17451
mp 520 1180 17452
intro 17453
mp 197 17427 17454
intro 17455
dne 17456
gen 17457
gen 17458
mp 522 17374 17459
intro 17460
spec 1198 17 1199
= 358 173
imp 17463 89
all 17464
imp 17465 89
imp 191 362
imp 17466 17467
spec 14673 198 14674
spec 17468 17 17469
spec 14677 1 14678
mp 102 17471 16352
mp 368 17470 17472
mp 392 1180 1180
intro 17474
intro 17475
mp 396 1180 17476
intro 17477
dne 17478
mp 392 17473 17479
mp 413 17462 17480
refl 17
law 17482
subst 408 17 0 1180 17483
mp 11928 17481 17484
intro 17485
dne 17486
intro 17487
mp 490 1180 17488
spec 501 1 1180
mp 397 17490 1180
intro 17491
intro 17492
mp 504 17489 17493
intro 17494
intro 17495
gen 17496
gen 17497
gen 17498
gen 17499
mp 512 17461 17500
intro 17501
= 8 51
imp 17503 89
all 17504
imp 17505 89
spec 219 1 1180
spec 218 51 17507
spec 460 1 1180
spec 459 51 17509
mp 481 1180 1180
intro 17511
intro 17512
mp 483 1180 17513
intro 17514
dne 17515
spec 368 51 1180
mp 468 17516 17517
mp 472 1180 1180
intro 17519
intro 17520
mp 479 17518 17521
intro 17522
dne 17523
mp 472 17510 17524
mp 17506 17508 17525
mp 362 17526 16357
intro 17527
intro 17528
gen 17529
gen 17530
mp 489 17502 17531
intro 17532
+ 17 51
+ 17534 1
+ 5 51
= 17535 17536
imp 17537 89
all 17538
imp 17539 89
= 14051 18
imp 17541 89
all 17542
imp 17543 89
imp 17544 15905
all 17545
spec 171 5 1180
spec 17546 1 17547
spec 169 51 17548
= 174 17536
imp 17550 89
all 17551
imp 17552 89
= 17535 173
imp 17554 89
all 17555
imp 17556 89
+ 117 51
+ 17558 1
= 17559 370
imp 17560 89
all 17561
imp 17562 89
= 17559 5
imp 17564 89
all 17565
imp 17566 89
imp 15751 17567
imp 17563 17568
+ 1 51
+ 132 51
+ 17571 1
= 17572 17
imp 17573 89
all 17574
imp 17575 89
= 17572 5
imp 17577 89
all 17578
imp 17579 89
imp 113 17580
imp 17576 17581
all 17582
spec 130 17536 1180
spec 17583 6 17584
spec 17569 17570 17585
= 17536 6
= 17534 1
imp 17588 17567
spec 115 17536 1180
spec 17589 6 17590
= 1 173
= 173 1
spec 15765 51 16592
= 1 17534
s 12269
s 12214
= 17597 198
refl 17596
law 17599
subst 17598 12269 5 12272 17600
addS 5 0
law 17602
subst 17588 17596 6 17601 17603
refl 17536
law 17605
subst 17595 17536 6 17604 17606
subst 17593 17536 1218 17594 17607
refl 6
law 17609
subst 17592 6 1218 17608 17610
subst 17588 1218 6 17611 17594
mp 17587 17591 17612
mp 17557 17586 17613
= 7 17536
imp 17615 89
all 17616
imp 17617 89
imp 191 15751
imp 16802 17619
spec 15760 198 15761
spec 17620 17570 17621
mp 178 17622 1180
= 198 17570
= 6 1
imp 17625 191
spec 115 198 1180
spec 17626 17570 17627
= 1 17536
spec 15 1 1180
spec 14 51 17630
refl 17570
law 17632
subst 17629 17570 358 17631 17633
= 17536 1
s 10453
= 17596 198
add0 1
law 17638
refl 17636
law 17640
subst 17637 10453 1 17639 17641
addS 1 0
law 17643
subst 17635 17636 198 17642 17644
subst 17629 17570 198 17645 17633
subst 17625 17570 358 17631 17646
subst 17625 358 17570 17634 17647
mp 17624 17628 17648
mp 17618 17623 17649
mp 17553 17614 17650
mp 17540 17549 17651
intro 17652
gen 17653
gen 17654
mp 461 17533 17655
intro 17656
imp 425 89
all 17658
imp 17659 89
imp 16519 89
all 17661
imp 17662 89
spec 17661 1 1180
imp 500 16519
imp 567 16544
all 17666
imp 16639 16571
all 17668
all 17669
spec 429 117 1180
spec 17670 17 17671
spec 17667 5 17672
spec 17665 1 17673
mp 397 17674 1180
mp 425 17664 17675
intro 17676
mp 17663 1180 17677
intro 17678
gen 17679
mp 399 1180 17680
intro 17681
dne 17682
mp 17660 1180 17683
intro 17684
gen 17685
mp 402 17388 17686
intro 17687
dne 17688
mp 456 1180 17689
intro 17690
= 5 5
imp 196 17692
+ 59 17
= 17694 17
imp 17695 89
all 17696
imp 17697 89
imp 17698 89
imp 191 17699
imp 17700 89
imp 362 17701
imp 17702 89
imp 17693 17703
imp 17704 89
spec 454 5 1180
intro 11629
mp 17693 1180 17707
mp 17702 17708 17448
intro 17709
mp 17705 17706 17710
intro 17711
mp 456 1180 17712
intro 17713
mp 197 17691 17714
intro 17715
dne 17716
gen 17717
gen 17718
mp 458 17657 17719
intro 17720
mp 409 1180 17488
mp 392 1180 17479
spec 416 5 1180
mp 396 1180 16654
intro 17725
dne 17726
mp 394 17724 17727
intro 17728
mp 418 17723 17729
intro 17730
intro 17731
mp 422 17722 17732
intro 17733
intro 17734
gen 17735
gen 17736
gen 17737
gen 17738
mp 430 17721 17739
intro 17740
spec 363 1 1180
mp 362 17742 1180
imp 1067 89
all 17744
imp 17745 89
imp 16473 89
all 17747
imp 17748 89
subst 432 5 198 1180 11629
= 7 173
imp 17751 89
all 17752
imp 17753 89
+ 16822 5
= 17755 132
imp 17756 89
all 17757
imp 17758 89
imp 17759 89
imp 17754 17760
imp 17761 89
imp 17762 89
all 17763
spec 387 1 1180
spec 386 17 17765
= 7 526
imp 17767 89
all 17768
imp 17769 89
+ 16833 1
= 17771 297
imp 17772 89
imp 17770 17773
imp 17774 89
imp 17775 89
all 17776
imp 17777 89
imp 17778 89
all 17779
imp 17780 89
= 7 528
imp 17782 89
all 17783
imp 17784 89
+ 533 1
= 17786 748
imp 17787 89
imp 17785 17788
imp 17789 89
imp 17790 89
all 17791
imp 17792 89
imp 17793 89
all 17794
imp 17795 89
spec 17794 1 1180
= 174 370
imp 17798 89
all 17799
imp 17800 89
imp 17801 17757
imp 17802 89
spec 17776 5 1180
mp 17801 1180 1180
mp 17756 17805 1180
intro 17806
mp 17803 17804 17807
intro 17808
mp 17778 17797 17809
intro 17810
mp 17796 1180 17811
intro 17812
gen 17813
mp 17758 1180 17814
intro 17815
dne 17816
intro 17817
mp 17759 1180 1180
intro 17819
intro 17820
mp 17761 1180 17821
intro 17822
dne 17823
mp 17759 17818 17824
intro 17825
mp 17754 1180 1180
intro 17827
intro 17828
mp 17761 1180 17829
intro 17830
dne 17831
mp 17754 17826 17832
intro 17833
mp 17762 17834 1180
mp 17781 1180 17835
intro 17836
gen 17837
mp 17764 17766 17838
intro 17839
dne 17840
subst 17749 198 5 17750 17841
mp 17746 1180 17842
intro 17843
gen 17844
mp 201 17743 17845
intro 17846
dne 17847
intro 17848
gen 17849
gen 17850
mp 406 17741 17851
intro 17852
= 376 173
imp 17854 89
all 17855
imp 17856 89
imp 17857 89
imp 374 17858
imp 17859 89
imp 17860 89
all 17861
imp 17862 89
imp 386 17863
all 17864
= 17755 0
imp 17866 89
all 17867
imp 17868 89
imp 17869 89
imp 17754 17870
imp 17871 89
imp 17872 89
all 17873
imp 17874 89
ind 386
+ 58 0
= 17877 0
imp 17878 89
all 17879
imp 17880 89
imp 17881 89
imp 368 17882
imp 17883 89
spec 17873 0 1180
spec 368 1 1180
mp 368 1180 17886
* 198 0
+ 17888 0
= 17889 0
spec 17879 0 1180
* 6 0
+ 17892 0
= 17893 1
mul0 198
law 17895
add0 17888
law 17897
subst 17894 17888 0 17896 17898
mp 17890 17891 17899
intro 17900
mp 17881 17887 17901
intro 17902
mp 17884 17885 17903
intro 17904
mp 17875 17876 17905
+ 536 5
= 17907 370
imp 17908 89
all 17909
imp 17910 89
imp 17911 89
imp 17770 17912
imp 17913 89
imp 17914 89
all 17915
imp 17916 89
mp 380 1180 1180
intro 17918
intro 17919
mp 382 1180 17920
intro 17921
dne 17922
* 528 1
+ 17924 5
= 17925 526
imp 17926 89
all 17927
imp 17928 89
imp 17929 89
imp 17785 17930
imp 17931 89
imp 17932 89
all 17933
imp 17934 89
= 6 370
imp 17936 89
s 173
+ 17938 1
= 17939 526
imp 17940 89
all 17941
imp 17942 89
+ 536 173
= 17944 370
imp 17945 89
all 17946
imp 17947 89
imp 17948 89
imp 17943 17949
imp 17950 89
spec 17933 6 1180
= 174 526
imp 17953 89
all 17954
imp 17955 89
imp 17593 89
s 370
+ 17958 1
= 17959 5
imp 17960 89
all 17961
imp 17962 89
imp 17957 17963
imp 15751 17964
spec 215 6 1180
spec 17965 370 17966
mp 17956 17967 1180
mp 17937 17968 1180
mp 17943 1180 17969
+ 375 6
= 17971 173
spec 17946 1 1180
+ 533 173
= 17974 1
s 376
+ 533 17
s 17977
= 17978 198
refl 17976
law 17980
subst 17979 376 17 1180 17981
addS 375 5
law 17983
subst 17975 17976 173 17982 17984
mp 17972 17973 17985
intro 17986
mp 17948 17970 17987
intro 17988
mp 17951 17952 17989
intro 17990
mp 17935 1180 17991
intro 17992
+ 536 0
= 17994 370
imp 17995 89
all 17996
imp 17997 89
imp 17998 89
imp 14664 17999
imp 18000 89
spec 17933 0 1180
spec 368 117 1180
mp 14664 1180 18003
* 370 198
+ 18005 0
= 18006 173
spec 17996 198 1180
+ 17246 0
= 18009 1
+ 375 370
= 17089 1
+ 64 1
+ 64 173
= 18013 18014
= 1 526
subst 17592 6 370 1180 17610
refl 370
law 18018
subst 18016 370 6 18017 18019
+ 58 6
refl 18021
law 18022
subst 18015 6 370 18020 18023
subst 18012 17971 173 17985 18024
mulS 370 1
law 18026
add0 18005
law 18028
subst 18010 18005 18011 18027 18029
subst 18010 18011 173 18025 18030
mp 18007 18008 18031
intro 18032
mp 17998 18004 18033
intro 18034
mp 18001 18002 18035
intro 18036
mp 17935 1180 18037
intro 18038
mp 17937 17993 18039
intro 18040
dne 18041
mp 17935 1180 18042
intro 18043
gen 18044
mp 379 17923 18045
intro 18046
dne 18047
intro 18048
mp 374 1180 1180
intro 18050
intro 18051
mp 382 1180 18052
intro 18053
dne 18054
mp 374 18049 18055
mp 17917 1180 18056
intro 18057
gen 18058
mp 385 1180 18059
intro 18060
dne 18061
intro 18062
gen 18063
mp 17865 17906 18064
gen 18065
mp 388 17853 18066
intro 18067
gen 17472
mp 369 18068 18069
intro 18070
spec 203 1 1180
mp 197 18072 17446
intro 18073
gen 18074
mp 364 18071 18075
intro 18076
= 332 14709
imp 18078 89
all 18079
imp 18080 89
imp 18081 89
all 18082
imp 18083 89
+ 17 16497
= 18085 282
imp 18086 89
all 18087
imp 18088 89
spec 18082 0 1180
= 15694 14498
spec 18087 1 1180
= 18085 1
+ 0 153
= 1 18094
= 18094 1
+ 0 1928
spec 3 1928 1180
= 18094 2
refl 14498
law 18100
subst 18099 70 1928 11509 18101
subst 18096 18097 1928 18098 18102
subst 18095 14498 1928 18103 18101
subst 16360 1928 14498 18104 11509
subst 569 70 14498 18105 16374
= 18085 25
refl 15694
law 18108
subst 18107 15085 0 16368 18109
subst 18093 12269 5 12272 18110
subst 18093 5 14498 18106 18111
mp 18091 18092 18112
intro 18113
mp 18089 18090 18114
intro 18115
mp 18084 1180 18116
intro 18117
gen 18118
mp 292 1180 18119
intro 18120
dne 18121
intro 18122
gen 18123
gen 18124
mp 357 18077 18125
intro 18126
= 309 15784
imp 18128 89
all 18129
imp 18130 89
imp 18131 89
all 18132
imp 18133 89
= 13353 15323
imp 18135 89
all 18136
imp 18137 89
imp 18138 89
all 18139
imp 18140 89
spec 18139 1 1180
= 334 332
spec 18129 5 1180
+ 132 6902
= 1 18145
refl 332
law 18147
subst 18146 332 334 1180 18148
mp 18143 18144 18149
intro 18150
mp 18131 18142 18151
intro 18152
mp 18141 1180 18153
intro 18154
gen 18155
mp 337 1180 18156
intro 18157
dne 18158
mp 18134 1180 18159
intro 18160
gen 18161
mp 340 1180 18162
intro 18163
dne 18164
intro 18165
gen 18166
gen 18167
gen 18168
mp 354 18127 18169
intro 18170
= 15386 14910
imp 18172 89
all 18173
imp 18174 89
imp 18175 89
all 18176
+ 297 13131
= 13213 18178
imp 18179 89
all 18180
imp 18181 89
imp 18182 89
all 18183
imp 18184 89
+ 1157 13159
+ 748 13161
= 18186 18187
imp 18188 89
all 18189
imp 18190 89
imp 18191 89
all 18192
imp 18193 89
* 1157 138
+ 1158 18195
= 18196 18178
imp 18197 89
all 18198
imp 18199 89
spec 18192 140 1180
* 1158 140
+ 748 18202
* 1158 25
+ 132 18204
= 18203 18205
spec 18198 25 1180
= 18196 1
+ 14203 5833
* 1157 132
+ 1158 18210
* 1157 17
+ 18211 18212
= 18213 1
+ 297 13221
+ 18215 5833
+ 748 12034
+ 18217 18212
= 18218 1
+ 15386 13221
+ 748 18212
+ 18221 12034
= 18222 1
+ 14910 13221
+ 13270 12034
= 18225 1
* 1 1158
+ 13670 132
+ 18227 18228
* 1157 140
+ 297 18230
= 1 18231
= 18231 1
+ 18227 13670
+ 132 18234
* 5 1157
* 117 1157
+ 18236 18237
+ 297 18238
= 18239 1
+ 132 13670
+ 18227 18241
+ 297 18237
+ 18236 18243
+ 18236 1
= 18244 18245
spec 6631 13670 6632
refl 18242
law 18248
subst 18246 18241 18228 18247 18249
+ 297 18245
+ 18236 2624
= 18251 18252
+ 5 2626
= 2947 18254
all 18255
spec 34 132 1180
spec 18256 18227 18257
spec 18253 13670 18258
subst 18240 18242 18229 18250 18259
= 18231 2624
= 18230 1
* 1158 42
* 1157 665
= 18264 1
+ 5834 13221
+ 12044 12034
= 18267 1
+ 18227 13221
+ 18236 12034
= 18270 18245
* 1 1157
= 13131 18272
spec 66 1158 1180
spec 18273 17 18274
refl 18269
law 18276
subst 18271 13221 13670 18275 18277
+ 1 12034
= 18267 18279
spec 18273 1 18274
refl 18266
law 18282
subst 18280 5834 18227 18281 18283
subst 18268 18269 18234 18278 18284
* 1157 8
+ 12044 13131
= 18286 18287
* 1309 8
+ 13159 13161
= 18289 18290
all 18291
spec 74 1158 1180
spec 18292 1 18293
spec 18288 17 18294
subst 18265 18266 18234 18285 18295
= 18230 13131
refl 18204
law 18298
subst 18297 25 42 11520 18299
subst 18262 18263 18234 18296 18300
refl 18205
law 18302
subst 18261 18204 18234 18301 18303
subst 18233 18235 18229 18260 18304
subst 18232 18205 18229 18305 18303
+ 18227 132
+ 18307 13670
+ 18236 297
+ 18309 18237
= 18310 1
+ 18309 1
= 18312 18252
* 17 1309
+ 18314 5
+ 18315 1
+ 18314 8
= 18316 18317
all 18318
spec 23 18227 1180
spec 18319 132 18320
spec 18313 13670 18321
subst 18311 18242 18229 18250 18322
+ 18307 13221
+ 18309 12034
= 18325 18312
refl 18324
law 18327
subst 18326 13221 13670 18275 18328
= 18225 18279
= 13270 1
+ 132 18227
spec 6631 18227 6632
= 13270 2624
refl 14910
law 18335
subst 18334 5834 18227 18281 18336
subst 18331 18332 18307 18333 18337
refl 18224
law 18339
subst 18330 14910 18307 18338 18340
subst 18226 18324 18308 18329 18341
subst 18226 18308 18229 18323 18342
subst 18226 18229 18205 18306 18343
= 18222 18279
refl 18220
law 18346
subst 18345 15386 14910 1180 18347
subst 18223 18224 18205 18344 18348
* 5 1158
+ 13670 297
+ 18350 18351
= 1 18222
+ 18350 297
+ 18354 13670
* 17 1157
+ 18356 748
+ 18357 18237
= 18358 1
+ 297 13670
+ 18350 18360
+ 748 18237
+ 18356 18362
+ 18356 1
= 18363 18364
spec 2768 13670 2769
refl 18361
law 18367
subst 18365 18360 18351 18366 18368
+ 18357 1
+ 18356 2626
= 18370 18371
* 117 1309
+ 18373 5
+ 18374 1
+ 18373 8
= 18375 18376
all 18377
spec 23 18350 1180
spec 18378 297 18379
spec 18372 13670 18380
subst 18359 18361 18352 18369 18381
+ 18354 13221
+ 18357 12034
= 18384 18370
refl 18383
law 18386
subst 18385 13221 13670 18275 18387
= 18221 1
+ 297 18350
spec 2768 18350 2769
= 18221 2626
spec 18273 5 18274
refl 15386
law 18394
subst 18392 5833 18350 18393 18395
subst 18389 18390 18354 18391 18396
subst 18345 15386 18354 18397 18347
subst 18223 18383 18355 18388 18398
subst 18223 18355 18352 18382 18399
subst 18353 18220 18352 18400 18347
+ 18351 18350
+ 18237 748
+ 18403 18356
= 18404 1
+ 13670 18354
+ 18237 18364
+ 18237 1
+ 18356 18408
= 18407 18409
* 132 1309
+ 18411 8
+ 18411 1
+ 5 18413
= 18412 18414
all 18415
spec 34 13670 1180
spec 18416 18350 18417
spec 18410 297 18418
+ 13670 18390
+ 748 18356
+ 18237 18421
= 18422 18408
refl 18420
law 18424
subst 18423 18390 18354 18391 18425
+ 18403 1
+ 18237 2626
= 18427 18428
+ 18411 5
+ 18430 1
= 18431 18412
all 18432
spec 23 13670 1180
spec 18433 297 18434
spec 18429 18350 18435
subst 18405 18420 18406 18426 18436
subst 18405 18406 18352 18419 18437
+ 18351 5833
+ 18403 18212
= 18440 18427
refl 18439
law 18442
subst 18441 5833 18350 18393 18443
+ 1 18212
= 18218 18445
= 18217 1
= 18217 2626
refl 18215
law 18449
subst 18448 13221 13670 18275 18450
subst 18447 18360 18351 18366 18451
refl 18216
law 18453
subst 18446 18215 18351 18452 18454
subst 18219 18439 18402 18444 18455
subst 18219 18402 18352 18438 18456
subst 18219 18352 18220 18401 18457
subst 18219 18220 18205 18349 18458
= 18213 18445
refl 18209
law 18461
subst 18460 14203 18215 1180 18462
subst 18214 18216 18205 18459 18463
+ 13719 748
+ 18350 18465
= 1 18213
+ 18465 18350
* 132 1157
+ 18469 1158
+ 18470 18356
= 18471 1
+ 18350 748
+ 13719 18473
+ 18469 18364
+ 18469 1
+ 18356 18476
= 18475 18477
* 297 1309
+ 18479 8
+ 18479 1
+ 5 18481
= 18480 18482
all 18483
spec 34 13719 1180
spec 18484 18350 18485
spec 18478 748 18486
+ 748 18350
+ 13719 18488
+ 1158 18356
+ 18469 18490
= 18491 18476
spec 2685 18350 2686
refl 18489
law 18494
subst 18492 18488 18473 18493 18495
+ 18470 1
+ 18469 2630
= 18497 18498
+ 18479 5
+ 18500 1
= 18501 18480
all 18502
spec 23 13719 1180
spec 18503 748 18504
spec 18499 18350 18505
subst 18472 18489 18474 18496 18506
subst 18472 18474 18466 18487 18507
+ 18465 5833
+ 18470 18212
= 18510 18497
refl 18509
law 18512
subst 18511 5833 18350 18393 18513
= 18211 1
+ 748 13719
spec 2685 13719 2686
= 18211 2630
spec 18273 117 18274
refl 14203
law 18520
subst 18518 14202 13719 18519 18521
subst 18515 18516 18465 18517 18522
subst 18460 14203 18465 18523 18462
subst 18214 18509 18468 18514 18524
subst 18214 18468 18466 18508 18525
subst 18467 18209 18466 18526 18462
+ 18350 13719
+ 748 18528
+ 18356 18469
+ 1158 18530
= 18531 1
+ 18350 18516
+ 1158 18469
+ 18356 18534
= 18535 18364
refl 18533
law 18537
subst 18536 18516 18465 18517 18538
+ 1158 18364
+ 18356 2630
= 18540 18541
spec 2722 18350 2723
spec 18542 13719 18543
subst 18532 18533 18466 18539 18544
= 18196 2630
= 18195 1
* 1158 665
* 1157 617
= 18549 1
+ 5833 14202
+ 18212 18210
= 18552 1
+ 18350 14202
+ 18356 18210
= 18555 18364
refl 18554
law 18557
subst 18556 14202 13719 18519 18558
+ 1 18210
= 18552 18560
refl 18551
law 18562
subst 18561 5833 18350 18393 18563
subst 18553 18554 18528 18559 18564
* 1157 25
+ 18212 13131
= 18566 18567
spec 18292 5 18293
spec 18568 117 18569
subst 18550 18551 18528 18565 18570
= 18195 13131
spec 5779 5 5780
refl 18202
law 18574
subst 18572 140 665 18573 18575
subst 18547 18548 18528 18571 18576
refl 18203
law 18578
subst 18546 18202 18528 18577 18579
subst 18208 18529 18466 18545 18580
subst 18208 18466 18209 18527 18581
subst 18208 18209 18205 18464 18582
mp 18206 18207 18583
intro 18584
mp 18200 18201 18585
intro 18586
mp 18194 1180 18587
intro 18588
gen 18589
mp 18174 1180 18590
intro 18591
dne 18592
mp 18185 1180 18593
intro 18594
gen 18595
mp 18177 1180 18596
intro 18597
dne 18598
mp 15603 1180 18599
intro 18600
gen 18601
mp 304 1180 18602
intro 18603
dne 18604
mp 15596 1180 18605
intro 18606
gen 18607
mp 307 1180 18608
intro 18609
dne 18610
intro 18611
intro 18612
gen 18613
gen 18614
gen 18615
gen 18616
mp 330 18171 18617
intro 18618
= 333 117
imp 18620 89
all 18621
imp 18622 89
+ 117 151
= 333 18624
imp 18625 89
all 18626
imp 18627 89
= 333 151
imp 18629 89
all 18630
imp 18631 89
= 300 1982
imp 18633 89
all 18634
imp 18635 89
= 300 132
imp 18637 89
all 18638
imp 18639 89
imp 18636 18640
imp 16010 18641
= 751 18
imp 18643 89
all 18644
imp 18645 89
= 751 17
imp 18647 89
all 18648
imp 18649 89
imp 18646 18650
imp 16051 18651
all 18652
spec 279 117 1180
spec 18653 17 18654
spec 18642 153 18655
= 153 153
spec 18630 5 1180
mp 18657 18658 11880
intro 18659
mp 18632 18656 18660
= 258 281
spec 18626 1 1180
= 331 1
= 1 18624
refl 281
law 18666
subst 18665 281 282 1180 18667
+ 0 331
= 1 18669
= 18669 1
+ 0 2014
spec 3 2014 1180
= 18669 2
refl 282
law 18675
subst 18674 258 2014 11861 18676
subst 18671 18672 2014 18673 18677
subst 18670 282 2014 18678 18676
subst 18664 2014 282 18679 11861
subst 18664 282 281 18668 18680
mp 18662 18663 18681
intro 18682
mp 18628 18661 18683
mp 18623 1180 18684
intro 18685
gen 18686
mp 285 1180 18687
intro 18688
dne 18689
mp 262 1180 18690
intro 18691
gen 18692
mp 288 1180 18693
intro 18694
dne 18695
intro 18696
gen 18697
gen 18698
mp 296 18619 18699
intro 18700
= 258 15813
imp 18702 89
all 18703
imp 18704 89
= 333 17
imp 18706 89
all 18707
imp 18708 89
= 333 18
imp 18710 89
all 18711
imp 18712 89
imp 18713 15000
imp 18709 18714
= 300 17
imp 18716 89
all 18717
imp 18718 89
= 300 18
imp 18720 89
all 18721
imp 18722 89
imp 18723 16010
imp 18719 18724
all 18725
spec 274 17 1180
spec 18726 1 18727
spec 18715 5 18728
mp 270 18729 1180
spec 15765 1 16592
subst 15000 8 13 18731 1180
mp 18705 18730 18732
intro 18733
intro 18734
gen 18735
gen 18736
gen 18737
mp 280 18701 18738
intro 18739
= 333 638
imp 18741 89
all 18742
= 300 117
imp 18744 89
all 18745
imp 18746 89
+ 1128 1
= 18748 132
imp 18749 89
all 18750
imp 18751 89
spec 92 132 1180
subst 16051 0 17 17484 18753
intro 18754
= 118 0
imp 18756 89
all 18757
imp 18758 89
spec 256 17 1180
+ 0 132
= 14048 18761
imp 18762 89
all 18763
imp 18764 89
+ 0 5
= 14051 18766
imp 18767 89
all 18768
imp 18769 89
= 133 0
imp 18771 89
all 18772
imp 18773 89
imp 18770 18774
+ 6947 1
= 18776 18
imp 18777 89
all 18778
imp 18779 89
imp 18780 16337
all 18781
spec 171 17 1180
spec 18782 0 18783
spec 18775 117 18784
= 18748 18761
imp 18786 89
all 18787
imp 18788 89
= 14048 1128
imp 18790 89
all 18791
imp 18792 89
= 15927 1141
imp 18794 89
all 18795
imp 18796 89
= 10502 5
imp 18798 89
all 18799
imp 18800 89
imp 18801 15939
imp 18797 18802
+ 0 117
spec 15953 638 15954
spec 18803 18804 18805
= 619 638
= 5715 1
imp 18808 15939
spec 115 619 1180
spec 18809 638 18810
= 1 1128
refl 638
law 18813
subst 18812 638 619 5781 18814
mp 18807 18811 18815
mp 18793 18806 18816
= 133 18761
imp 18818 89
all 18819
imp 18820 89
= 10502 297
imp 18822 89
all 18823
imp 18824 89
imp 15968 18801
imp 18825 18826
+ 1160 1
= 18828 17
imp 18829 89
all 18830
imp 18831 89
= 18828 5
imp 18833 89
all 18834
imp 18835 89
imp 113 18836
imp 18832 18837
all 18838
spec 130 638 1180
spec 18839 117 18840
spec 18827 18804 18841
mp 18752 18842 1180
= 117 18804
imp 15144 15968
spec 115 117 1180
spec 18845 18804 18846
= 1 18761
spec 3 117 1180
refl 18804
law 18850
subst 18848 18804 117 18849 18851
mp 18844 18847 18852
mp 18821 18843 18853
mp 18789 18817 18854
mp 18765 18785 18855
mp 18759 18760 18856
mp 407 18755 18857
intro 18858
all 11725
imp 18860 89
= 18748 298
imp 18862 89
all 18863
imp 18864 89
= 10502 11747
imp 18866 89
all 18867
imp 18868 89
= 11748 5
imp 18870 89
all 18871
imp 18872 89
imp 18873 18801
imp 18869 18874
spec 18839 333 18840
spec 18875 117 18876
= 638 333
= 1128 1
imp 18879 18801
spec 115 638 1180
spec 18880 333 18881
= 1 298
refl 333
law 18884
subst 18883 333 638 1180 18885
mp 18878 18882 18886
mp 18865 18877 18887
all 11815
imp 18889 89
= 11723 6902
imp 18891 89
all 18892
imp 18893 89
= 11748 6904
imp 18895 89
all 18896
imp 18897 89
+ 6904 1
= 18899 5
imp 18900 89
all 18901
imp 18902 89
imp 18903 18873
imp 18898 18904
+ 14202 1
= 18906 17
imp 18907 89
all 18908
imp 18909 89
= 18906 5
imp 18911 89
all 18912
imp 18913 89
imp 113 18914
imp 18910 18915
all 18916
spec 130 333 1180
spec 18917 331 18918
spec 18905 117 18919
= 2626 748
imp 18921 89
all 18922
imp 18923 89
= 11748 749
imp 18925 89
all 18926
imp 18927 89
imp 113 18928
imp 18924 18929
= 2630 1158
imp 18931 89
all 18932
imp 18933 89
+ 13221 1
= 18935 5833
imp 18936 89
all 18937
imp 18938 89
imp 113 18939
imp 18934 18940
all 18941
= 2646 117
imp 18943 89
all 18944
imp 18945 89
+ 18212 1
= 18947 153
imp 18948 89
all 18949
imp 18950 89
imp 113 18951
imp 18946 18952
all 18953
all 18954
spec 162 132 1180
spec 18955 132 18956
spec 18942 1 18957
spec 18930 5 18958
spec 97 132 1180
mp 15978 18959 18960
mp 209 18961 17362
mp 18894 18920 18962
= 331 117
= 6902 1
imp 18965 18903
spec 115 331 1180
spec 18966 117 18967
mp 18964 18968 1180
mp 18890 18963 18969
mp 18861 18888 18970
mp 18752 18859 18971
mp 18747 1180 18972
intro 18973
= 751 132
imp 18975 89
all 18976
imp 18977 89
spec 18976 1 1180
= 15784 1128
= 14064 5778
= 749 132
imp 18981 18982
+ 1 13221
= 18984 13
= 13221 5
imp 18985 18986
all 18987
spec 46 300 1180
spec 18988 117 18989
spec 18983 132 18990
= 750 1
+ 6902 300
+ 6904 749
= 18994 1
* 297 25
* 748 140
= 18997 1
= 18997 751
refl 18996
law 19000
subst 18999 25 5 1180 19001
subst 18998 298 1128 1180 19002
= 1 18997
spec 6921 1 6922
subst 19004 18996 18993 19005 19001
subst 18995 18996 1128 19003 19006
= 750 14064
= 1 6904
refl 6902
law 19010
subst 19009 6902 132 1180 19011
refl 15784
law 19013
subst 19008 132 6902 19012 19014
subst 18992 18993 1128 19007 19015
mp 18980 18991 19016
mp 18744 18979 19017
intro 19018
mp 18978 1180 19019
intro 19020
gen 19021
mp 112 1180 19022
intro 19023
dne 19024
mp 18747 1180 19025
intro 19026
mp 205 18974 19027
intro 19028
dne 19029
mp 18747 1180 19030
intro 19031
gen 19032
mp 18743 1180 19033
intro 19034
dne 19035
mp 18709 1180 19036
intro 19037
gen 19038
mp 261 1180 19039
intro 19040
dne 19041
intro 19042
intro 19043
gen 19044
gen 19045
gen 19046
mp 275 18740 19047
intro 19048
spec 218 0 17507
mp 255 19050 1180
mp 102 19051 16352
intro 19052
gen 19053
mp 257 19049 19054
intro 19055
spec 11639 1 1180
subst 432 5 236 1180 11629
subst 12658 236 5 19058 12679
mp 243 19057 19059
intro 19060
mp 11641 1180 19061
intro 19062
gen 19063
mp 239 1180 19064
intro 19065
dne 19066
intro 19067
mp 247 1180 19068
spec 874 1 1180
= 1 863
subst 19071 242 5 1180 12677
subst 569 242 236 12679 19072
mp 237 19070 19073
intro 19074
mp 876 1180 19075
intro 19076
gen 19077
mp 245 1180 19078
intro 19079
dne 19080
intro 19081
mp 248 19069 19082
intro 19083
gen 19084
mp 252 19056 19085
intro 19086
imp 122 89
= 226 225
imp 11352 89
all 19090
imp 19091 89
= 118 132
imp 19093 89
all 19094
imp 19095 89
* 117 198
= 225 19097
= 17 117
imp 19098 19099
imp 19096 19100
= 19097 226
imp 19102 568
imp 15905 19103
all 19104
spec 231 5 1180
spec 19105 17 19106
spec 19101 1 19107
imp 15747 89
imp 19109 16811
spec 211 17 1180
spec 19110 5 19111
mp 19088 19112 1180
mp 19092 19108 19113
* 117 6
= 1 19115
refl 225
law 19117
subst 19116 225 226 1180 19118
mp 19089 19114 19119
subst 432 5 17 19120 11629
mp 37 1180 19121
intro 19122
= 19097 225
imp 19124 11959
imp 137 19125
* 132 198
= 19127 226
imp 19128 15174
imp 16337 19129
all 19130
spec 231 17 1180
spec 19131 5 19132
spec 19126 1 19133
mp 122 19134 1180
mp 227 19135 1180
mp 37 1180 19136
intro 19137
mp 19088 19123 19138
intro 19139
dne 19140
intro 19141
gen 19142
gen 19143
gen 19144
mp 235 19087 19145
intro 19146
* 1 6
= 19148 0
= 132 133
= 1 12248
refl 12204
law 19152
subst 19151 12204 117 15646 19153
subst 19150 0 1 16086 19154
subst 15144 118 17 1180 19155
intro 19156
= 18013 0
= 12753 0
imp 19159 196
spec 223 64 1180
spec 19160 1 19161
+ 11284 5
= 19163 1
* 5 173
= 1 19165
mulS 1 5
law 19167
refl 19148
law 19169
subst 19166 19148 18013 19168 19170
subst 19164 19148 0 1180 19171
mp 19158 19162 19172
mp 196 19157 19173
intro 19174
+ 19115 19148
+ 19115 0
= 19176 19177
+ 1 19165
= 19179 10453
= 19165 0
imp 19180 19181
* 17 370
+ 1 19183
= 19184 13
= 19183 5
imp 19185 19186
all 19187
spec 46 19148 1180
spec 19188 0 19189
spec 19182 19115 19190
* 132 173
+ 19192 19165
= 19193 1
* 118 6
* 1982 173
= 19196 1
* 17 6
* 117 173
= 19199 1
+ 19192 0
= 1 19201
add0 19115
law 19203
refl 19177
law 19205
subst 19202 19177 19115 19204 19206
= 1 19192
refl 19115
law 19209
subst 19208 19115 19198 1180 19210
subst 19200 19115 19177 19207 19211
* 1 173
= 19196 19213
refl 19195
law 19215
subst 19214 118 17 1180 19216
subst 19197 19198 19177 19212 19217
+ 11422 117
+ 64 19219
+ 1 19220
= 1 19196
* 11517 1218
+ 51 17
* 15722 19224
= 19225 1
+ 1 64
+ 19227 19219
+ 5 11284
+ 19229 1
+ 5 12753
= 19230 19231
spec 23 1 1180
spec 22 64 19233
spec 19232 19219 19234
* 1 1218
* 117 1218
+ 19236 19237
* 5 19224
* 132 19224
+ 19239 19240
= 19241 1
+ 19227 19237
+ 19229 19240
= 19244 19230
= 19240 1
+ 117 11422
spec 5779 11422 5780
+ 16401 153
* 132 51
+ 19250 151
= 19251 1
+ 117 153
+ 132 151
= 19254 133
spec 5741 5 5742
refl 19253
law 19257
subst 19255 153 11422 19256 19258
+ 1 151
= 19251 19260
spec 53 117 1180
refl 19249
law 19263
subst 19261 16401 117 19262 19264
subst 19252 19253 19247 19259 19265
* 132 358
+ 19250 333
= 19267 19268
spec 5753 51 5754
spec 19269 5 19270
subst 19246 19249 19247 19266 19271
subst 19246 19247 19219 19248 19272
refl 19243
law 19274
subst 19245 19237 19219 19273 19275
+ 1 19240
= 19241 19277
= 19239 1
+ 52 64
+ 16413 11284
+ 1 11284
= 19281 19282
spec 53 1 1180
refl 19280
law 19285
subst 19283 52 1 19284 19286
* 5 358
+ 16413 59
= 19288 19289
spec 73 51 11592
spec 19290 5 19291
subst 19279 19280 19227 19287 19292
refl 19238
law 19294
subst 19278 19236 19227 19293 19295
subst 19242 19243 19228 19276 19296
* 15722 1
+ 59 333
= 19298 19299
spec 79 117 11602
spec 19300 1218 19301
subst 19226 19238 19228 19297 19302
subst 19226 19228 19221 19235 19303
* 11517 6
* 15722 173
= 19306 19298
refl 19305
law 19308
subst 19307 6 1218 17608 19309
spec 5779 1 5780
subst 19214 118 11517 19311 19216
subst 19197 19305 19223 19310 19312
subst 19197 19223 19221 19304 19313
subst 19222 19195 19221 19314 19216
+ 19219 19227
+ 933 132
+ 19317 19229
= 19318 1
+ 64 117
+ 1 19320
+ 11422 19321
+ 11284 132
+ 5 19323
+ 933 19324
= 19325 1
+ 11422 19320
+ 1 19327
+ 933 19323
+ 5 19329
= 19330 8
+ 933 12753
+ 933 1
+ 11284 19333
= 19332 19334
+ 3142 8
+ 5 3415
= 19336 19337
all 19338
spec 34 11422 1180
spec 19339 64 19340
spec 19335 117 19341
refl 19328
law 19343
subst 19331 19327 19220 19342 19344
+ 5 19333
= 11447 19346
spec 19339 1 19340
spec 19347 19320 19348
subst 19326 19328 19221 19345 19349
+ 117 19227
+ 11422 19351
+ 132 19229
+ 933 19353
= 19354 19333
= 19353 1
+ 117 64
+ 1 19357
+ 132 11284
+ 5 19359
= 19360 8
spec 5779 64 5780
refl 19358
law 19363
subst 19361 19357 19320 19362 19364
+ 297 8
+ 5 2624
= 19366 19367
all 19368
spec 34 117 1180
spec 19369 1 19370
spec 14036 64 19371
subst 19356 19358 19321 19365 19372
refl 19352
law 19374
subst 19355 19351 19321 19373 19375
+ 19317 1
+ 933 133
= 19377 19378
+ 3142 5
+ 19380 1
= 19381 19336
all 19382
spec 23 11422 1180
spec 19383 117 19384
spec 19379 19227 19385
subst 19319 19352 19322 19376 19386
subst 19319 19322 19221 19350 19387
+ 19219 19148
+ 19317 19165
= 19390 19377
= 19165 1
= 19165 59
subst 19393 6 1218 17608 19170
subst 19392 19236 19227 19293 19394
refl 19389
law 19396
subst 19391 19148 19227 19395 19397
= 19193 19179
= 19192 1
= 19192 333
subst 19401 6 1218 17608 19210
subst 19400 19237 19219 19273 19402
refl 19176
law 19404
subst 19399 19115 19219 19403 19405
subst 19194 19389 19316 19398 19406
subst 19194 19316 19221 19388 19407
subst 19194 19221 19195 19315 19408
subst 19194 19195 19177 19218 19409
mp 19178 19191 19410
mp 19149 19175 19411
mp 11959 1180 19412
intro 19413
gen 19414
mp 121 1180 19415
intro 19416
dne 19417
intro 19418
intro 19419
gen 19420
gen 19421
gen 19422
mp 232 19147 19423
intro 19424
+ 5 198
= 19426 0
= 198 0
imp 19427 19428
imp 222 19429
all 19430
= 10453 0
imp 19432 15029
ind 222
mp 19433 19434 15078
= 9 0
nz 8
law 19437
s 18
= 19439 1
+ 17 6
= 1 19441
addS 5 1
law 19443
refl 19426
law 19445
subst 19442 19426 9 19444 19446
subst 19440 19426 0 1180 19447
mp 19436 19438 19448
intro 19449
dne 19450
intro 19451
intro 19452
gen 19453
mp 19431 19435 19454
gen 19455
mp 224 19425 19456
intro 19457
spec 15760 1 15761
spec 15815 5 19459
imp 570 15751
imp 126 19461
spec 215 5 1180
spec 19462 1 19463
mp 113 19464 1180
mp 192 19465 1180
mp 191 19460 19466
mp 209 19467 1180
mp 15840 15841 19468
intro 19469
dne 19470
intro 19471
intro 19472
gen 19473
gen 19474
mp 220 19458 19475
intro 19476
mp 197 18072 1180
= 527 117
imp 19479 89
all 19480
imp 19481 89
spec 19480 1 1180
+ 526 5
= 19484 1
= 1 138
refl 140
law 19487
subst 19486 140 17 1180 19488
subst 408 17 140 19489 17483
= 19484 133
+ 51 11517
+ 117 198
+ 132 6
= 1 19494
= 19494 1
+ 117 358
+ 132 1218
= 19498 1
+ 51 118
+ 51 1982
= 19501 358
refl 19500
law 19503
subst 19502 118 11517 19311 19504
+ 132 358
+ 51 133
= 19506 19507
spec 19369 51 19370
spec 19508 1 19509
subst 19499 19500 19492 19505 19510
= 19494 133
refl 19493
law 19513
subst 19512 198 358 17647 19514
subst 19496 19497 19492 19511 19515
subst 19495 19493 19492 19516 19514
+ 51 117
+ 19518 1
+ 51 132
+ 19520 5
= 19521 1
+ 19520 1
= 19523 19507
spec 1222 117 1223
spec 19524 1 19525
subst 19522 19500 19492 19505 19526
= 19484 13
= 526 1
spec 5779 51 5780
= 1 17571
= 17571 1
s 12204
s 12248
= 19534 198
refl 19533
law 19536
subst 19535 12204 117 15646 19537
addS 117 0
law 19539
subst 19532 19533 370 19538 19540
refl 17558
law 19542
subst 19531 17558 370 19541 19543
subst 19529 17558 19518 19530 19544
refl 548
law 19546
subst 19528 370 19518 19545 19547
subst 19485 19519 19492 19527 19548
subst 19485 19492 19493 19517 19549
subst 19491 198 5 17750 19550
subst 19485 140 17 19490 19551
mp 14538 19483 19552
intro 19553
mp 19482 1180 19554
intro 19555
gen 19556
mp 201 19478 19557
intro 19558
dne 19559
mp 14541 1180 19560
intro 19561
= 117 118
subst 19563 0 1 16086 12327
subst 11998 25 5 1180 19564
mp 37 1180 19565
intro 19566
dne 19567
mp 14541 1180 19568
intro 19569
mp 197 19562 19570
intro 19571
dne 19572
mp 14541 1180 19573
intro 19574
gen 19575
mp 112 1180 19576
intro 19577
dne 19578
intro 19579
intro 19580
gen 19581
gen 19582
mp 216 19477 19583
intro 19584
imp 191 89
= 8 173
imp 19587 89
all 19588
imp 19589 89
imp 19586 19590
all 19591
imp 211 19592
all 19593
imp 102 89
imp 19595 255
all 19596
ind 211
mp 102 1180 16352
intro 19599
dne 19600
intro 19601
gen 19602
mp 19597 19598 19603
= 25 370
imp 19605 89
all 19606
imp 19607 89
= 8 526
imp 19609 89
all 19610
imp 19611 89
spec 180 1 1180
spec 179 17 19613
spec 19110 1 1180
imp 15747 16770
spec 180 17 1180
spec 19616 1 19617
mp 126 19618 1180
subst 14668 198 5 17750 19619
mp 14541 1180 19620
intro 19621
mp 15875 19615 19622
mp 15717 19614 19623
subst 19612 198 5 17750 19624
mp 19608 1180 19625
intro 19626
gen 19627
mp 201 19478 19628
intro 19629
dne 19630
mp 19590 1180 19631
intro 19632
= 8 370
imp 19634 89
all 19635
imp 19636 89
spec 102 6 1180
subst 19637 0 1 16086 19638
mp 19590 1180 19639
intro 19640
mp 197 19633 19641
intro 19642
dne 19643
intro 19644
gen 19645
intro 19646
gen 19647
mp 19594 19604 19648
mp 212 19585 19649
intro 19650
imp 19428 89
= 6 198
imp 19653 89
all 19654
imp 19655 89
imp 19652 19656
imp 203 19657
all 19658
imp 15029 89
= 0 198
imp 19661 89
all 19662
imp 19663 89
imp 19660 19664
ind 203
mp 15029 1180 11852
intro 19667
dne 19668
intro 19669
mp 19665 19666 19670
= 198 198
spec 19654 1 1180
refl 198
law 19674
mp 19672 19673 19675
intro 19676
intro 19677
intro 19678
gen 19679
mp 19659 19671 19680
mp 204 19651 19681
intro 19682
mp 191 19460 1180
spec 115 1 1180
spec 114 5 19685
mp 463 19686 15620
mp 209 19684 19687
mp 15840 15841 19688
intro 19689
intro 19690
gen 19691
gen 19692
mp 195 19683 19693
intro 19694
nz 1
law 19696
= 19426 12269
+ 1 6
= 19699 10453
= 6 0
imp 19700 19701
+ 1 173
= 19703 13
= 173 5
imp 19704 19705
all 19706
spec 46 198 1180
spec 19707 0 19708
spec 19702 5 19709
= 19441 1
+ 173 5
= 19712 1
subst 19713 5 12269 12275 1180
+ 51 13
= 1 19712
+ 19224 5
= 19717 1
+ 51 18
= 19719 358
refl 1220
law 19721
subst 19720 8 13 18731 19722
+ 19224 1
+ 51 25
= 19724 19725
spec 1222 5 1223
spec 19726 1 19727
subst 19718 1220 19715 19723 19728
= 19712 13
refl 7
law 19731
subst 19730 6 1218 17608 19732
subst 19713 1219 19715 19729 19733
subst 19716 7 19715 19734 19732
+ 5 358
+ 17 1218
= 19737 1
+ 17 358
= 19739 19725
+ 117 8
+ 5 118
= 19741 19742
all 19743
spec 34 5 1180
spec 19744 51 19745
spec 19740 1 19746
subst 19738 1220 19715 19723 19747
= 19441 25
subst 19749 198 358 17647 19446
subst 19711 19736 19715 19748 19750
subst 19711 19715 7 19735 19751
subst 19711 7 12269 19714 19752
mp 19698 19710 19753
mp 19428 19697 19754
mp 89 1180 19755
intro 19756
gen 19757
mp 184 1180 19758
intro 19759
dne 19760
intro 19761
gen 19762
mp 187 19695 19763
intro 19764
spec 16800 1 1180
+ 370 5
= 19767 198
= 19767 1
+ 51 42
s 25
s 140
= 1 19772
= 19772 1
+ 42 51
+ 665 51
= 19776 1
+ 1 19224
= 19736 1220
spec 34 1 1180
spec 33 51 19780
spec 19779 17 19781
+ 1 17534
+ 5 17558
= 19784 8
spec 11518 51 11519
refl 19783
law 19787
subst 19785 17534 19224 19786 19788
= 15842 19742
spec 22 17 19233
spec 19790 51 19791
subst 19777 19783 19778 19789 19792
subst 19777 19778 19770 19782 19793
s 42
= 1 19776
+ 42 0
s 19797
+ 665 0
s 19799
= 19800 198
add0 42
law 19802
refl 19798
law 19804
subst 19801 19797 42 19803 19805
addS 42 0
law 19807
subst 19777 19798 19795 19806 19808
refl 19775
law 19810
subst 19796 19775 19795 19809 19811
= 19772 198
refl 19771
law 19814
subst 19813 25 42 11520 19815
subst 19774 19795 19775 19812 19816
subst 19774 19775 19770 19794 19817
subst 19773 19771 19770 19818 19815
+ 19518 5
= 19820 1
+ 51 140
= 19822 358
refl 19725
law 19824
subst 19823 25 42 11520 19825
= 19519 19500
spec 1222 17 1223
spec 19827 1 19828
subst 19821 19725 19770 19826 19829
= 19767 13
= 370 1
= 1 17558
= 17558 1
= 19533 198
refl 17597
law 19836
subst 19835 12214 17 12324 19837
addS 17 0
law 19839
subst 19834 17597 173 19838 19840
refl 17534
law 19842
subst 19833 17534 173 19841 19843
subst 19832 17534 19224 19786 19844
refl 174
law 19846
subst 19831 173 19224 19845 19847
subst 19769 19724 19770 19830 19848
subst 19769 19770 19771 19819 19849
subst 19768 25 5 11630 19850
mp 175 19766 19851
intro 19852
mp 16802 1180 19853
intro 19854
gen 19855
mp 112 1180 19856
intro 19857
dne 19858
intro 19859
gen 19860
gen 19861
mp 181 19765 19862
intro 19863
spec 135 1 1180
+ 118 5
= 19866 18
= 14051 118
= 1982 117
imp 19868 19869
= 15979 8
= 1126 5
imp 19871 19872
all 19873
spec 40 118 1180
spec 19874 17 19875
spec 19870 5 19876
+ 1982 17
= 19878 1
+ 1 665
+ 138 5
= 1 19881
= 19881 1
+ 617 5
= 19884 1
+ 5 11517
spec 19744 1 19745
spec 32 117 19887
+ 17 1982
= 19889 25
refl 19742
law 19891
subst 19890 118 11517 19311 19892
+ 17 133
= 15851 19894
= 164 19741
all 19896
spec 23 5 1180
spec 19897 117 19898
spec 19895 1 19899
subst 19885 19742 19886 19893 19900
subst 19885 19886 19880 19888 19901
= 19881 13
refl 164
law 19904
subst 19903 140 665 18573 19905
subst 19883 15842 19880 19902 19906
subst 19882 164 19880 19907 19905
+ 11517 5
+ 15722 17
= 19910 1
+ 1 140
+ 5 138
= 19913 8
refl 19912
law 19915
subst 19914 140 665 18573 19916
+ 15722 1
= 19918 14035
spec 22 117 19233
spec 19919 5 19920
subst 19911 19912 19880 19917 19921
= 19878 42
refl 19866
law 19924
subst 19923 118 11517 19311 19925
subst 19879 19909 19880 19922 19926
subst 19879 19880 164 19908 19927
subst 19879 164 18 1180 19928
mp 19867 19877 19929
mp 119 19865 19930
intro 19931
mp 137 1180 19932
intro 19933
gen 19934
mp 167 1180 19935
intro 19936
dne 19937
intro 19938
gen 19939
gen 19940
gen 19941
mp 172 19864 19942
intro 19943
= 11710 151
imp 19945 89
all 19946
imp 19947 89
+ 6584 1
= 19949 958
imp 19950 89
all 19951
imp 19952 89
+ 11422 333
+ 958 19954
= 19955 151
spec 19951 19954 1180
+ 933 64
+ 6584 19958
= 19959 2014
= 1 15991
refl 6947
law 19962
subst 19961 6947 132 1180 19963
subst 2038 132 6947 19964 2042
* 15991 5
+ 933 19966
+ 6584 19967
* 15991 1
= 19968 19969
= 1 1982
refl 118
law 19972
subst 19971 118 17 1180 19973
subst 408 17 118 19974 17483
= 19968 1
+ 11422 3142
+ 9965 19977
+ 64 19978
* 6947 118
* 15991 1982
= 1 19981
= 19981 1
* 15729 11517
+ 17 748
* 19985 15722
= 19986 1
+ 64 11422
+ 9965 3142
+ 19988 19989
+ 11284 933
+ 13379 3205
+ 19991 19992
= 19993 1
+ 11422 19989
+ 64 19995
+ 933 19992
+ 11284 19997
= 19998 12753
+ 933 13458
+ 13379 19333
= 20000 20001
spec 19339 9965 19340
spec 20002 3142 20003
refl 19996
law 20005
subst 19999 19995 19978 20004 20006
+ 19991 1
= 20008 19334
+ 935 5
+ 20010 1
+ 935 8
= 20011 20012
all 20013
spec 23 64 1180
spec 20014 11422 20015
spec 20009 19989 20016
subst 19994 19996 19979 20007 20017
* 5 11517
* 297 11517
+ 20019 20020
* 17 15722
* 748 15722
+ 20022 20023
= 20024 1
+ 19988 20020
+ 19991 20023
= 20027 20008
= 20023 1
+ 300 958
+ 749 6584
= 20031 1
+ 9965 958
+ 13379 6584
= 20034 13458
refl 20033
law 20036
subst 20035 958 3142 6595 20037
+ 1 6584
= 20031 20039
refl 20030
law 20041
subst 20040 300 9965 13389 20042
subst 20032 20033 19989 20038 20043
spec 5837 1 5838
spec 5852 117 20045
subst 20029 20030 19989 20044 20046
refl 20026
law 20048
subst 20028 20020 19989 20047 20049
+ 1 20023
= 20024 20051
= 20022 1
+ 59 11422
+ 69 933
+ 1 933
= 20055 20056
= 70 1928
spec 66 5 1180
spec 20058 1 20059
refl 20054
law 20061
subst 20057 59 64 20060 20062
spec 1867 1 1868
spec 72 117 20064
subst 20053 20054 19988 20063 20065
refl 20021
law 20067
subst 20052 20019 19988 20066 20068
subst 20025 20026 19990 20050 20069
* 19985 1
+ 70 751
= 20071 20072
spec 1886 297 1887
spec 20073 11517 20074
subst 19987 20021 19990 20070 20075
subst 19987 19990 19979 20018 20076
* 15729 118
* 19985 1982
= 20079 20071
refl 20078
law 20081
subst 20080 118 11517 19311 20082
* 1 1982
= 19981 20084
spec 2768 5 2769
refl 19980
law 20087
subst 20085 6947 15729 20086 20088
subst 19983 20078 19984 20083 20089
subst 19983 19984 19979 20077 20090
subst 19982 19980 19979 20091 20088
+ 9965 11422
+ 64 20093
+ 3142 20094
+ 13379 933
+ 11284 20096
+ 3205 20097
= 20098 1
+ 3142 20093
+ 64 20100
+ 3205 20096
+ 11284 20102
= 20103 12753
= 20102 1
+ 3142 11422
+ 9965 20106
+ 3205 933
+ 13379 20108
= 20109 13458
+ 1 3205
= 3419 20111
spec 15 3142 1180
spec 20112 11422 20113
refl 20107
law 20115
subst 20110 20106 19977 20114 20116
+ 3205 13458
+ 13379 3419
= 20118 20119
spec 3995 9965 3996
spec 20120 11422 20121
subst 20105 20107 19978 20117 20122
refl 20101
law 20124
subst 20104 20100 19978 20123 20125
+ 3205 12753
+ 11284 3419
= 20127 20128
spec 3995 64 3996
spec 20129 20093 20130
subst 20099 20101 19979 20126 20131
+ 11422 6948
+ 3142 20133
+ 3205 19967
= 20135 3419
= 19967 1
+ 64 9965
+ 11422 20138
+ 11284 13379
+ 933 20140
= 20141 1
+ 11422 9965
+ 64 20143
+ 933 13379
+ 11284 20145
= 20146 12753
= 19333 20056
spec 15 11422 1180
spec 20148 9965 20149
refl 20144
law 20151
subst 20147 20143 20093 20150 20152
spec 19335 9965 19341
subst 20142 20144 20094 20153 20154
= 19967 19333
= 19966 1
* 15729 1
* 19985 5
= 20159 1
+ 59 300
+ 69 749
= 20162 1
+ 64 300
+ 11284 749
= 20165 12753
refl 20164
law 20167
subst 20166 300 9965 13389 20168
= 20162 14064
refl 20161
law 20171
subst 20170 59 64 20060 20172
subst 20163 20164 20138 20169 20173
spec 20073 1 20074
subst 20160 20161 20138 20174 20175
= 19966 64
refl 6948
law 20178
subst 20177 6947 15729 20086 20179
subst 20157 20158 20138 20176 20180
refl 20133
law 20182
subst 20156 6948 20138 20181 20183
subst 20137 20139 20094 20155 20184
refl 20134
law 20186
subst 20136 20133 20094 20185 20187
+ 1 19967
= 19968 20189
+ 958 20133
refl 20191
law 20192
subst 20190 958 3142 6595 20193
subst 19976 20134 20095 20188 20194
subst 19976 20095 19979 20132 20195
subst 19976 19979 19980 20092 20196
subst 19970 118 17 19975 20197
subst 19960 6947 132 19965 20198
mp 19956 19957 20199
intro 20200
mp 19953 1180 20201
intro 20202
gen 20203
mp 121 1180 20204
intro 20205
dne 20206
mp 19948 1180 20207
intro 20208
gen 20209
mp 136 1180 20210
intro 20211
dne 20212
intro 20213
intro 20214
gen 20215
gen 20216
gen 20217
gen 20218
mp 163 19944 20219
intro 20220
all 1137
imp 20222 89
all 10469
imp 20224 89
+ 1134 8
= 20226 138
spec 10469 8 1180
+ 2486 18
= 20229 11517
= 20229 15992
= 20229 1
+ 5 6867
+ 1 20233
+ 6947 118
+ 15991 1982
= 1 20236
= 20236 1
+ 15729 11517
+ 19985 15722
= 20240 1
+ 1 6867
+ 5 20242
spec 32 6867 19887
+ 297 11517
+ 5 20245
+ 748 15722
+ 17 20247
= 20248 25
= 20247 1
+ 1 1134
+ 5 2486
= 20252 8
refl 20251
law 20254
subst 20253 1134 6867 6966 20255
spec 2633 1 2634
spec 18255 117 20257
subst 20250 20251 20242 20256 20258
refl 20246
law 20260
subst 20249 20245 20242 20259 20261
+ 19985 1
+ 17 2626
= 20263 20264
spec 19897 297 19898
spec 20265 11517 20266
subst 20241 20246 20243 20262 20267
subst 20241 20243 20234 20244 20268
+ 15729 118
+ 19985 1982
= 20271 20263
refl 20270
law 20273
subst 20272 118 11517 19311 20274
+ 1 1982
= 20236 20276
refl 20235
law 20278
subst 20277 6947 15729 20086 20279
subst 20238 20270 20239 20275 20280
subst 20238 20239 20234 20269 20281
subst 20237 20235 20234 20282 20279
+ 6867 13
+ 2617 15813
= 20285 1
+ 1 15729
+ 117 20287
+ 5 19985
+ 132 20289
= 20290 1
+ 117 15729
+ 1 20292
+ 132 19985
+ 5 20294
= 20295 8
+ 132 25
= 20297 19894
spec 19369 5 19370
spec 20298 297 20299
refl 20293
law 20301
subst 20296 20292 20233 20300 20302
spec 14036 15729 19371
subst 20291 20293 20234 20303 20304
+ 297 13
+ 117 20306
+ 748 15813
+ 132 20308
= 20309 133
= 20308 1
+ 1 6947
+ 5 15991
= 20313 8
refl 20312
law 20315
subst 20314 6947 15729 20086 20316
spec 18255 5 20257
subst 20311 20312 20287 20317 20318
refl 20307
law 20320
subst 20310 20306 20287 20319 20321
+ 2617 1
+ 132 2626
= 20323 20324
= 18776 19366
all 20326
spec 23 117 1180
spec 20327 297 20328
spec 20325 13 20329
subst 20286 20307 20288 20322 20330
subst 20286 20288 20234 20305 20331
+ 6867 8
+ 2617 18
= 20334 20323
refl 20333
law 20336
subst 20335 8 13 18731 20337
+ 1 18
= 20229 20339
refl 20226
law 20341
subst 20340 1134 6867 6966 20342
subst 20232 20333 20284 20338 20343
subst 20232 20284 20234 20332 20344
subst 20232 20234 20235 20283 20345
subst 20231 118 17 19975 20346
subst 20230 6947 132 19965 20347
mp 20227 20228 20348
intro 20349
mp 20225 1180 20350
intro 20351
gen 20352
mp 121 1180 20353
intro 20354
dne 20355
mp 20223 1180 20356
intro 20357
gen 20358
mp 136 1180 20359
intro 20360
dne 20361
intro 20362
intro 20363
gen 20364
gen 20365
gen 20366
gen 20367
mp 150 20221 20368
intro 20369
= 14034 17
spec 16445 8 1180
+ 297 18
= 20373 1
= 20373 13
= 1 1126
refl 1982
law 20377
subst 20376 1982 117 1180 20378
subst 2046 117 1982 20379 2050
+ 1 15722
= 1 1127
= 1127 1
+ 6560 5
= 20384 1
+ 5 5778
spec 32 132 19887
+ 17 6947
= 20388 25
spec 6631 1 6632
refl 14035
law 20391
subst 20389 133 5778 20390 20392
+ 17 2624
= 15863 20394
spec 19897 132 19898
spec 20395 1 20396
subst 20385 14035 20386 20393 20397
subst 20385 20386 20381 20387 20398
= 1127 13
spec 6631 5 6632
refl 14051
law 20402
subst 20400 1982 15722 20401 20403
subst 20383 19918 20381 20399 20404
subst 20382 14051 20381 20405 20403
+ 132 13
+ 297 15813
= 20408 1
+ 5 1126
= 20410 8
refl 20276
law 20412
subst 20411 1982 15722 20401 20413
spec 18256 1 18257
spec 19368 5 20415
subst 20409 20276 20381 20414 20416
= 20373 2624
refl 14034
law 20419
subst 20418 8 13 18731 20420
subst 20374 20407 20381 20417 20421
subst 20374 20381 14051 20406 20422
subst 20375 1982 117 20380 20423
subst 20374 118 17 19975 20424
mp 20371 20372 20425
intro 20426
mp 16447 1180 20427
intro 20428
gen 20429
mp 121 1180 20430
intro 20431
dne 20432
mp 15905 1180 20433
intro 20434
gen 20435
mp 121 1180 20436
intro 20437
dne 20438
intro 20439
intro 20440
gen 20441
gen 20442
gen 20443
mp 131 20370 20444
intro 20445
= 12269 1
spec 111 0 1180
= 12214 1
subst 20449 5 1 1180 12272
mp 20447 20448 20450
intro 20451
intro 20452
gen 20453
gen 20454
mp 116 20446 20455
intro 20456
= 17570 198
spec 105 51 1180
= 1 6
subst 20460 198 358 17647 19675
subst 17635 358 198 20461 17631
mp 20458 20459 20462
intro 20463
gen 20464
mp 108 20457 20465
intro 20466
spec 100 1 1180
mp 3 20468 16662
intro 20469
gen 20470
mp 103 20467 20471
intro 20472
= 10453 1
spec 95 0 1180
mp 20474 20475 17639
intro 20476
gen 20477
mp 98 20473 20478
intro 20479
* 1 0
= 20481 0
spec 90 0 1180
mul0 1
law 20484
mp 20482 20483 20485
intro 20486
gen 20487
mp 93 20480 20488
intro 20489
* 69 198
* 17 226
= 20491 20492
imp 84 20493
all 20494
* 59 0
* 5 20481
= 20496 20497
ind 84
* 69 0
= 20500 1
= 15085 70
= 1 15081
refl 20481
law 20504
subst 20503 20481 0 20485 20505
refl 15081
law 20507
subst 20502 0 20481 20506 20508
= 1 15085
subst 20510 15081 0 15090 20508
subst 1196 15081 20497 20509 20511
mul0 59
law 20513
subst 20501 0 20497 20512 20514
mp 20498 20499 20515
* 495 6
= 20517 1
+ 82 69
* 495 5
+ 20520 495
= 20521 1
+ 83 69
* 117 69
+ 20524 495
= 20525 1
+ 59 5
* 17 20527
+ 69 17
* 117 20529
= 20530 258
= 1 19198
mulS 5 1
law 20533
refl 226
law 20535
subst 20532 226 20527 20534 20536
refl 20528
law 20538
subst 20531 20527 226 20537 20539
= 1 20530
* 117 393
+ 20524 258
= 20542 20543
spec 1966 59 1967
spec 20544 5 20545
subst 20541 20528 20523 20546 20539
subst 20526 20528 20492 20540 20547
+ 1 495
= 20521 20549
refl 20519
law 20551
subst 20550 82 83 1180 20552
subst 20522 20523 20492 20548 20553
mulS 69 1
law 20555
subst 20518 20519 20492 20554 20556
intro 20557
gen 20558
mp 20495 20516 20559
gen 20560
gen 20561
mp 87 20490 20562
intro 20563
* 638 5
= 20565 1
* 1 18
* 5 638
= 20568 1
+ 1928 64
+ 11422 11284
= 20571 1
+ 70 64
+ 153 11284
= 20574 1060
spec 66 1 1180
spec 65 5 20576
refl 20573
law 20578
subst 20575 64 59 20577 20579
= 20571 19282
spec 65 17 20576
refl 20570
law 20583
subst 20581 1928 70 20582 20584
subst 20572 20573 77 20580 20585
* 5 118
+ 11422 59
= 20587 20588
spec 73 17 11592
spec 20589 5 20590
subst 20569 20570 77 20586 20591
* 638 1
* 1 638
= 20593 20594
spec 66 18 1180
spec 20595 1 20596
subst 20566 20567 77 20592 20597
gen 20598
gen 20599
gen 20600
mp 81 20564 20601
intro 20602
* 17 19426
+ 69 225
= 20604 20605
imp 72 20606
all 20607
* 5 10453
+ 59 15081
= 20609 20610
ind 72
* 17 12269
= 20613 1
= 69 1
+ 59 0
+ 69 0
= 20617 393
refl 20616
law 20619
subst 20618 0 15081 20511 20620
= 1 20617
add0 59
law 20623
subst 20622 20616 59 20624 20620
subst 20615 20616 20610 20621 20625
= 20613 70
refl 20609
law 20628
subst 20627 10453 1 17639 20629
subst 20614 59 20610 20626 20630
mp 20611 20612 20631
* 117 19441
= 20633 1
* 17 9
* 117 19439
= 20636 1
+ 68 17
* 117 18
+ 20639 117
= 20640 1
+ 71 17
+ 495 153
+ 20643 117
= 20644 1
+ 70 17
+ 69 20646
+ 153 117
+ 495 20648
= 20649 496
mulS 17 1
law 20651
subst 19116 225 20646 20652 19118
refl 20647
law 20654
subst 20650 20646 225 20653 20655
+ 20643 1
+ 495 1060
= 20657 20658
+ 11961 1
+ 553 8
= 20660 20661
all 20662
spec 23 69 1180
spec 20663 70 20664
spec 20659 17 20665
subst 20645 20647 20605 20656 20666
= 20640 11517
refl 20638
law 20669
subst 20668 68 71 1180 20670
subst 20641 20642 20605 20667 20671
mulS 17 8
law 20673
subst 20637 20638 20605 20672 20674
= 20633 258
refl 20604
law 20677
subst 20676 19426 9 19444 20678
subst 20634 20635 20605 20675 20679
intro 20680
gen 20681
mp 20608 20632 20682
gen 20683
gen 20684
mp 75 20603 20685
intro 20686
* 198 5
= 226 20688
imp 65 20689
all 20690
= 20481 48
ind 65
= 15081 1
subst 20694 0 48 11896 20485
mp 20692 20693 20695
= 19198 1
= 20529 1
+ 64 5
* 6 17
= 1 20700
spec 62 1 1180
spec 61 5 20702
refl 20688
law 20704
subst 20701 20688 20699 20703 20705
= 20529 42
refl 20527
law 20708
subst 20707 59 64 1180 20709
subst 20698 20699 20688 20706 20710
subst 20697 20527 20688 20711 20534
intro 20712
gen 20713
mp 20691 20696 20714
gen 20715
mp 67 20687 20716
intro 20717
* 6 198
+ 226 198
= 20719 20720
imp 61 20721
all 20722
+ 20481 0
= 17888 20724
ind 61
= 17892 1
= 1 15082
add0 20481
law 20729
refl 20724
law 20731
subst 20728 20724 20481 20730 20732
subst 1196 20481 20724 20733 20506
subst 20727 0 20724 20734 17896
mp 20725 20726 20735
* 173 6
= 20737 1
+ 16819 173
= 20739 1
+ 60 6
+ 69 5
+ 20742 173
= 20743 1
+ 60 5
s 20745
+ 20742 17
s 20747
= 20748 1
+ 20527 1
s 20750
+ 20529 5
s 20752
= 20753 1
+ 20527 198
+ 20529 6
= 20756 19699
refl 20755
law 20758
subst 20757 20527 226 20537 20759
= 1 20756
addS 20527 1
law 20762
subst 20761 20755 20751 20763 20759
subst 20754 20755 20720 20760 20764
= 20748 198
+ 20742 1
+ 393 5
= 20767 20768
+ 16660 1
+ 496 5
= 20770 20771
all 20772
spec 29 59 1180
spec 20773 1 20774
spec 20769 5 20775
refl 20746
law 20777
subst 20766 20745 20750 20776 20778
subst 20749 20751 20720 20765 20779
addS 60 5
law 20781
subst 20744 20746 20720 20780 20782
= 20739 19703
subst 20784 58 60 1180 18023
subst 20740 20741 20720 20783 20785
mulS 6 1
law 20787
subst 20738 18021 20720 20786 20788
intro 20789
gen 20790
mp 20723 20736 20791
gen 20792
mp 63 20718 20793
intro 20794
* 51 198
= 20796 198
imp 56 20797
all 20798
* 51 0
= 20800 0
ind 56
mul0 51
law 20803
mp 20801 20802 20804
* 51 6
= 20806 1
+ 55 51
+ 1899 51
= 20809 1
+ 55 0
s 20811
+ 1899 0
s 20813
= 20814 1
s 55
s 1899
= 20817 198
refl 20816
law 20819
subst 20818 55 1 1180 20820
= 20814 198
add0 55
law 20823
refl 20812
law 20825
subst 20822 20811 55 20824 20826
subst 20815 20816 198 20821 20827
addS 55 0
law 20829
subst 20810 20812 198 20828 20830
mulS 51 1
law 20832
subst 20807 20808 198 20831 20833
intro 20834
gen 20835
mp 20799 20805 20836
mp 57 20795 20837
intro 20838
= 16413 1
+ 20481 1
+ 15081 5
= 20842 1
= 20842 13
refl 20841
law 20845
subst 20844 20481 0 20485 20846
subst 20843 2 1 16662 20847
mulS 1 0
law 20849
subst 20840 20841 1 20848 20850
gen 20851
mp 54 20839 20852
intro 20853
* 0 198
= 20855 0
imp 49 20856
all 20857
* 0 0
= 20859 0
ind 49
mul0 0
law 20862
mp 20860 20861 20863
* 0 6
= 20865 1
+ 48 0
+ 695 0
= 20868 1
add0 48
law 20870
subst 20869 48 0 1180 20871
mulS 0 1
law 20873
subst 20866 20867 0 20872 20874
intro 20875
gen 20876
mp 20858 20864 20877
mp 50 20854 20878
intro 20879
= 118 25
imp 20881 11959
= 133 8
imp 20883 15174
all 20884
spec 40 17 1180
spec 20885 5 20886
spec 20882 1 20887
= 665 1
spec 14 5 17630
subst 20889 13 8 20890 1180
subst 16073 42 8 20891 11520
mp 36 20888 20892
intro 20893
gen 20894
gen 20895
gen 20896
mp 47 20880 20897
intro 20898
+ 17 198
= 20900 19426
imp 20901 37
imp 38 20902
all 20903
= 12269 10453
imp 20905 109
ind 38
subst 20449 10453 1 17639 1180
subst 569 12269 1 20908 12275
intro 20909
mp 20906 20907 20910
= 19771 9
inj 25 8
law 20913
+ 117 6
= 20915 1
subst 20916 19426 9 19444 1180
= 1 20915
addS 17 1
law 20919
refl 20900
law 20921
subst 20918 20900 19771 20920 20922
subst 19774 20900 9 20917 20923
mp 20912 20914 20924
mp 36 1180 20925
intro 20926
intro 20927
gen 20928
mp 20904 20911 20929
gen 20930
gen 20931
mp 41 20899 20932
intro 20933
+ 117 18
= 20935 1
+ 638 5
= 20937 1
+ 15813 1
+ 17 118
= 655 20940
spec 19897 17 19898
spec 20941 1 20942
= 20937 13
refl 19
law 20945
subst 20944 18 15813 15823 20946
subst 20938 20939 31 20943 20947
= 1 20937
+ 638 1
+ 117 25
= 20950 20951
spec 14053 5 14054
spec 20952 1 20953
subst 20949 19 20 20954 20946
subst 20936 19 31 20948 20955
gen 20956
gen 20957
gen 20958
mp 35 20934 20959
intro 20960
+ 17 13
+ 140 17
= 1 20963
spec 14053 1 14054
spec 19896 5 20965
refl 26
law 20967
subst 20964 26 20962 20966 20968
= 20935 118
refl 20
law 20971
subst 20970 8 13 18731 20972
subst 20936 20962 26 20969 20973
subst 20938 20 26 20974 20954
gen 20975
gen 20976
gen 20977
mp 30 20961 20978
intro 20979
+ 18 198
+ 17 19426
= 20981 20982
imp 21 20983
all 20984
+ 8 0
+ 5 10453
= 20986 20987
ind 21
+ 18 0
= 20990 1
= 18 25
= 1 12269
refl 10453
law 20994
subst 20993 10453 1 17639 20995
subst 20992 1 10453 20996 12259
add0 8
law 20998
subst 20991 8 20987 20997 20999
mp 20988 20989 21000
+ 638 6
= 21002 1
s 19
s 20937
= 21005 1
s 20
s 20935
= 21008 1
+ 17 9
+ 117 19439
= 21011 118
refl 21010
law 21013
subst 21012 9 19426 19447 21014
= 1 21011
addS 17 8
law 21017
subst 21016 21010 21007 21018 21014
subst 21009 21010 20982 21015 21019
= 21005 198
refl 21004
law 21022
subst 21021 19 20 1180 21023
subst 21006 21007 20982 21020 21024
addS 18 1
law 21026
subst 21003 21004 20982 21025 21027
intro 21028
gen 21029
mp 20985 21001 21030
gen 21031
gen 21032
mp 24 20980 21033
intro 21034
+ 198 5
= 19426 21036
imp 14 21037
all 21038
= 10453 2
ind 14
= 1 18766
refl 2
law 21043
subst 21042 2 1 16662 21044
subst 20447 1 2 21045 17639
mp 21040 21041 21046
s 13
+ 6 17
= 1 21049
spec 11 1 1180
spec 10 5 21051
refl 21036
law 21053
subst 21050 21036 21048 21052 21054
= 19439 198
refl 9
law 21057
subst 21056 8 13 1180 21058
subst 19440 21048 21036 21055 21059
subst 19711 9 21036 21060 19444
intro 21061
gen 21062
mp 21039 21047 21063
gen 21064
mp 16 21035 21065
intro 21066
+ 6 198
s 19426
= 21068 21069
imp 10 21070
all 21071
+ 198 0
= 21073 17636
ind 10
+ 6 0
= 21076 1
subst 19653 1 10453 20996 19675
add0 198
law 21079
subst 21077 198 17636 21078 21080
mp 21074 21075 21081
+ 173 6
= 21083 1
s 7
s 19712
= 21086 1
s 9
s 19439
= 21089 198
refl 21088
law 21091
subst 21090 9 19426 19447 21092
= 21086 198
refl 21085
law 21095
subst 21094 7 9 1180 21096
subst 21087 21088 21069 21093 21097
addS 6 1
law 21099
subst 21084 21085 21069 21098 21100
intro 21101
gen 21102
mp 21072 21082 21103
gen 21104
mp 12 21067 21105
intro 21106
+ 0 198
= 21108 198
imp 3 21109
all 21110
= 10423 0
ind 3
mp 21112 21113 10432
+ 0 6
= 21115 1
s 2
s 18766
= 21118 198
refl 21117
law 21120
subst 21119 2 1 1180 21121
addS 0 1
law 21123
subst 21116 21117 198 21122 21124
intro 21125
gen 21126
mp 21111 21114 21127
mp 4 21107 21128"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) * n0) = (((n1 + n2) * (n1 + n2)) + ((n3 + n4) * (n3 + n4)))) → (((n1 * n2) = 0) → (((n3 * n4) = 0) → ((((((n1 + n4) + n5) = (n2 + n3)) → False) → (((n2 + n3) + n5) = (n1 + n4))) → ((((((n1 + n3) + n6) = (n2 + n4)) → False) → (((n2 + n4) + n6) = (n1 + n3))) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n7 = 0)) → ((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n9 : Nat, (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n7) + n9) = n5) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n8 = 0)) → ((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n9 : Nat, (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n8) + n9) = n6) → False)) → False) → False)) → False)) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n7) = n5) → ((((((Nat.succ (Nat.succ 0)) * n8) = n6) → ((n0 = ((n7 * n7) + (n8 * n8))) → False)) → False) → False)) → False))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) * n0) = (((n1 + n2) * (n1 + n2)) + ((n3 + n4) * (n3 + n4)))) → (((n1 * n2) = 0) → (((n3 * n4) = 0) → ((((((n1 + n4) + n5) = (n2 + n3)) → False) → (((n2 + n3) + n5) = (n1 + n4))) → ((((((n1 + n3) + n6) = (n2 + n4)) → False) → (((n2 + n4) + n6) = (n1 + n3))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n7 = 0)) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ (Nat.succ 0)))) → (∃ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n7) + n9) = n5))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n8 = 0)) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ (Nat.succ 0)))) → (∃ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n8) + n9) = n6))))) → ((((Nat.succ (Nat.succ 0)) * n7) = n5) ∧ ((((Nat.succ (Nat.succ 0)) * n8) = n6) ∧ (n0 = ((n7 * n7) + (n8 * n8))))))))))))))))))))) :=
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
