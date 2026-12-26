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
  peanis_table% "v n1
z
s 1
s 2
v n0
* 3 4
+ 5 2
= 0 6
bot
imp 7 8
all 9
imp 10 8
v n2
s 12
+ 13 4
v n3
= 14 15
imp 16 8
all 17
imp 18 8
s 0
+ 20 4
= 21 15
imp 22 8
all 23
imp 24 8
* 15 12
v n4
* 27 0
+ 26 28
* 27 4
+ 2 30
= 29 31
imp 32 8
all 33
imp 34 8
imp 35 8
all 36
imp 37 8
imp 38 8
imp 25 39
imp 40 8
imp 41 8
imp 19 42
imp 43 8
v n5
= 14 45
imp 46 8
all 47
imp 48 8
= 21 45
imp 50 8
all 51
imp 52 8
v n6
* 54 0
+ 26 55
* 54 4
+ 2 57
= 56 58
imp 59 8
all 60
imp 61 8
imp 62 8
all 63
imp 64 8
imp 65 8
imp 53 66
imp 67 8
imp 68 8
imp 49 69
imp 70 8
+ 3 4
* 2 0
s 73
= 72 74
imp 75 8
all 76
imp 77 8
* 4 74
+ 79 2
= 12 80
imp 81 8
all 82
imp 83 8
imp 84 8
imp 78 85
imp 86 8
= 14 54
imp 88 8
all 89
imp 90 8
* 13 15
s 92
= 21 93
imp 94 8
all 95
imp 96 8
* 4 93
+ 98 0
= 27 99
imp 100 8
all 101
imp 102 8
imp 103 8
imp 97 104
imp 105 8
v n10
* 0 107
s 108
+ 109 4
s 13
* 111 15
s 112
= 110 113
imp 114 8
all 115
imp 116 8
* 4 113
+ 118 108
= 27 119
imp 120 8
all 121
imp 122 8
imp 123 8
imp 117 124
imp 125 8
imp 106 126
imp 91 127
all 128
all 129
s 15
+ 131 4
s 27
* 133 0
s 134
= 132 135
imp 136 8
all 137
imp 138 8
* 4 135
+ 140 15
= 12 141
imp 142 8
all 143
imp 144 8
imp 145 8
imp 139 146
imp 147 8
imp 148 8
imp 130 149
imp 150 8
imp 151 8
imp 87 152
imp 153 8
imp 154 8
all 155
imp 156 8
imp 157 8
all 158
imp 159 8
v n8
* 161 0
+ 12 162
* 161 4
+ 45 164
= 163 165
imp 166 8
all 167
imp 168 8
imp 169 8
all 170
imp 171 8
imp 172 8
imp 160 173
imp 174 8
imp 175 8
v n9
* 0 177
s 178
+ 179 4
= 180 113
imp 181 8
all 182
imp 183 8
+ 118 178
= 27 185
imp 186 8
all 187
imp 188 8
imp 189 8
imp 184 190
imp 191 8
imp 106 192
imp 91 193
all 194
all 195
imp 196 149
imp 197 8
imp 198 8
imp 87 199
imp 200 8
imp 201 8
all 202
imp 203 8
imp 204 8
all 205
imp 206 8
imp 207 173
imp 208 8
imp 176 209
imp 210 8
all 211
imp 212 8
imp 213 8
all 214
imp 215 8
imp 71 216
all 217
all 218
imp 219 8
imp 44 220
imp 221 8
imp 222 8
all 223
imp 224 8
imp 225 8
all 226
imp 227 8
= 72 12
imp 229 8
all 230
imp 231 8
* 0 4
= 233 15
imp 234 8
all 235
imp 236 8
= 4 2
imp 238 8
= 4 12
imp 239 240
imp 237 241
all 242
imp 243 8
imp 232 244
imp 245 8
= 12 6
imp 247 8
all 248
imp 249 8
* 0 54
s 251
+ 252 4
= 253 113
imp 254 8
all 255
imp 256 8
+ 118 251
= 27 258
imp 259 8
all 260
imp 261 8
imp 262 8
imp 257 263
imp 264 8
imp 106 265
imp 49 266
all 267
all 268
s 45
+ 270 4
* 131 0
s 272
= 271 273
imp 274 8
all 275
imp 276 8
* 4 273
+ 278 45
= 12 279
imp 280 8
all 281
imp 282 8
imp 283 8
imp 277 284
imp 285 8
imp 286 8
imp 269 287
imp 288 8
imp 289 8
imp 87 290
imp 291 8
imp 292 8
all 293
imp 294 8
imp 295 8
all 296
imp 297 8
imp 298 8
imp 250 299
imp 300 8
imp 301 8
imp 246 302
imp 303 8
imp 304 8
all 305
imp 306 8
imp 307 8
all 308
imp 309 8
imp 228 310
imp 310 228
imp 312 8
imp 311 313
imp 314 8
+ 12 4
= 316 15
imp 317 8
all 318
imp 319 8
+ 0 4
= 321 15
imp 322 8
all 323
imp 324 8
imp 325 305
imp 326 8
imp 327 8
imp 320 328
imp 329 8
imp 330 8
all 331
imp 332 8
imp 333 8
all 334
imp 335 8
imp 239 336
imp 228 337
imp 338 8
imp 315 339
imp 340 8
imp 11 341
all 342
s 3
s 344
* 345 4
= 346 1
= 26 1
= 233 1
* 15 0
* 12 4
+ 350 351
+ 352 1
* 12 0
* 15 4
+ 354 355
+ 356 2
= 353 357
= 21 3
imp 359 8
all 360
imp 361 8
= 4 1
+ 27 1
+ 15 2
= 364 365
imp 366 8
imp 363 367
imp 368 8
imp 369 8
+ 27 2
+ 15 1
= 371 372
imp 373 8
imp 238 374
imp 375 8
imp 370 376
imp 377 8
imp 362 378
imp 379 8
imp 380 8
all 381
imp 382 8
imp 358 383
imp 349 384
imp 348 385
all 386
all 387
all 388
all 389
imp 390 8
imp 347 391
imp 392 8
imp 393 8
imp 347 8
* 345 15
= 14 396
imp 397 8
all 398
imp 399 8
= 21 396
imp 401 8
all 402
imp 403 8
* 345 27
* 405 0
+ 26 406
* 405 4
+ 2 408
= 407 409
imp 410 8
all 411
imp 412 8
imp 413 8
all 414
imp 415 8
imp 416 8
imp 404 417
imp 418 8
imp 419 8
imp 400 420
imp 421 8
* 345 45
= 14 423
imp 424 8
all 425
imp 426 8
= 21 423
imp 428 8
all 429
imp 430 8
* 345 54
* 432 0
+ 26 433
* 432 4
+ 2 435
= 434 436
imp 437 8
all 438
imp 439 8
imp 440 8
all 441
imp 442 8
imp 443 8
imp 431 444
imp 445 8
imp 446 8
imp 427 447
imp 448 8
* 345 161
* 450 0
+ 12 451
* 450 4
+ 45 453
= 452 454
imp 455 8
all 456
imp 457 8
imp 458 8
all 459
imp 460 8
imp 461 8
imp 160 462
imp 463 8
imp 464 8
imp 207 462
imp 466 8
imp 465 467
imp 468 8
all 469
imp 470 8
imp 471 8
all 472
imp 473 8
imp 449 474
all 475
all 476
imp 477 8
imp 422 478
imp 479 8
imp 480 8
all 481
imp 482 8
imp 483 8
all 484
imp 485 8
imp 486 8
imp 395 487
imp 488 8
imp 394 489
imp 363 8
imp 491 238
imp 490 492
imp 492 490
imp 494 8
imp 493 495
imp 496 8
all 497
+ 133 4
* 3 45
= 499 500
imp 501 8
all 502
imp 503 8
= 132 500
imp 505 8
all 506
imp 507 8
* 45 27
* 3 54
* 510 0
+ 509 511
* 510 4
+ 2 513
= 512 514
imp 515 8
all 516
imp 517 8
imp 518 8
all 519
imp 520 8
imp 521 8
imp 508 522
imp 523 8
imp 524 8
imp 504 525
imp 526 8
= 14 500
imp 528 8
all 529
imp 530 8
= 21 500
imp 532 8
all 533
imp 534 8
+ 26 511
= 536 514
imp 537 8
all 538
imp 539 8
imp 540 8
all 541
imp 542 8
imp 543 8
imp 535 544
imp 545 8
imp 546 8
imp 531 547
imp 548 8
+ 45 55
+ 15 57
= 550 551
imp 552 8
all 553
imp 554 8
imp 555 8
all 556
imp 557 8
= 15 0
imp 558 559
imp 549 560
imp 527 561
all 562
all 563
all 564
all 565
+ 15 55
+ 45 57
= 567 568
imp 569 8
all 570
imp 571 8
imp 572 8
all 573
imp 574 8
+ 12 55
+ 27 57
= 576 577
imp 578 8
all 579
imp 580 8
imp 581 8
all 582
imp 583 8
imp 584 8
imp 575 585
imp 586 8
imp 587 8
imp 549 588
imp 589 8
imp 590 8
all 591
imp 592 8
imp 593 8
all 594
imp 595 8
imp 44 596
all 597
all 598
* 3 15
= 14 600
imp 601 8
all 602
imp 603 8
= 21 600
imp 605 8
all 606
imp 607 8
* 3 27
* 609 0
+ 26 610
* 609 4
+ 2 612
= 611 613
imp 614 8
all 615
imp 616 8
imp 617 8
all 618
imp 619 8
imp 620 8
imp 608 621
imp 622 8
imp 623 8
imp 604 624
imp 625 8
* 3 161
* 627 0
+ 12 628
* 627 4
+ 45 630
= 629 631
imp 632 8
all 633
imp 634 8
imp 635 8
all 636
imp 637 8
imp 638 8
imp 160 639
imp 640 8
imp 641 8
imp 207 639
imp 643 8
imp 642 644
imp 645 8
all 646
imp 647 8
imp 648 8
all 649
imp 650 8
imp 549 651
all 652
all 653
imp 654 8
imp 626 655
imp 656 8
imp 657 8
all 658
imp 659 8
imp 660 8
all 661
imp 662 8
imp 663 228
imp 228 663
imp 665 8
imp 664 666
imp 667 8
imp 668 8
imp 599 669
imp 670 8
imp 671 8
imp 566 672
imp 673 8
imp 11 674
all 675
= 4 3
imp 677 8
= 4 345
imp 679 8
= 72 15
imp 681 8
all 682
imp 683 8
= 233 27
imp 685 8
all 686
imp 687 8
= 4 15
imp 239 689
imp 688 690
all 691
imp 692 8
imp 684 693
imp 694 8
= 15 6
imp 696 8
all 697
imp 698 8
+ 2 4
= 700 12
imp 701 8
all 702
imp 703 8
v n7
* 0 705
s 706
+ 707 4
= 708 113
imp 709 8
all 710
imp 711 8
+ 118 706
= 27 713
imp 714 8
all 715
imp 716 8
imp 717 8
imp 712 718
imp 719 8
imp 106 720
imp 91 721
all 722
all 723
imp 724 149
imp 725 8
imp 726 8
imp 87 727
imp 728 8
imp 729 8
all 730
imp 731 8
imp 732 8
all 733
imp 734 8
= 15 4
imp 736 8
= 15 5
imp 737 738
imp 739 8
imp 735 740
imp 741 8
imp 742 8
imp 704 743
imp 744 8
imp 745 8
imp 699 746
imp 747 8
imp 748 8
imp 695 749
imp 750 8
imp 751 8
all 752
imp 753 8
imp 754 8
all 755
imp 756 8
imp 757 8
all 758
imp 759 8
imp 680 760
imp 678 761
imp 239 762
imp 491 763
imp 363 391
imp 765 8
imp 766 8
imp 228 8
imp 491 768
imp 769 8
imp 767 770
imp 764 771
all 772
imp 676 773
imp 498 774
imp 343 775"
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
= 59 0
imp 94 89
all 95
imp 96 89
all 97
= 8 5
imp 99 89
all 100
imp 101 89
all 102
= 2 5
imp 104 89
all 105
imp 106 89
all 107
= 8 6
imp 109 89
all 110
imp 111 89
all 112
= 5 1
= 25 5
imp 115 89
all 116
imp 117 89
imp 114 118
all 119
all 120
v n3
+ 122 1
= 123 17
imp 124 89
all 125
imp 126 89
= 123 5
imp 128 89
all 129
imp 130 89
imp 118 131
imp 127 132
all 133
all 134
all 135
v n4
+ 137 1
= 138 122
imp 139 89
all 140
imp 141 89
+ 137 17
+ 143 1
+ 122 5
= 144 145
imp 146 89
all 147
imp 148 89
imp 118 149
imp 142 150
all 151
all 152
all 153
all 154
* 137 17
+ 156 1
* 122 5
= 157 158
imp 159 89
all 160
imp 161 89
imp 118 162
imp 142 163
all 164
all 165
all 166
all 167
+ 145 1
= 169 18
imp 170 89
all 171
imp 172 89
imp 173 127
all 174
all 175
all 176
s 17
+ 178 1
= 179 6
imp 180 89
all 181
imp 182 89
imp 118 183
all 184
all 185
= 7 5
imp 187 89
all 188
imp 189 89
imp 190 89
all 191
= 179 5
imp 193 89
all 194
imp 195 89
imp 114 89
imp 196 197
all 198
all 199
= 1 0
imp 201 89
s 1
= 5 203
imp 204 89
all 205
imp 206 89
imp 202 207
all 208
imp 118 89
= 8 17
imp 211 89
all 212
imp 213 89
imp 210 214
all 215
all 216
imp 197 196
imp 118 218
all 219
all 220
imp 214 114
imp 118 222
all 223
all 224
= 7 17
imp 226 89
all 227
imp 228 89
imp 210 229
all 230
all 231
s 137
+ 233 1
v n5
s 235
= 234 236
imp 237 89
all 238
imp 239 89
* 233 5
+ 241 122
= 242 235
* 233 1
+ 244 17
= 245 235
imp 246 214
imp 243 247
imp 240 248
all 249
all 250
all 251
all 252
all 253
all 254
s 122
= 179 256
imp 257 89
all 258
imp 259 89
* 256 1
+ 261 17
= 262 137
imp 263 89
all 264
imp 265 89
imp 266 89
imp 260 267
imp 268 89
= 7 256
imp 270 89
all 271
imp 272 89
+ 261 5
= 274 137
imp 275 89
all 276
imp 277 89
imp 278 89
imp 273 279
imp 280 89
imp 281 114
imp 269 282
all 283
all 284
all 285
all 286
* 178 122
s 288
= 7 289
imp 290 89
all 291
imp 292 89
* 1 289
+ 294 5
= 137 295
imp 296 89
all 297
imp 298 89
imp 299 89
imp 293 300
imp 301 89
* 289 1
+ 303 5
= 304 137
imp 305 89
all 306
imp 307 89
imp 308 89
imp 293 309
imp 310 89
imp 302 311
all 312
all 313
all 314
all 315
* 256 137
s 317
= 179 318
imp 319 89
all 320
imp 321 89
* 1 318
+ 323 17
= 235 324
imp 325 89
all 326
imp 327 89
imp 328 89
imp 322 329
imp 330 89
= 7 318
imp 332 89
all 333
imp 334 89
+ 323 5
= 235 336
imp 337 89
all 338
imp 339 89
imp 340 89
imp 335 341
imp 342 89
imp 343 114
imp 331 344
all 345
all 346
all 347
all 348
all 349
s 51
+ 351 1
* 51 5
s 353
= 352 354
imp 355 89
all 356
imp 357 89
* 1 354
+ 359 51
= 17 360
imp 361 89
all 362
imp 363 89
imp 364 89
imp 358 365
imp 366 89
= 179 0
imp 368 89
all 369
imp 370 89
v n6
* 5 372
s 373
+ 374 1
s 178
* 376 122
s 377
= 375 378
imp 379 89
all 380
imp 381 89
* 1 378
+ 383 373
= 137 384
imp 385 89
all 386
imp 387 89
imp 388 89
imp 382 389
imp 390 89
imp 302 391
imp 371 392
all 393
all 394
+ 256 1
= 396 354
imp 397 89
all 398
imp 399 89
+ 359 122
= 17 401
imp 402 89
all 403
imp 404 89
imp 405 89
imp 400 406
imp 407 89
imp 408 89
imp 395 409
imp 410 89
imp 411 89
imp 367 412
imp 413 89
imp 414 89
all 415
imp 416 89
imp 417 89
all 418
imp 419 89
= 1 51
imp 420 421
all 422
all 423
+ 51 1
= 425 6
imp 426 89
all 427
imp 428 89
all 429
= 274 17
imp 431 89
all 432
imp 433 89
imp 434 89
imp 273 435
imp 436 89
imp 437 89
all 438
imp 439 89
all 440
all 441
imp 311 302
all 443
all 444
all 445
all 446
imp 302 89
all 448
imp 449 89
all 450
all 451
all 452
s 372
= 179 454
imp 455 89
all 456
imp 457 89
v n7
* 5 459
s 460
+ 461 1
= 462 378
imp 463 89
all 464
imp 465 89
+ 383 460
= 137 467
imp 468 89
all 469
imp 470 89
imp 471 89
imp 466 472
imp 473 89
imp 302 474
imp 458 475
all 476
all 477
s 233
* 479 5
s 480
= 396 481
imp 482 89
all 483
imp 484 89
* 1 481
+ 486 122
= 17 487
imp 488 89
all 489
imp 490 89
imp 491 89
imp 485 492
imp 493 89
imp 494 89
imp 478 495
imp 496 89
imp 497 89
imp 367 498
imp 499 89
imp 500 89
all 501
imp 502 89
imp 503 89
all 504
imp 505 89
= 179 459
imp 507 89
all 508
imp 509 89
v n8
* 5 511
s 512
+ 513 1
= 514 378
imp 515 89
all 516
imp 517 89
+ 383 512
= 137 519
imp 520 89
all 521
imp 522 89
imp 523 89
imp 518 524
imp 525 89
imp 302 526
imp 510 527
all 528
all 529
* 236 5
s 531
= 396 532
imp 533 89
all 534
imp 535 89
* 1 532
+ 537 122
= 17 538
imp 539 89
all 540
imp 541 89
imp 542 89
imp 536 543
imp 544 89
imp 545 89
imp 530 546
imp 547 89
imp 548 89
imp 367 549
imp 550 89
imp 551 89
all 552
imp 553 89
imp 554 89
all 555
imp 556 89
* 1 122
= 5 558
imp 559 89
imp 557 560
imp 561 89
imp 562 89
all 563
imp 564 89
imp 506 565
all 566
all 567
all 568
= 425 5
imp 570 89
all 571
imp 572 89
imp 573 207
all 574
= 7 122
imp 576 89
all 577
imp 578 89
+ 69 1
= 580 122
imp 581 89
imp 579 582
imp 583 89
imp 584 89
all 585
imp 586 89
imp 587 89
all 588
imp 589 89
imp 573 590
all 591
all 592
= 17 0
= 5 0
imp 594 595
= 425 122
imp 597 89
all 598
imp 599 89
= 7 137
imp 601 89
all 602
imp 603 89
* 122 17
+ 605 1
= 606 137
imp 607 89
imp 604 608
imp 609 89
imp 610 89
all 611
imp 612 89
imp 600 613
imp 614 89
imp 596 615
imp 616 89
imp 584 617
all 618
all 619
all 620
all 621
imp 595 201
= 425 17
imp 624 89
all 625
imp 626 89
imp 627 587
imp 628 89
imp 623 629
imp 630 89
imp 631 89
all 632
imp 633 89
all 634
all 635
= 1 122
imp 594 637
* 122 1
+ 639 5
= 640 137
imp 641 89
all 642
imp 643 89
imp 644 89
imp 579 645
imp 646 89
imp 600 647
imp 648 89
imp 638 649
imp 650 89
imp 584 651
all 652
all 653
all 654
all 655
= 1 17
imp 595 657
+ 70 5
= 659 122
imp 660 89
all 661
imp 662 89
imp 663 89
imp 229 664
imp 665 89
imp 627 666
imp 667 89
imp 658 668
imp 669 89
imp 670 89
all 671
imp 672 89
all 673
all 674
imp 183 118
all 676
all 677
= 351 0
= 1 5
imp 679 680
= 425 351
imp 682 89
all 683
imp 684 89
= 7 351
imp 686 89
all 687
imp 688 89
* 351 1
+ 690 5
= 691 17
imp 692 89
all 693
imp 694 89
imp 695 89
imp 689 696
imp 697 89
imp 685 698
imp 699 89
imp 681 700
imp 701 89
imp 202 421
imp 702 703
all 704
all 705
+ 1 1
= 5 707
imp 708 89
all 709
imp 710 89
= 690 5
imp 712 89
all 713
imp 714 89
imp 711 715
imp 715 711
imp 717 89
imp 716 718
imp 719 89
all 720
= 8 0
imp 722 89
all 723
imp 724 89
imp 725 201
all 726
= 639 17
imp 728 89
all 729
imp 730 89
= 639 18
imp 732 89
all 733
imp 734 89
= 639 5
imp 736 89
all 737
imp 738 89
imp 735 739
imp 731 740
all 741
all 742
all 743
imp 735 731
imp 739 745
all 746
all 747
all 748
+ 17 158
+ 0 639
= 750 751
imp 752 89
all 753
imp 754 89
imp 755 89
all 756
imp 757 89
= 70 5
imp 759 89
all 760
imp 761 89
imp 758 762
all 763
all 764
* 137 5
+ 122 766
* 137 1
+ 17 768
= 767 769
imp 770 89
all 771
imp 772 89
imp 773 89
all 774
imp 775 89
+ 17 766
+ 122 768
= 777 778
imp 779 89
all 780
imp 781 89
imp 782 89
all 783
imp 784 89
imp 776 785
all 786
all 787
all 788
= 396 235
imp 790 89
all 791
imp 792 89
* 137 122
+ 794 17
= 795 235
imp 796 89
imp 793 797
imp 798 89
= 7 235
imp 800 89
all 801
imp 802 89
+ 766 1
= 804 235
imp 805 89
imp 803 806
imp 807 89
= 122 5
= 17 1
imp 810 89
imp 809 811
imp 812 89
imp 808 813
imp 799 814
all 815
all 816
all 817
all 818
all 819
all 820
imp 651 584
imp 617 822
imp 600 823
all 824
all 825
all 826
all 827
imp 651 581
imp 617 829
all 830
all 831
all 832
all 833
+ 137 639
= 750 835
imp 836 89
all 837
imp 838 89
imp 839 89
all 840
imp 841 89
imp 670 842
all 843
all 844
all 845
= 25 69
imp 847 89
all 848
imp 849 89
imp 573 850
all 851
all 852
imp 202 118
imp 762 854
all 855
all 856
+ 17 137
* 235 5
+ 858 859
+ 17 122
* 235 1
+ 861 862
= 860 863
imp 864 89
all 865
imp 866 89
imp 867 89
all 868
imp 869 89
+ 137 859
+ 122 862
= 871 872
imp 873 89
all 874
imp 875 89
imp 876 89
all 877
imp 878 89
imp 870 879
all 880
all 881
all 882
all 883
imp 879 870
all 885
all 886
all 887
all 888
imp 762 758
all 890
all 891
+ 122 17
+ 893 768
= 767 894
imp 895 89
all 896
imp 897 89
imp 898 89
all 899
imp 900 89
imp 901 739
imp 739 901
imp 903 89
imp 902 904
imp 905 89
all 906
all 907
all 908
+ 861 1
= 910 5
imp 911 89
all 912
imp 913 89
imp 196 914
imp 776 915
all 916
all 917
all 918
+ 5 122
= 179 920
imp 921 89
all 922
imp 923 89
imp 924 118
imp 776 925
all 926
all 927
all 928
= 179 122
imp 930 89
all 931
imp 932 89
imp 579 114
imp 933 934
imp 776 935
all 936
all 937
all 938
+ 122 859
+ 17 862
= 940 941
imp 942 89
all 943
imp 944 89
imp 945 89
all 946
imp 947 89
= 871 941
imp 949 89
all 950
imp 951 89
imp 952 89
all 953
imp 954 89
imp 948 955
imp 879 956
all 957
all 958
all 959
all 960
+ 17 639
= 750 962
imp 963 89
all 964
imp 965 89
imp 966 89
all 967
imp 968 89
all 969
all 970
* 0 5
+ 122 972
+ 17 48
= 973 974
imp 975 89
all 976
imp 977 89
imp 978 89
all 979
imp 980 89
imp 981 114
imp 114 981
imp 983 89
imp 982 984
imp 985 89
all 986
all 987
= 137 0
= 5 122
imp 989 990
= 425 235
imp 992 89
all 993
imp 994 89
= 179 235
imp 996 89
all 997
imp 998 89
+ 862 17
= 1000 137
imp 1001 89
all 1002
imp 1003 89
imp 1004 89
imp 999 1005
imp 1006 89
imp 995 1007
imp 1008 89
imp 991 1009
imp 1010 89
imp 989 657
+ 862 5
= 1013 122
imp 1014 89
all 1015
imp 1016 89
imp 1017 89
imp 803 1018
imp 1019 89
imp 995 1020
imp 1021 89
imp 1012 1022
imp 1023 89
* 372 5
+ 235 1025
* 372 1
+ 137 1027
= 1026 1028
imp 1029 89
all 1030
imp 1031 89
imp 1032 89
all 1033
imp 1034 89
imp 1035 114
imp 114 1035
imp 1037 89
imp 1036 1038
imp 1039 89
imp 1024 1040
imp 1011 1041
all 1042
all 1043
all 1044
all 1045
all 1046
imp 594 990
+ 639 17
= 1049 137
imp 1050 89
all 1051
imp 1052 89
imp 1053 89
imp 933 1054
imp 1055 89
imp 600 1056
imp 1057 89
imp 1048 1058
imp 1059 89
imp 651 114
imp 1060 1061
all 1062
all 1063
all 1064
all 1065
= 659 0
imp 1067 89
all 1068
imp 1069 89
imp 1070 89
imp 229 1071
imp 1072 89
imp 627 1073
imp 1074 89
imp 623 1075
imp 1076 89
imp 1077 201
all 1078
all 1079
= 70 122
imp 1081 89
all 1082
imp 1083 89
imp 201 1084
imp 1084 201
imp 1086 89
imp 1085 1087
imp 1088 89
imp 670 1089
all 1090
all 1091
all 1092
+ 137 69
+ 122 70
= 1094 1095
imp 1096 89
all 1097
imp 1098 89
imp 1099 89
all 1100
imp 1101 89
imp 595 637
= 659 137
imp 1104 89
all 1105
imp 1106 89
imp 1107 89
imp 229 1108
imp 1109 89
imp 627 1110
imp 1111 89
imp 1103 1112
imp 1113 89
imp 1114 657
all 1115
imp 196 1116
imp 1102 1117
all 1118
all 1119
all 1120
imp 702 201
all 1122
imp 711 1123
imp 1123 711
imp 1125 89
imp 1124 1126
imp 1127 89
all 1128
imp 711 89
imp 702 421
all 1131
imp 1130 1132
imp 1132 1130
imp 1134 89
imp 1133 1135
imp 1136 89
all 1137
* 351 5
+ 1139 51
= 690 1140
imp 1141 89
all 1142
all 1143
imp 1143 89
imp 1145 89
all 1146
= 1140 707
imp 1148 89
all 1149
imp 1150 89
imp 1151 89
all 1152
+ 690 51
= 5 1154
imp 1155 89
all 1156
imp 1157 89
imp 1130 1158
imp 1158 1130
imp 1160 89
imp 1159 1161
imp 1162 89
all 1163
imp 715 89
imp 1158 1165
all 1166
imp 762 739
imp 731 1168
all 1169
all 1170
all 1171
= 17 1154
imp 1173 89
all 1174
imp 1175 89
imp 762 1176
imp 1158 1177
all 1178
all 1179
+ 156 859
+ 605 862
= 1181 1182
imp 1183 89
all 1184
imp 1185 89
imp 1186 89
all 1187
imp 1188 89
imp 879 1189
all 1190
all 1191
all 1192
all 1193
* 17 137
+ 1195 859
* 17 122
+ 1197 862
= 1196 1198
imp 1199 89
all 1200
imp 1201 89
imp 1202 89
all 1203
imp 1204 89
imp 879 1205
all 1206
all 1207
all 1208
all 1209
+ 122 1025
+ 17 1027
= 1211 1212
imp 1213 89
all 1214
imp 1215 89
imp 1216 89
all 1217
imp 1218 89
* 235 122
+ 1220 1025
+ 156 1027
= 1221 1222
imp 1223 89
all 1224
imp 1225 89
imp 1226 89
all 1227
imp 1228 89
imp 1219 1229
imp 1035 1230
all 1231
all 1232
all 1233
all 1234
all 1235
imp 679 657
= 691 122
imp 1238 89
all 1239
imp 1240 89
imp 1241 89
imp 689 1242
imp 1243 89
imp 685 1244
imp 1245 89
imp 1237 1246
imp 1247 89
imp 1248 421
all 1249
= 1 69
imp 679 1251
= 691 605
imp 1253 89
all 1254
imp 1255 89
imp 1256 89
imp 689 1257
imp 1258 89
imp 685 1259
imp 1260 89
imp 1252 1261
imp 1262 89
imp 1263 421
all 1264
imp 1132 1265
imp 1250 1266
all 1267
all 1268
= 69 707
imp 1270 89
all 1271
imp 1272 89
= 17 707
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
imp 1278 711
imp 1273 1279
imp 1279 1273
imp 1281 89
imp 1280 1282
imp 1283 89
all 1284
all 1285
= 69 1154
imp 1287 89
all 1288
imp 1289 89
imp 1158 89
imp 1176 1291
imp 1292 89
imp 1290 1293
imp 1293 1290
imp 1295 89
imp 1294 1296
imp 1297 89
all 1298
all 1299
= 179 372
imp 1301 89
all 1302
imp 1303 89
imp 1304 475
all 1305
all 1306
s 241
= 396 1308
imp 1309 89
all 1310
imp 1311 89
* 1 1308
+ 1313 122
= 17 1314
imp 1315 89
all 1316
imp 1317 89
imp 1318 89
imp 1312 1319
imp 1320 89
imp 1321 89
imp 1307 1322
imp 1323 89
imp 1324 89
imp 367 1325
imp 1326 89
imp 1327 89
all 1328
imp 1329 89
imp 1330 89
all 1331
imp 1332 89
imp 1333 1158
all 1334
all 1335
imp 1158 1336
all 1337
+ 605 766
+ 51 768
= 1339 1340
imp 1341 89
all 1342
imp 1343 89
imp 1344 89
all 1345
imp 1346 89
imp 1347 89
imp 579 1348
imp 1349 89
imp 1350 89
imp 933 1351
imp 1352 89
+ 605 1025
+ 51 1027
= 1354 1355
imp 1356 89
all 1357
imp 1358 89
imp 1359 89
all 1360
imp 1361 89
imp 1362 89
imp 803 1363
imp 1364 89
imp 1365 89
imp 999 1366
imp 1367 89
v n10
* 5 1369
s 1370
+ 1371 1
= 1372 378
imp 1373 89
all 1374
imp 1375 89
+ 383 1370
= 137 1377
imp 1378 89
all 1379
imp 1380 89
imp 1381 89
imp 1376 1382
imp 1383 89
imp 302 1384
imp 1304 1385
all 1386
all 1387
imp 1388 1322
imp 1389 89
imp 1390 89
imp 367 1391
imp 1392 89
imp 1393 89
all 1394
imp 1395 89
imp 1396 89
all 1397
imp 1398 89
* 511 5
+ 17 1400
* 511 1
+ 235 1402
= 1401 1403
imp 1404 89
all 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
imp 1410 89
imp 1399 1411
imp 1412 89
imp 1413 89
v n9
* 5 1415
s 1416
+ 1417 1
= 1418 378
imp 1419 89
all 1420
imp 1421 89
+ 383 1416
= 137 1423
imp 1424 89
all 1425
imp 1426 89
imp 1427 89
imp 1422 1428
imp 1429 89
imp 302 1430
imp 1304 1431
all 1432
all 1433
imp 1434 1322
imp 1435 89
imp 1436 89
imp 367 1437
imp 1438 89
imp 1439 89
all 1440
imp 1441 89
imp 1442 89
all 1443
imp 1444 89
imp 1445 1411
imp 1446 89
imp 1414 1447
imp 1448 89
all 1449
imp 1450 89
imp 1451 89
all 1452
imp 1453 89
imp 1368 1454
all 1455
all 1456
imp 1457 89
imp 1353 1458
imp 1459 89
imp 1460 89
all 1461
imp 1462 89
imp 1463 89
all 1464
imp 1465 89
= 605 0
+ 158 70
+ 1468 0
+ 69 639
+ 1470 51
= 1469 1471
+ 137 0
+ 122 51
= 1473 1474
imp 1475 89
imp 201 1476
imp 1477 89
imp 1478 89
+ 137 51
+ 122 0
= 1480 1481
imp 1482 89
imp 421 1483
imp 1484 89
imp 1479 1485
imp 1486 89
imp 689 1487
imp 1488 89
imp 1489 89
all 1490
imp 1491 89
imp 1472 1492
imp 94 1493
imp 1467 1494
all 1495
all 1496
all 1497
all 1498
imp 1499 89
imp 201 1500
imp 1501 89
imp 1502 89
imp 1466 89
imp 202 1504
imp 1505 89
imp 1503 1506
imp 1466 1507
imp 202 1508
all 1509
= 425 69
imp 1511 89
all 1512
imp 1513 89
imp 573 1514
imp 627 1515
all 1516
all 1517
imp 1333 573
all 1519
all 1520
imp 573 1521
all 1522
= 352 5
imp 1524 89
all 1525
imp 1526 89
= 59 17
imp 1528 89
all 1529
imp 1530 89
imp 421 89
imp 1532 680
imp 1531 1533
all 1534
imp 1535 89
imp 1527 1536
imp 1537 89
imp 1538 89
imp 680 89
imp 1540 89
imp 1532 1541
imp 1542 89
imp 1543 89
imp 1531 1544
imp 1545 89
imp 1546 89
all 1547
imp 1548 89
imp 1539 1549
imp 1527 1550
all 1551
= 48 5
imp 1553 89
all 1554
imp 1555 89
imp 1556 201
all 1557
imp 595 89
imp 202 1559
imp 762 1560
all 1561
all 1562
imp 229 89
imp 1527 1564
imp 1565 89
imp 1566 89
imp 1531 1567
imp 1568 89
imp 1569 89
all 1570
imp 1571 89
imp 1539 1572
imp 1527 1573
all 1574
* 0 0
+ 1576 1
= 1577 0
imp 1578 89
all 1579
imp 1580 89
* 51 51
= 425 1582
imp 1583 89
all 1584
imp 1585 89
imp 1586 89
imp 1581 1587
imp 1588 89
imp 196 89
imp 1590 214
all 1591
all 1592
* 5 5
s 1594
+ 1595 1
* 6 6
= 1596 1597
imp 1598 89
all 1599
imp 1600 89
all 1601
+ 1594 1
= 1603 1594
imp 1604 89
all 1605
imp 1606 89
imp 1601 89
imp 1607 1608
imp 1609 89
all 1610
= 1603 17
imp 1612 89
all 1613
imp 1614 89
= 179 1597
imp 1616 89
all 1617
imp 1618 89
imp 1619 89
imp 1615 1620
imp 1621 89
= 1603 256
imp 1623 89
all 1624
imp 1625 89
s 256
+ 1627 1
= 1628 1597
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
imp 1626 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
imp 1622 1638
all 1639
all 1640
imp 1622 89
all 1642
imp 1643 89
all 1644
= 5 51
imp 1646 89
imp 197 1539
imp 1647 1648
imp 762 1649
all 1650
all 1651
= 352 17
imp 1653 89
all 1654
imp 1655 89
imp 196 1539
imp 1656 1657
imp 762 1658
all 1659
all 1660
= 234 122
imp 1662 89
all 1663
imp 1664 89
s 156
+ 1666 1
= 1667 158
imp 1668 89
all 1669
imp 1670 89
imp 118 1671
imp 627 1672
imp 1665 1673
all 1674
all 1675
all 1676
all 1677
= 7 1594
imp 1679 89
all 1680
imp 1681 89
imp 1527 1682
all 1683
imp 1622 229
imp 1656 1685
all 1686
all 1687
all 1685
imp 1527 1689
all 1690
* 17 17
+ 1692 1
= 1693 122
imp 1694 89
all 1695
imp 1696 89
= 1603 122
imp 1698 89
all 1699
imp 1700 89
= 396 1597
imp 1702 89
all 1703
imp 1704 89
imp 1705 89
imp 1701 1706
imp 1707 89
imp 1708 118
imp 1697 1709
all 1710
all 1711
all 1712
all 1709
imp 1531 89
imp 1714 1715
imp 1527 1716
all 1717
imp 1718 89
imp 1527 1719
imp 1720 89
imp 1538 1721
imp 1721 1538
imp 1723 89
imp 1722 1724
imp 1725 89
all 1726
= 59 122
imp 1728 89
all 1729
imp 1730 89
imp 1731 89
imp 214 1732
imp 1527 1733
all 1734
imp 1532 657
imp 1731 1736
all 1737
imp 1738 89
imp 1656 1739
imp 1740 89
imp 1735 1741
imp 1619 1742
imp 1656 1743
all 1744
all 1745
= 352 351
imp 1747 89
all 1748
imp 1749 89
= 59 351
imp 1751 89
all 1752
imp 1753 89
= 1 351
imp 1532 1755
imp 1754 1756
all 1757
imp 1758 89
imp 1750 1759
imp 1760 89
imp 1538 1715
imp 1762 89
imp 1763 89
all 1764
imp 1765 89
imp 1532 1766
all 1767
= 5 351
imp 1769 89
imp 762 1770
imp 1158 1771
all 1772
all 1773
imp 1755 89
imp 1775 1158
imp 1538 1776
all 1777
s 351
+ 1779 1
= 1780 5
imp 1781 89
all 1782
imp 1783 89
imp 1158 1784
imp 1784 1158
imp 1786 89
imp 1785 1787
imp 1788 89
imp 1538 1789
all 1790
= 352 1779
imp 1792 89
all 1793
imp 1794 89
= 59 1779
imp 1796 89
all 1797
imp 1798 89
= 1 1779
imp 1532 1800
imp 1799 1801
all 1802
imp 1803 89
imp 1795 1804
imp 1805 89
* 5 235
s 1807
+ 1808 1
= 1809 378
imp 1810 89
all 1811
imp 1812 89
+ 383 1807
= 137 1814
imp 1815 89
all 1816
imp 1817 89
imp 1818 89
imp 1813 1819
imp 1820 89
imp 302 1821
imp 371 1822
all 1823
all 1824
imp 367 89
imp 1825 1826
imp 1827 89
imp 1828 89
imp 367 1829
imp 1830 89
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
all 1835
imp 1836 89
all 1837
imp 999 392
all 1839
all 1840
+ 236 1
* 256 5
s 1843
= 1842 1844
imp 1845 89
all 1846
imp 1847 89
* 1 1844
+ 1849 235
= 17 1850
imp 1851 89
all 1852
imp 1853 89
imp 1854 89
imp 1848 1855
imp 1856 89
imp 1857 89
imp 1841 1858
imp 1859 89
imp 1860 89
imp 367 1861
imp 1862 89
imp 1863 89
all 1864
imp 1865 89
imp 1866 89
all 1867
imp 1868 89
imp 1869 89
imp 1176 1870
imp 1871 89
imp 1872 89
imp 1741 1873
imp 1874 89
imp 1875 89
all 1876
imp 1877 89
imp 1878 89
all 1879
imp 1880 89
imp 1466 1881
imp 1881 1466
imp 1883 89
imp 1882 1884
imp 1885 89
= 25 122
imp 1887 89
all 1888
imp 1889 89
= 8 122
imp 1891 89
all 1892
imp 1893 89
imp 1894 1876
imp 1895 89
imp 1896 89
imp 1890 1897
imp 1898 89
imp 1899 89
all 1900
imp 1901 89
imp 1902 89
all 1903
imp 1904 89
imp 1532 1905
imp 1466 1906
imp 1907 89
imp 1886 1908
imp 1909 89
imp 1158 1910
all 1911
s 1779
* 1913 1
= 1914 0
imp 1915 1500
imp 1916 89
imp 1917 89
imp 1915 89
* 1913 122
= 179 1920
imp 1921 89
all 1922
imp 1923 89
= 7 1920
imp 1925 89
all 1926
imp 1927 89
* 1913 137
* 1929 5
+ 605 1930
* 1929 1
+ 51 1932
= 1931 1933
imp 1934 89
all 1935
imp 1936 89
imp 1937 89
all 1938
imp 1939 89
imp 1940 89
imp 1928 1941
imp 1942 89
imp 1943 89
imp 1924 1944
imp 1945 89
* 1913 235
= 179 1947
imp 1948 89
all 1949
imp 1950 89
= 7 1947
imp 1952 89
all 1953
imp 1954 89
* 1913 372
* 1956 5
+ 605 1957
* 1956 1
+ 51 1959
= 1958 1960
imp 1961 89
all 1962
imp 1963 89
imp 1964 89
all 1965
imp 1966 89
imp 1967 89
imp 1955 1968
imp 1969 89
imp 1970 89
imp 1951 1971
imp 1972 89
* 1913 511
* 1974 5
+ 17 1975
* 1974 1
+ 235 1977
= 1976 1978
imp 1979 89
all 1980
imp 1981 89
imp 1982 89
all 1983
imp 1984 89
imp 1985 89
imp 1399 1986
imp 1987 89
imp 1988 89
imp 1445 1986
imp 1990 89
imp 1989 1991
imp 1992 89
all 1993
imp 1994 89
imp 1995 89
all 1996
imp 1997 89
imp 1973 1998
all 1999
all 2000
imp 2001 89
imp 1946 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
imp 2007 89
all 2008
imp 2009 89
imp 2010 89
imp 1919 2011
imp 2012 89
imp 1918 2013
imp 2014 703
imp 703 2014
imp 2016 89
imp 2015 2017
imp 2018 89
all 2019
* 351 235
= 234 2021
imp 2022 89
all 2023
imp 2024 89
= 396 2021
imp 2026 89
all 2027
imp 2028 89
* 235 137
* 351 372
* 2031 5
+ 2030 2032
* 2031 1
+ 51 2034
= 2033 2035
imp 2036 89
all 2037
imp 2038 89
imp 2039 89
all 2040
imp 2041 89
imp 2042 89
imp 2029 2043
imp 2044 89
imp 2045 89
imp 2025 2046
imp 2047 89
= 179 2021
imp 2049 89
all 2050
imp 2051 89
= 7 2021
imp 2053 89
all 2054
imp 2055 89
+ 605 2032
= 2057 2035
imp 2058 89
all 2059
imp 2060 89
imp 2061 89
all 2062
imp 2063 89
imp 2064 89
imp 2056 2065
imp 2066 89
imp 2067 89
imp 2052 2068
imp 2069 89
+ 122 1027
= 1026 2071
imp 2072 89
all 2073
imp 2074 89
imp 2075 89
all 2076
imp 2077 89
imp 2078 809
imp 2070 2079
imp 2048 2080
all 2081
all 2082
all 2083
all 2084
+ 235 1027
= 1211 2086
imp 2087 89
all 2088
imp 2089 89
imp 2090 89
all 2091
imp 2092 89
+ 17 1025
= 2094 1028
imp 2095 89
all 2096
imp 2097 89
imp 2098 89
all 2099
imp 2100 89
imp 2101 89
imp 2093 2102
imp 2103 89
imp 2104 89
imp 2070 2105
imp 2106 89
imp 2107 89
all 2108
imp 2109 89
imp 2110 89
all 2111
imp 2112 89
imp 1353 2113
all 2114
all 2115
* 351 122
= 179 2117
imp 2118 89
all 2119
imp 2120 89
= 7 2117
imp 2122 89
all 2123
imp 2124 89
* 351 137
* 2126 5
+ 605 2127
* 2126 1
+ 51 2129
= 2128 2130
imp 2131 89
all 2132
imp 2133 89
imp 2134 89
all 2135
imp 2136 89
imp 2137 89
imp 2125 2138
imp 2139 89
imp 2140 89
imp 2121 2141
imp 2142 89
* 351 511
* 2144 5
+ 17 2145
* 2144 1
+ 235 2147
= 2146 2148
imp 2149 89
all 2150
imp 2151 89
imp 2152 89
all 2153
imp 2154 89
imp 2155 89
imp 1399 2156
imp 2157 89
imp 2158 89
imp 1445 2156
imp 2160 89
imp 2159 2161
imp 2162 89
all 2163
imp 2164 89
imp 2165 89
all 2166
imp 2167 89
imp 2070 2168
all 2169
all 2170
imp 2171 89
imp 2143 2172
imp 2173 89
imp 2174 89
all 2175
imp 2176 89
imp 2177 89
all 2178
imp 2179 89
imp 2180 1466
imp 1466 2180
imp 2182 89
imp 2181 2183
imp 2184 89
imp 2185 89
imp 2116 2186
imp 2187 89
imp 2188 89
imp 2085 2189
imp 2190 89
imp 1158 2191
all 2192
= 1 1913
imp 2194 89
= 352 122
imp 2196 89
all 2197
imp 2198 89
= 59 137
imp 2200 89
all 2201
imp 2202 89
imp 1532 637
imp 2203 2204
all 2205
imp 2206 89
imp 2199 2207
imp 2208 89
= 122 1154
imp 2210 89
all 2211
imp 2212 89
= 122 1
imp 2214 89
= 122 690
imp 2215 2216
imp 2217 89
imp 1333 2218
imp 2219 89
imp 2220 89
imp 627 2221
imp 2222 89
imp 2223 89
imp 2213 2224
imp 2225 89
imp 2226 89
imp 2209 2227
imp 2228 89
imp 2229 89
all 2230
imp 2231 89
imp 2232 89
all 2233
imp 2234 89
imp 2235 89
all 2236
imp 2237 89
imp 2195 2238
imp 1775 2239
imp 1532 2240
imp 202 2241
imp 2242 1507
imp 2193 2243
imp 2020 2244
imp 1912 2245
all 2246
hyp
spec 2246 1 2248
mp 1912 2249 2248
mp 2020 2250 2248
mp 2193 2251 2248
mp 2242 2252 2248
intro 2253
gen 2254
intro 2255
intro 2256
intro 2257
intro 2258
mp 202 2248 2248
mp 1532 2260 2248
mp 1775 2261 2248
mp 2195 2262 2248
imp 595 1500
imp 2264 89
imp 2265 89
= 179 137
imp 2267 89
all 2268
imp 2269 89
+ 605 859
+ 51 862
= 2271 2272
imp 2273 89
all 2274
imp 2275 89
imp 2276 89
all 2277
imp 2278 89
imp 2279 89
imp 604 2280
imp 2281 89
imp 2282 89
imp 2270 2283
imp 2284 89
= 7 372
imp 2286 89
all 2287
imp 2288 89
* 459 5
+ 605 2290
* 459 1
+ 51 2292
= 2291 2293
imp 2294 89
all 2295
imp 2296 89
imp 2297 89
all 2298
imp 2299 89
imp 2300 89
imp 2289 2301
imp 2302 89
imp 2303 89
imp 1304 2304
imp 2305 89
* 1415 5
+ 17 2307
* 1415 1
+ 235 2309
= 2308 2310
imp 2311 89
all 2312
imp 2313 89
imp 2314 89
all 2315
imp 2316 89
imp 2317 89
imp 1399 2318
imp 2319 89
imp 2320 89
imp 1445 2318
imp 2322 89
imp 2321 2323
imp 2324 89
all 2325
imp 2326 89
imp 2327 89
all 2328
imp 2329 89
imp 2306 2330
all 2331
all 2332
imp 2333 89
imp 2285 2334
imp 2335 89
imp 2336 89
all 2337
imp 2338 89
imp 2339 89
all 2340
imp 2341 89
imp 2342 89
imp 1559 2343
imp 2344 89
imp 2266 2345
imp 594 1500
imp 2347 89
imp 2348 89
imp 594 89
= 7 459
imp 2351 89
all 2352
imp 2353 89
+ 605 1400
+ 51 1402
= 2355 2356
imp 2357 89
all 2358
imp 2359 89
imp 2360 89
all 2361
imp 2362 89
imp 2363 89
imp 2354 2364
imp 2365 89
imp 2366 89
imp 510 2367
imp 2368 89
* 1369 5
+ 17 2370
* 1369 1
+ 235 2372
= 2371 2373
imp 2374 89
all 2375
imp 2376 89
imp 2377 89
all 2378
imp 2379 89
imp 2380 89
imp 1399 2381
imp 2382 89
imp 2383 89
imp 1445 2381
imp 2385 89
imp 2384 2386
imp 2387 89
all 2388
imp 2389 89
imp 2390 89
all 2391
imp 2392 89
imp 2369 2393
all 2394
all 2395
imp 2396 89
imp 1368 2397
imp 2398 89
imp 2399 89
all 2400
imp 2401 89
imp 2402 89
all 2403
imp 2404 89
imp 2405 89
imp 2350 2406
imp 2407 89
imp 2349 2408
= 122 0
imp 2410 1500
imp 2411 89
imp 2412 89
imp 2410 89
= 179 511
imp 2415 89
all 2416
imp 2417 89
= 7 511
imp 2419 89
all 2420
imp 2421 89
+ 605 2307
+ 51 2309
= 2423 2424
imp 2425 89
all 2426
imp 2427 89
imp 2428 89
all 2429
imp 2430 89
imp 2431 89
imp 2422 2432
imp 2433 89
imp 2434 89
imp 2418 2435
imp 2436 89
v n11
* 2438 5
+ 17 2439
* 2438 1
+ 235 2441
= 2440 2442
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
all 2447
imp 2448 89
imp 2449 89
imp 1399 2450
imp 2451 89
imp 2452 89
imp 1445 2450
imp 2454 89
imp 2453 2455
imp 2456 89
all 2457
imp 2458 89
imp 2459 89
all 2460
imp 2461 89
imp 2437 2462
all 2463
all 2464
imp 2465 89
imp 2306 2466
imp 2467 89
imp 2468 89
all 2469
imp 2470 89
imp 2471 89
all 2472
imp 2473 89
imp 2474 89
imp 2414 2475
imp 2476 89
imp 2413 2477
= 1 137
refl 122
law 2480
subst 2479 122 690 2248 2481
= 690 0
imp 2483 89
spec 1509 690 2248
= 0 690
= 425 1139
imp 2487 89
all 2488
imp 2489 89
= 0 1
imp 2491 89
imp 573 2492
spec 199 0 2248
spec 2493 690 2494
imp 573 2490
imp 685 2496
spec 1517 351 2248
spec 2497 1 2498
+ 51 51
= 2500 351
spec 683 51 2248
= 1 2500
= 2500 1
+ 51 0
s 2505
= 2506 203
add0 51
law 2508
refl 2506
law 2510
subst 2507 2505 51 2509 2511
addS 51 0
law 2513
subst 2504 2506 351 2512 2514
refl 2500
law 2516
subst 2503 2500 351 2515 2517
refl 351
law 2519
subst 1755 351 2500 2518 2520
mp 2501 2502 2521
intro 2522
mp 685 2499 2523
imp 557 573
imp 1445 573
all 2526
spec 1522 17 2248
imp 1527 573
imp 685 2529
imp 118 573
imp 627 2531
all 2532
spec 135 51 2248
spec 2533 351 2534
spec 2530 17 2535
mp 685 2536 2523
mp 2199 2248 2248
intro 2538
intro 2539
mp 2208 2248 2540
intro 2541
dne 2542
mp 2199 2537 2543
mp 600 2528 2544
spec 2527 5 2545
spec 2525 1 2546
mp 1333 2547 2248
mp 573 2524 2548
mp 2490 2495 2549
= 1 1139
refl 690
law 2552
subst 2551 690 0 2248 2553
mp 2486 2550 2554
intro 2555
mp 2484 2485 2556
spec 2192 1 2248
mp 1158 2558 2248
mp 2188 2248 2248
intro 2560
intro 2561
mp 2190 2559 2562
intro 2563
dne 2564
mp 2185 2248 2248
intro 2566
intro 2567
mp 2187 2565 2568
intro 2569
dne 2570
mp 2182 2248 2248
intro 2572
intro 2573
mp 2184 2571 2574
intro 2575
dne 2576
mp 1466 2577 2248
mp 2180 2557 2578
subst 1507 690 122 2482 2579
intro 2580
mp 2215 2248 2248
mp 2216 2581 2582
mp 2478 2248 2583
intro 2584
subst 2479 122 1 2248 2481
spec 1509 1 2248
spec 2493 1 2494
mp 573 2588 2548
refl 1
law 2590
subst 680 1 0 2248 2591
mp 2491 2589 2592
intro 2593
mp 202 2587 2594
mp 1466 2595 2248
subst 1507 1 122 2586 2596
mp 2478 2248 2597
intro 2598
mp 2215 2585 2599
intro 2600
dne 2601
intro 2602
spec 1911 1 2248
mp 1158 2604 2248
mp 1886 2248 2248
intro 2606
intro 2607
mp 1909 2605 2608
intro 2609
dne 2610
mp 1883 2248 2248
intro 2612
intro 2613
mp 1885 2611 2614
intro 2615
dne 2616
mp 1881 2617 2248
mp 1466 2603 2618
intro 2619
= 352 137
imp 2621 89
all 2622
imp 2623 89
= 59 235
imp 2625 89
all 2626
imp 2627 89
imp 1532 2479
imp 2628 2629
all 2630
imp 2631 89
imp 2624 2632
imp 2633 89
= 137 1154
imp 2635 89
all 2636
imp 2637 89
imp 999 527
all 2639
all 2640
= 234 1844
imp 2642 89
all 2643
imp 2644 89
+ 1849 137
= 17 2646
imp 2647 89
all 2648
imp 2649 89
imp 2650 89
imp 2645 2651
imp 2652 89
imp 2653 89
imp 2641 2654
imp 2655 89
imp 2656 89
imp 367 2657
imp 2658 89
imp 2659 89
all 2660
imp 2661 89
imp 2662 89
all 2663
imp 2664 89
imp 2665 89
imp 2638 2666
imp 2667 89
imp 2668 89
imp 2634 2669
imp 2670 89
imp 2671 89
all 2672
imp 2673 89
spec 1879 17 2248
imp 1333 89
imp 2213 2676
imp 2677 89
imp 2678 89
imp 2209 2679
imp 2680 89
spec 2672 5 2248
mp 2209 2248 2248
mp 2213 2248 2248
mp 1333 2684 2248
intro 2685
mp 2678 2683 2686
intro 2687
mp 2681 2682 2688
intro 2689
mp 2674 2675 2690
intro 2691
mp 1881 2620 2692
intro 2693
imp 557 1158
imp 1445 1158
all 2696
spec 1337 17 2248
mp 2213 2698 2248
spec 2697 5 2699
spec 2695 1 2700
mp 1333 2701 2248
mp 1158 2694 2702
intro 2703
mp 2217 2248 2248
intro 2705
intro 2706
mp 2219 2248 2707
intro 2708
dne 2709
mp 2217 2704 2710
intro 2711
mp 1333 2248 2248
intro 2713
intro 2714
mp 2219 2248 2715
intro 2716
dne 2717
mp 1333 2712 2718
intro 2719
mp 2220 2248 2248
intro 2721
intro 2722
mp 2222 2248 2723
intro 2724
dne 2725
mp 2220 2720 2726
intro 2727
mp 627 2248 2248
intro 2729
intro 2730
mp 2222 2248 2731
intro 2732
dne 2733
mp 627 2728 2734
intro 2735
mp 2223 2248 2248
intro 2737
intro 2738
mp 2225 2248 2739
intro 2740
dne 2741
mp 2223 2736 2742
intro 2743
intro 2684
intro 2745
mp 2225 2248 2746
intro 2747
dne 2748
mp 2213 2744 2749
intro 2750
mp 2226 2248 2248
intro 2752
intro 2753
mp 2228 2248 2754
intro 2755
dne 2756
mp 2226 2751 2757
intro 2758
intro 2683
intro 2760
mp 2228 2248 2761
intro 2762
dne 2763
mp 2209 2759 2764
intro 2765
mp 2229 2766 2248
mp 2478 2248 2767
intro 2768
gen 2769
mp 2231 2248 2770
intro 2771
dne 2772
mp 2409 2248 2773
intro 2774
gen 2775
mp 2234 2248 2776
intro 2777
dne 2778
mp 2346 2248 2779
intro 2780
gen 2781
mp 2237 2263 2782
intro 2783
dne 2784
mp 1507 2248 2785
intro 2786
* 1913 51
= 2788 1
subst 680 1 1913 2248 2591
+ 51 2500
+ 51 2791
= 1913 1
+ 2791 51
= 2794 1
+ 2500 51
+ 51 2796
= 2797 425
+ 2500 1
+ 51 425
= 2799 2800
+ 51 5
+ 2802 1
+ 51 8
= 2803 2804
all 2805
spec 23 51 2248
spec 2806 51 2807
spec 2801 51 2808
refl 2797
law 2810
subst 2798 2796 2791 2809 2811
+ 2791 1
+ 51 2799
= 2813 2814
spec 2806 2500 2807
spec 2815 51 2816
subst 2795 2797 2792 2812 2817
s 2791
= 1 2794
+ 2791 0
s 2821
= 2822 203
add0 2791
law 2824
refl 2822
law 2826
subst 2823 2821 2791 2825 2827
addS 2791 0
law 2829
subst 2795 2822 2819 2828 2830
refl 2794
law 2832
subst 2820 2794 2819 2831 2833
= 1913 203
= 1779 1
s 2500
= 1 2796
= 2796 1
+ 2500 0
s 2840
= 2841 203
add0 2500
law 2843
refl 2841
law 2845
subst 2842 2840 2500 2844 2846
addS 2500 0
law 2848
subst 2839 2841 2837 2847 2849
refl 2796
law 2851
subst 2838 2796 2837 2850 2852
= 1779 203
refl 1779
law 2855
subst 2854 351 2500 2518 2856
subst 2836 2837 2796 2853 2857
subst 2836 2796 2791 2809 2858
refl 1913
law 2860
subst 2835 1779 2791 2859 2861
subst 2793 2819 2794 2834 2862
subst 2793 2794 2792 2818 2863
subst 2194 1913 2792 2864 2861
* 2792 51
= 2866 1
* 2791 51
+ 1582 2868
= 2869 1
+ 51 2868
= 2871 425
= 2868 1
* 2500 51
+ 1582 2874
= 2875 1
+ 51 2874
= 2877 425
= 2874 1
+ 1582 1582
= 2880 1
+ 51 1582
= 2882 425
spec 56 51 2248
refl 2882
law 2885
subst 2883 1582 51 2884 2886
+ 1 1582
= 2880 2888
refl 2880
law 2890
subst 2889 1582 51 2884 2891
subst 2881 2882 2500 2887 2892
* 2500 1
+ 55 55
= 2894 2895
* 2802 1
+ 55 59
= 2897 2898
all 2899
spec 80 51 2248
spec 2900 51 2901
spec 2896 51 2902
subst 2879 2880 2500 2893 2903
refl 2877
law 2905
subst 2878 2874 2500 2904 2906
+ 1 2874
= 2875 2908
refl 2875
law 2910
subst 2909 1582 51 2884 2911
subst 2876 2877 2791 2907 2912
* 2791 1
+ 55 2894
= 2914 2915
spec 2900 2500 2901
spec 2916 51 2917
subst 2873 2875 2791 2913 2918
refl 2871
law 2920
subst 2872 2868 2791 2919 2921
+ 1 2868
= 2869 2923
refl 2869
law 2925
subst 2924 1582 51 2884 2926
subst 2870 2871 2792 2922 2927
* 2792 1
+ 55 2914
= 2929 2930
spec 2900 2791 2901
spec 2931 51 2932
subst 2867 2869 2792 2928 2933
= 2788 52
refl 2788
law 2936
subst 2935 1913 2792 2864 2937
subst 2789 2866 2792 2934 2938
subst 2789 2792 1913 2865 2939
subst 2789 1913 1 2790 2940
= 51 0
imp 2942 89
= 51 51
imp 2943 2944
= 2788 0
imp 2946 1500
imp 2947 89
imp 2948 89
imp 2946 89
= 179 2788
imp 2951 89
all 2952
imp 2953 89
= 7 2788
imp 2955 89
all 2956
imp 2957 89
* 2788 5
+ 605 2959
* 2788 1
+ 51 2961
= 2960 2962
imp 2963 89
all 2964
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
imp 2969 89
imp 2958 2970
imp 2971 89
imp 2972 89
imp 2954 2973
imp 2974 89
+ 17 2959
+ 235 2961
= 2976 2977
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
imp 1399 2985
imp 2986 89
imp 2987 89
imp 1445 2985
imp 2989 89
imp 2988 2990
imp 2991 89
all 2992
imp 2993 89
imp 2994 89
all 2995
imp 2996 89
imp 2975 2997
all 2998
all 2999
imp 3000 89
imp 2975 3001
imp 3002 89
imp 3003 89
all 3004
imp 3005 89
imp 3006 89
all 3007
imp 3008 89
imp 3009 89
imp 2950 3010
imp 3011 89
imp 2949 3012
imp 3013 2945
imp 2945 3013
imp 3015 89
imp 3014 3016
spec 2019 51 2248
mp 3015 2248 2248
intro 3019
intro 3020
mp 3017 3018 3021
intro 3022
dne 3023
refl 51
law 3025
intro 3026
mp 2945 3024 3027
subst 1507 2788 1 2941 3028
mp 1507 2248 3029
intro 3030
mp 2195 2787 3031
intro 3032
dne 3033
mp 1507 2248 3034
intro 3035
subst 680 1 351 2248 2591
= 179 351
imp 3038 89
all 3039
imp 3040 89
+ 605 1139
+ 51 690
= 3042 3043
imp 3044 89
all 3045
imp 3046 89
imp 3047 89
all 3048
imp 3049 89
imp 3050 89
imp 689 3051
imp 3052 89
imp 3053 89
imp 3041 3054
imp 3055 89
+ 17 1139
+ 235 690
= 3057 3058
imp 3059 89
all 3060
imp 3061 89
imp 3062 89
all 3063
imp 3064 89
imp 3065 89
imp 1399 3066
imp 3067 89
imp 3068 89
imp 1445 3066
imp 3070 89
imp 3069 3071
imp 3072 89
all 3073
imp 3074 89
imp 3075 89
all 3076
imp 3077 89
imp 3056 3078
all 3079
all 3080
imp 3081 89
imp 3056 3082
imp 3083 89
imp 3084 89
all 3085
imp 3086 89
imp 3087 89
all 3088
imp 3089 89
imp 679 89
spec 1509 351 2248
= 0 351
spec 2493 351 2494
mp 685 3094 2523
subst 1755 351 0 2248 2520
mp 3093 3095 3096
intro 3097
mp 3091 3092 3098
= 51 1154
imp 3100 89
all 3101
imp 3102 89
* 351 51
= 3104 1
= 3104 52
refl 3104
law 3107
subst 3106 351 2500 2518 3108
subst 3105 2874 2500 2904 3109
subst 3105 2500 351 2521 3110
= 179 51
imp 3112 89
all 3113
imp 3114 89
= 7 51
imp 3116 89
all 3117
imp 3118 89
+ 605 353
+ 51 55
= 3120 3121
imp 3122 89
all 3123
imp 3124 89
imp 3125 89
all 3126
imp 3127 89
imp 3128 89
imp 3119 3129
imp 3130 89
imp 3131 89
imp 3115 3132
imp 3133 89
+ 17 353
+ 235 55
= 3135 3136
imp 3137 89
all 3138
imp 3139 89
imp 3140 89
all 3141
imp 3142 89
imp 3143 89
imp 1399 3144
imp 3145 89
imp 3146 89
imp 1445 3144
imp 3148 89
imp 3147 3149
imp 3150 89
all 3151
imp 3152 89
imp 3153 89
all 3154
imp 3155 89
imp 3134 3156
all 3157
all 3158
imp 3159 89
imp 3134 3160
imp 3161 89
imp 3162 89
all 3163
imp 3164 89
imp 3165 89
all 3166
imp 3167 89
= 179 3104
imp 3169 89
all 3170
imp 3171 89
= 7 3104
imp 3173 89
all 3174
imp 3175 89
* 3104 5
+ 605 3177
* 3104 1
+ 51 3179
= 3178 3180
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
all 3185
imp 3186 89
imp 3187 89
imp 3176 3188
imp 3189 89
imp 3190 89
imp 3172 3191
imp 3192 89
+ 17 3177
+ 235 3179
= 3194 3195
imp 3196 89
all 3197
imp 3198 89
imp 3199 89
all 3200
imp 3201 89
imp 3202 89
imp 1399 3203
imp 3204 89
imp 3205 89
imp 1445 3203
imp 3207 89
imp 3206 3208
imp 3209 89
all 3210
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
imp 3193 3215
all 3216
all 3217
imp 3218 89
imp 3193 3219
imp 3220 89
imp 3221 89
all 3222
imp 3223 89
imp 3224 89
all 3225
imp 3226 89
imp 3227 3168
imp 3168 3227
imp 3229 89
imp 3228 3230
+ 122 353
= 3232 3136
imp 3233 89
all 3234
imp 3235 89
imp 3236 89
all 3237
imp 3238 89
+ 137 55
= 3135 3240
imp 3241 89
all 3242
imp 3243 89
imp 3244 89
all 3245
imp 3246 89
imp 3247 89
imp 3239 3248
imp 3249 89
imp 3250 89
imp 3193 3251
imp 3252 89
imp 3253 89
all 3254
imp 3255 89
imp 3256 89
all 3257
imp 3258 89
imp 3134 3259
all 3260
all 3261
imp 3231 89
imp 3263 89
imp 3262 3264
= 234 3104
imp 3266 89
all 3267
imp 3268 89
= 396 3104
imp 3270 89
all 3271
imp 3272 89
+ 2030 3177
= 3274 3180
imp 3275 89
all 3276
imp 3277 89
imp 3278 89
all 3279
imp 3280 89
imp 3281 89
imp 3273 3282
imp 3283 89
imp 3284 89
imp 3269 3285
imp 3286 89
+ 235 353
+ 122 55
= 3288 3289
imp 3290 89
all 3291
imp 3292 89
imp 3293 89
all 3294
imp 3295 89
imp 3296 809
imp 3193 3297
imp 3287 3298
all 3299
all 3300
all 3301
all 3302
imp 3265 89
imp 3304 89
imp 3303 3305
spec 2192 51 2248
mp 3103 3307 2248
mp 3304 2248 2248
intro 3309
intro 3310
mp 3306 3308 3311
intro 3312
dne 3313
mp 3263 2248 2248
intro 3315
intro 3316
mp 3265 3314 3317
intro 3318
dne 3319
mp 3229 2248 2248
intro 3321
intro 3322
mp 3231 3320 3323
intro 3324
dne 3325
= 352 1844
imp 3327 89
all 3328
imp 3329 89
+ 1849 51
= 17 3331
imp 3332 89
all 3333
imp 3334 89
imp 3335 89
imp 3330 3336
imp 3337 89
imp 3338 89
imp 1841 3339
imp 3340 89
imp 3341 89
imp 367 3342
imp 3343 89
imp 3344 89
all 3345
imp 3346 89
imp 3347 89
all 3348
imp 3349 89
imp 3350 89
imp 1176 3351
imp 3352 89
imp 3353 89
imp 1741 3354
imp 3355 89
imp 3356 89
all 3357
imp 3358 89
imp 3359 89
all 3360
imp 3361 89
imp 3168 3362
imp 3362 3168
imp 3364 89
imp 3363 3365
imp 3366 89
imp 2944 89
= 25 51
imp 3369 89
all 3370
imp 3371 89
= 8 51
imp 3373 89
all 3374
imp 3375 89
imp 3376 3357
imp 3377 89
imp 3378 89
imp 3372 3379
imp 3380 89
imp 3381 89
all 3382
imp 3383 89
imp 3384 89
all 3385
imp 3386 89
imp 3368 3387
imp 3168 3388
imp 3389 89
imp 3367 3390
spec 1911 51 2248
mp 3103 3392 2248
mp 3367 2248 2248
intro 3394
intro 3395
mp 3391 3393 3396
intro 3397
dne 3398
mp 3364 2248 2248
intro 3400
intro 3401
mp 3366 3399 3402
intro 3403
dne 3404
mp 3362 3405 2248
intro 3406
= 1779 1154
imp 3408 89
all 3409
imp 3410 89
* 5 1779
s 3412
+ 3413 1
= 3414 378
imp 3415 89
all 3416
imp 3417 89
+ 383 3412
= 137 3419
imp 3420 89
all 3421
imp 3422 89
imp 3423 89
imp 3418 3424
imp 3425 89
imp 302 3426
imp 999 3427
all 3428
all 3429
imp 3430 3339
imp 3431 89
imp 3432 89
imp 367 3433
imp 3434 89
imp 3435 89
all 3436
imp 3437 89
imp 3438 89
all 3439
imp 3440 89
imp 3441 89
imp 3411 3442
imp 3443 89
imp 3444 89
imp 1806 3445
imp 3446 89
imp 3447 89
all 3448
imp 3449 89
spec 3360 1779 2248
imp 371 3427
all 3452
all 3453
imp 3454 1826
imp 3455 89
imp 3456 89
imp 367 3457
imp 3458 89
imp 3459 89
all 3460
imp 3461 89
imp 3462 89
all 3463
imp 3464 89
imp 3465 89
imp 3411 3466
imp 3467 89
imp 3468 89
imp 1806 3469
imp 3470 89
spec 3448 0 2248
mp 1806 2248 2248
+ 3104 51
= 1779 3474
spec 3409 51 2248
= 1 3474
= 3474 1
+ 1 51
= 3474 3479
refl 3474
law 3481
subst 3480 3104 2500 3110 3482
subst 3478 2796 2791 2809 3483
subst 3477 3474 2791 3484 3482
subst 2836 2791 3474 3485 2859
mp 3475 3476 3486
intro 3487
mp 3411 2248 3488
spec 1837 1779 2248
mp 3465 3489 3490
intro 3491
mp 3468 3473 3492
intro 3493
mp 3471 3472 3494
intro 3495
mp 3450 3451 3496
intro 3497
mp 3362 3407 3498
intro 3499
* 351 0
+ 3501 51
= 51 3502
spec 3101 0 2248
= 1 3502
= 3502 1
+ 0 51
spec 3 51 2248
= 3502 3479
= 3501 1
* 2500 0
mul0 2500
law 3512
* 1 0
= 3501 3514
refl 3501
law 3516
subst 3515 351 2500 2518 3517
subst 3510 3511 0 3513 3518
refl 3502
law 3520
subst 3509 3501 0 3519 3521
subst 3506 3507 51 3508 3522
subst 3505 3502 51 3523 3521
mp 3503 3504 3524
intro 3525
mp 3103 3500 3526
mp 3168 3326 3527
subst 1466 3104 351 3111 3528
intro 3529
mp 3103 3530 3526
mp 3090 3099 3531
subst 1507 351 1 3037 3532
mp 1507 2248 3533
intro 3534
mp 1775 3036 3535
intro 3536
dne 3537
mp 1507 2248 3538
intro 3539
subst 680 1 51 2248 2591
spec 1509 51 2248
= 0 51
= 425 51
imp 3544 89
all 3545
imp 3546 89
spec 2493 51 2494
spec 429 0 2248
mp 3547 3548 3549
subst 421 51 0 2248 3026
mp 3543 3550 3551
intro 3552
mp 2943 3542 3553
mp 3168 3554 3527
subst 1507 51 1 3541 3555
mp 1507 2248 3556
intro 3557
mp 1532 3540 3558
intro 3559
dne 3560
mp 1507 2248 3561
intro 3562
* 1913 0
= 3564 1
* 2792 0
mul0 2792
law 3567
= 3564 3514
refl 3564
law 3570
subst 3569 1913 2792 2864 3571
subst 3565 3566 0 3568 3572
subst 3565 0 1 2592 3573
= 0 0
imp 3575 89
imp 3576 3543
= 3564 0
imp 3578 1500
imp 3579 89
imp 3580 89
imp 3578 89
= 179 3564
imp 3583 89
all 3584
imp 3585 89
= 7 3564
imp 3587 89
all 3588
imp 3589 89
* 3564 5
+ 605 3591
* 3564 1
+ 51 3593
= 3592 3594
imp 3595 89
all 3596
imp 3597 89
imp 3598 89
all 3599
imp 3600 89
imp 3601 89
imp 3590 3602
imp 3603 89
imp 3604 89
imp 3586 3605
imp 3606 89
+ 17 3591
+ 235 3593
= 3608 3609
imp 3610 89
all 3611
imp 3612 89
imp 3613 89
all 3614
imp 3615 89
imp 3616 89
imp 1399 3617
imp 3618 89
imp 3619 89
imp 1445 3617
imp 3621 89
imp 3620 3622
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
all 3627
imp 3628 89
imp 3607 3629
all 3630
all 3631
imp 3632 89
imp 3607 3633
imp 3634 89
imp 3635 89
all 3636
imp 3637 89
imp 3638 89
all 3639
imp 3640 89
imp 3641 89
imp 3582 3642
imp 3643 89
imp 3581 3644
imp 3645 3577
imp 3577 3645
imp 3647 89
imp 3646 3648
spec 2019 0 2248
mp 3647 2248 2248
intro 3651
intro 3652
mp 3649 3650 3653
intro 3654
dne 3655
refl 0
law 3657
mp 3575 2248 3658
intro 3659
dne 3660
intro 3661
mp 3577 3656 3662
subst 1507 3564 1 3574 3663
mp 1507 2248 3664
intro 3665
mp 202 3563 3666
intro 3667
dne 3668
intro 3669
intro 3670
intro 3671
intro 3672
gen 3673
mp 2247 2259 3674
intro 3675
= 51 360
imp 3677 89
all 3678
imp 3679 89
imp 3680 89
imp 358 3681
imp 3682 89
= 51 295
imp 3684 89
all 3685
imp 3686 89
imp 3687 89
imp 293 3688
imp 3689 89
* 5 137
s 3691
+ 3692 1
= 3693 378
imp 3694 89
all 3695
imp 3696 89
+ 383 3691
= 51 3698
imp 3699 89
all 3700
imp 3701 89
imp 3702 89
imp 3697 3703
imp 3704 89
imp 3690 3705
imp 371 3706
all 3707
all 3708
imp 3683 89
imp 3709 3710
imp 3711 89
imp 3712 89
imp 3683 3713
imp 3714 89
imp 3715 89
all 3716
imp 3717 89
spec 1835 51 2248
s 1582
= 352 3720
imp 3721 89
all 3722
imp 3723 89
* 1 3720
+ 3725 51
= 51 3726
imp 3727 89
all 3728
imp 3729 89
imp 3730 89
imp 3724 3731
imp 3732 89
* 178 51
s 3734
= 7 3735
imp 3736 89
all 3737
imp 3738 89
* 1 3735
+ 3740 5
= 51 3741
imp 3742 89
all 3743
imp 3744 89
imp 3745 89
imp 3739 3746
imp 3747 89
* 5 122
s 3749
+ 3750 1
* 376 51
s 3752
= 3751 3753
imp 3754 89
all 3755
imp 3756 89
* 1 3753
+ 3758 3749
= 51 3759
imp 3760 89
all 3761
imp 3762 89
imp 3763 89
imp 3757 3764
imp 3765 89
imp 3748 3766
imp 371 3767
all 3768
all 3769
imp 3733 89
imp 3770 3771
imp 3772 89
imp 3773 89
imp 3733 3774
imp 3775 89
spec 3716 51 2248
+ 351 0
= 3778 3720
spec 3722 0 2248
= 3778 1
= 1 3720
= 3720 1
= 3720 203
refl 3720
law 3785
subst 3784 1582 51 2884 3786
subst 3783 351 2500 2518 3787
subst 3782 3720 2500 3788 3786
+ 1 0
= 3778 3790
refl 3778
law 3792
subst 3791 351 2500 2518 3793
subst 3781 2840 2500 2844 3794
subst 3781 2500 3720 3789 3795
mp 3779 3780 3796
intro 3797
mp 3724 2248 3798
* 0 3720
+ 3800 51
= 51 3801
spec 3728 0 2248
= 1 3801
= 3801 1
= 3801 3479
= 3800 1
* 0 2500
spec 49 2500 2248
= 3800 48
refl 3800
law 3811
subst 3810 3720 2500 3788 3812
subst 3807 3808 0 3809 3813
refl 3801
law 3815
subst 3806 3800 0 3814 3816
subst 3805 3507 51 3508 3817
subst 3804 3801 51 3818 3816
mp 3802 3803 3819
intro 3820
mp 3730 3799 3821
intro 3822
mp 3733 2248 3823
= 179 17
imp 3825 89
all 3826
imp 3827 89
spec 191 5 2248
= 2 17
imp 3830 89
all 3831
imp 3832 89
= 396 0
imp 3834 89
all 3835
imp 3836 89
= 396 5
imp 3838 89
all 3839
imp 3840 89
imp 107 3841
imp 3837 3842
= 234 17
imp 3844 89
all 3845
imp 3846 89
= 234 5
imp 3848 89
all 3849
imp 3850 89
imp 118 3851
imp 3847 3852
all 3853
spec 135 6 2248
spec 3854 0 3855
spec 3843 5 3856
mp 371 3857 2248
spec 107 5 2248
mp 3833 3858 3859
mp 3828 3829 3860
intro 3861
dne 3862
intro 3863
intro 3864
gen 3865
gen 3866
mp 3770 2248 3867
mp 3733 3868 3823
intro 3869
mp 3773 3824 3870
intro 3871
mp 3776 3777 3872
intro 3873
mp 3718 3719 3874
intro 3875
gen 3876
mp 1838 3676 3877
intro 3878
imp 1799 89
imp 1538 3880
imp 3881 89
imp 3882 89
all 3883
= 1779 51
imp 3885 89
spec 1767 1779 2248
= 51 1779
= 51 1
imp 3889 89
imp 1527 3890
spec 199 51 2248
spec 3891 1779 3892
+ 351 51
= 3894 1779
spec 1793 51 2248
= 3894 1
subst 1800 1779 2791 2859 2856
= 3894 3479
refl 3894
law 3900
subst 3899 351 2500 2518 3901
subst 3897 2796 2791 2809 3902
subst 3897 2791 1779 3898 3903
mp 3895 3896 3904
intro 3905
mp 1795 3893 3906
subst 1800 1779 51 2248 2856
mp 3888 3907 3908
intro 3909
mp 3886 3887 3910
= 8 1779
imp 3912 89
all 3913
imp 3914 89
spec 224 1 2248
spec 223 1779 3916
= 1779 0
imp 3918 89
spec 856 1 2248
spec 855 1779 3920
mp 1799 3921 2248
= 0 1779
= 425 1779
imp 3924 89
all 3925
imp 3926 89
spec 2493 1779 2494
+ 51 351
= 3929 1779
spec 3925 351 2248
= 3929 1
= 3929 425
refl 3929
law 3934
subst 3933 351 2500 2518 3935
subst 3932 2791 1779 3898 3936
mp 3930 3931 3937
intro 3938
mp 3927 3928 3939
subst 1800 1779 0 2248 2856
mp 3923 3940 3941
intro 3942
mp 3919 3922 3943
mp 3915 3917 3944
spec 1790 1 2248
mp 1538 3946 2248
mp 1785 2248 2248
intro 3948
intro 3949
mp 1788 3947 3950
intro 3951
dne 3952
spec 1179 1 2248
spec 1178 1779 3954
mp 3411 3955 3488
mp 1799 3956 2248
mp 1158 3953 3957
mp 1784 3945 3958
subst 1538 1 1779 3959 2248
intro 3960
mp 1799 2248 2248
intro 3962
intro 3963
mp 3881 2248 3964
intro 3965
dne 3966
mp 1799 3961 3967
intro 3968
mp 1538 2248 2248
intro 3970
intro 3971
mp 3881 2248 3972
intro 3973
dne 3974
mp 1538 3969 3975
intro 3976
mp 3882 3977 2248
mp 1806 2248 3978
intro 3979
gen 3980
mp 3884 3911 3981
intro 3982
dne 3983
mp 1806 3879 3984
intro 3985
= 351 1
imp 3987 89
imp 3988 1784
imp 1527 3989
spec 220 351 2248
spec 3990 1 3991
mp 1527 2248 2248
intro 3993
intro 3994
mp 1537 2248 3995
intro 3996
dne 3997
mp 1527 3992 3998
spec 1773 1 2248
spec 1772 1 4000
mp 1158 4001 2248
spec 92 1 2248
mp 92 4002 4003
subst 1755 351 1 2248 2520
mp 1755 4004 4005
intro 4006
mp 3988 3999 4007
intro 4008
mp 1785 2248 4009
spec 1777 1 2248
mp 1538 4011 2248
imp 1784 3988
spec 199 351 2248
spec 4013 1 4014
mp 1784 4015 2248
mp 3987 4016 3037
intro 4017
mp 1775 4012 4018
intro 4019
mp 1786 4010 4020
intro 4021
intro 4022
gen 4023
mp 1791 3986 4024
intro 4025
spec 1163 1 2248
mp 1159 2248 2248
intro 4028
intro 4029
mp 1162 4027 4030
intro 4031
dne 4032
= 351 51
imp 4034 89
mp 1535 2248 2248
intro 4036
intro 4037
mp 1537 2248 4038
intro 4039
dne 4040
spec 1534 351 4041
spec 720 1 2248
mp 716 2248 2248
intro 4044
intro 4045
mp 719 4043 4046
intro 4047
dne 4048
mp 711 4049 2248
mp 715 4042 4050
= 51 351
spec 3891 351 3892
mp 1750 2248 2248
intro 4054
intro 4055
mp 1760 2248 4056
intro 4057
dne 4058
mp 1750 4053 4059
subst 1755 351 51 2248 2520
mp 4052 4060 4061
intro 4062
mp 4035 4051 4063
subst 1755 351 1 4064 2520
mp 1755 2248 4065
intro 4066
mp 1130 4033 4067
intro 4068
intro 4069
gen 4070
mp 1778 4026 4071
intro 4072
spec 1166 1 2248
mp 1158 4074 2248
subst 1531 5 351 2248 2248
mp 715 4075 4076
intro 4077
intro 4078
intro 4079
gen 4080
gen 4081
mp 1774 4073 4082
intro 4083
imp 229 1767
all 4085
all 4086
= 7 6
imp 4088 89
all 4089
imp 4090 89
= 7 178
imp 4092 89
all 4093
imp 4094 89
imp 4095 1767
spec 4086 203 2248
spec 4096 1 4097
spec 102 203 2248
mp 4091 4098 4099
gen 4100
intro 4101
all 4096
imp 4086 4103
all 4104
= 7 0
imp 4106 89
all 4107
imp 4108 89
imp 4109 1767
all 4110
ind 4086
spec 191 1 2248
imp 107 196
imp 371 4114
= 396 17
imp 4116 89
all 4117
imp 4118 89
imp 118 3841
imp 4119 4120
all 4121
spec 135 203 2248
spec 4122 0 4123
spec 4115 1 4124
mp 4109 4125 2248
spec 107 1 2248
mp 107 4126 4127
mp 190 4113 4128
intro 4129
dne 4130
intro 4131
gen 4132
mp 4111 4112 4133
spec 1574 1 2248
imp 3890 1527
imp 573 4136
spec 220 51 2248
spec 4137 1 4138
imp 2492 573
imp 107 4140
spec 220 0 2248
spec 4141 1 4142
mp 107 4143 4127
subst 201 0 1 2248 3658
mp 201 2248 4145
intro 4146
mp 2492 4144 4147
mp 573 4139 4148
subst 421 51 1 2248 3026
mp 421 2248 4150
intro 4151
mp 3890 4149 4152
mp 1527 4135 4153
mp 1539 4154 2248
imp 1538 1732
imp 4156 89
imp 4157 89
all 4158
imp 4159 89
imp 579 1767
spec 4161 1 2248
mp 229 4162 2248
spec 3891 1 3892
mp 1527 4164 2248
mp 3889 4165 3541
intro 4166
mp 1532 4163 4167
imp 2203 89
imp 1538 4169
imp 4170 89
imp 4171 89
all 4172
imp 4173 89
spec 4172 1 2248
imp 739 762
imp 1084 4176
spec 1171 1 2248
spec 1170 5 4178
spec 4177 17 4179
mp 1531 4180 2248
mp 1084 4181 2248
mp 1731 3970 4182
intro 4183
mp 4157 4175 4184
intro 4185
intro 4186
mp 1531 2248 2248
intro 4188
intro 4189
mp 1762 2248 4190
intro 4191
dne 4192
mp 1531 4187 4193
intro 4194
mp 1762 2248 3972
intro 4196
dne 4197
mp 1538 4195 4198
intro 4199
mp 1763 4200 2248
mp 4174 2248 4201
intro 4202
gen 4203
mp 1765 4168 4204
intro 4205
dne 4206
intro 4207
mp 229 2248 2248
intro 4209
intro 4210
mp 1565 2248 4211
intro 4212
dne 4213
mp 229 4208 4214
intro 4215
mp 1565 2248 3995
intro 4217
dne 4218
mp 1527 4216 4219
intro 4220
mp 1566 2248 2248
intro 4222
intro 4223
mp 1568 2248 4224
intro 4225
dne 4226
mp 1566 4221 4227
intro 4228
mp 1568 2248 4190
intro 4230
dne 4231
mp 1531 4229 4232
intro 4233
mp 1569 4234 2248
mp 4160 2248 4235
intro 4236
gen 4237
mp 1571 4155 4238
intro 4239
dne 4240
mp 1766 2248 4241
intro 4242
imp 92 89
imp 1538 4244
imp 4245 89
spec 1764 1 2248
mp 92 3970 4003
intro 4248
mp 4246 4247 4249
intro 4250
mp 1766 2248 4251
intro 4252
mp 1539 4243 4253
intro 4254
dne 4255
mp 1766 2248 4256
intro 4257
imp 1761 1165
imp 4259 89
spec 1764 351 2248
mp 1761 2248 2248
spec 97 351 2248
subst 715 0 1 2592 4263
mp 715 4262 4264
intro 4265
mp 4260 4261 4266
intro 4267
mp 1766 2248 4268
intro 4269
mp 202 4258 4270
intro 4271
dne 4272
intro 4273
intro 4274
imp 604 1767
spec 4276 1 2248
imp 131 196
imp 933 4278
spec 4122 5 4123
spec 4279 17 4280
mp 229 4281 2248
= 396 6
imp 4283 89
all 4284
imp 4285 89
imp 4286 131
spec 677 5 2248
spec 4287 17 4288
mp 260 4289 2248
mp 1890 4282 4290
mp 579 4277 4291
intro 4292
gen 4293
mp 4086 4275 4294
intro 4295
gen 4296
intro 4297
gen 4298
mp 4105 4134 4299
mp 4087 4102 4300
mp 1768 4084 4301
intro 4302
imp 1754 89
imp 3376 4304
imp 1527 4305
all 4306
* 351 351
= 1780 4308
imp 4309 89
all 4310
imp 4311 89
= 1780 1597
imp 4313 89
all 4314
imp 4315 89
imp 214 4304
imp 1527 4317
all 4318
imp 4319 1761
imp 4316 4320
imp 1750 4321
spec 1745 351 2248
spec 4322 51 4323
= 3778 351
spec 1748 0 2248
subst 3781 2500 351 2521 3795
mp 4325 4326 4327
intro 4328
mp 1750 4324 4329
+ 1779 51
= 4331 4308
spec 4310 51 2248
= 4331 1
= 1 4308
= 4308 1
* 2500 2500
= 4337 1
+ 2500 2500
spec 2801 2500 2808
* 51 2500
+ 4341 4341
= 4342 1
+ 2500 4341
= 4344 2799
= 4341 1
* 51 425
+ 1582 55
= 4347 4348
* 51 8
+ 353 55
= 4350 4351
all 4352
spec 74 51 2248
spec 4353 51 4354
spec 4349 51 4355
subst 4346 2880 2500 2893 4356
refl 4344
law 4358
subst 4345 4341 2500 4357 4359
+ 1 4341
= 4342 4361
refl 4342
law 4363
subst 4362 4341 2500 4357 4364
subst 4343 4344 4339 4360 4365
spec 2896 2500 2902
subst 4338 4342 4339 4366 4367
subst 4338 4339 2792 4340 4368
* 2500 351
= 4370 2894
refl 4370
law 4372
subst 4371 351 2500 2518 4373
* 1 351
= 4308 4375
refl 4308
law 4377
subst 4376 351 2500 2518 4378
subst 4336 4370 4337 4374 4379
subst 4336 4337 2792 4369 4380
subst 4335 4308 2792 4381 4378
= 4331 3479
refl 4331
law 4384
subst 4383 1779 2791 2859 4385
subst 4334 2794 2792 2818 4386
subst 4334 2792 4308 4382 4387
mp 4332 4333 4388
intro 4389
mp 4312 4330 4390
= 352 51
imp 4392 89
all 4393
imp 4394 89
spec 191 51 2248
imp 118 1527
imp 1656 4397
all 4398
spec 135 351 2248
spec 4399 1 4400
spec 4398 51 4401
mp 1527 4402 2248
mp 3376 4403 2248
mp 4395 4396 4404
intro 4405
intro 4406
intro 4407
gen 4408
mp 4307 4391 4409
mp 1761 4303 4410
intro 4411
= 1603 137
imp 4413 89
all 4414
imp 4415 89
= 234 1597
imp 4417 89
all 4418
imp 4419 89
imp 4420 89
imp 4416 4421
imp 4422 89
imp 4423 118
all 4424
imp 4425 1732
imp 1527 4426
all 4427
imp 4428 89
imp 1656 4429
imp 4430 89
imp 1741 4431
imp 4431 1741
imp 4433 89
imp 4432 4434
spec 1726 5 2248
mp 4433 2248 2248
intro 4437
intro 4438
mp 4435 4436 4439
intro 4440
dne 4441
mp 1656 2248 2248
imp 1894 4169
imp 1527 4444
spec 4445 1 2248
mp 1527 4446 2248
imp 3841 89
imp 4448 1894
spec 1592 5 2248
spec 4449 1 4450
imp 4423 89
all 4452
spec 1644 17 2248
= 234 137
imp 4455 89
all 4456
imp 4457 89
spec 191 122 2248
* 256 256
+ 4460 1
= 4461 137
imp 4462 89
all 4463
imp 4464 89
= 234 4460
imp 4466 89
all 4467
imp 4468 89
* 233 233
= 1842 4470
imp 4471 89
all 4472
imp 4473 89
+ 4470 1
= 4475 5
imp 4476 89
all 4477
imp 4478 89
= 1842 5
imp 4480 89
all 4481
imp 4482 89
imp 4479 4483
imp 4474 4484
+ 454 1
= 4486 17
imp 4487 89
all 4488
imp 4489 89
= 4486 5
imp 4491 89
all 4492
imp 4493 89
imp 118 4494
imp 4490 4495
all 4496
* 178 178
spec 135 256 2248
spec 4497 4498 4499
spec 4485 122 4500
mp 4469 4501 2248
= 4461 1594
imp 4503 89
all 4504
imp 4505 89
= 4475 1692
imp 4507 89
all 4508
imp 4509 89
= 1693 5
imp 4511 89
all 4512
imp 4513 89
imp 4514 4479
imp 4510 4515
* 236 236
+ 4517 1
= 4518 17
imp 4519 89
all 4520
imp 4521 89
= 4518 5
imp 4523 89
all 4524
imp 4525 89
imp 118 4526
imp 4522 4527
all 4528
* 1 1
spec 135 4498 2248
spec 4529 4530 4531
spec 4516 122 4532
= 4475 69
imp 4534 89
all 4535
imp 4536 89
imp 3851 4537
imp 3847 4538
= 1842 122
imp 4540 89
all 4541
imp 4542 89
* 236 17
+ 4544 1
= 4545 158
imp 4546 89
all 4547
imp 4548 89
imp 118 4549
imp 4543 4550
all 4551
= 4486 122
imp 4553 89
all 4554
imp 4555 89
* 454 17
+ 4557 1
= 4558 158
imp 4559 89
all 4560
imp 4561 89
imp 118 4562
imp 4556 4563
all 4564
all 4565
spec 167 178 2248
spec 4566 1 4567
spec 4552 178 4568
spec 4539 1 4569
imp 131 3851
imp 1665 4571
= 1842 17
imp 4573 89
all 4574
imp 4575 89
imp 118 4483
imp 4576 4577
all 4578
spec 135 178 2248
spec 4579 5 4580
spec 4572 1 4581
mp 4119 4582 2248
= 1603 235
imp 4584 89
all 4585
imp 4586 89
= 1842 1597
imp 4588 89
all 4589
imp 4590 89
imp 4591 89
imp 4587 4592
imp 4593 89
imp 4594 131
spec 4595 1 2248
mp 4423 4596 2248
mp 118 4583 4597
mp 3841 4570 4598
mp 3841 4599 4598
mp 4506 4533 4600
mp 4416 2248 2248
intro 4602
intro 4603
mp 4422 2248 4604
intro 4605
dne 4606
mp 4416 4601 4607
mp 4465 4502 4608
mp 4458 4459 4609
mp 89 2248 4610
intro 4611
gen 4612
mp 4453 4454 4613
intro 4614
dne 4615
intro 4616
mp 1590 4451 4617
mp 214 4447 4618
mp 1731 4619 2248
intro 4620
intro 4621
intro 4622
gen 4623
mp 4428 4443 4624
intro 4625
mp 4431 4442 4626
intro 4627
intro 4628
intro 4629
gen 4630
gen 4631
mp 1746 4412 4632
intro 4633
mp 1527 2248 3998
imp 1708 89
all 4636
spec 1644 5 2248
imp 3841 1539
imp 2199 4639
imp 739 4640
spec 1660 5 2248
spec 4641 17 4642
mp 1084 4643 2248
mp 1656 4644 2248
= 396 178
imp 4646 89
all 4647
imp 4648 89
imp 196 3841
imp 4649 4650
spec 3854 203 3855
spec 4651 17 4652
imp 131 4286
spec 185 5 2248
spec 4654 1 4655
imp 4423 131
spec 4657 1 2248
mp 1708 4658 2248
mp 118 4656 4659
mp 183 4653 4660
imp 4423 604
spec 1690 17 2248
mp 2199 4663 2543
spec 4662 1 4664
mp 1708 4665 2248
mp 579 4661 4666
mp 933 4645 4667
mp 2209 4668 2248
mp 89 2248 4669
intro 4670
gen 4671
mp 4637 4638 4672
intro 4673
dne 4674
intro 4675
intro 4676
intro 4677
gen 4678
mp 1718 4635 4679
intro 4680
intro 4681
mp 1722 2248 4682
mp 1527 4135 2248
mp 1539 4684 2248
imp 4594 118
all 4686
imp 4687 4169
imp 1527 4688
spec 4689 1 2248
spec 1562 1 2248
spec 1561 17 4691
= 64 17
spec 1729 5 2248
* 5 17
= 4695 1
* 1 17
= 70 4697
spec 66 5 2248
spec 4698 1 4699
refl 59
law 4701
subst 1251 59 64 4700 4702
subst 4696 59 17 2248 4703
mp 4693 4694 4704
intro 4705
mp 1731 4692 4706
= 0 17
spec 2493 17 2494
spec 112 51 2248
mp 685 2536 4710
mp 2199 4711 2248
mp 600 4709 4712
refl 17
law 4714
subst 637 17 0 2248 4715
mp 4708 4713 4716
intro 4717
mp 2350 4707 4718
mp 201 4719 4145
intro 4720
mp 2492 4144 4721
mp 573 4139 4722
= 5 17
imp 3841 811
spec 199 5 2248
spec 4725 17 4726
mp 933 4727 2248
= 70 17
spec 53 5 2248
subst 4729 51 1 3541 4730
subst 1251 59 5 4731 4702
subst 810 59 17 2248 4732
mp 4724 4728 4733
intro 4734
mp 421 4735 4150
intro 4736
mp 3890 4723 4737
mp 1527 4690 4738
= 1693 137
imp 4740 89
all 4741
imp 4742 89
* 122 122
+ 4744 1
= 4745 235
imp 4746 89
all 4747
imp 4748 89
imp 4749 4595
= 1693 372
imp 4751 89
all 4752
imp 4753 89
= 1603 372
imp 4755 89
all 4756
imp 4757 89
= 4486 1597
imp 4759 89
all 4760
imp 4761 89
imp 4762 89
imp 4758 4763
imp 4764 89
imp 4765 118
imp 4754 4766
all 4767
spec 1712 122 2248
spec 4768 5 4769
spec 4750 1 4770
all 608
imp 4772 89
= 1693 605
imp 4774 89
all 4775
imp 4776 89
= 4745 794
imp 4778 89
all 4779
imp 4780 89
+ 794 1
= 4782 5
imp 4783 89
all 4784
imp 4785 89
= 4745 5
imp 4787 89
all 4788
imp 4789 89
imp 4786 4790
imp 4781 4791
* 137 137
+ 4793 1
= 4794 17
imp 4795 89
all 4796
imp 4797 89
= 4794 5
imp 4799 89
all 4800
imp 4801 89
imp 118 4802
imp 4798 4803
all 4804
spec 135 1594 2248
spec 4805 69 4806
spec 4792 122 4807
= 25 17
imp 4809 89
all 4810
imp 4811 89
= 123 137
imp 4813 89
all 4814
imp 4815 89
= 4745 766
imp 4817 89
all 4818
imp 4819 89
imp 131 4820
imp 4816 4821
= 138 235
imp 4823 89
all 4824
imp 4825 89
= 157 859
imp 4827 89
all 4828
imp 4829 89
imp 118 4830
imp 4826 4831
all 4832
+ 235 1
= 4834 122
imp 4835 89
all 4836
imp 4837 89
* 235 17
+ 4839 1
= 4840 158
imp 4841 89
all 4842
imp 4843 89
imp 118 4844
imp 4838 4845
all 4846
all 4847
spec 167 5 2248
spec 4848 17 4849
spec 4833 5 4850
spec 4822 5 4851
imp 127 89
= 138 5
imp 4854 89
all 4855
imp 4856 89
imp 4857 89
= 8 137
imp 4859 89
all 4860
imp 4861 89
imp 4858 4862
spec 216 17 2248
spec 4863 5 4864
mp 4853 4865 2248
mp 1890 4852 4866
spec 102 5 2248
mp 4812 4867 4868
mp 4777 4808 4869
= 69 122
= 605 1
imp 4872 4786
spec 120 69 2248
spec 4873 122 4874
mp 4871 4875 2248
mp 4773 4870 4876
mp 4743 4771 4877
mp 4423 4878 2248
intro 4879
gen 4880
mp 4425 4739 4881
mp 1731 4882 4706
mp 89 2248 4883
intro 4884
all 4657
spec 4689 5 2248
mp 1656 4887 2248
= 4745 137
imp 4889 89
all 4890
imp 4891 89
= 4794 235
imp 4893 89
all 4894
imp 4895 89
imp 4594 4857
imp 4896 4897
spec 4768 17 4769
spec 4898 1 4899
= 4745 605
imp 4901 89
all 4902
imp 4903 89
= 4794 794
imp 4905 89
all 4906
imp 4907 89
imp 4786 4802
imp 4908 4909
* 235 235
+ 4911 1
= 4912 17
imp 4913 89
all 4914
imp 4915 89
= 4912 5
imp 4917 89
all 4918
imp 4919 89
imp 118 4920
imp 4916 4921
all 4922
spec 135 1692 2248
spec 4923 69 4924
spec 4910 122 4925
= 123 122
imp 4927 89
all 4928
imp 4929 89
= 138 137
imp 4931 89
all 4932
imp 4933 89
= 4794 766
imp 4935 89
all 4936
imp 4937 89
imp 4857 4938
imp 4934 4939
= 4834 235
imp 4941 89
all 4942
imp 4943 89
= 4840 859
imp 4945 89
all 4946
imp 4947 89
imp 118 4948
imp 4944 4949
all 4950
+ 372 1
= 4952 122
imp 4953 89
all 4954
imp 4955 89
* 372 17
+ 4957 1
= 4958 158
imp 4959 89
all 4960
imp 4961 89
imp 118 4962
imp 4956 4963
all 4964
all 4965
spec 167 17 2248
spec 4966 17 4967
spec 4951 17 4968
spec 4940 5 4969
spec 102 17 2248
mp 4930 4970 4971
mp 127 4972 2248
mp 4904 4926 4973
mp 4773 4974 4876
mp 4892 4900 4975
mp 4423 4976 2248
intro 4977
gen 4978
mp 4886 4888 4979
mp 1084 4980 2248
mp 89 2248 4981
intro 4982
mp 210 4885 4983
intro 4984
dne 4985
mp 89 2248 4986
intro 4987
gen 4988
mp 1530 2248 4989
intro 4990
dne 4991
intro 4992
mp 229 4993 4214
intro 4994
mp 1527 4995 4219
intro 4996
mp 1566 4997 4227
intro 4998
mp 1531 4999 4232
intro 5000
mp 1569 5001 2248
mp 89 2248 5002
intro 5003
gen 5004
mp 1571 4685 5005
intro 5006
dne 5007
intro 5008
dne 5009
intro 5010
mp 1718 2248 2248
intro 5012
intro 5013
mp 1720 2248 5014
intro 5015
dne 5016
mp 1718 5011 5017
intro 5018
mp 1720 2248 3995
intro 5020
dne 5021
mp 1527 5019 5022
intro 5023
mp 1721 5024 2248
intro 5025
mp 1723 4683 5026
intro 5027
gen 5028
mp 1727 4634 5029
intro 5030
spec 1592 1 2248
spec 1591 5 5032
= 396 122
imp 5034 89
all 5035
imp 5036 89
spec 191 17 2248
+ 1597 1
= 5039 122
imp 5040 89
all 5041
imp 5042 89
= 234 4498
imp 5044 89
all 5045
imp 5046 89
+ 4498 1
= 5048 5
imp 5049 89
all 5050
imp 5051 89
imp 5052 3851
imp 5047 5053
* 203 203
spec 4579 5055 4580
spec 5054 17 5056
mp 1705 2248 2248
intro 5058
intro 5059
mp 1707 2248 5060
intro 5061
dne 5062
mp 1705 5057 5063
= 5039 1692
imp 5065 89
all 5066
imp 5067 89
= 5048 4744
imp 5069 89
all 5070
imp 5071 89
imp 4790 5052
imp 5072 5073
= 4461 17
imp 5075 89
all 5076
imp 5077 89
= 4461 5
imp 5079 89
all 5080
imp 5081 89
imp 118 5082
imp 5078 5083
all 5084
spec 135 5055 2248
spec 5085 1594 5086
spec 5074 17 5087
= 5048 158
imp 5089 89
all 5090
imp 5091 89
imp 196 5092
imp 933 5093
= 396 137
imp 5095 89
all 5096
imp 5097 89
* 256 17
+ 5099 1
= 5100 766
imp 5101 89
all 5102
imp 5103 89
imp 118 5104
imp 5098 5105
all 5106
* 233 17
+ 5108 1
= 5109 158
imp 5110 89
all 5111
imp 5112 89
imp 118 5113
imp 1665 5114
all 5115
all 5116
spec 167 203 2248
spec 5117 5 5118
spec 5107 203 5119
spec 5094 5 5120
mp 229 5121 2248
mp 229 5122 2248
mp 5068 5088 5123
mp 1697 5124 2248
mp 5043 5064 5125
mp 5037 5038 5126
intro 5127
mp 1564 5033 5128
intro 5129
intro 5130
gen 5131
gen 5132
gen 5133
mp 1713 5031 5134
intro 5135
imp 1708 579
imp 2199 5137
spec 1687 5 2248
spec 5138 1 5139
mp 1656 5140 2248
mp 1622 5141 2248
intro 5142
gen 5143
intro 5144
gen 5145
mp 1691 5136 5146
intro 5147
imp 131 89
imp 5149 579
spec 231 5 2248
spec 5150 1 5151
= 1693 17
imp 5153 89
all 5154
imp 5155 89
= 179 1692
imp 5157 89
all 5158
imp 5159 89
= 396 4744
imp 5161 89
all 5162
imp 5163 89
imp 4790 3841
imp 5164 5165
spec 3854 1594 3855
spec 5166 5 5167
spec 1683 5 2248
mp 1656 5169 2248
mp 5160 5168 5170
= 1693 1594
imp 5172 89
all 5173
imp 5174 89
= 4745 1692
imp 5176 89
all 5177
imp 5178 89
imp 4514 4790
imp 5179 5180
spec 4805 4530 4806
spec 5181 5 5182
= 4745 69
imp 5184 89
all 5185
imp 5186 89
imp 131 5187
imp 127 5188
spec 4848 1 4849
spec 165 5 5190
spec 5189 1 5191
mp 118 5192 2248
mp 118 5193 2248
mp 5175 5183 5194
mp 1615 2248 2248
intro 5196
intro 5197
mp 1621 2248 5198
intro 5199
dne 5200
mp 1615 5195 5201
mp 5156 5171 5202
mp 3828 3829 5203
intro 5204
mp 210 5152 5205
intro 5206
intro 5207
gen 5208
gen 5209
mp 1688 5148 5210
intro 5211
+ 354 1
= 5213 1594
imp 5214 89
all 5215
imp 5216 89
= 7 354
imp 5218 89
all 5219
imp 5220 89
* 51 17
s 5222
= 179 5223
imp 5224 89
all 5225
imp 5226 89
+ 5223 1
= 5228 5
imp 5229 89
all 5230
imp 5231 89
imp 5232 196
imp 5227 5233
s 55
spec 4122 5235 4123
spec 5234 4530 5236
= 203 5235
= 6 1
imp 5239 196
spec 120 203 2248
spec 5240 5235 5241
= 1 354
= 354 1
spec 15 1 2248
spec 14 51 5245
+ 5 51
= 1 5247
= 5247 1
s 3790
+ 5 0
s 5251
= 5252 203
add0 1
law 5254
refl 5250
law 5256
subst 5253 3790 1 5255 5257
addS 1 0
law 5259
subst 5249 5250 203 5258 5260
refl 3479
law 5262
subst 5248 3479 203 5261 5263
= 354 203
spec 56 1 2248
refl 5235
law 5267
subst 5265 55 1 5266 5268
subst 5244 203 3479 5264 5269
subst 5244 3479 425 5246 5270
subst 5243 5235 425 5271 5268
subst 5239 3479 425 5246 5264
subst 5239 425 5235 5272 5273
mp 5238 5242 5274
mp 5221 5237 5275
= 5228 1692
imp 5277 89
all 5278
imp 5279 89
imp 4514 5232
imp 5280 5281
* 51 122
s 5283
+ 5284 1
= 5285 17
imp 5286 89
all 5287
imp 5288 89
= 5285 5
imp 5290 89
all 5291
imp 5292 89
imp 118 5293
imp 5289 5294
all 5295
spec 135 5235 2248
spec 5296 4530 5297
spec 5282 4530 5298
= 5228 69
imp 5300 89
all 5301
imp 5302 89
imp 118 5303
imp 627 5304
imp 1656 5305
= 5228 158
imp 5307 89
all 5308
imp 5309 89
imp 118 5310
imp 627 5311
imp 2199 5312
all 5313
all 5314
spec 1677 51 2248
spec 5315 1 5316
spec 5314 1 5317
spec 5306 1 5318
mp 1527 5319 2248
spec 2530 1 2535
mp 685 5321 4710
mp 1527 5322 2248
mp 573 5320 5323
spec 102 1 2248
mp 102 5324 5325
mp 5217 5299 5326
= 4530 4530
= 1594 1
imp 5329 4514
spec 120 4530 2248
spec 5330 4530 5331
refl 4530
law 5333
mp 5328 5332 5334
mp 1607 5327 5335
mp 5217 5276 5336
intro 5337
gen 5338
mp 1684 5212 5339
intro 5340
= 1667 5108
imp 5342 89
all 5343
imp 5344 89
s 1220
+ 5346 1
* 236 122
= 5347 5348
imp 5349 89
all 5350
imp 5351 89
+ 5348 1
= 5353 5
imp 5354 89
all 5355
imp 5356 89
= 5347 5
imp 5358 89
all 5359
imp 5360 89
imp 5357 5361
imp 5352 5362
* 372 137
s 5364
+ 5365 1
= 5366 17
imp 5367 89
all 5368
imp 5369 89
= 5366 5
imp 5371 89
all 5372
imp 5373 89
imp 118 5374
imp 5370 5375
all 5376
s 158
spec 135 5378 2248
spec 5377 1843 5379
spec 5363 70 5380
+ 156 51
+ 5382 1
= 5383 5108
imp 5384 89
all 5385
imp 5386 89
= 1667 5382
imp 5388 89
all 5389
imp 5390 89
+ 1220 51
= 5347 5392
imp 5393 89
all 5394
imp 5395 89
+ 5392 1
= 5397 5
imp 5398 89
all 5399
imp 5400 89
imp 5401 5361
imp 5396 5402
+ 158 51
spec 5377 5404 5379
spec 5403 1843 5405
= 5378 5404
= 1666 1
imp 5408 5361
spec 120 5378 2248
spec 5409 5404 5410
+ 51 3749
= 1 5382
= 5382 1
+ 3749 51
+ 1195 1
+ 1 1195
= 5416 5417
spec 15 3749 2248
spec 5418 51 5419
= 5382 3479
* 1 137
= 768 5422
spec 66 122 2248
spec 5423 5 5424
refl 5404
law 5426
subst 5421 158 3749 5425 5427
subst 5414 5415 5412 5420 5428
subst 5413 5404 5412 5429 5427
+ 1195 51
= 1 5431
= 5431 1
+ 3749 0
s 5434
+ 1195 0
s 5436
= 5437 203
add0 3749
law 5439
refl 5435
law 5441
subst 5438 5434 3749 5440 5442
addS 3749 0
law 5444
subst 5433 5435 3750 5443 5445
refl 5415
law 5447
subst 5432 5415 3750 5446 5448
= 1666 203
refl 5378
law 5451
subst 5450 158 3749 5425 5452
subst 5408 3750 5415 5449 5453
subst 5408 5415 5412 5420 5454
subst 5408 5412 5404 5430 5455
mp 5407 5411 5456
mp 5391 5406 5457
+ 156 17
+ 5459 1
= 5460 5108
imp 5461 89
all 5462
imp 5463 89
= 5383 5459
imp 5465 89
all 5466
imp 5467 89
+ 1220 122
= 5397 5469
imp 5470 89
all 5471
imp 5472 89
+ 5469 1
= 5474 5
imp 5475 89
all 5476
imp 5477 89
imp 5478 5401
imp 5473 5479
+ 5364 51
+ 5481 1
= 5482 17
imp 5483 89
all 5484
imp 5485 89
= 5482 5
imp 5487 89
all 5488
imp 5489 89
imp 118 5490
imp 5486 5491
all 5492
+ 158 5
spec 135 5404 2248
spec 5493 5494 5495
spec 5480 1843 5496
= 157 156
imp 5498 89
all 5499
imp 5500 89
+ 1220 1
= 5502 1220
imp 5503 89
all 5504
imp 5505 89
+ 1220 5
= 5397 5507
imp 5508 89
all 5509
imp 5510 89
imp 573 5511
imp 5506 5512
+ 5364 1
= 5514 5364
imp 5515 89
all 5516
imp 5517 89
+ 5364 17
+ 5519 1
+ 5364 5
= 5520 5521
imp 5522 89
all 5523
imp 5524 89
imp 118 5525
imp 5518 5526
all 5527
* 459 235
+ 5529 1
= 5530 122
imp 5531 89
all 5532
imp 5533 89
+ 5529 17
+ 5535 1
= 5536 145
imp 5537 89
all 5538
imp 5539 89
imp 118 5540
imp 5534 5541
all 5542
all 5543
spec 154 158 2248
spec 5544 158 5545
spec 5528 51 5546
spec 5513 5 5547
spec 102 158 2248
mp 5501 5548 5549
mp 627 5550 2248
mp 5468 5497 5551
= 5494 1843
= 5459 1
imp 5554 5478
spec 120 5494 2248
spec 5555 1843 5556
+ 5 3749
= 1 5108
= 5108 1
+ 51 122
* 5561 5
+ 51 137
* 5563 17
= 5564 1
+ 353 158
+ 5222 156
= 5567 1
+ 5 158
+ 17 156
= 5570 25
refl 5569
law 5572
subst 5571 158 3749 5425 5573
+ 1 156
= 5567 5575
spec 56 5 2248
refl 5566
law 5578
subst 5576 353 5 5577 5579
subst 5568 5569 5558 5574 5580
* 5563 1
+ 55 768
= 5582 5583
spec 2900 122 2901
spec 5584 5 5585
subst 5565 5566 5558 5581 5586
= 5108 4697
= 233 1
+ 1 137
= 138 5590
spec 15 122 2248
spec 5591 51 5592
= 1 1480
= 1480 1
s 1481
s 1473
= 5597 203
add0 122
law 5599
refl 5596
law 5601
subst 5598 1481 122 5600 5602
addS 122 0
law 5604
subst 5595 5596 256 5603 5605
refl 1474
law 5607
subst 5594 1474 256 5606 5608
subst 5589 1474 5561 5593 5609
refl 1843
law 5611
subst 5588 256 5561 5610 5612
subst 5560 5562 5558 5587 5613
subst 5559 1843 5558 5614 5612
+ 3749 5
spec 5418 5 5419
= 5459 42
refl 5494
law 5619
subst 5618 158 3749 5425 5620
subst 5554 5616 5558 5617 5621
subst 5554 5558 1843 5615 5622
mp 5553 5557 5623
mp 5464 5552 5624
mp 5387 5458 5625
mp 5345 5381 5626
= 1842 137
imp 5628 89
all 5629
imp 5630 89
= 5353 766
imp 5632 89
all 5633
imp 5634 89
imp 131 5635
imp 5631 5636
= 4486 235
imp 5638 89
all 5639
imp 5640 89
= 4558 859
imp 5642 89
all 5643
imp 5644 89
imp 118 5645
imp 5641 5646
all 5647
s 459
+ 5649 1
= 5650 122
imp 5651 89
all 5652
imp 5653 89
* 5649 17
+ 5655 1
= 5656 158
imp 5657 89
all 5658
imp 5659 89
imp 118 5660
imp 5654 5661
all 5662
all 5663
spec 167 256 2248
spec 5664 17 5665
spec 5648 5 5666
spec 5637 1 5667
mp 1665 5668 2248
mp 118 5669 2248
mp 5113 5627 5670
intro 5671
intro 5672
intro 5673
gen 5674
gen 5675
gen 5676
gen 5677
mp 1678 5341 5678
intro 5679
= 17 51
imp 5681 89
imp 811 1539
imp 5682 5683
imp 739 5684
spec 1651 5 2248
spec 5685 1 5686
mp 762 5687 2248
= 51 5
spec 3891 5 3892
mp 1656 5690 2248
refl 5
law 5692
subst 657 5 51 2248 5693
mp 5689 5691 5694
intro 5695
mp 1647 5688 5696
spec 4725 1 4726
mp 196 5698 2248
mp 197 5697 5699
intro 5700
intro 5701
intro 5702
gen 5703
gen 5704
mp 1661 5680 5705
intro 5706
spec 1534 5 4041
mp 762 5708 2248
mp 1647 5709 2248
mp 114 2248 5710
intro 5711
intro 5712
intro 5713
intro 5714
gen 5715
gen 5716
mp 1652 5707 5717
intro 5718
= 1603 178
imp 5720 89
all 5721
imp 5722 89
+ 376 1
= 5724 1597
imp 5725 89
all 5726
imp 5727 89
imp 5728 89
imp 5723 5729
imp 5730 89
imp 5731 89
all 5732
imp 5733 89
imp 1644 5734
all 5735
= 1603 0
imp 5737 89
all 5738
imp 5739 89
= 425 1597
imp 5741 89
all 5742
imp 5743 89
imp 5744 89
imp 5740 5745
imp 5746 89
imp 5747 89
all 5748
imp 5749 89
ind 1644
spec 5748 0 2248
mp 1589 5752 2248
intro 5753
mp 5750 5751 5754
= 1603 233
imp 5756 89
all 5757
imp 5758 89
+ 479 1
= 5760 1597
imp 5761 89
all 5762
imp 5763 89
imp 5764 89
imp 5759 5765
imp 5766 89
imp 5767 89
all 5768
imp 5769 89
imp 1708 5770
spec 1640 5 2248
spec 5771 1 5772
mp 1622 5773 2248
mp 1638 2248 5774
intro 5775
gen 5776
mp 1643 2248 5777
intro 5778
dne 5779
intro 5780
gen 5781
mp 5736 5755 5782
mp 1645 5719 5783
intro 5784
= 5039 178
imp 5786 89
all 5787
imp 5788 89
s 6
* 5790 5790
= 5724 5791
imp 5792 89
all 5793
imp 5794 89
imp 5795 89
imp 5789 5796
imp 5797 89
spec 1636 203 2248
* 376 376
= 7 5800
imp 5801 89
all 5802
imp 5803 89
imp 5804 89
imp 5052 5805
imp 5806 89
= 8 4498
imp 5808 89
all 5809
imp 5810 89
= 1597 1
imp 5811 5812
imp 5052 5813
spec 224 5055 2248
spec 5814 6 5815
= 1628 5
imp 5817 89
all 5818
imp 5819 89
imp 5820 89
= 8 256
imp 5822 89
all 5823
imp 5824 89
imp 5821 5825
spec 1592 6 2248
spec 5826 5055 5827
mp 5729 5828 2248
mp 5789 5816 5829
mp 1619 2248 2248
intro 5831
intro 5832
mp 1621 2248 5833
intro 5834
dne 5835
mp 1619 5830 5836
spec 1610 203 2248
subst 5807 5055 6 5837 5838
mp 5798 5799 5839
intro 5840
mp 1638 2248 5841
intro 5842
spec 1636 1 2248
= 25 178
imp 5845 89
all 5846
imp 5847 89
imp 131 4514
imp 1697 5849
= 4745 17
imp 5851 89
all 5852
imp 5853 89
imp 118 4790
imp 5854 5855
all 5856
spec 135 4530 2248
spec 5857 5 5858
spec 5850 6 5859
mp 1615 5860 5201
spec 112 5 2248
mp 5848 5861 5862
mp 5723 2248 5863
mp 5728 5864 2248
intro 5865
mp 5731 5844 5866
intro 5867
mp 1638 2248 5868
intro 5869
mp 5729 5843 5870
intro 5871
dne 5872
intro 5873
gen 5874
gen 5875
mp 1641 5785 5876
intro 5877
spec 102 4530 2248
mp 1607 2248 5879
spec 1601 1 2248
mp 1601 5880 5881
intro 5882
gen 5883
mp 1611 5878 5884
intro 5885
s 4530
+ 5887 707
= 5888 5055
spec 1599 707 2248
+ 5 5
+ 1595 5891
= 5892 1
+ 1 4530
+ 1 5894
+ 51 5895
= 1 1597
* 425 425
* 2802 2802
= 5899 1
+ 425 5894
spec 2806 1 2807
spec 2805 5894 5902
* 1 425
+ 4347 5904
* 51 2802
* 5 2802
+ 5906 5907
= 5908 1
+ 425 5904
+ 2802 5907
= 5911 2803
= 5907 1
+ 52 4530
* 5 51
+ 5915 1594
+ 1 1594
= 5916 5917
spec 53 1 2248
refl 5914
law 5920
subst 5918 52 1 5919 5921
* 5 425
+ 5915 59
= 5923 5924
spec 74 1 2248
spec 73 51 5926
spec 5925 1 5927
subst 5913 5914 5894 5922 5928
refl 5910
law 5930
subst 5912 5904 5894 5929 5931
+ 1 5907
= 5908 5933
= 5906 1
+ 1582 353
= 5936 1
+ 51 353
= 5938 425
refl 3121
law 5940
subst 5939 55 1 5266 5941
+ 1 353
= 5936 5943
refl 4348
law 5945
subst 5944 1582 51 2884 5946
subst 5937 3121 425 5942 5947
spec 4349 1 4355
subst 5935 4348 425 5948 5949
refl 5905
law 5951
subst 5934 4347 425 5950 5952
subst 5909 5910 5901 5932 5953
spec 2900 1 2901
spec 2899 425 5955
subst 5900 5905 5901 5954 5956
subst 5900 5901 5896 5903 5957
* 425 203
* 2802 6
= 5960 2897
refl 5959
law 5962
subst 5961 203 425 5273 5963
* 1 6
= 1597 5965
refl 5055
law 5967
subst 5966 203 425 5273 5968
subst 5812 5959 5898 5964 5969
subst 5812 5898 5896 5958 5970
subst 5897 5055 5896 5971 5968
+ 51 4530
+ 5973 707
+ 51 1594
+ 5975 5891
= 5976 1
+ 4530 707
+ 51 5978
+ 1594 5891
+ 51 5980
= 5981 425
= 5980 1
+ 4530 1
+ 1 5984
+ 1594 5
+ 5 5986
= 5987 8
= 1603 5917
spec 15 4530 2248
spec 5989 1 5990
refl 5985
law 5992
subst 5988 5984 5894 5991 5993
+ 1594 8
+ 5 1603
= 5995 5996
+ 1692 8
+ 5 1693
= 5998 5999
all 6000
spec 34 4530 2248
spec 6001 1 6002
spec 5997 1 6003
subst 5983 5985 5895 5994 6004
refl 5979
law 6006
subst 5982 5978 5895 6005 6007
+ 5975 1
+ 51 1603
= 6009 6010
spec 2806 4530 2807
spec 6011 707 6012
subst 5977 5979 5896 6008 6013
+ 1 5891
= 5892 6015
= 1595 1
+ 4530 51
spec 5989 51 5990
+ 1594 51
= 1 6020
= 6020 1
+ 4530 0
s 6023
+ 1594 0
s 6025
= 6026 203
add0 4530
law 6028
refl 6024
law 6030
subst 6027 6023 4530 6029 6031
addS 4530 0
law 6033
subst 6022 6024 5887 6032 6034
refl 6018
law 6036
subst 6021 6018 5887 6035 6037
subst 6017 6018 5973 6019 6038
refl 5888
law 6040
subst 6016 5887 5973 6039 6041
subst 5893 5974 5896 6014 6042
subst 5893 5896 5055 5972 6043
mp 5889 5890 6044
intro 6045
gen 6046
mp 1602 5886 6047
intro 6048
imp 214 89
spec 231 1 2248
spec 230 5 6051
mp 6050 6052 2248
mp 196 2248 6053
intro 6054
dne 6055
intro 6056
gen 6057
gen 6058
mp 1593 6049 6059
intro 6060
+ 1576 0
= 6062 0
spec 1579 0 2248
= 6062 1
+ 0 0
add0 0
law 6067
= 6062 3790
mul0 0
law 6070
refl 6062
law 6072
subst 6069 1576 0 6071 6073
subst 6065 6066 0 6068 6074
mp 6063 6064 6075
intro 6076
mp 1581 2248 6077
= 2505 1582
spec 1584 0 2248
= 2505 1
= 1 1582
refl 1582
law 6083
subst 6082 1582 51 2884 6084
subst 6081 51 1582 6085 2509
mp 6079 6080 6086
intro 6087
mp 1586 6078 6088
intro 6089
mp 1589 6061 6090
intro 6091
spec 1551 1 2248
mp 1527 6093 2248
mp 1539 6094 2248
imp 579 89
imp 1527 6096
imp 6097 89
imp 6098 89
imp 1731 6099
imp 6100 89
imp 6101 89
all 6102
imp 6103 89
spec 6102 1 2248
spec 1561 5 4691
mp 1531 6106 2248
= 0 5
spec 2493 5 2494
spec 2530 5 2535
mp 685 6110 4710
mp 1656 6111 2248
mp 627 6109 6112
subst 657 5 0 2248 5693
mp 6108 6113 6114
intro 6115
mp 1559 6107 6116
mp 201 6117 4145
intro 6118
mp 2492 4144 6119
mp 573 4139 6120
mp 3890 6121 4152
mp 1527 2248 6122
spec 220 1 2248
spec 219 5 6124
spec 855 5 3920
mp 1531 6126 2248
mp 1559 6127 6116
mp 214 6125 6128
mp 1540 6129 2248
mp 229 6123 6130
intro 6131
mp 1566 4188 6132
intro 6133
mp 1569 6105 6134
intro 6135
intro 6136
mp 1540 2248 2248
intro 6138
intro 6139
mp 1542 2248 6140
intro 6141
dne 6142
mp 1540 6137 6143
intro 6144
mp 1532 2248 2248
intro 6146
intro 6147
mp 1542 2248 6148
intro 6149
dne 6150
mp 1532 6145 6151
intro 6152
mp 1543 2248 2248
intro 6154
intro 6155
mp 1545 2248 6156
intro 6157
dne 6158
mp 1543 6153 6159
intro 6160
mp 1545 2248 4190
intro 6162
dne 6163
mp 1531 6161 6164
intro 6165
mp 1546 6166 2248
mp 6104 2248 6167
intro 6168
gen 6169
mp 1548 6095 6170
intro 6171
dne 6172
intro 6173
intro 6174
gen 6175
mp 1575 6092 6176
intro 6177
spec 1557 1 2248
subst 1531 5 0 2248 2248
mp 1556 6179 6180
mp 201 2248 6181
intro 6182
intro 6183
intro 6184
gen 6185
gen 6186
mp 1563 6178 6187
intro 6188
spec 49 1 2248
= 1 972
refl 48
law 6192
subst 6191 48 5 2248 6193
subst 810 48 0 6190 6194
mp 595 2248 6195
intro 6196
gen 6197
mp 1555 2248 6198
intro 6199
dne 6200
intro 6201
gen 6202
mp 1558 6189 6203
intro 6204
imp 657 89
imp 6206 89
imp 1532 6207
imp 6208 89
imp 6209 89
imp 1731 6210
imp 6211 89
imp 6212 89
all 6213
imp 6214 89
spec 6213 1 2248
mp 1540 6146 2248
intro 6217
mp 1543 4188 6218
intro 6219
mp 1546 6216 6220
intro 6221
mp 6215 2248 6222
intro 6223
dne 6224
intro 6225
intro 6226
gen 6227
mp 1535 3993 6228
intro 6229
mp 1538 2248 6230
intro 6231
dne 6232
intro 6233
intro 6234
gen 6235
mp 1552 6205 6236
intro 6237
imp 506 573
all 6239
imp 1520 6240
all 6241
imp 420 573
all 6243
ind 1520
imp 371 475
all 6246
all 6247
imp 6248 409
imp 6249 89
imp 6250 89
imp 367 6251
imp 6252 89
imp 6253 89
all 6254
imp 6255 89
imp 6256 89
all 6257
imp 6258 89
imp 6259 421
spec 423 5 2248
spec 6260 1 6261
mp 420 6262 2248
subst 680 1 51 6263 2591
spec 102 51 2248
subst 573 51 1 6264 6265
intro 6266
gen 6267
mp 6244 6245 6268
= 179 5649
imp 6270 89
all 6271
imp 6272 89
imp 6273 527
all 6274
all 6275
s 236
* 6277 5
s 6278
= 396 6279
imp 6280 89
all 6281
imp 6282 89
* 1 6279
+ 6284 122
= 17 6285
imp 6286 89
all 6287
imp 6288 89
imp 6289 89
imp 6283 6290
imp 6291 89
imp 6292 89
imp 6276 6293
imp 6294 89
imp 6295 89
imp 367 6296
imp 6297 89
imp 6298 89
all 6299
imp 6300 89
imp 6301 89
all 6302
imp 6303 89
imp 2418 1431
all 6305
all 6306
* 454 5
s 6308
= 396 6309
imp 6310 89
all 6311
imp 6312 89
* 1 6309
+ 6314 122
= 17 6315
imp 6316 89
all 6317
imp 6318 89
imp 6319 89
imp 6313 6320
imp 6321 89
imp 6322 89
imp 6307 6323
imp 6324 89
imp 6325 89
imp 367 6326
imp 6327 89
imp 6328 89
all 6329
imp 6330 89
imp 6331 89
all 6332
imp 6333 89
= 5 5422
imp 6335 89
imp 6334 6336
imp 6337 89
imp 6338 89
all 6339
imp 6340 89
imp 6304 6341
imp 458 1431
all 6343
all 6344
imp 6345 495
imp 6346 89
imp 6347 89
imp 367 6348
imp 6349 89
imp 6350 89
all 6351
imp 6352 89
imp 6353 89
all 6354
imp 6355 89
imp 510 1385
all 6357
all 6358
imp 6359 546
imp 6360 89
imp 6361 89
imp 367 6362
imp 6363 89
imp 6364 89
all 6365
imp 6366 89
imp 6367 89
all 6368
imp 6369 89
* 1 235
= 5 6371
imp 6372 89
imp 6370 6373
imp 6374 89
imp 6375 89
all 6376
imp 6377 89
imp 6356 6378
all 6379
spec 568 17 2248
spec 6380 5 6381
spec 6342 1 6382
mp 506 6383 2248
mp 559 2248 2248
intro 6385
intro 6386
mp 561 2248 6387
intro 6388
dne 6389
subst 657 5 558 6390 5693
= 425 137
imp 6392 89
all 6393
imp 6394 89
spec 1517 1 2248
spec 1516 122 6396
imp 6334 573
spec 6398 1 2248
mp 557 2248 2248
intro 6400
intro 6401
mp 561 2248 6402
intro 6403
dne 6404
mp 557 6399 6405
mp 573 6397 6406
mp 6395 6407 2248
subst 573 558 5 6391 6408
mp 627 2248 6409
intro 6410
gen 6411
mp 564 6384 6412
intro 6413
dne 6414
intro 6415
gen 6416
intro 6417
gen 6418
mp 6242 6269 6419
intro 6420
gen 6421
mp 1523 6238 6422
intro 6423
+ 1582 1
= 6425 69
imp 6426 89
all 6427
imp 6428 89
= 6425 5
imp 6430 89
all 6431
imp 6432 89
imp 6433 573
imp 1586 6434
spec 2533 1582 2534
spec 6435 59 6436
= 51 1582
imp 3889 573
spec 120 51 2248
spec 6439 1582 6440
mp 6438 6441 6085
mp 1586 6437 6442
= 6425 158
imp 6444 89
all 6445
imp 6446 89
imp 573 6447
imp 600 6448
+ 5222 1
= 6450 766
imp 6451 89
all 6452
imp 6453 89
imp 118 6454
imp 6395 6455
all 6456
= 6450 158
imp 6458 89
all 6459
imp 6460 89
imp 118 6461
imp 600 6462
all 6463
all 6464
spec 167 51 2248
spec 6465 5 6466
spec 6457 51 6467
spec 6449 1 6468
mp 627 6469 2248
mp 573 6470 2248
mp 6429 6443 6471
intro 6472
intro 6473
gen 6474
gen 6475
mp 1518 6424 6476
intro 6477
mp 1466 2260 2248
intro 6479
intro 6480
intro 6481
intro 6482
gen 6483
mp 1510 6478 6484
intro 6485
imp 506 1158
all 6487
imp 1335 6488
all 6489
imp 420 1158
all 6491
ind 1335
subst 1158 51 1 6264 3526
intro 6494
gen 6495
mp 6492 6493 6496
subst 657 5 558 2248 5693
imp 2638 89
imp 1158 6499
imp 6500 89
= 3691 1154
imp 6502 89
all 6503
imp 6504 89
imp 6505 6501
imp 6501 6505
imp 6507 89
imp 6506 6508
spec 1299 1 2248
spec 1298 122 6510
mp 6507 2248 2248
intro 6512
intro 6513
mp 6509 6511 6514
intro 6515
dne 6516
imp 6334 1158
spec 6518 1 2248
mp 557 6519 2248
mp 1158 2248 6520
mp 2638 6521 2248
intro 6522
mp 6501 6517 6523
subst 1158 558 5 6498 6524
intro 6525
mp 559 6526 6390
intro 6527
mp 557 6528 6405
intro 6529
mp 562 6530 2248
mp 1176 2248 6531
intro 6532
gen 6533
mp 564 6384 6534
intro 6535
dne 6536
intro 6537
gen 6538
intro 6539
gen 6540
mp 6490 6497 6541
intro 6542
gen 6543
mp 1338 6486 6544
intro 6545
= 70 69
imp 6547 89
all 6548
imp 6549 89
imp 739 2213
imp 1158 6551
spec 1179 5 2248
spec 6552 59 6553
mp 1290 6554 2248
= 59 59
spec 6548 1 2248
mp 6556 6557 4702
intro 6558
mp 6550 6555 6559
mp 1176 2248 6560
= 59 69
imp 6562 89
all 6563
imp 6564 89
spec 1178 59 3954
mp 1290 6566 2248
= 64 59
spec 6563 5 2248
mp 6568 6569 4703
intro 6570
mp 6565 6567 6571
mp 1158 6561 6572
intro 6573
intro 6574
mp 1294 2248 6575
imp 1273 89
imp 6577 1290
imp 1290 6577
imp 6579 89
imp 6578 6580
spec 1163 59 2248
mp 6578 2248 2248
intro 6583
intro 6584
mp 6581 6582 6585
intro 6586
dne 6587
mp 1160 2248 2248
intro 6589
intro 6590
mp 1162 4027 6591
intro 6592
dne 6593
mp 1158 2248 2248
intro 6595
intro 6596
mp 1292 2248 6597
intro 6598
dne 6599
mp 1158 6594 6600
= 158 707
imp 6602 89
all 6603
imp 6604 89
= 122 707
imp 6606 89
all 6607
imp 6608 89
imp 6609 89
imp 6610 711
imp 6605 6611
imp 6611 6605
imp 6613 89
imp 6612 6614
imp 6615 89
spec 1285 5 2248
spec 6616 1 6617
mp 1280 2248 2248
intro 6619
intro 6620
mp 1283 6618 6621
intro 6622
dne 6623
mp 1273 6624 2248
imp 1278 1176
imp 1176 1278
imp 6627 89
imp 6626 6628
spec 1163 5 2248
mp 6627 2248 2248
intro 6631
intro 6632
mp 6629 6630 6633
intro 6634
dne 6635
mp 1176 2248 2248
intro 6637
intro 6638
mp 1292 2248 6639
intro 6640
dne 6641
mp 1176 6636 6642
mp 1278 6625 6643
mp 711 6601 6644
intro 6645
mp 6577 6588 6646
intro 6647
mp 1295 6576 6648
intro 6649
gen 6650
gen 6651
mp 1300 6546 6652
intro 6653
imp 6577 1265
imp 1265 6577
imp 6656 89
imp 6655 6657
spec 1137 59 2248
mp 6656 2248 2248
intro 6660
intro 6661
mp 6658 6659 6662
intro 6663
dne 6664
imp 679 637
= 691 137
imp 6667 89
all 6668
imp 6669 89
imp 6670 89
imp 689 6671
imp 6672 89
imp 685 6673
imp 6674 89
imp 6666 6675
imp 6676 89
imp 6677 421
all 6678
= 1 158
imp 679 6680
= 691 156
imp 6682 89
all 6683
imp 6684 89
imp 6685 89
imp 689 6686
imp 6687 89
imp 685 6688
imp 6689 89
imp 6681 6690
imp 6691 89
imp 6692 421
all 6693
imp 1132 6694
imp 6679 6695
spec 1268 5 2248
spec 6696 1 6697
imp 1278 1250
imp 1250 1278
imp 6700 89
imp 6699 6701
spec 1137 5 2248
mp 6699 2248 2248
intro 6704
intro 6705
mp 6702 6703 6706
intro 6707
dne 6708
mp 1278 6709 2248
mp 1250 6698 6710
spec 1137 1 2248
mp 1133 2248 2248
intro 6713
intro 6714
mp 1136 6712 6715
intro 6716
dne 6717
mp 1130 6718 2248
mp 1132 6711 6719
mp 1265 6665 6720
mp 1273 6721 2248
intro 6722
dne 6723
intro 6724
intro 6725
mp 1280 2248 6726
= 605 707
imp 6728 89
all 6729
imp 6730 89
= 690 605
imp 6732 89
all 6733
imp 6734 89
imp 6731 6735
imp 6735 6731
imp 6737 89
imp 6736 6738
spec 720 69 2248
mp 6737 2248 2248
intro 6741
intro 6742
mp 6739 6740 6743
intro 6744
dne 6745
* 351 4697
= 6747 69
spec 6733 4697 2248
* 351 3749
= 6750 1
* 17 690
* 122 1139
= 6753 639
refl 6752
law 6755
subst 6754 690 5 2248 6756
+ 4697 4697
= 1 6753
= 6753 1
* 17 707
* 122 5891
= 6762 1
+ 70 70
+ 158 158
= 6765 1
+ 4697 70
+ 3749 158
+ 3749 1
= 6768 6769
= 639 558
spec 66 17 2248
spec 6771 1 6772
refl 6767
law 6774
subst 6770 70 4697 6773 6775
+ 1 158
= 6765 6777
refl 6764
law 6779
subst 6778 70 4697 6773 6780
subst 6766 6767 6758 6776 6781
* 122 8
+ 158 639
= 6783 6784
* 137 8
+ 766 768
= 6786 6787
all 6788
spec 74 17 2248
spec 6789 1 6790
spec 6785 1 6791
subst 6763 6764 6758 6782 6792
= 1139 1
* 2500 5
= 6795 1
+ 353 353
= 6797 1
+ 1 55
+ 5 353
= 6800 8
refl 6799
law 6802
subst 6801 55 1 5266 6803
= 6797 5943
refl 2895
law 6806
subst 6805 55 1 5266 6807
subst 6798 6799 707 6804 6808
spec 2896 1 2902
subst 6796 2895 707 6809 6810
= 1139 64
subst 6812 351 2500 2518 2553
subst 6794 2894 707 6811 6813
subst 6754 690 707 6814 6756
subst 6760 6761 6758 6793 6815
subst 6759 6752 6758 6816 6756
* 2500 4697
* 2500 3749
= 6819 1
* 51 4697
+ 6821 6821
* 51 3749
+ 6823 6823
= 6824 1
+ 4697 6821
+ 3749 6823
= 6827 6769
spec 56 4697 2248
refl 6826
law 6830
subst 6828 6821 4697 6829 6831
+ 1 6823
= 6824 6833
refl 6822
law 6835
subst 6834 6821 4697 6829 6836
subst 6825 6826 6758 6832 6837
spec 2896 4697 2902
subst 6820 6822 6758 6838 6839
* 1 3749
= 6750 6841
refl 6747
law 6843
subst 6842 351 2500 2518 6844
subst 6751 6818 6758 6840 6845
subst 6751 6758 6752 6817 6846
subst 6751 6752 69 6757 6847
mp 6748 6749 6848
intro 6849
mp 6735 6746 6850
mp 6731 2248 6851
intro 6852
gen 6853
mp 714 4050 6854
intro 6855
dne 6856
intro 6857
mp 1278 2248 2248
mp 711 6858 6859
mp 1273 2248 6860
intro 6861
= 690 17
imp 6863 89
all 6864
imp 6865 89
imp 1277 6866
imp 6866 1277
imp 6868 89
imp 6867 6869
spec 720 5 2248
mp 6867 2248 2248
intro 6872
intro 6873
mp 6870 6871 6874
intro 6875
dne 6876
mp 1277 6877 2248
* 351 64
= 6879 69
spec 6733 64 2248
* 351 4695
= 6882 1
* 690 5
* 1139 17
= 6885 4697
refl 6884
law 6887
subst 6886 690 17 2248 6888
+ 64 64
= 1 6885
= 6885 1
* 707 5
* 5891 1
+ 59 59
= 6894 6895
spec 80 1 2248
spec 79 1 6897
spec 6896 5 6898
subst 6886 690 707 6814 6888
subst 6892 6893 6890 6899 6900
subst 6891 6884 6890 6901 6888
* 2500 64
* 2500 4695
= 6904 1
* 51 64
+ 6906 6906
* 51 4695
+ 6908 6908
= 6909 1
+ 64 6906
+ 4695 6908
+ 4695 1
= 6912 6913
spec 56 64 2248
refl 6911
law 6916
subst 6914 6906 64 6915 6917
+ 1 6908
= 6909 6919
refl 6907
law 6921
subst 6920 6906 64 6915 6922
subst 6910 6911 6890 6918 6923
spec 2896 64 2902
subst 6905 6907 6890 6924 6925
* 1 4695
= 6882 6927
refl 6879
law 6929
subst 6928 351 2500 2518 6930
subst 6883 6903 6890 6926 6931
subst 6883 6890 6884 6902 6932
subst 6883 6884 69 6889 6933
mp 6880 6881 6934
intro 6935
mp 6735 6746 6936
mp 6731 2248 6937
intro 6938
gen 6939
mp 6865 6878 6940
intro 6941
dne 6942
mp 1273 2248 6943
intro 6944
mp 1278 6862 6945
intro 6946
dne 6947
intro 6948
mp 1281 6727 6949
intro 6950
gen 6951
gen 6952
mp 1286 6654 6953
intro 6954
+ 794 69
+ 51 70
= 6956 6957
imp 6958 89
all 6959
imp 6960 89
imp 6961 89
all 6962
imp 6963 89
= 1 605
imp 595 6965
= 659 794
imp 6967 89
all 6968
imp 6969 89
imp 6970 89
imp 229 6971
imp 6972 89
imp 627 6973
imp 6974 89
imp 6966 6975
imp 6976 89
imp 6977 421
all 6978
imp 1527 6979
imp 6964 6980
+ 2030 69
= 6982 1095
imp 6983 89
all 6984
imp 6985 89
imp 6986 89
all 6987
imp 6988 89
= 1 794
imp 595 6990
= 659 2030
imp 6992 89
all 6993
imp 6994 89
imp 6995 89
imp 229 6996
imp 6997 89
imp 627 6998
imp 6999 89
imp 6991 7000
imp 7001 89
imp 7002 657
all 7003
imp 196 7004
imp 6989 7005
all 7006
spec 1120 59 2248
spec 7007 51 7008
spec 6981 351 7009
+ 794 1139
+ 17 690
= 7011 7012
imp 7013 89
all 7014
imp 7015 89
imp 7016 89
all 7017
imp 7018 89
+ 1582 690
= 3057 7020
imp 7021 89
all 7022
imp 7023 89
imp 7024 89
all 7025
imp 7026 89
= 3057 3043
imp 7028 89
all 7029
imp 7030 89
imp 7031 89
all 7032
imp 7033 89
+ 122 1139
= 7035 3043
imp 7036 89
all 7037
imp 7038 89
imp 7039 89
all 7040
imp 7041 89
+ 137 1139
= 7043 3043
imp 7044 89
all 7045
imp 7046 89
imp 7047 89
all 7048
imp 7049 89
= 7035 7012
imp 7051 89
all 7052
imp 7053 89
imp 7054 89
all 7055
imp 7056 89
+ 5222 690
= 7011 7058
imp 7059 89
all 7060
imp 7061 89
imp 7062 89
all 7063
imp 7064 89
imp 7057 7065
imp 7050 7066
+ 235 1139
= 7068 3043
imp 7069 89
all 7070
imp 7071 89
imp 7072 89
all 7073
imp 7074 89
+ 1220 1139
= 7076 7058
imp 7077 89
all 7078
imp 7079 89
imp 7080 89
all 7081
imp 7082 89
imp 7057 7083
imp 7075 7084
all 7085
+ 372 1139
+ 137 690
= 7087 7088
imp 7089 89
all 7090
imp 7091 89
imp 7092 89
all 7093
imp 7094 89
* 372 122
+ 7096 1139
+ 156 690
= 7097 7098
imp 7099 89
all 7100
imp 7101 89
imp 7102 89
all 7103
imp 7104 89
imp 7057 7105
imp 7095 7106
all 7107
all 7108
= 7068 7088
imp 7110 89
all 7111
imp 7112 89
imp 7113 89
all 7114
imp 7115 89
= 7076 7098
imp 7117 89
all 7118
imp 7119 89
imp 7120 89
all 7121
imp 7122 89
imp 7057 7123
imp 7116 7124
all 7125
all 7126
all 7127
spec 1235 351 2248
spec 7128 5 7129
spec 7109 51 7130
spec 7086 1 7131
spec 7067 51 7132
imp 1248 89
all 7134
imp 1114 89
all 7136
imp 7137 89
spec 674 5 2248
spec 7138 351 7139
= 7068 7012
imp 7141 89
all 7142
imp 7143 89
imp 7144 89
all 7145
imp 7146 89
spec 6678 1 2248
mp 1248 7148 2248
= 3057 7088
imp 7150 89
all 7151
imp 7152 89
imp 7153 89
all 7154
imp 7155 89
+ 122 690
= 3057 7157
imp 7158 89
all 7159
imp 7160 89
imp 7161 89
all 7162
imp 7163 89
imp 7057 7164
all 7165
spec 788 351 2248
spec 7166 1 7167
spec 7165 17 7168
imp 6677 3065
imp 595 2479
= 659 235
imp 7172 89
all 7173
imp 7174 89
imp 7175 89
imp 229 7176
imp 7177 89
imp 627 7178
imp 7179 89
imp 7171 7180
imp 7181 89
+ 372 639
= 750 7183
imp 7184 89
all 7185
imp 7186 89
imp 7187 89
all 7188
imp 7189 89
imp 7182 7190
all 7191
spec 845 17 2248
spec 7192 351 7193
spec 7170 1 7194
mp 1248 7195 2248
mp 7156 7169 7196
subst 7147 1 51 7149 7197
mp 7050 2248 7198
intro 7199
gen 7200
mp 7135 7140 7201
intro 7202
dne 7203
mp 7042 7133 7204
imp 702 89
all 7206
spec 674 1 2248
spec 673 351 7208
= 7043 7012
imp 7210 89
all 7211
imp 7212 89
imp 7213 89
all 7214
imp 7215 89
spec 1249 1 2248
mp 702 7217 2248
spec 7165 5 7168
imp 1248 7156
+ 235 639
= 750 7221
imp 7222 89
all 7223
imp 7224 89
imp 7225 89
all 7226
imp 7227 89
imp 1114 7228
all 7229
spec 845 5 2248
spec 7230 351 7231
spec 7220 1 7232
mp 702 7233 2248
mp 7164 7219 7234
subst 7216 1 51 7218 7235
mp 7042 2248 7236
intro 7237
gen 7238
mp 7207 7209 7239
intro 7240
dne 7241
mp 7034 7205 7242
subst 7027 59 59 4702 7243
subst 7019 1582 51 2884 7244
mp 3050 7010 7245
mp 1750 7246 4329
intro 7247
intro 7248
gen 7249
gen 7250
mp 1269 6955 7251
intro 7252
+ 794 1025
= 7254 1222
imp 7255 89
all 7256
imp 7257 89
imp 7258 89
all 7259
imp 7260 89
+ 794 1027
= 1221 7262
imp 7263 89
all 7264
imp 7265 89
imp 7266 89
all 7267
imp 7268 89
+ 5364 2290
+ 2030 2292
= 7270 7271
imp 7272 89
all 7273
imp 7274 89
imp 7275 89
all 7276
imp 7277 89
+ 2030 2290
+ 17 2292
= 7279 7280
imp 7281 89
all 7282
imp 7283 89
imp 7284 89
all 7285
imp 7286 89
= 7270 7280
imp 7288 89
all 7289
imp 7290 89
imp 7291 89
all 7292
imp 7293 89
imp 7287 7294
imp 7278 7295
+ 5529 1400
+ 122 1402
= 7297 7298
imp 7299 89
all 7300
imp 7301 89
imp 7302 89
all 7303
imp 7304 89
+ 122 1400
+ 17 1402
= 7306 7307
imp 7308 89
all 7309
imp 7310 89
imp 7311 89
all 7312
imp 7313 89
= 7297 7307
imp 7315 89
all 7316
imp 7317 89
imp 7318 89
all 7319
imp 7320 89
imp 7314 7321
imp 7305 7322
all 7323
+ 137 2307
+ 122 2309
= 7325 7326
imp 7327 89
all 7328
imp 7329 89
imp 7330 89
all 7331
imp 7332 89
+ 122 2307
+ 17 2309
= 7334 7335
imp 7336 89
all 7337
imp 7338 89
imp 7339 89
all 7340
imp 7341 89
= 7325 7335
imp 7343 89
all 7344
imp 7345 89
imp 7346 89
all 7347
imp 7348 89
imp 7342 7349
imp 7333 7350
all 7351
all 7352
spec 960 137 2248
spec 7353 158 7354
spec 7324 69 7355
spec 7296 70 7356
+ 372 2290
+ 235 2292
= 7358 7359
imp 7360 89
all 7361
imp 7362 89
imp 7363 89
all 7364
imp 7365 89
+ 4957 2290
+ 4839 2292
= 7367 7368
imp 7369 89
all 7370
imp 7371 89
imp 7372 89
all 7373
imp 7374 89
imp 7366 7375
+ 459 1400
= 7377 7298
imp 7378 89
all 7379
imp 7380 89
imp 7381 89
all 7382
imp 7383 89
* 459 17
+ 7385 1400
+ 605 1402
= 7386 7387
imp 7388 89
all 7389
imp 7390 89
imp 7391 89
all 7392
imp 7393 89
imp 7384 7394
all 7395
+ 156 2307
+ 605 2309
= 7397 7398
imp 7399 89
all 7400
imp 7401 89
imp 7402 89
all 7403
imp 7404 89
imp 7333 7405
all 7406
all 7407
spec 1193 137 2248
spec 7408 122 7409
spec 7396 17 7410
spec 7376 5 7411
mp 1035 7412 2248
mp 7269 7357 7413
+ 137 2290
+ 122 2292
= 7415 7416
imp 7417 89
all 7418
imp 7419 89
imp 7420 89
all 7421
imp 7422 89
+ 1195 2290
+ 1197 2292
= 7424 7425
imp 7426 89
all 7427
imp 7428 89
imp 7429 89
all 7430
imp 7431 89
imp 7423 7432
+ 235 1400
= 7434 7298
imp 7435 89
all 7436
imp 7437 89
imp 7438 89
all 7439
imp 7440 89
* 17 235
+ 7442 1400
+ 1197 1402
= 7443 7444
imp 7445 89
all 7446
imp 7447 89
imp 7448 89
all 7449
imp 7450 89
imp 7441 7451
all 7452
+ 1195 2307
+ 1197 2309
= 7454 7455
imp 7456 89
all 7457
imp 7458 89
imp 7459 89
all 7460
imp 7461 89
imp 7333 7462
all 7463
all 7464
spec 1209 137 2248
spec 7465 5 7466
spec 7453 1 7467
spec 7433 17 7468
mp 1219 7469 2248
mp 7261 7414 7470
intro 7471
intro 7472
gen 7473
gen 7474
gen 7475
gen 7476
gen 7477
mp 1236 7253 7478
intro 7479
* 122 235
+ 7481 1025
* 122 137
+ 7483 1027
= 7482 7484
imp 7485 89
all 7486
imp 7487 89
imp 7488 89
all 7489
imp 7490 89
* 137 372
+ 7492 2290
* 137 235
+ 7494 2292
= 7493 7495
imp 7496 89
all 7497
imp 7498 89
imp 7499 89
all 7500
imp 7501 89
* 372 605
+ 7481 7503
= 7504 7484
imp 7505 89
all 7506
imp 7507 89
spec 7500 69 2248
* 235 69
+ 1195 7510
* 235 70
+ 1197 7512
= 7511 7513
spec 7506 70 2248
= 7504 1
* 17 871
+ 235 4957
* 122 7518
= 7519 1
* 17 872
+ 137 1025
* 122 7522
= 7523 1
* 1 7442
+ 7525 1197
* 372 158
+ 7483 7527
= 1 7528
= 7528 1
+ 1197 7525
+ 7483 1
+ 1 7483
= 7532 7533
spec 15 1197 2248
spec 7534 7525 7535
= 7528 7532
= 7527 1
* 235 4697
* 372 3749
= 7540 1
* 1 4839
* 5 7096
= 7543 59
* 1 372
= 1027 7545
spec 66 235 2248
spec 7546 17 7547
refl 7542
law 7549
subst 7544 4839 7442 7548 7550
* 6371 17
* 373 1
* 5 1027
= 7553 7554
spec 86 1 2248
spec 85 235 7556
spec 7555 17 7557
* 862 17
* 1025 122
= 7560 558
spec 7546 1 7547
refl 7559
law 7563
subst 7561 862 6371 7562 7564
= 1 7560
* 1025 1
* 372 59
= 7567 7568
* 2290 1
* 459 59
= 7570 7571
all 7572
spec 86 235 2248
spec 7573 1 7574
spec 7569 17 7575
subst 7566 7559 7539 7576 7564
subst 7541 7559 7552 7565 7577
subst 7541 7552 7542 7558 7578
subst 7541 7542 7525 7551 7579
= 7527 1027
refl 7512
law 7582
subst 7581 70 4697 6773 7583
subst 7538 7539 7525 7580 7584
refl 7513
law 7586
subst 7537 7512 7525 7585 7587
subst 7530 7531 7526 7536 7588
subst 7529 7513 7526 7589 7587
+ 6371 122
* 17 7591
+ 373 137
* 122 7593
= 7594 1
* 17 6371
+ 7596 1197
* 122 373
+ 7598 7483
= 7599 7533
= 7598 1
* 4697 235
* 3749 1
* 5 639
= 7603 7604
spec 85 17 7556
spec 7605 235 7606
* 70 235
* 158 372
= 7609 7545
refl 7608
law 7611
subst 7610 70 4697 6773 7612
= 1 7609
* 158 1
* 122 59
= 7615 7616
* 766 1
* 137 59
= 7618 7619
all 7620
spec 86 17 2248
spec 7621 1 7622
spec 7617 235 7623
subst 7614 7608 7596 7624 7612
subst 7601 7608 7602 7613 7625
subst 7601 7602 7525 7607 7626
refl 7597
law 7628
subst 7600 7596 7525 7627 7629
+ 373 1
* 122 7631
+ 7598 639
= 7632 7633
spec 6789 6371 6790
spec 7634 122 7635
subst 7595 7597 7526 7630 7636
= 7523 639
= 7522 1
+ 122 6371
spec 5591 6371 5592
= 7522 138
refl 872
law 7643
subst 7642 862 6371 7562 7644
subst 7639 7640 7591 7641 7645
refl 7521
law 7647
subst 7638 872 7591 7646 7648
subst 7524 7592 7526 7637 7649
subst 7524 7526 7513 7590 7650
= 7519 639
refl 7517
law 7653
subst 7652 871 872 2248 7654
subst 7520 7521 7513 7651 7655
* 5 7442
+ 7657 1195
= 1 7519
+ 1807 137
* 17 7660
* 17 372
+ 7662 235
* 122 7663
= 7664 1
* 17 1807
+ 7666 1195
* 122 7662
+ 7668 7481
+ 1 7481
= 7669 7670
= 7668 1
* 4695 235
* 1197 1
* 17 639
= 7674 7675
all 7617
spec 86 5 2248
spec 7677 17 7678
spec 7676 235 7679
* 69 235
* 605 372
= 7682 7545
spec 6771 5 6772
refl 7681
law 7685
subst 7683 69 4695 7684 7686
= 1 7682
* 605 1
* 122 70
= 7689 7690
spec 7621 5 7622
spec 7691 235 7692
subst 7688 7681 7666 7693 7686
subst 7672 7681 7673 7687 7694
subst 7672 7673 7657 7680 7695
refl 7667
law 7697
subst 7671 7666 7657 7696 7698
+ 7662 1
* 122 7700
+ 7668 639
= 7701 7702
spec 6789 1807 6790
spec 7703 137 7704
subst 7665 7667 7658 7699 7705
= 7518 1
+ 137 1807
+ 1 235
= 4834 7709
spec 15 137 2248
spec 7710 1807 7711
= 7518 4834
spec 7546 5 7547
refl 871
law 7715
subst 7713 859 1807 7714 7716
subst 7707 7708 7660 7712 7717
subst 7652 871 7660 7718 7654
subst 7520 7661 7658 7706 7719
subst 7659 7517 7658 7720 7654
+ 1195 7657
+ 7481 1
= 7723 7670
spec 15 1195 2248
spec 7724 7657 7725
= 7504 7723
= 7503 1
* 235 4695
* 372 1197
= 7730 1
* 5 4839
* 17 7096
= 7733 70
refl 7732
law 7735
subst 7734 4839 7442 7548 7736
* 1807 17
* 7662 1
* 17 1027
= 7739 7740
spec 7677 235 7678
spec 7741 17 7742
* 859 17
* 4957 122
= 7745 558
refl 7744
law 7747
subst 7746 859 1807 7714 7748
= 1 7745
* 4957 1
* 372 70
= 7751 7752
spec 7573 5 7574
spec 7753 17 7754
subst 7750 7744 7729 7755 7748
subst 7731 7744 7738 7749 7756
subst 7731 7738 7732 7743 7757
subst 7731 7732 7657 7737 7758
= 7503 1027
refl 7510
law 7761
subst 7760 69 4695 7684 7762
subst 7728 7729 7657 7759 7763
refl 7511
law 7765
subst 7727 7510 7657 7764 7766
subst 7516 7722 7658 7726 7767
subst 7516 7658 7517 7721 7768
subst 7516 7517 7513 7656 7769
mp 7514 7515 7770
intro 7771
mp 7508 7509 7772
intro 7773
mp 7502 2248 7774
intro 7775
gen 7776
mp 875 2248 7777
intro 7778
dne 7779
mp 7491 2248 7780
intro 7781
gen 7782
mp 878 2248 7783
intro 7784
dne 7785
intro 7786
gen 7787
gen 7788
gen 7789
gen 7790
mp 1210 7480 7791
intro 7792
+ 1220 7503
= 7794 7262
imp 7795 89
all 7796
imp 7797 89
spec 7276 69 2248
+ 156 7510
+ 605 7512
= 7800 7801
spec 7796 70 2248
= 7794 1
* 871 17
* 7518 122
= 7806 1
* 872 17
* 7522 122
= 7809 1
+ 794 7527
= 1 7811
= 7811 1
+ 1 7527
= 7811 7814
spec 5423 17 5424
refl 7801
law 7817
subst 7815 605 1197 7816 7818
subst 7813 7513 7531 7588 7819
subst 7813 7531 7526 7536 7820
subst 7812 7801 7526 7821 7818
* 7591 17
* 7593 122
= 7824 1
+ 7552 605
* 373 122
+ 7827 794
= 7828 1
+ 7525 605
* 122 372
* 5 7831
+ 7832 794
+ 7832 1
= 7833 7834
refl 7830
law 7836
subst 7835 605 1197 7816 7837
+ 1 794
= 7828 7839
= 7827 1
subst 7841 7542 7525 7551 7558
refl 7826
law 7843
subst 7840 7552 7525 7842 7844
subst 7829 7830 7526 7838 7845
* 7593 1
+ 7553 768
= 7847 7848
* 17 459
+ 7850 5
* 7851 1
* 7850 1
+ 7853 59
= 7852 7854
all 7855
spec 80 6371 2248
spec 7856 122 7857
spec 7849 17 7858
subst 7825 7826 7526 7846 7859
= 7809 558
refl 7808
law 7862
subst 7861 872 7591 7646 7863
subst 7810 7823 7526 7860 7864
subst 7810 7526 7801 7822 7865
= 7806 558
refl 7805
law 7868
subst 7867 871 872 2248 7869
subst 7807 7808 7801 7866 7870
= 1 7806
* 7660 17
* 7663 122
= 7874 1
+ 7738 156
* 7662 122
+ 7877 1220
= 7878 1
+ 7657 156
* 17 7831
+ 7881 1220
+ 7881 1
= 7882 7883
= 862 6371
spec 66 137 2248
spec 7885 17 7886
refl 7880
law 7888
subst 7884 156 1195 7887 7889
+ 1 1220
= 7878 7891
= 7877 1
subst 7893 7732 7657 7737 7743
refl 7876
law 7895
subst 7892 7738 7657 7894 7896
subst 7879 7880 7658 7890 7897
* 7663 1
+ 7739 862
= 7899 7900
* 122 459
+ 7902 5
* 7903 1
* 7902 1
+ 7905 59
= 7904 7906
all 7907
spec 80 1807 2248
spec 7908 137 7909
spec 7901 17 7910
subst 7875 7876 7658 7898 7911
subst 7867 871 7660 7718 7869
subst 7807 7873 7658 7912 7913
subst 7872 7805 7658 7914 7869
+ 1 7503
= 7794 7916
refl 7800
law 7918
subst 7917 156 1195 7887 7919
subst 7804 7511 7722 7767 7920
subst 7804 7722 7658 7726 7921
subst 7804 7658 7805 7915 7922
subst 7804 7805 7801 7871 7923
mp 7802 7803 7924
intro 7925
mp 7798 7799 7926
intro 7927
mp 7278 2248 7928
intro 7929
gen 7930
mp 875 2248 7931
intro 7932
dne 7933
mp 7269 2248 7934
intro 7935
gen 7936
mp 878 2248 7937
intro 7938
dne 7939
intro 7940
gen 7941
gen 7942
gen 7943
gen 7944
mp 1194 7793 7945
intro 7946
mp 6626 2248 2248
intro 7948
intro 7949
mp 6629 6630 7950
intro 7951
dne 7952
= 690 122
imp 7954 89
all 7955
imp 7956 89
imp 739 715
imp 7957 7958
imp 762 715
imp 6866 7960
all 7961
spec 1171 351 2248
spec 7962 5 7963
spec 7959 1 7964
mp 6866 7965 6878
mp 762 7966 2248
mp 715 4075 7967
intro 7968
mp 1278 7953 7969
intro 7970
intro 7971
gen 7972
gen 7973
mp 1180 7947 7974
intro 7975
= 768 17
imp 7977 89
all 7978
imp 7979 89
= 862 122
imp 7981 89
all 7982
imp 7983 89
= 7619 17
spec 7982 59 2248
= 7510 1
* 4839 5
= 7988 1
= 7988 64
refl 7618
law 7991
subst 7990 766 122 2248 7992
subst 7989 639 17 2248 7993
= 1 7988
* 4839 1
= 7996 7512
all 7569
spec 86 137 2248
spec 7998 5 7999
spec 7997 1 8000
subst 7995 7618 7619 8001 7992
subst 7987 7618 17 7994 8002
mp 7985 7986 8003
intro 8004
mp 7984 2248 8005
intro 8006
gen 8007
mp 730 2248 8008
intro 8009
dne 8010
mp 7980 2248 8011
intro 8012
gen 8013
mp 730 2248 8014
intro 8015
dne 8016
intro 8017
intro 8018
gen 8019
gen 8020
gen 8021
mp 1172 7976 8022
intro 8023
mp 1158 6594 2248
mp 717 2248 2248
intro 8026
intro 8027
mp 719 4043 8028
intro 8029
dne 8030
mp 715 8031 2248
mp 711 8025 8032
intro 8033
intro 8034
gen 8035
mp 1167 8024 8036
intro 8037
imp 679 201
+ 1139 1
= 8040 17
imp 8041 89
imp 689 8042
imp 8043 89
imp 8044 89
all 8045
imp 8046 89
imp 685 8047
imp 8048 89
imp 8039 8049
imp 8050 89
imp 8051 89
all 8052
spec 635 1 2248
spec 634 351 8054
= 17 1140
spec 2211 5 2248
* 351 17
+ 8058 51
= 1 8059
= 8059 1
imp 679 595
+ 8058 1
= 8063 122
imp 8064 89
imp 689 8065
imp 8066 89
imp 8067 89
all 8068
imp 8069 89
imp 685 8070
imp 8071 89
imp 8062 8072
imp 8073 89
imp 679 594
+ 2117 1
= 8076 137
imp 8077 89
imp 689 8078
imp 8079 89
imp 8080 89
all 8081
imp 8082 89
imp 685 8083
imp 8084 89
imp 8075 8085
imp 8086 89
imp 6677 8064
imp 8087 8088
= 8063 235
imp 8090 89
imp 689 8091
imp 8092 89
imp 8093 89
all 8094
imp 8095 89
imp 685 8096
imp 8097 89
imp 8062 8098
imp 8099 89
imp 679 2479
= 691 235
imp 8102 89
all 8103
imp 8104 89
imp 8105 89
imp 689 8106
imp 8107 89
imp 685 8108
imp 8109 89
imp 8101 8110
imp 8111 89
= 8040 137
imp 8112 8113
imp 8100 8114
all 8115
= 606 372
imp 8117 89
imp 604 8118
imp 8119 89
imp 8120 89
all 8121
imp 8122 89
imp 600 8123
imp 8124 89
imp 596 8125
imp 8126 89
= 1 235
imp 594 8128
= 640 372
imp 8130 89
all 8131
imp 8132 89
imp 8133 89
imp 579 8134
imp 8135 89
imp 600 8136
imp 8137 89
imp 8129 8138
imp 8139 89
= 580 235
imp 8140 8141
imp 8127 8142
all 8143
all 8144
spec 833 17 2248
spec 8145 351 8146
spec 8116 5 8147
spec 8089 1 8148
mp 8074 8149 2248
mp 1248 8150 2248
= 8059 8063
imp 6610 6679
imp 6679 6610
imp 8154 89
imp 8153 8155
spec 1137 17 2248
mp 8153 2248 2248
intro 8158
intro 8159
mp 8156 8157 8160
intro 8161
dne 8162
mp 6610 8163 2248
spec 6678 1 8164
mp 1248 8165 2248
subst 680 1 51 8166 2591
refl 1140
law 8168
subst 8152 51 1 8167 8169
subst 8061 8040 17 8151 8170
subst 8060 1140 17 8171 8169
mp 8056 8057 8172
intro 8173
mp 2213 2248 8174
intro 8175
gen 8176
mp 7135 7140 8177
intro 8178
dne 8179
mp 1176 2248 8180
intro 8181
gen 8182
mp 8053 8055 8183
intro 8184
dne 8185
intro 8186
mp 1159 2248 8187
subst 657 5 1154 2248 5693
spec 1152 1 2248
subst 1130 1154 5 8189 8190
mp 1278 2248 8191
intro 8192
gen 8193
mp 1157 2248 8194
intro 8195
dne 8196
intro 8197
mp 1160 8188 8198
intro 8199
gen 8200
mp 1164 8038 8201
intro 8202
spec 1146 1 2248
imp 1151 1145
imp 1145 1151
imp 8206 89
imp 8205 8207
spec 720 1154 2248
mp 8205 2248 2248
intro 8210
intro 8211
mp 8208 8209 8212
intro 8213
dne 8214
mp 1151 8215 2248
mp 1145 8204 8216
intro 8217
gen 8218
mp 1153 8203 8219
intro 8220
= 690 8059
imp 8222 89
spec 1143 5 2248
spec 8223 1 8224
mp 1141 8225 2248
mp 89 2248 8226
intro 8227
gen 8228
mp 1143 2248 8229
intro 8230
dne 8231
intro 8232
gen 8233
mp 1147 8221 8234
intro 8235
s 8059
+ 8237 1
= 8238 8059
imp 8239 89
all 8240
imp 8241 89
spec 191 1140 2248
+ 8059 1
= 8244 8059
imp 8245 89
all 8246
imp 8247 89
+ 2117 51
s 8249
+ 8250 1
= 8251 8249
imp 8252 89
all 8253
imp 8254 89
+ 8249 1
= 8256 5
imp 8257 89
all 8258
imp 8259 89
= 8251 5
imp 8261 89
all 8262
imp 8263 89
imp 8260 8264
imp 8255 8265
+ 2126 51
s 8267
+ 8268 1
= 8269 17
imp 8270 89
all 8271
imp 8272 89
= 8269 5
imp 8274 89
all 8275
imp 8276 89
imp 118 8277
imp 8273 8278
all 8279
s 1140
spec 135 8281 2248
spec 8280 1140 8282
spec 8266 1140 8283
* 351 178
+ 8285 1
= 8286 8059
imp 8287 89
all 8288
imp 8289 89
= 8238 8285
imp 8291 89
all 8292
imp 8293 89
* 351 256
= 8251 8295
imp 8296 89
all 8297
imp 8298 89
+ 8295 1
= 8300 5
imp 8301 89
all 8302
imp 8303 89
imp 8304 8264
imp 8299 8305
* 351 6
spec 8280 8307 8282
spec 8306 1140 8308
= 8281 8307
= 8237 1
imp 8311 8264
spec 120 8281 2248
spec 8312 8307 8313
+ 51 5891
+ 51 8315
= 1 8285
= 8285 1
* 2500 2802
+ 51 17
* 2500 8320
= 8321 1
+ 2802 2802
+ 8320 8320
= 8324 1
+ 5 2802
+ 51 8326
+ 17 8320
+ 51 8328
= 8329 425
+ 17 425
+ 51 25
= 8331 8332
+ 122 8
+ 5 123
= 8334 8335
all 8336
spec 34 5 2248
spec 8337 51 8338
spec 8333 5 8339
refl 8327
law 8341
subst 8330 8326 8315 8340 8342
+ 8320 1
= 8344 8332
spec 2806 5 2807
spec 8345 2802 8346
subst 8325 8327 8316 8343 8347
+ 5906 5906
* 51 8320
+ 8350 8350
= 8351 1
+ 2802 5906
+ 8320 8350
= 8354 8344
= 8350 1
+ 1582 5222
= 8357 1
+ 51 5222
= 8359 425
refl 5938
law 8361
subst 8360 353 5 5577 8362
+ 1 5222
= 8357 8364
refl 5936
law 8366
subst 8365 1582 51 2884 8367
subst 8358 5938 2802 8363 8368
spec 4349 5 4355
subst 8356 5936 2802 8369 8370
refl 8353
law 8372
subst 8355 5906 2802 8371 8373
+ 1 8350
= 8351 8375
refl 8349
law 8377
subst 8376 5906 2802 8371 8378
subst 8352 8353 8323 8374 8379
spec 2896 2802 2902
subst 8322 8349 8323 8380 8381
subst 8322 8323 8316 8348 8382
* 2500 6
* 2500 178
= 8385 2894
= 178 1
= 25 42
spec 15 5 2248
spec 8388 51 8389
+ 17 51
= 1 8391
= 8391 1
+ 17 0
s 8394
= 8395 203
add0 5
law 8397
refl 5252
law 8399
subst 8396 5251 5 8398 8400
addS 5 0
law 8402
subst 8393 5252 6 8401 8403
refl 5247
law 8405
subst 8392 5247 6 8404 8406
subst 8387 5247 2802 8390 8407
refl 8384
law 8409
subst 8386 6 2802 8408 8410
* 1 178
= 8285 8412
refl 8307
law 8414
subst 8413 351 2500 2518 8415
subst 8318 8384 8319 8411 8416
subst 8318 8319 8316 8383 8417
subst 8317 8307 8316 8418 8415
+ 8315 51
+ 17 17
+ 51 8421
+ 8422 51
= 8423 1
+ 5891 51
+ 51 8425
+ 8421 51
+ 51 8427
= 8428 425
= 8427 1
+ 5 5247
+ 17 8391
= 8432 25
refl 8431
law 8434
subst 8433 5247 2802 8390 8435
+ 8421 1
+ 17 25
= 8437 8438
= 169 8334
all 8440
spec 23 5 2248
spec 8441 5 8442
spec 8439 51 8443
subst 8430 8431 8326 8436 8444
subst 8430 8326 8315 8340 8445
refl 8426
law 8447
subst 8429 8425 8315 8446 8448
+ 8422 1
+ 51 8437
= 8450 8451
spec 2806 5891 2807
spec 8452 51 8453
subst 8424 8426 8316 8449 8454
s 8315
= 1 8423
+ 8315 0
s 8458
+ 8422 0
s 8460
= 8461 203
add0 8315
law 8463
refl 8459
law 8465
subst 8462 8458 8315 8464 8466
addS 8315 0
law 8468
subst 8424 8459 8456 8467 8469
refl 8420
law 8471
subst 8457 8420 8456 8470 8472
= 8237 203
= 8059 3479
= 8058 1
* 2500 17
= 8477 1
+ 5222 5222
= 8479 1
+ 17 5222
= 8481 25
refl 6800
law 8483
subst 8482 353 5 5577 8484
= 8479 8364
refl 6797
law 8487
subst 8486 353 5 5577 8488
subst 8480 6800 5891 8485 8489
spec 2896 5 2902
subst 8478 6797 5891 8490 8491
= 8058 4697
refl 1139
law 8494
subst 8493 351 2500 2518 8495
subst 8476 6795 5891 8492 8496
subst 8475 1139 5891 8497 8169
subst 8061 8425 8315 8446 8498
refl 8281
law 8500
subst 8474 1140 8315 8499 8501
subst 8311 8456 8420 8473 8502
subst 8311 8420 8316 8455 8503
subst 8311 8316 8307 8419 8504
mp 8310 8314 8505
mp 8294 8309 8506
= 8040 8059
imp 8508 89
all 8509
imp 8510 89
= 8286 1139
imp 8512 89
all 8513
imp 8514 89
= 8300 8058
imp 8516 89
all 8517
imp 8518 89
= 8063 5
imp 8520 89
all 8521
imp 8522 89
imp 8523 8304
imp 8519 8524
* 351 233
+ 8526 1
= 8527 17
imp 8528 89
all 8529
imp 8530 89
= 8527 5
imp 8532 89
all 8533
imp 8534 89
imp 118 8535
imp 8531 8536
all 8537
spec 135 8307 2248
spec 8538 690 8539
spec 8525 1140 8540
= 8300 1139
imp 8542 89
all 8543
imp 8544 89
imp 3841 8545
imp 1750 8546
= 8063 1139
imp 8548 89
all 8549
imp 8550 89
imp 118 8551
imp 1750 8552
all 8553
= 8063 158
imp 8555 89
all 8556
imp 8557 89
imp 118 8558
imp 2199 8559
all 8560
all 8561
spec 167 351 2248
spec 8562 351 8563
spec 8554 6 8564
spec 8547 1 8565
spec 102 351 2248
mp 1750 8566 8567
mp 196 8568 6053
mp 8515 8541 8569
imp 6794 8523
spec 120 690 2248
spec 8571 1140 8572
mp 1141 8573 2248
mp 8511 8570 8574
mp 8290 8507 8575
mp 8242 8284 8576
spec 102 1140 2248
mp 8248 8577 8578
mp 8242 8243 8579
mp 89 2248 8580
intro 8581
s 8058
+ 8583 1
= 8584 8058
imp 8585 89
all 8586
imp 8587 89
spec 191 1139 2248
= 8063 8058
imp 8590 89
all 8591
imp 8592 89
s 2117
+ 8594 1
= 8595 2117
imp 8596 89
all 8597
imp 8598 89
= 8076 5
imp 8600 89
all 8601
imp 8602 89
= 8595 5
imp 8604 89
all 8605
imp 8606 89
imp 8603 8607
imp 8599 8608
s 2126
+ 8610 1
= 8611 17
imp 8612 89
all 8613
imp 8614 89
= 8611 5
imp 8616 89
all 8617
imp 8618 89
imp 118 8619
imp 8615 8620
all 8621
s 1139
spec 135 8623 2248
spec 8622 1139 8624
spec 8609 1139 8625
= 8040 8058
imp 8627 89
all 8628
imp 8629 89
= 8584 1139
imp 8631 89
all 8632
imp 8633 89
= 8595 8058
imp 8635 89
all 8636
imp 8637 89
imp 8523 8607
imp 8638 8639
spec 8622 690 8624
spec 8640 1139 8641
= 8623 690
= 8583 1
imp 8644 8607
spec 120 8623 2248
spec 8645 690 8646
subst 2551 690 1140 2248 2553
subst 8060 1140 8315 8499 8169
s 5891
= 1 8427
+ 5891 0
s 8652
+ 8421 0
s 8654
= 8655 203
add0 5891
law 8657
refl 8653
law 8659
subst 8656 8652 5891 8658 8660
addS 5891 0
law 8662
subst 8430 8653 8650 8661 8663
refl 8425
law 8665
subst 8651 8425 8650 8664 8666
= 8583 203
refl 8623
law 8669
subst 8668 1139 5891 8497 8670
subst 8644 8650 8425 8667 8671
subst 8644 8425 8315 8446 8672
subst 8644 8315 1140 8649 8673
subst 8644 1140 690 8648 8674
mp 8643 8647 8675
mp 8634 8642 8676
spec 8554 1 8564
spec 8553 5 8678
mp 1750 8679 8567
mp 214 8680 2248
mp 8630 8677 8681
mp 8588 8626 8682
spec 102 1139 2248
mp 8593 8683 8684
mp 8588 8589 8685
mp 89 2248 8686
intro 8687
mp 6050 8582 8688
intro 8689
dne 8690
intro 8691
gen 8692
gen 8693
mp 1144 8236 8694
intro 8695
imp 1248 703
spec 705 5 2248
spec 8697 1 8698
mp 702 8699 2248
mp 6868 2248 2248
intro 8701
intro 8702
mp 6870 6871 8703
intro 8704
dne 8705
imp 201 6866
imp 6866 201
imp 8708 89
imp 8707 8709
imp 201 7957
imp 7957 201
imp 8712 89
imp 8711 8713
imp 8714 89
imp 1248 8715
= 70 137
imp 8717 89
all 8718
imp 8719 89
imp 201 8720
imp 8720 201
imp 8722 89
imp 8721 8723
imp 8724 89
imp 1114 8725
all 8726
spec 1092 5 2248
spec 8727 351 8728
spec 8716 1 8729
mp 702 8730 2248
mp 8707 2248 2248
intro 8732
intro 8733
mp 8710 8731 8734
intro 8735
dne 8736
mp 201 8737 2248
mp 6866 8706 8738
mp 1277 2248 8739
intro 8740
mp 202 8700 8741
intro 8742
gen 8743
intro 8744
mp 1133 2248 8745
imp 1248 201
all 8747
imp 1277 8748
imp 8748 1277
imp 8750 89
imp 8749 8751
spec 1128 5 2248
mp 8749 2248 2248
intro 8754
intro 8755
mp 8752 8753 8756
intro 8757
dne 8758
mp 1277 8759 2248
spec 8747 1 8760
mp 702 8761 2248
subst 680 1 0 8762 2591
subst 2491 1 51 7218 8763
mp 3543 3550 8764
mp 89 2248 8765
intro 8766
gen 8767
mp 7207 7209 8768
intro 8769
dne 8770
intro 8771
intro 8772
mp 1134 8746 8773
intro 8774
gen 8775
mp 1138 8696 8776
intro 8777
+ 0 690
= 3057 8779
imp 8780 89
all 8781
imp 8782 89
imp 8783 89
all 8784
imp 8785 89
+ 122 69
+ 0 70
= 8787 8788
imp 8789 89
all 8790
imp 8791 89
imp 8792 89
all 8793
imp 8794 89
imp 670 201
all 8796
imp 573 8797
imp 8795 8798
spec 1120 1 2248
spec 1119 0 8800
spec 8799 351 8801
imp 715 8786
spec 891 351 2248
spec 8803 1 8804
mp 715 8805 4050
mp 8786 8802 8806
mp 685 8807 2523
intro 8808
mp 1124 2248 8809
imp 8786 715
spec 764 351 2248
spec 8811 1 8812
= 7035 8779
imp 8814 89
all 8815
imp 8816 89
imp 8817 89
all 8818
imp 8819 89
spec 8747 1 2248
mp 702 8821 2248
subst 7216 1 0 8822 7235
mp 8820 2248 8823
intro 8824
gen 8825
mp 7207 7209 8826
intro 8827
dne 8828
mp 8786 8813 8829
mp 715 8031 8830
intro 8831
mp 1125 8810 8832
intro 8833
gen 8834
mp 1129 8778 8835
intro 8836
imp 604 114
imp 2270 8838
imp 948 8839
all 8840
spec 938 5 2248
spec 8841 1 8842
spec 936 17 8843
+ 235 158
= 8845 835
imp 8846 89
all 8847
imp 8848 89
imp 8849 89
all 8850
imp 8851 89
+ 372 768
= 767 8853
imp 8854 89
all 8855
imp 8856 89
imp 8857 89
all 8858
imp 8859 89
+ 372 766
= 8861 769
imp 8862 89
all 8863
imp 8864 89
imp 8865 89
all 8866
imp 8867 89
imp 8868 776
imp 8860 8869
= 7522 2071
imp 8871 89
all 8872
imp 8873 89
imp 8874 89
all 8875
imp 8876 89
= 7522 1212
imp 8878 89
all 8879
imp 8880 89
imp 8881 89
all 8882
imp 8883 89
imp 1219 8884
imp 8877 8885
all 8886
all 8887
spec 960 5 2248
spec 8888 1 8889
spec 958 122 8890
spec 8870 17 8891
imp 594 2479
= 640 235
imp 8894 89
all 8895
imp 8896 89
imp 8897 89
imp 579 8898
imp 8899 89
imp 600 8900
imp 8901 89
imp 8893 8902
imp 8903 89
= 777 8853
imp 8905 89
all 8906
imp 8907 89
imp 8908 89
all 8909
imp 8910 89
imp 8904 8911
imp 595 8128
= 659 372
imp 8914 89
all 8915
imp 8916 89
imp 8917 89
imp 229 8918
imp 8919 89
imp 627 8920
imp 8921 89
imp 8913 8922
imp 8923 89
+ 459 639
= 750 8925
imp 8926 89
all 8927
imp 8928 89
imp 8929 89
all 8930
imp 8931 89
imp 8924 8932
all 8933
spec 845 122 2248
spec 8934 5 8935
spec 8912 1 8936
mp 1114 8937 2248
mp 7228 8892 8938
mp 8852 8939 2248
mp 842 8844 8940
mp 1111 2248 2248
intro 8942
intro 8943
mp 1113 2248 8944
intro 8945
dne 8946
= 425 256
imp 8948 89
all 8949
imp 8950 89
= 425 233
imp 8952 89
all 8953
imp 8954 89
imp 3851 573
imp 8955 8956
spec 2533 178 2534
spec 8957 5 8958
= 2 122
imp 8960 89
all 8961
imp 8962 89
imp 107 429
spec 185 0 2248
spec 8964 17 8965
spec 107 17 2248
mp 8963 8966 8967
mp 8951 8959 8968
mp 4119 8969 2248
mp 627 8947 8970
mp 1109 8971 4211
intro 8972
dne 8973
mp 229 8941 8974
mp 4119 8975 2248
intro 8976
gen 8977
intro 8978
intro 8979
gen 8980
gen 8981
gen 8982
mp 1121 8837 8983
intro 8984
+ 137 158
= 8986 751
imp 8987 89
all 8988
imp 8989 89
imp 8990 89
all 8991
imp 8992 89
+ 0 768
= 777 8994
imp 8995 89
all 8996
imp 8997 89
imp 8998 89
all 8999
imp 9000 89
imp 9001 739
spec 764 5 2248
spec 9002 17 9003
+ 235 766
= 9005 769
imp 9006 89
all 9007
imp 9008 89
imp 9009 89
all 9010
imp 9011 89
+ 17 859
= 9013 872
imp 9014 89
all 9015
imp 9016 89
imp 9017 89
all 9018
imp 9019 89
imp 948 9020
all 9021
spec 788 5 2248
spec 9022 1 9023
spec 786 17 9024
+ 235 768
= 777 9026
imp 9027 89
all 9028
imp 9029 89
imp 9030 89
all 9031
imp 9032 89
imp 651 9033
spec 7192 5 7193
spec 9034 1 9035
mp 670 9036 2248
mp 842 9025 9037
subst 9012 1 0 2248 9038
mp 8993 9004 9039
intro 9040
mp 1085 2248 9041
imp 594 201
= 640 0
imp 9044 89
all 9045
imp 9046 89
imp 9047 89
imp 579 9048
imp 9049 89
imp 600 9050
imp 9051 89
imp 9043 9052
imp 9053 89
imp 9054 89
all 9055
imp 1077 89
all 9057
imp 9058 89
spec 674 0 2248
spec 9059 5 9060
imp 2410 201
+ 768 5
= 9063 0
imp 9064 89
all 9065
imp 9066 89
imp 9067 89
imp 604 9068
imp 9069 89
imp 6395 9070
imp 9071 89
imp 9062 9072
imp 9073 89
imp 9074 201
spec 1079 17 2248
spec 9075 1 9076
mp 9054 9077 2248
= 9005 8994
imp 9079 89
all 9080
imp 9081 89
imp 9082 89
all 9083
imp 9084 89
imp 9085 114
imp 114 9085
imp 9087 89
imp 9086 9088
= 17 137
imp 2410 9090
+ 768 122
= 9092 235
imp 9093 89
all 9094
imp 9095 89
imp 9096 89
imp 5098 9097
imp 9098 89
imp 6395 9099
imp 9100 89
imp 9091 9101
imp 9102 89
+ 372 859
+ 0 862
= 9104 9105
imp 9106 89
all 9107
imp 9108 89
imp 9109 89
all 9110
imp 9111 89
imp 9112 810
imp 810 9112
imp 9114 89
imp 9113 9115
imp 9116 89
imp 9074 9117
imp 9103 9118
= 5 235
imp 989 9120
= 1000 372
imp 9122 89
all 9123
imp 9124 89
imp 9125 89
imp 999 9126
imp 9127 89
imp 995 9128
imp 9129 89
imp 9121 9130
imp 9131 89
imp 989 201
= 1013 0
imp 9134 89
all 9135
imp 9136 89
imp 9137 89
imp 803 9138
imp 9139 89
imp 995 9140
imp 9141 89
imp 9133 9142
imp 9143 89
+ 459 1025
+ 0 1027
= 9145 9146
imp 9147 89
all 9148
imp 9149 89
imp 9150 89
all 9151
imp 9152 89
imp 9153 114
imp 114 9153
imp 9155 89
imp 9154 9156
imp 9157 89
imp 9144 9158
imp 9132 9159
all 9160
= 235 0
= 5 372
imp 9162 9163
= 425 372
imp 9165 89
all 9166
imp 9167 89
+ 1027 17
= 9169 459
imp 9170 89
all 9171
imp 9172 89
imp 9173 89
imp 1304 9174
imp 9175 89
imp 9168 9176
imp 9177 89
imp 9164 9178
imp 9179 89
imp 9162 657
+ 1027 5
= 9182 122
imp 9183 89
all 9184
imp 9185 89
imp 9186 89
imp 2289 9187
imp 9188 89
imp 9168 9189
imp 9190 89
imp 9181 9191
imp 9192 89
+ 511 2290
+ 137 2292
= 9194 9195
imp 9196 89
all 9197
imp 9198 89
imp 9199 89
all 9200
imp 9201 89
imp 9202 114
imp 114 9202
imp 9204 89
imp 9203 9205
imp 9206 89
imp 9193 9207
imp 9180 9208
all 9209
all 9210
= 372 0
imp 9212 990
= 425 459
imp 9214 89
all 9215
imp 9216 89
+ 2292 17
= 9218 137
imp 9219 89
all 9220
imp 9221 89
imp 9222 89
imp 510 9223
imp 9224 89
imp 9217 9225
imp 9226 89
imp 9213 9227
imp 9228 89
imp 9212 657
+ 2292 5
= 9231 122
imp 9232 89
all 9233
imp 9234 89
imp 9235 89
imp 2354 9236
imp 9237 89
imp 9217 9238
imp 9239 89
imp 9230 9240
imp 9241 89
+ 137 1402
= 7434 9243
imp 9244 89
all 9245
imp 9246 89
imp 9247 89
all 9248
imp 9249 89
imp 9250 114
imp 114 9250
imp 9252 89
imp 9251 9253
imp 9254 89
imp 9242 9255
imp 9229 9256
all 9257
all 9258
all 9259
spec 1046 17 2248
spec 9260 122 9261
spec 9211 0 9262
spec 9161 5 9263
spec 9119 1 9264
mp 1060 9265 2248
mp 9054 9266 2248
mp 9086 2248 2248
intro 9268
intro 9269
mp 9089 9267 9270
intro 9271
dne 9272
= 639 137
imp 9274 89
all 9275
imp 9276 89
= 768 5
imp 9278 89
all 9279
imp 9280 89
= 9013 9105
imp 9282 89
all 9283
imp 9284 89
imp 9285 89
all 9286
imp 9287 89
imp 9281 9288
spec 891 17 2248
spec 9289 122 9290
mp 9277 9291 2248
mp 9085 9273 9292
subst 810 1 0 9078 9293
mp 595 2248 9294
intro 9295
gen 9296
mp 9056 9061 9297
intro 9298
dne 9299
intro 9300
mp 1086 9042 9301
intro 9302
intro 9303
gen 9304
gen 9305
gen 9306
mp 1093 8985 9307
intro 9308
imp 595 3575
+ 70 0
= 9311 0
imp 9312 89
all 9313
imp 9314 89
imp 9315 89
imp 627 9316
imp 9317 89
imp 627 9318
imp 9319 89
imp 9310 9320
imp 9321 89
= 1049 0
imp 9323 89
all 9324
imp 9325 89
imp 9326 89
imp 933 9327
imp 9328 89
imp 600 9329
imp 9330 89
imp 596 9331
imp 9332 89
imp 9054 114
imp 9333 9334
imp 2410 595
+ 768 17
= 9337 0
imp 9338 89
all 9339
imp 9340 89
imp 9341 89
imp 2270 9342
imp 9343 89
imp 6395 9344
imp 9345 89
imp 9336 9346
imp 9347 89
imp 9074 114
imp 9348 9349
all 9350
all 9335
all 9352
spec 1065 0 2248
spec 9353 5 9354
spec 9351 1 9355
spec 9335 0 9356
mp 1077 9357 2248
intro 3658
mp 9310 2248 9359
* 5 0
+ 9361 0
= 9362 0
spec 9313 0 2248
* 17 0
+ 9365 0
= 9366 1
= 9366 3790
mul0 5
law 9369
refl 9362
law 9371
subst 9368 9361 0 9370 9372
subst 9367 6066 0 6068 9373
mp 9363 9364 9374
intro 9375
mp 9315 2729 9376
intro 9377
intro 9378
mp 9319 9360 9379
intro 9380
mp 9322 9358 9381
intro 9382
gen 9383
gen 9384
mp 1080 9309 9385
intro 9386
imp 5098 1051
imp 9388 89
= 9337 235
imp 9390 89
all 9391
imp 9392 89
imp 9393 89
imp 2270 9394
imp 9395 89
= 122 17
imp 793 9391
imp 9398 89
imp 9397 89
imp 114 9400
= 234 235
imp 9402 89
all 9403
imp 9404 89
+ 766 122
= 9406 235
imp 9407 89
imp 9405 9408
imp 9409 89
= 1842 372
imp 9411 89
all 9412
imp 9413 89
+ 4839 137
= 9415 372
imp 9416 89
imp 9414 9417
imp 9418 89
+ 859 1
= 9420 372
imp 9421 89
imp 2289 9422
imp 9423 89
= 137 1
imp 9425 89
imp 37 9426
imp 9427 89
imp 9424 9428
imp 9419 9429
= 4486 459
imp 9431 89
all 9432
imp 9433 89
+ 7096 235
= 9435 459
imp 9436 89
imp 9434 9437
imp 9438 89
+ 1025 1
= 9440 459
imp 9441 89
imp 2354 9442
imp 9443 89
= 235 1
imp 9445 89
imp 809 9446
imp 9447 89
imp 9444 9448
imp 9439 9449
all 9450
= 396 511
imp 9452 89
all 9453
imp 9454 89
* 459 137
+ 9456 17
= 9457 511
imp 9458 89
imp 9455 9459
imp 9460 89
+ 2290 1
= 9462 511
imp 9463 89
imp 2422 9464
imp 9465 89
= 137 5
imp 9467 811
imp 9468 89
imp 9466 9469
imp 9461 9470
all 9471
all 9472
= 396 1415
imp 9474 89
all 9475
imp 9476 89
* 511 122
+ 9478 17
= 9479 1415
imp 9480 89
imp 9477 9481
imp 9482 89
= 7 1415
imp 9484 89
all 9485
imp 9486 89
+ 1400 1
= 9488 1415
imp 9489 89
imp 9487 9490
imp 9491 89
imp 9492 813
imp 9483 9493
all 9494
all 9495
all 9496
= 795 1369
imp 9498 89
imp 793 9499
imp 9500 89
= 804 1369
imp 9502 89
imp 803 9503
imp 9504 89
imp 9505 813
imp 9501 9506
all 9507
all 9508
all 9509
all 9510
spec 820 235 2248
spec 9511 137 9512
spec 9497 5 9513
spec 9473 122 9514
spec 9451 1 9515
spec 9430 17 9516
mp 9410 9517 2248
mp 9399 9518 2248
mp 9397 2248 2248
intro 9520
intro 9521
mp 9401 9519 9522
intro 9523
dne 9524
intro 9525
mp 793 2248 2248
mp 9390 9527 2248
intro 9528
mp 9399 9526 9529
mp 9397 2248 9530
intro 9531
gen 9532
mp 9392 2248 9533
intro 9534
dne 9535
intro 9536
mp 9393 2248 2248
intro 9538
intro 9539
mp 9395 2248 9540
intro 9541
dne 9542
mp 9393 9537 9543
intro 9544
mp 2270 2248 2248
intro 9546
intro 9547
mp 9395 2248 9548
intro 9549
dne 9550
mp 2270 9545 9551
intro 9552
= 5 137
imp 2410 9554
imp 6395 9396
imp 9556 89
imp 9555 9557
mp 9556 2248 2248
intro 9559
intro 9560
mp 9558 2248 9561
intro 9562
dne 9563
= 0 122
imp 9565 89
= 2 137
imp 9567 89
all 9568
imp 9569 89
spec 4141 122 4142
spec 107 122 2248
mp 9570 9571 9572
subst 201 0 122 2248 3658
mp 2410 2248 9574
intro 9575
mp 9566 9573 9576
mp 6395 9564 9577
mp 9396 9553 9578
intro 9579
mp 5098 2248 2248
mp 1050 9581 2248
intro 9582
mp 9389 9580 9583
mp 37 2248 9584
intro 9585
gen 9586
mp 1052 2248 9587
intro 9588
dne 9589
intro 9590
mp 1053 2248 2248
intro 9592
intro 9593
mp 1055 2248 9594
intro 9595
dne 9596
mp 1053 9591 9597
intro 9598
mp 933 2248 2248
intro 9600
intro 9601
mp 1055 2248 9602
intro 9603
dne 9604
mp 933 9599 9605
intro 9606
mp 1057 2248 2248
intro 9608
intro 9609
mp 1059 2248 9610
intro 9611
dne 9612
imp 4708 89
spec 4141 17 4142
mp 8963 9615 8967
subst 201 0 17 2248 3658
mp 594 2248 9617
intro 9618
mp 9614 9616 9619
mp 600 9613 9620
mp 1056 9607 9621
mp 114 2248 9622
intro 9623
mp 638 2248 2248
intro 9625
intro 9626
mp 650 2248 9627
intro 9628
dne 9629
mp 594 9630 2248
subst 680 1 122 9631 2591
mp 1048 2248 2248
intro 9633
intro 9634
mp 1059 2248 9635
intro 9636
dne 9637
mp 594 9638 2248
subst 810 122 1 9632 9639
mp 114 2248 9640
intro 9641
mp 2350 9624 9642
intro 9643
dne 9644
intro 9645
intro 9646
gen 9647
gen 9648
gen 9649
gen 9650
mp 1066 9387 9651
intro 9652
imp 989 89
= 7415 7280
imp 9655 89
all 9656
imp 9657 89
imp 9658 89
all 9659
imp 9660 89
= 396 372
imp 9662 89
all 9663
imp 9664 89
imp 2289 810
imp 9665 9666
imp 9661 9667
imp 2354 114
imp 510 9669
imp 7314 9670
all 9671
spec 938 137 2248
spec 9672 5 9673
spec 9668 1 9674
= 1026 1212
imp 9676 89
all 9677
imp 9678 89
imp 9679 89
all 9680
imp 9681 89
+ 372 2292
= 7415 9683
imp 9684 89
all 9685
imp 9686 89
imp 9687 89
all 9688
imp 9689 89
= 7358 7280
imp 9691 89
all 9692
imp 9693 89
imp 9694 89
all 9695
imp 9696 89
imp 9697 9661
imp 9690 9698
= 7434 7307
imp 9700 89
all 9701
imp 9702 89
imp 9703 89
all 9704
imp 9705 89
imp 7314 9706
imp 7441 9707
all 9708
spec 7353 5 7354
spec 9709 122 9710
spec 9699 1 9711
imp 9162 2479
= 9182 235
imp 9714 89
all 9715
imp 9716 89
imp 9717 89
imp 2289 9718
imp 9719 89
imp 9168 9720
imp 9721 89
imp 9713 9722
imp 9723 89
+ 17 2290
= 9725 9683
imp 9726 89
all 9727
imp 9728 89
imp 9729 89
all 9730
imp 9731 89
imp 9724 9732
spec 8934 137 8935
spec 9733 5 9734
mp 1011 9735 2248
mp 2093 9712 9736
+ 235 2290
= 9738 7280
imp 9739 89
all 9740
imp 9741 89
imp 9742 89
all 9743
imp 9744 89
imp 9745 9697
imp 7366 9746
= 7377 7307
imp 9748 89
all 9749
imp 9750 89
imp 9751 89
all 9752
imp 9753 89
imp 7314 9754
imp 7384 9755
all 9756
spec 7353 122 7354
spec 9757 17 9758
spec 9747 1 9759
mp 1035 9760 2248
+ 122 2290
= 9762 7280
imp 9763 89
all 9764
imp 9765 89
imp 9766 89
all 9767
imp 9768 89
= 9725 7416
imp 9770 89
all 9771
imp 9772 89
imp 9773 89
all 9774
imp 9775 89
imp 9769 9776
= 1401 7298
imp 9778 89
all 9779
imp 9780 89
imp 9781 89
all 9782
imp 9783 89
imp 7314 9784
all 9785
spec 788 137 2248
spec 9786 1 9787
spec 9777 17 9788
imp 9162 637
= 9182 137
imp 9791 89
all 9792
imp 9793 89
imp 9794 89
imp 2289 9795
imp 9796 89
imp 9168 9797
imp 9798 89
imp 9790 9799
imp 9800 89
= 9725 7359
imp 9802 89
all 9803
imp 9804 89
imp 9805 89
all 9806
imp 9807 89
imp 9801 9808
spec 7192 137 7193
spec 9809 1 9810
mp 1024 9811 2248
mp 2101 9789 9812
mp 8884 9761 9813
mp 9682 9737 9814
mp 1219 9675 9815
mp 1008 2248 2248
intro 9817
intro 9818
mp 1010 2248 9819
intro 9820
dne 9821
= 0 137
imp 9823 89
= 2 235
imp 9825 89
all 9826
imp 9827 89
spec 4141 137 4142
spec 107 137 2248
mp 9828 9829 9830
subst 201 0 137 2248 3658
mp 989 2248 9832
intro 9833
mp 9824 9831 9834
mp 995 9822 9835
mp 999 2248 2248
intro 9837
intro 9838
mp 1006 9836 9839
intro 9840
dne 9841
mp 999 9816 9842
mp 1021 2248 2248
intro 9844
intro 9845
mp 1023 2248 9846
intro 9847
dne 9848
mp 995 9849 9835
mp 803 2248 2248
intro 9851
intro 9852
mp 1019 9850 9853
intro 9854
dne 9855
mp 803 9843 9856
mp 114 2248 9857
intro 9858
mp 1012 2248 2248
intro 9860
intro 9861
mp 1023 2248 9862
intro 9863
dne 9864
mp 989 9865 2248
subst 680 1 17 9866 2591
+ 235 972
+ 137 48
= 9868 9869
imp 9870 89
all 9871
imp 9872 89
imp 9873 89
all 9874
imp 9875 89
imp 9876 9397
imp 9397 9876
imp 9878 89
imp 9877 9879
+ 372 972
= 9881 974
imp 9882 89
all 9883
imp 9884 89
imp 9885 89
all 9886
imp 9887 89
imp 9888 9425
imp 9425 9888
imp 9890 89
imp 9889 9891
imp 9892 89
spec 987 122 2248
spec 9893 17 9894
mp 9877 2248 2248
intro 9896
intro 9897
mp 9880 9895 9898
intro 9899
dne 9900
+ 372 69
+ 235 70
= 9902 9903
imp 9904 89
all 9905
imp 9906 89
imp 9907 89
all 9908
imp 9909 89
subst 9910 137 0 2248 2248
mp 9876 9901 9911
subst 9425 17 1 9867 9912
mp 991 2248 2248
intro 9914
intro 9915
mp 1010 2248 9916
intro 9917
dne 9918
mp 989 9919 2248
subst 810 122 1 9913 9920
mp 114 2248 9921
intro 9922
mp 9654 9859 9923
intro 9924
dne 9925
intro 9926
mp 1036 2248 9927
= 1211 1028
imp 9929 89
all 9930
imp 9931 89
imp 9932 89
all 9933
imp 9934 89
= 7358 9195
imp 9936 89
all 9937
imp 9938 89
imp 9939 89
all 9940
imp 9941 89
imp 9661 9697
imp 9942 9943
spec 9757 5 9758
spec 9944 17 9945
= 9725 9195
imp 9947 89
all 9948
imp 9949 89
imp 9950 89
all 9951
imp 9952 89
imp 9661 9953
spec 9786 5 9787
spec 9954 122 9955
mp 2093 9956 9736
mp 2078 9946 9957
subst 657 5 1 2248 5693
subst 9808 1 5 9959 9812
mp 9935 9958 9960
intro 9961
mp 1037 9928 9962
intro 9963
intro 9964
intro 9965
gen 9966
gen 9967
gen 9968
gen 9969
gen 9970
mp 1047 9653 9971
intro 9972
* 0 17
+ 137 9974
= 9975 1
= 973 1
add0 17
law 9978
= 973 123
refl 974
law 9981
subst 9980 48 0 6190 9982
subst 9977 8394 17 9979 9983
subst 9976 974 17 9984 2248
= 1 9975
= 9975 138
spec 49 5 2248
refl 973
law 9989
subst 9987 972 0 9988 9990
subst 9976 1481 122 5600 9991
subst 9986 973 122 9992 9990
subst 9425 973 17 9985 9993
mp 9397 2248 9994
intro 9995
gen 9996
mp 977 2248 9997
intro 9998
dne 9999
mp 37 2248 10000
intro 10001
gen 10002
mp 980 2248 10003
intro 10004
dne 10005
intro 10006
mp 982 2248 10007
+ 137 972
= 10009 974
imp 10010 89
all 10011
imp 10012 89
imp 10013 89
all 10014
imp 10015 89
+ 17 972
= 10017 974
imp 10018 89
all 10019
imp 10020 89
imp 10021 89
all 10022
imp 10023 89
spec 970 0 2248
spec 10024 5 10025
subst 10016 5 1 2248 10026
intro 10027
mp 983 10008 10028
intro 10029
gen 10030
gen 10031
mp 988 9973 10032
intro 10033
+ 5 9365
+ 5 70
= 10035 10036
imp 10037 89
all 10038
imp 10039 89
spec 967 0 2248
+ 1 9361
= 10042 10042
spec 10038 0 2248
refl 10042
law 10045
mp 10043 10044 10046
intro 10047
mp 10040 10041 10048
intro 10049
gen 10050
gen 10051
mp 971 10034 10052
intro 10053
= 9738 9195
imp 10055 89
all 10056
imp 10057 89
imp 10058 89
all 10059
= 7377 1403
imp 10061 89
all 10062
imp 10063 89
imp 10064 89
all 10065
imp 10066 89
+ 511 2307
+ 372 2309
= 10068 10069
imp 10070 89
all 10071
imp 10072 89
imp 10073 89
all 10074
imp 10075 89
* 511 143
+ 459 10077
= 10078 1403
imp 10079 89
all 10080
imp 10081 89
spec 10074 145 2248
* 459 145
+ 372 10084
* 459 25
+ 137 10086
= 10085 10087
spec 10080 25 2248
= 10078 1
* 459 122
+ 372 10091
+ 10092 2290
* 511 137
+ 459 10094
* 511 17
+ 10095 10096
= 10097 1
+ 235 7385
+ 10099 2290
+ 372 9478
+ 10101 10096
= 10102 1
+ 9738 7385
+ 372 10096
+ 10105 9478
= 10106 1
+ 9195 7385
+ 7434 9478
= 10109 1
* 1 459
+ 7850 137
+ 10111 10112
* 511 145
+ 235 10114
= 1 10115
= 10115 1
+ 10111 7850
+ 137 10118
* 122 511
+ 512 10120
+ 235 10121
= 10122 1
+ 137 7850
+ 10111 10124
+ 235 10120
+ 512 10126
+ 512 1
= 10127 10128
spec 7710 7850 7711
refl 10125
law 10131
subst 10129 10124 10112 10130 10132
+ 235 10128
+ 512 4834
= 10134 10135
+ 372 8
+ 5 4952
= 10137 10138
all 10139
spec 34 137 2248
spec 10140 10111 10141
spec 10136 7850 10142
subst 10123 10125 10113 10133 10143
= 10115 4834
= 10114 1
* 459 42
* 511 920
= 10148 1
+ 2292 7385
+ 1400 9478
= 10151 1
+ 10111 7385
+ 512 9478
= 10154 10128
* 1 511
= 1402 10156
spec 66 459 2248
spec 10157 17 10158
refl 10153
law 10160
subst 10155 7385 7850 10159 10161
+ 1 9478
= 10151 10163
spec 10157 1 10158
refl 10150
law 10166
subst 10164 2292 10111 10165 10167
subst 10152 10153 10118 10162 10168
* 511 8
+ 1400 1402
= 10170 10171
* 1415 8
+ 2307 2309
= 10173 10174
all 10175
spec 74 459 2248
spec 10176 1 10177
spec 10172 17 10178
subst 10149 10150 10118 10169 10179
= 10114 1402
+ 1 122
= 123 10182
spec 15 17 2248
spec 10183 1 10184
refl 10086
law 10186
subst 10181 25 42 10185 10187
subst 10146 10147 10118 10180 10188
refl 10087
law 10190
subst 10145 10086 10118 10189 10191
subst 10117 10119 10113 10144 10192
subst 10116 10087 10113 10193 10191
+ 10111 137
+ 10195 7850
+ 512 235
+ 10197 10120
= 10198 1
+ 10197 1
= 10200 10135
* 17 1415
+ 10202 5
+ 10203 1
+ 10202 8
= 10204 10205
all 10206
spec 23 10111 2248
spec 10207 137 10208
spec 10201 7850 10209
subst 10199 10125 10113 10133 10210
+ 10195 7385
+ 10197 9478
= 10213 10200
refl 10212
law 10215
subst 10214 7385 7850 10159 10216
= 10109 10163
= 7434 1
+ 137 10111
spec 7710 10111 7711
= 7434 4834
refl 9195
law 10223
subst 10222 2292 10111 10165 10224
subst 10219 10220 10195 10221 10225
refl 10108
law 10227
subst 10218 9195 10195 10226 10228
subst 10110 10212 10196 10217 10229
subst 10110 10196 10113 10211 10230
subst 10110 10113 10087 10194 10231
= 10106 10163
refl 10104
law 10234
subst 10233 9738 9195 2248 10235
subst 10107 10108 10087 10232 10236
+ 7850 235
+ 460 10238
= 1 10106
+ 460 235
+ 10241 7850
* 17 511
+ 10243 372
+ 10244 10120
= 10245 1
+ 235 7850
+ 460 10247
+ 372 10120
+ 10243 10249
+ 10243 1
= 10250 10251
+ 1 372
= 4952 10253
spec 15 235 2248
spec 10254 7850 10255
refl 10248
law 10257
subst 10252 10247 10238 10256 10258
+ 10244 1
+ 10243 4952
= 10260 10261
* 122 1415
+ 10263 5
+ 10264 1
+ 10263 8
= 10265 10266
all 10267
spec 23 460 2248
spec 10268 235 10269
spec 10262 7850 10270
subst 10246 10248 10239 10259 10271
+ 10241 7385
+ 10244 9478
= 10274 10260
refl 10273
law 10276
subst 10275 7385 7850 10159 10277
= 10105 1
+ 235 460
spec 10254 460 10255
= 10105 4952
spec 10157 5 10158
refl 9738
law 10284
subst 10282 2290 460 10283 10285
subst 10279 10280 10241 10281 10286
subst 10233 9738 10241 10287 10235
subst 10107 10273 10242 10278 10288
subst 10107 10242 10239 10272 10289
subst 10240 10104 10239 10290 10235
+ 10238 460
+ 10120 372
+ 10293 10243
= 10294 1
+ 7850 10241
+ 10120 10251
+ 10120 1
+ 10243 10298
= 10297 10299
* 137 1415
+ 10301 8
+ 10301 1
+ 5 10303
= 10302 10304
all 10305
spec 34 7850 2248
spec 10306 460 10307
spec 10300 235 10308
+ 7850 10280
+ 372 10243
+ 10120 10311
= 10312 10298
refl 10310
law 10314
subst 10313 10280 10241 10281 10315
+ 10293 1
+ 10120 4952
= 10317 10318
+ 10301 5
+ 10320 1
= 10321 10302
all 10322
spec 23 7850 2248
spec 10323 235 10324
spec 10319 460 10325
subst 10295 10310 10296 10316 10326
subst 10295 10296 10239 10309 10327
+ 10238 2290
+ 10293 10096
= 10330 10317
refl 10329
law 10332
subst 10331 2290 460 10283 10333
+ 1 10096
= 10102 10335
= 10101 1
= 10101 4952
refl 10099
law 10339
subst 10338 7385 7850 10159 10340
subst 10337 10247 10238 10256 10341
refl 10100
law 10343
subst 10336 10099 10238 10342 10344
subst 10103 10329 10292 10334 10345
subst 10103 10292 10239 10328 10346
subst 10103 10239 10104 10291 10347
subst 10103 10104 10087 10237 10348
= 10097 10335
refl 10093
law 10351
subst 10350 10092 10099 2248 10352
subst 10098 10100 10087 10349 10353
+ 7902 372
+ 460 10355
= 1 10097
+ 10355 460
* 137 511
+ 10359 459
+ 10360 10243
= 10361 1
+ 460 372
+ 7902 10363
+ 10359 10251
+ 10359 1
+ 10243 10366
= 10365 10367
* 235 1415
+ 10369 8
+ 10369 1
+ 5 10371
= 10370 10372
all 10373
spec 34 7902 2248
spec 10374 460 10375
spec 10368 372 10376
+ 372 460
+ 7902 10378
+ 459 10243
+ 10359 10380
= 10381 10366
+ 459 1
+ 1 459
= 10383 10384
spec 15 372 2248
spec 10385 460 10386
refl 10379
law 10388
subst 10382 10378 10363 10387 10389
+ 10360 1
+ 10359 10383
= 10391 10392
+ 10369 5
+ 10394 1
= 10395 10370
all 10396
spec 23 7902 2248
spec 10397 372 10398
spec 10393 460 10399
subst 10362 10379 10364 10390 10400
subst 10362 10364 10356 10377 10401
+ 10355 2290
+ 10360 10096
= 10404 10391
refl 10403
law 10406
subst 10405 2290 460 10283 10407
= 10095 1
+ 372 7902
spec 10385 7902 10386
= 10095 10383
spec 10157 122 10158
refl 10092
law 10414
subst 10412 10091 7902 10413 10415
subst 10409 10410 10355 10411 10416
subst 10350 10092 10355 10417 10352
subst 10098 10403 10358 10408 10418
subst 10098 10358 10356 10402 10419
subst 10357 10093 10356 10420 10352
+ 460 7902
+ 372 10422
+ 10243 10359
+ 459 10424
= 10425 1
+ 460 10410
+ 459 10359
+ 10243 10428
= 10429 10251
refl 10427
law 10431
subst 10430 10410 10355 10411 10432
+ 459 10251
+ 10243 10383
= 10434 10435
+ 511 8
+ 511 1
+ 5 10438
= 10437 10439
all 10440
spec 34 372 2248
spec 10441 460 10442
spec 10436 7902 10443
subst 10426 10427 10356 10433 10444
= 10078 10383
= 10077 1
* 459 920
* 511 858
= 10449 1
+ 2290 10091
+ 10096 10094
= 10452 1
+ 460 10091
+ 10243 10094
= 10455 10251
refl 10454
law 10457
subst 10456 10091 7902 10413 10458
+ 1 10094
= 10452 10460
refl 10451
law 10462
subst 10461 2290 460 10283 10463
subst 10453 10454 10422 10459 10464
* 511 25
+ 10096 1402
= 10466 10467
spec 10176 5 10177
spec 10468 122 10469
subst 10450 10451 10422 10465 10470
= 10077 1402
spec 5591 5 5592
refl 10084
law 10474
subst 10472 145 920 10473 10475
subst 10447 10448 10422 10471 10476
refl 10085
law 10478
subst 10446 10084 10422 10477 10479
subst 10090 10423 10356 10445 10480
subst 10090 10356 10093 10421 10481
subst 10090 10093 10087 10354 10482
mp 10088 10089 10483
intro 10484
mp 10082 10083 10485
intro 10486
mp 10076 2248 10487
intro 10488
gen 10489
mp 10057 2248 10490
intro 10491
dne 10492
mp 10067 2248 10493
intro 10494
gen 10495
mp 10060 2248 10496
intro 10497
dne 10498
mp 9942 2248 10499
intro 10500
gen 10501
mp 875 2248 10502
intro 10503
dne 10504
mp 2078 2248 10505
intro 10506
gen 10507
mp 878 2248 10508
intro 10509
dne 10510
intro 10511
intro 10512
gen 10513
gen 10514
gen 10515
gen 10516
mp 961 10054 10517
intro 10518
imp 1894 810
imp 131 10520
spec 224 5 2248
spec 10521 1 10522
+ 5 137
= 396 10524
imp 10525 89
all 10526
imp 10527 89
imp 10528 131
imp 955 10529
+ 5 235
= 179 10531
imp 10532 89
all 10533
imp 10534 89
imp 10535 118
imp 1219 10536
all 10537
spec 928 17 2248
spec 10538 5 10539
spec 10530 1 10540
mp 776 10541 2248
= 123 920
imp 10543 89
all 10544
imp 10545 89
imp 4857 3841
imp 5098 10547
spec 3854 17 3855
spec 10548 42 10549
mp 933 10550 2248
spec 10544 1 2248
mp 8388 10552 10185
intro 10553
mp 10546 10551 10554
mp 924 10542 10555
mp 118 10523 10556
= 7 861
imp 10558 89
all 10559
imp 10560 89
= 179 10524
imp 10562 89
all 10563
imp 10564 89
imp 10565 118
imp 948 10566
spec 10538 1 10539
spec 10567 5 10568
+ 137 862
= 9013 10570
imp 10571 89
all 10572
imp 10573 89
imp 10574 89
all 10575
imp 10576 89
imp 955 10577
= 2094 2071
imp 10579 89
all 10580
imp 10581 89
imp 10582 89
all 10583
imp 10584 89
imp 1219 10585
all 10586
spec 788 17 2248
spec 10587 5 10588
spec 10578 1 10589
mp 776 10590 2248
mp 785 10569 10591
= 123 861
imp 10593 89
all 10594
imp 10595 89
imp 4857 196
imp 2270 10597
+ 5 17
spec 4122 17 4123
spec 10598 10599 10600
mp 579 10601 2248
= 18 10599
spec 10594 5 2248
spec 10183 5 10184
mp 10603 10604 10605
intro 10606
mp 10596 10602 10607
mp 10561 10592 10608
mp 214 10557 10609
intro 10610
intro 10611
intro 10612
gen 10613
gen 10614
gen 10615
mp 939 10519 10616
intro 10617
+ 920 1
= 10619 17
imp 10620 89
all 10621
imp 10622 89
= 396 858
imp 10624 89
all 10625
imp 10626 89
+ 858 1
= 10628 5
imp 10629 89
all 10630
imp 10631 89
imp 10632 3841
imp 10627 10633
spec 3854 42 3855
spec 10634 5 10635
mp 924 10636 2248
imp 196 10632
imp 948 10638
+ 17 235
+ 10640 1
= 10641 5
imp 10642 89
all 10643
imp 10644 89
imp 196 10645
imp 1219 10646
all 10647
spec 918 17 2248
spec 10648 1 10649
spec 10639 5 10650
mp 785 10651 10591
mp 210 5152 2248
mp 229 10652 10653
mp 10623 10637 10654
mp 3828 3829 10655
intro 10656
dne 10657
intro 10658
intro 10659
gen 10660
gen 10661
gen 10662
mp 929 10618 10663
intro 10664
= 123 256
imp 10666 89
all 10667
imp 10668 89
imp 3841 131
imp 10669 10670
= 138 17
imp 10672 89
all 10673
imp 10674 89
imp 118 4857
imp 10675 10676
all 10677
spec 135 5 2248
spec 10678 6 10679
spec 10671 1 10680
mp 5848 10681 5862
mp 196 10682 2248
+ 122 137
+ 10684 1
= 10685 17
imp 10686 89
all 10687
imp 10688 89
= 169 17
imp 10690 89
all 10691
imp 10692 89
= 10685 145
imp 10694 89
all 10695
imp 10696 89
+ 137 235
+ 10698 1
= 10699 143
imp 10700 89
all 10701
imp 10702 89
= 144 5
imp 10704 89
all 10705
imp 10706 89
= 10699 5
imp 10708 89
all 10709
imp 10710 89
imp 10707 10711
imp 10703 10712
+ 235 372
+ 10714 1
= 10715 17
imp 10716 89
all 10717
imp 10718 89
= 10715 5
imp 10720 89
all 10721
imp 10722 89
imp 118 10723
imp 10719 10724
all 10725
spec 135 861 2248
spec 10726 25 10727
spec 10713 5 10728
= 4834 5
imp 10730 89
all 10731
imp 10732 89
+ 137 5
= 10699 10734
imp 10735 89
all 10736
imp 10737 89
imp 10733 10738
imp 4934 10739
+ 235 17
+ 10741 1
+ 235 5
= 10742 10743
imp 10744 89
all 10745
imp 10746 89
imp 118 10747
imp 4944 10748
all 10749
+ 372 17
+ 10751 1
= 10752 145
imp 10753 89
all 10754
imp 10755 89
imp 118 10756
imp 4956 10757
all 10758
all 10759
spec 154 17 2248
spec 10760 17 10761
spec 10750 122 10762
spec 10740 1 10763
mp 4930 10764 4971
= 862 5
imp 10766 89
all 10767
imp 10768 89
imp 202 10733
imp 10769 10770
spec 856 122 2248
spec 10771 1 10772
+ 143 862
= 871 10774
imp 10775 89
all 10776
imp 10777 89
imp 10778 89
all 10779
imp 10780 89
imp 10781 9281
imp 9281 10781
imp 10783 89
imp 10782 10784
+ 10741 1027
= 1026 10786
imp 10787 89
all 10788
imp 10789 89
imp 10790 89
all 10791
imp 10792 89
imp 10793 10769
imp 10769 10793
imp 10795 89
imp 10794 10796
imp 10797 89
+ 893 2292
= 9762 10799
imp 10800 89
all 10801
imp 10802 89
imp 10803 89
all 10804
imp 10805 89
= 1027 5
imp 10807 89
all 10808
imp 10809 89
imp 10806 10810
imp 10810 10806
imp 10812 89
imp 10811 10813
imp 10814 89
all 10815
spec 908 122 2248
spec 10816 17 10817
spec 10798 1 10818
mp 10782 2248 2248
intro 10820
intro 10821
mp 10785 10819 10822
intro 10823
dne 10824
= 1 145
refl 25
law 10827
subst 10826 25 5 2248 10828
subst 9682 5 25 10829 2248
mp 10781 10825 10830
mp 9281 10773 10831
mp 202 10832 2248
mp 4857 10765 10833
mp 10697 10729 10834
= 145 1
imp 10836 10707
spec 120 25 2248
spec 10837 5 10838
mp 115 10839 2248
mp 10693 10835 10840
intro 10841
imp 3851 2215
spec 199 17 2248
spec 10843 5 10844
mp 4119 10845 2248
= 1481 1
= 1481 123
refl 8394
law 10849
subst 10848 0 1 2592 10850
subst 10847 25 5 2248 10851
= 1 1481
subst 10853 8394 17 9979 10850
subst 2214 8394 5 10852 10854
mp 37 10846 10855
intro 10856
mp 202 10842 10857
mp 10689 2248 10858
intro 10859
gen 10860
mp 117 10683 10861
intro 10862
dne 10863
intro 10864
intro 10865
gen 10866
gen 10867
gen 10868
mp 919 10665 10869
intro 10870
imp 9288 9281
spec 764 17 2248
spec 10872 1 10873
+ 893 766
+ 1481 768
= 10875 10876
imp 10877 89
all 10878
imp 10879 89
imp 10880 89
all 10881
imp 10882 89
+ 861 859
+ 8394 862
= 10884 10885
imp 10886 89
all 10887
imp 10888 89
imp 10889 89
all 10890
imp 10891 89
= 940 9105
imp 10893 89
all 10894
imp 10895 89
imp 10896 89
all 10897
imp 10898 89
imp 10892 10899
+ 858 1025
+ 861 1027
= 10901 10902
imp 10903 89
all 10904
imp 10905 89
imp 10906 89
all 10907
imp 10908 89
imp 10909 8877
all 10910
+ 858 2290
+ 861 2292
= 10912 10913
imp 10914 89
all 10915
imp 10916 89
imp 10917 89
all 10918
imp 10919 89
imp 10920 7423
all 10921
all 10922
spec 883 17 2248
spec 10923 1 10924
spec 10911 0 10925
spec 10900 5 10926
+ 137 122
+ 10928 859
= 10929 941
imp 10930 89
all 10931
imp 10932 89
imp 10933 89
all 10934
imp 10935 89
= 1 8394
refl 5251
law 10938
subst 10937 5251 5 8398 10939
refl 8
law 10941
spec 10578 8 10589
mp 901 10943 2248
subst 10577 8 8 10942 10944
subst 10936 5 5251 10940 10945
mp 10883 10927 10946
mp 9001 10874 10947
intro 10948
mp 902 2248 10949
= 10875 778
imp 10951 89
all 10952
imp 10953 89
imp 10954 89
all 10955
imp 10956 89
+ 10928 862
= 9013 10958
imp 10959 89
all 10960
imp 10961 89
imp 10962 89
all 10963
imp 10964 89
imp 10936 10965
spec 10587 8 10588
spec 10966 5 10967
+ 1473 862
= 9013 10969
imp 10970 89
all 10971
imp 10972 89
imp 10973 89
all 10974
imp 10975 89
imp 10899 10892
imp 8877 10909
all 10978
imp 7423 10920
all 10980
all 10981
spec 888 17 2248
spec 10982 1 10983
spec 10979 0 10984
spec 10977 5 10985
spec 9289 1 9290
mp 739 10987 2248
mp 9001 10986 10988
subst 10976 8 8 10942 10989
subst 10936 5251 5 8398 10990
mp 10957 10968 10991
intro 10992
mp 903 10950 10993
intro 10994
gen 10995
gen 10996
gen 10997
mp 909 10871 10998
intro 10999
= 767 8994
imp 11001 89
all 11002
imp 11003 89
imp 11004 89
all 11005
imp 11006 89
* 122 0
+ 17 11008
= 11009 751
imp 11010 89
all 11011
imp 11012 89
spec 11005 0 2248
= 10035 8788
spec 11011 1 2248
= 11009 1
= 158 1
+ 0 158
= 1 11019
= 11019 1
+ 0 4697
spec 3 4697 2248
= 11019 2
refl 8788
law 11025
subst 11024 70 4697 6773 11026
subst 11021 11022 4697 11023 11027
subst 11020 8788 4697 11028 11026
subst 11018 4697 8788 11029 6773
refl 70
law 11031
subst 6680 70 5 2248 11032
subst 810 70 8788 11030 11033
= 11009 25
mul0 17
law 11036
refl 10035
law 11038
subst 11035 9365 0 11037 11039
subst 11017 5251 5 8398 11040
subst 11017 5 8788 11034 11041
mp 11015 11016 11042
intro 11043
mp 11013 11014 11044
intro 11045
mp 11007 2248 11046
intro 11047
gen 11048
mp 761 2248 11049
intro 11050
dne 11051
intro 11052
gen 11053
gen 11054
mp 892 11000 11055
intro 11056
+ 122 235
+ 11058 1025
+ 10684 1027
= 11059 11060
imp 11061 89
all 11062
imp 11063 89
imp 11064 89
all 11065
imp 11066 89
+ 137 372
+ 11068 2290
+ 10698 2292
= 11069 11070
imp 11071 89
all 11072
imp 11073 89
imp 11074 89
all 11075
imp 11076 89
+ 11058 4957
= 11078 11060
imp 11079 89
all 11080
imp 11081 89
spec 11075 5 2248
spec 11080 1 2248
= 11078 1
+ 17 871
+ 122 7518
= 11087 1
+ 17 872
+ 122 7522
= 11090 1
+ 6371 861
+ 10684 1025
= 1 11093
= 11093 1
+ 861 6371
+ 10684 373
= 11097 1
+ 17 7591
+ 122 7631
+ 373 123
= 11100 11101
+ 137 8
+ 5 138
= 11103 11104
all 11105
spec 34 17 2248
spec 11106 6371 11107
spec 11102 122 11108
+ 17 7640
+ 137 373
+ 122 11111
= 11112 123
refl 11110
law 11114
subst 11113 7640 7591 7641 11115
+ 122 138
= 10685 11117
+ 10734 1
= 11119 11103
all 11120
spec 23 17 2248
spec 11121 122 11122
spec 11118 6371 11123
subst 11098 11110 11099 11116 11124
subst 11098 11099 11092 11109 11125
= 11093 10685
refl 863
law 11128
subst 11127 862 6371 7562 11129
subst 11095 11096 11092 11126 11130
subst 11094 863 11092 11131 11129
= 11090 123
refl 11089
law 11134
subst 11133 872 7591 7646 11135
subst 11091 11099 11092 11109 11136
subst 11091 11092 863 11132 11137
= 11087 123
refl 11086
law 11140
subst 11139 871 872 2248 11141
subst 11088 11089 863 11138 11142
+ 1807 858
= 1 11087
+ 17 7660
+ 122 7700
+ 7662 123
= 11147 11148
spec 11106 1807 11107
spec 11149 137 11150
subst 11139 871 7660 7718 11141
subst 11088 11146 11144 11151 11152
subst 11145 11086 11144 11153 11141
+ 858 1807
+ 11058 7662
= 11156 1
+ 17 7708
+ 235 7662
+ 122 11159
= 11160 123
refl 11158
law 11162
subst 11161 7708 7660 7712 11163
+ 11058 1
+ 122 4834
= 11165 11166
spec 11121 137 11122
spec 11167 1807 11168
subst 11157 11158 11146 11164 11169
subst 11157 11146 11144 11151 11170
= 11078 11165
refl 860
law 11173
subst 11172 859 1807 7714 11174
subst 11085 11155 11144 11171 11175
subst 11085 11144 11086 11154 11176
subst 11085 11086 863 11143 11177
mp 864 11084 11178
intro 11179
mp 11082 11083 11180
intro 11181
mp 11077 2248 11182
intro 11183
gen 11184
mp 875 2248 11185
intro 11186
dne 11187
mp 11067 2248 11188
intro 11189
gen 11190
mp 878 2248 11191
intro 11192
dne 11193
intro 11194
gen 11195
gen 11196
gen 11197
gen 11198
mp 889 11057 11199
intro 11200
= 7518 1028
imp 11202 89
all 11203
imp 11204 89
spec 7364 5 2248
spec 11203 1 2248
= 11086 11089
+ 1 7518
+ 1 7522
= 11209 11210
= 7518 7522
imp 11211 11212
+ 1 10092
= 11214 13
= 10092 5
imp 11215 11216
all 11217
spec 46 871 2248
spec 11218 872 11219
spec 11213 17 11220
= 1 11090
subst 11222 11089 11092 11137 11135
subst 11095 11092 11089 11223 11131
subst 11085 863 11089 11224 2248
= 1 11078
subst 11226 860 11144 11176 11174
subst 11088 11144 860 11227 11153
subst 11088 860 11089 11225 11228
mp 11208 11221 11229
mp 873 11207 11230
intro 11231
mp 11205 11206 11232
intro 11233
mp 7366 2248 11234
intro 11235
gen 11236
mp 866 2248 11237
intro 11238
dne 11239
mp 1035 2248 11240
intro 11241
gen 11242
mp 869 2248 11243
intro 11244
dne 11245
intro 11246
gen 11247
gen 11248
gen 11249
gen 11250
mp 884 11201 11251
intro 11252
+ 158 1
= 11254 17
imp 11255 89
all 11256
imp 11257 89
= 123 158
imp 11259 89
all 11260
imp 11261 89
= 138 156
imp 11263 89
all 11264
imp 11265 89
= 157 5
imp 11267 89
all 11268
imp 11269 89
imp 11270 4857
imp 11266 11271
= 4834 17
imp 11273 89
all 11274
imp 11275 89
imp 118 10733
imp 11276 11277
all 11278
spec 135 17 2248
spec 11279 70 11280
spec 11272 5 11281
= 138 766
imp 11283 89
all 11284
imp 11285 89
imp 573 11286
spec 852 17 2248
spec 11287 1 11288
mp 573 11289 4148
mp 11262 11282 11290
imp 11018 11270
spec 120 70 2248
spec 11292 5 11293
mp 759 11294 2248
mp 11258 11291 11295
intro 11296
= 158 639
subst 11298 1 0 2248 11032
subst 11018 9365 0 11037 11299
subst 810 70 0 11300 11033
mp 595 2248 11301
intro 11302
mp 202 11297 11303
mp 127 2248 11304
intro 11305
gen 11306
mp 761 2248 11307
intro 11308
dne 11309
intro 11310
intro 11311
gen 11312
gen 11313
mp 857 11253 11314
intro 11315
* 17 51
+ 11317 1
= 11318 69
imp 11319 89
all 11320
imp 11321 89
= 25 11317
imp 11323 89
all 11324
imp 11325 89
* 122 51
= 123 11327
imp 11328 89
all 11329
imp 11330 89
+ 11327 1
= 11332 5
imp 11333 89
all 11334
imp 11335 89
imp 11336 131
imp 11331 11337
spec 10678 5915 10679
spec 11338 59 11339
= 5 5915
imp 810 131
spec 120 5 2248
spec 11342 5915 11343
= 1 11317
refl 5915
law 11346
subst 11345 5915 5 4730 11347
mp 11341 11344 11348
mp 11326 11340 11349
= 11332 158
imp 11351 89
all 11352
imp 11353 89
imp 573 11354
imp 4930 11355
= 157 766
imp 11357 89
all 11358
imp 11359 89
imp 118 11360
imp 4934 11361
all 11362
spec 4848 5 4849
spec 11363 51 11364
spec 11356 1 11365
mp 4812 11366 4868
mp 573 11367 2248
mp 11322 11350 11368
intro 11369
gen 11370
gen 11371
mp 853 11316 11372
intro 11373
= 11254 137
imp 11375 89
imp 604 11376
imp 11377 89
imp 11378 89
all 11379
imp 11380 89
imp 600 11381
imp 11382 89
imp 9043 11383
imp 11384 89
imp 11385 89
all 11386
imp 8141 89
imp 579 11388
imp 11389 89
imp 11390 89
all 11391
imp 11392 89
imp 627 11393
imp 11394 89
imp 623 11395
imp 11396 89
imp 11397 89
all 11398
imp 11399 89
spec 635 17 2248
spec 11400 5 11401
= 767 9026
imp 11403 89
all 11404
imp 11405 89
imp 11406 89
all 11407
imp 11408 89
spec 11407 1 2248
+ 122 9365
= 10036 11411
spec 837 0 2248
= 750 1
+ 158 17
= 11415 1
+ 137 11008
= 1 11417
= 11417 1
= 11417 138
refl 11411
law 11421
subst 11420 9365 0 11037 11422
subst 11419 1481 122 5600 11423
subst 11418 11411 122 11424 11422
= 157 235
imp 11426 89
imp 803 11427
imp 11428 89
imp 11429 89
all 11430
imp 11431 89
imp 6395 11432
imp 11433 89
imp 9336 11434
imp 11435 89
imp 2410 2479
= 9063 235
imp 11438 89
all 11439
imp 11440 89
imp 11441 89
imp 604 11442
imp 11443 89
imp 6395 11444
imp 11445 89
imp 11437 11446
imp 11447 89
imp 11448 11375
imp 11436 11449
imp 989 595
= 4840 372
imp 11452 89
imp 2289 11453
imp 11454 89
imp 11455 89
all 11456
imp 11457 89
imp 995 11458
imp 11459 89
imp 11451 11460
imp 11461 89
imp 989 8128
= 1013 372
imp 11464 89
all 11465
imp 11466 89
imp 11467 89
imp 803 11468
imp 11469 89
imp 995 11470
imp 11471 89
imp 11463 11472
imp 11473 89
imp 11474 805
imp 11462 11475
all 11476
= 606 459
imp 11478 89
imp 604 11479
imp 11480 89
imp 11481 89
all 11482
imp 11483 89
imp 600 11484
imp 11485 89
imp 596 11486
imp 11487 89
= 1 372
imp 594 11489
= 640 459
imp 11491 89
all 11492
imp 11493 89
imp 11494 89
imp 579 11495
imp 11496 89
imp 600 11497
imp 11498 89
imp 11490 11499
imp 11500 89
= 580 372
imp 11501 11502
imp 11488 11503
all 11504
all 11505
spec 833 122 2248
spec 11506 17 11507
spec 11477 1 11508
spec 11450 5 11509
mp 11385 11510 2248
mp 1060 11511 2248
subst 11416 122 11411 11425 11512
+ 4697 5
= 1 11415
= 11415 42
refl 659
law 11517
subst 11516 70 4697 6773 11518
subst 11515 659 11514 11519 11518
+ 5 4697
spec 8388 4697 8389
= 750 25
refl 10036
law 11524
subst 11523 70 4697 6773 11525
subst 11414 11521 11514 11522 11526
subst 11414 11514 659 11520 11527
subst 11414 659 11411 11513 11528
mp 11412 11413 11529
intro 11530
mp 839 11410 11531
intro 11532
mp 11409 2248 11533
intro 11534
gen 11535
mp 11387 11402 11536
intro 11537
dne 11538
intro 11539
gen 11540
gen 11541
gen 11542
mp 846 11374 11543
intro 11544
imp 2410 594
= 4782 235
imp 11547 89
imp 803 11548
imp 11549 89
imp 11550 89
all 11551
imp 11552 89
imp 6395 11553
imp 11554 89
imp 11546 11555
imp 11556 89
imp 11448 610
imp 11557 11558
imp 6395 11559
imp 11474 808
imp 11462 11561
imp 995 11562
all 11563
imp 11502 89
imp 579 11565
imp 11566 89
imp 11501 11567
imp 11488 11568
imp 600 11569
all 11570
all 11571
spec 827 122 2248
spec 11572 17 11573
spec 11564 5 11574
spec 11560 1 11575
mp 600 11576 9620
mp 617 11577 2248
mp 651 11578 2248
mp 581 2248 2248
intro 11580
intro 11581
mp 583 11579 11582
intro 11583
dne 11584
mp 581 2248 11585
intro 11586
+ 605 5
= 11588 1
spec 3 1 2248
= 11588 13
= 605 4697
refl 69
law 11593
subst 11592 17 0 2248 11594
subst 4872 972 0 9988 11595
refl 580
law 11597
subst 11591 69 0 11596 11598
subst 11589 2 1 11590 11599
subst 11589 1 122 9631 11600
mp 581 2248 11601
intro 11602
mp 2350 11587 11603
intro 11604
dne 11605
intro 11606
intro 11607
gen 11608
gen 11609
gen 11610
gen 11611
mp 834 11545 11612
intro 11613
mp 614 2248 2248
intro 11615
intro 11616
mp 616 2248 11617
intro 11618
dne 11619
mp 600 11620 2248
= 11588 137
imp 11622 89
imp 2270 11623
imp 11624 89
+ 2030 1
= 11626 372
imp 11627 89
imp 2289 11628
imp 11629 89
imp 4724 89
imp 2214 11631
+ 794 5
= 11633 235
imp 11634 89
imp 999 11635
imp 11636 89
+ 2030 17
= 11638 372
imp 11639 89
imp 9665 11640
imp 11641 89
imp 9424 9469
imp 11642 11643
= 234 459
imp 11645 89
all 11646
imp 11647 89
* 372 235
+ 11649 122
= 11650 459
imp 11651 89
imp 11648 11652
imp 11653 89
= 235 5
imp 11655 2215
imp 11656 89
imp 9444 11657
imp 11654 11658
all 11659
* 459 372
+ 11661 17
= 11662 511
imp 11663 89
imp 9455 11664
imp 11665 89
= 372 5
imp 11667 811
imp 11668 89
imp 9466 11669
imp 11666 11670
all 11671
all 11672
spec 9497 122 9513
spec 11673 5 11674
spec 11660 1 11675
spec 11644 17 11676
mp 11637 11677 2248
mp 9399 11678 2248
mp 4724 2248 2248
intro 11680
intro 11681
mp 11632 11679 11682
intro 11683
dne 11684
subst 11630 5 17 11685 2248
intro 11686
mp 9399 11687 9529
mp 799 2248 11688
intro 11689
gen 11690
mp 9392 2248 11691
intro 11692
dne 11693
intro 11694
mp 9393 11695 9543
intro 11696
mp 2270 11697 9551
intro 11698
mp 6395 9564 2248
mp 9396 11699 11700
intro 11701
mp 607 2248 2248
intro 11703
intro 11704
mp 609 2248 11705
intro 11706
dne 11707
mp 607 11702 11708
intro 11709
mp 604 2248 2248
intro 11711
intro 11712
mp 609 2248 11713
intro 11714
dne 11715
mp 604 11710 11716
intro 11717
mp 610 11718 2248
mp 11625 2248 11719
intro 11720
gen 11721
mp 612 11621 11722
intro 11723
dne 11724
intro 11725
intro 11726
intro 11727
gen 11728
gen 11729
gen 11730
gen 11731
mp 828 11614 11732
intro 11733
= 235 203
imp 11735 89
all 11736
spec 574 137 2248
spec 8957 137 8958
mp 8951 11739 8968
intro 9527
intro 11741
mp 798 2248 11742
intro 11743
dne 11744
mp 793 11740 11745
mp 995 11738 11746
= 137 17
imp 809 89
imp 11748 11749
imp 11750 89
= 234 6
imp 11752 89
all 11753
imp 11754 89
* 203 137
+ 11756 122
= 11757 372
imp 11758 89
imp 11755 11759
imp 11760 89
* 203 17
+ 11762 5
= 11763 372
imp 11764 89
imp 183 11765
imp 11766 89
= 123 235
imp 11768 89
all 11769
imp 11770 89
= 4952 5
imp 11772 89
all 11773
imp 11774 89
= 8 372
imp 11776 89
all 11777
imp 11778 89
imp 11779 9445
imp 11775 11780
spec 224 137 2248
spec 11781 17 11782
* 6 122
+ 11784 17
= 11785 459
+ 58 137
= 11787 459
imp 11788 4862
imp 11786 11789
imp 4649 11790
= 234 256
imp 11792 89
all 11793
imp 11794 89
* 178 5
+ 11796 122
= 11797 511
* 178 1
+ 11799 235
= 11800 511
imp 11801 214
imp 11798 11802
imp 11795 11803
all 11804
= 1842 233
imp 11806 89
all 11807
imp 11808 89
+ 1843 137
= 11810 1415
= 262 1415
imp 11812 214
imp 11811 11813
imp 11809 11814
all 11815
all 11816
= 242 1369
= 245 1369
imp 11819 214
imp 11818 11820
imp 240 11821
all 11822
all 11823
all 11824
= 242 2438
= 245 2438
imp 11827 214
imp 11826 11828
imp 240 11829
all 11830
all 11831
all 11832
all 11833
spec 254 372 2248
spec 11834 1 11835
spec 11825 5 11836
spec 11817 122 11837
spec 11805 17 11838
spec 11791 137 11839
mp 183 11840 2248
mp 11764 11841 2248
mp 11758 11842 2248
mp 4838 11783 11843
= 1842 178
imp 11845 89
all 11846
imp 11847 89
* 6 235
+ 11849 137
= 11850 459
+ 58 17
= 11852 459
imp 11853 11779
imp 11851 11854
imp 11848 11855
= 4486 256
imp 11857 89
all 11858
imp 11859 89
+ 11796 235
= 11861 511
+ 11799 122
= 11863 511
imp 11864 214
imp 11862 11865
imp 11860 11866
all 11867
= 5650 233
imp 11869 89
all 11870
imp 11871 89
+ 1843 372
= 11873 1415
imp 11874 11813
imp 11872 11875
all 11876
all 11877
spec 11825 122 11836
spec 11878 5 11879
spec 11868 137 11880
spec 11856 17 11881
mp 11755 11882 2248
mp 11758 11883 2248
mp 11764 11884 2248
mp 11771 11844 11885
mp 11748 2248 11886
+ 11756 5
= 11757 11888
= 5590 42
imp 11890 11748
= 7709 13
imp 11892 11655
all 11893
spec 46 122 2248
spec 11894 5 11895
spec 11891 11756 11896
= 11850 1
= 459 1
= 11785 11852
refl 137
law 11901
subst 8128 137 17 11886 11902
refl 11763
law 11904
subst 11900 17 137 11903 11905
= 1 11785
subst 11907 11763 372 2248 11905
subst 11899 11763 11888 11906 11908
subst 11898 372 11888 11909 2248
mp 11889 11897 11910
mp 809 11887 11911
intro 11912
intro 11913
mp 11764 2248 2248
intro 11915
intro 11916
mp 11766 2248 11917
intro 11918
dne 11919
mp 11764 11914 11920
intro 11921
mp 183 2248 2248
intro 11923
intro 11924
mp 11766 2248 11925
intro 11926
dne 11927
mp 183 11922 11928
intro 11929
+ 558 17
= 11931 459
imp 11932 89
imp 3841 11933
imp 11934 89
subst 11935 235 203 2248 2248
mp 11767 11930 11936
intro 11937
mp 11758 2248 2248
intro 11939
intro 11940
mp 11760 2248 11941
intro 11942
dne 11943
mp 11758 11938 11944
intro 11945
mp 11755 2248 2248
intro 11947
intro 11948
mp 11760 2248 11949
intro 11950
dne 11951
mp 11755 11946 11952
intro 11953
+ 6371 137
= 11955 459
imp 11956 89
imp 4483 11957
imp 11958 89
subst 11959 235 203 2248 2248
mp 11761 11954 11960
mp 11751 2248 11961
intro 11962
gen 11963
mp 11737 11747 11964
intro 11965
dne 11966
intro 11967
intro 11968
gen 11969
gen 11970
gen 11971
gen 11972
gen 11973
gen 11974
mp 821 11734 11975
intro 11976
= 940 10570
imp 11978 89
all 11979
imp 11980 89
imp 11981 89
all 11982
imp 11983 89
= 7522 2086
imp 11985 89
all 11986
imp 11987 89
imp 11988 89
all 11989
imp 11990 89
spec 11989 1 2248
= 769 767
spec 11979 5 2248
+ 137 4839
= 1 11995
refl 767
law 11997
subst 11996 767 769 2248 11998
mp 11993 11994 11999
intro 12000
mp 11981 11992 12001
intro 12002
mp 11991 2248 12003
intro 12004
gen 12005
mp 772 2248 12006
intro 12007
dne 12008
mp 11984 2248 12009
intro 12010
gen 12011
mp 775 2248 12012
intro 12013
dne 12014
intro 12015
gen 12016
gen 12017
gen 12018
mp 789 11977 12019
intro 12020
= 768 122
imp 12022 89
all 12023
imp 12024 89
+ 122 156
= 768 12026
imp 12027 89
all 12028
imp 12029 89
= 768 156
imp 12031 89
all 12032
imp 12033 89
= 862 10734
imp 12035 89
all 12036
imp 12037 89
= 862 137
imp 12039 89
all 12040
imp 12041 89
imp 12038 12042
imp 10769 12043
= 1027 18
imp 12045 89
all 12046
imp 12047 89
= 1027 17
imp 12049 89
all 12050
imp 12051 89
imp 12048 12052
imp 10810 12053
all 12054
spec 748 122 2248
spec 12055 17 12056
spec 12044 158 12057
= 158 158
spec 12032 5 2248
refl 158
law 12061
mp 12059 12060 12062
intro 12063
mp 12034 12058 12064
= 639 750
spec 12028 1 2248
= 766 1
= 1 12026
refl 750
law 12070
subst 12069 750 751 2248 12071
+ 0 766
= 1 12073
= 12073 1
+ 0 558
spec 3 558 2248
= 12073 2
spec 5423 1 5424
refl 751
law 12080
subst 12078 639 558 12079 12081
subst 12075 12076 558 12077 12082
subst 12074 751 558 12083 12081
subst 12068 558 751 12084 12079
subst 12068 751 750 12072 12085
mp 12066 12067 12086
intro 12087
mp 12030 12065 12088
mp 12025 2248 12089
intro 12090
gen 12091
mp 754 2248 12092
intro 12093
dne 12094
mp 731 2248 12095
intro 12096
gen 12097
mp 757 2248 12098
intro 12099
dne 12100
intro 12101
gen 12102
gen 12103
mp 765 12021 12104
intro 12105
= 639 10599
imp 12107 89
all 12108
imp 12109 89
= 768 18
imp 12111 89
all 12112
imp 12113 89
imp 12114 9281
imp 7980 12115
= 862 17
imp 12117 89
all 12118
imp 12119 89
= 862 18
imp 12121 89
all 12122
imp 12123 89
imp 12124 10769
imp 12120 12125
all 12126
spec 743 17 2248
spec 12127 1 12128
spec 12116 5 12129
mp 739 12130 2248
spec 8388 1 8389
subst 9281 8 13 12132 2248
mp 12110 12131 12133
intro 12134
intro 12135
gen 12136
gen 12137
gen 12138
mp 749 12106 12139
intro 12140
= 768 893
imp 12142 89
all 12143
+ 10928 1
= 12145 137
imp 12146 89
all 12147
imp 12148 89
spec 97 137 2248
subst 10810 0 17 4716 12150
intro 12151
= 123 0
imp 12153 89
all 12154
imp 12155 89
spec 726 17 2248
+ 0 137
= 10685 12158
imp 12159 89
all 12160
imp 12161 89
+ 0 5
= 11119 12163
imp 12164 89
all 12165
imp 12166 89
= 138 0
imp 12168 89
all 12169
imp 12170 89
imp 12167 12171
+ 10743 1
= 12173 18
imp 12174 89
all 12175
imp 12176 89
imp 12177 11276
all 12178
spec 176 17 2248
spec 12179 0 12180
spec 12172 122 12181
= 12145 12158
imp 12183 89
all 12184
imp 12185 89
= 10685 10928
imp 12187 89
all 12188
imp 12189 89
+ 235 137
= 10699 12191
imp 12192 89
all 12193
imp 12194 89
+ 12191 1
= 12196 5
imp 12197 89
all 12198
imp 12199 89
imp 12200 10711
imp 12195 12201
+ 0 122
spec 10726 893 10727
spec 12202 12203 12204
= 861 893
= 10684 1
imp 12207 10711
spec 120 861 2248
spec 12208 893 12209
= 1 10928
spec 5591 17 5592
refl 893
law 12213
subst 12211 893 861 12212 12214
mp 12206 12210 12215
mp 12190 12205 12216
= 138 12158
imp 12218 89
all 12219
imp 12220 89
= 12196 235
imp 12222 89
all 12223
imp 12224 89
imp 10733 12200
imp 12225 12226
+ 372 235
+ 12228 1
= 12229 17
imp 12230 89
all 12231
imp 12232 89
= 12229 5
imp 12234 89
all 12235
imp 12236 89
imp 118 12237
imp 12233 12238
all 12239
spec 135 893 2248
spec 12240 122 12241
spec 12227 12203 12242
mp 12149 12243 2248
= 122 12203
imp 9425 10733
spec 120 122 2248
spec 12246 12203 12247
= 1 12158
spec 3 122 2248
refl 12203
law 12251
subst 12249 12203 122 12250 12252
mp 12245 12248 12253
mp 12221 12244 12254
mp 12186 12217 12255
mp 12162 12182 12256
mp 12156 12157 12257
mp 594 12152 12258
intro 12259
= 9420 137
imp 12261 89
all 12262
imp 12263 89
= 12145 859
imp 12265 89
all 12266
imp 12267 89
= 12196 4957
imp 12269 89
all 12270
imp 12271 89
= 4958 5
imp 12273 89
all 12274
imp 12275 89
imp 12276 12200
imp 12272 12277
spec 12240 768 12241
spec 12278 122 12279
= 893 768
= 10928 1
imp 12282 12200
spec 120 893 2248
spec 12283 768 12284
= 1 859
refl 768
law 12287
subst 12286 768 893 2248 12288
mp 12281 12285 12289
mp 12268 12280 12290
= 4840 137
imp 12292 89
all 12293
imp 12294 89
= 9420 4839
imp 12296 89
all 12297
imp 12298 89
= 4958 7096
imp 12300 89
all 12301
imp 12302 89
+ 7096 1
= 12304 5
imp 12305 89
all 12306
imp 12307 89
imp 12308 12276
imp 12303 12309
+ 10091 1
= 12311 17
imp 12312 89
all 12313
imp 12314 89
= 12311 5
imp 12316 89
all 12317
imp 12318 89
imp 118 12319
imp 12315 12320
all 12321
spec 135 768 2248
spec 12322 766 12323
spec 12310 122 12324
= 4952 372
imp 12326 89
all 12327
imp 12328 89
= 4958 1025
imp 12330 89
all 12331
imp 12332 89
imp 118 12333
imp 12329 12334
= 10383 459
imp 12336 89
all 12337
imp 12338 89
+ 7385 1
= 12340 2290
imp 12341 89
all 12342
imp 12343 89
imp 118 12344
imp 12339 12345
all 12346
= 10438 122
imp 12348 89
all 12349
imp 12350 89
+ 10096 1
= 12352 158
imp 12353 89
all 12354
imp 12355 89
imp 118 12356
imp 12351 12357
all 12358
all 12359
spec 167 137 2248
spec 12360 137 12361
spec 12347 1 12362
spec 12335 5 12363
spec 102 137 2248
mp 4944 12364 12365
imp 5149 1894
spec 216 5 2248
spec 12367 1 12368
mp 210 12369 2248
mp 214 12366 12370
mp 12299 12325 12371
= 766 122
= 4839 1
imp 12374 12308
spec 120 766 2248
spec 12375 122 12376
mp 12373 12377 2248
mp 12295 12372 12378
mp 12264 12291 12379
mp 12149 12260 12380
mp 7984 2248 12381
intro 12382
= 1027 137
imp 12384 89
all 12385
imp 12386 89
spec 12385 1 2248
= 10570 10928
+ 1 1025
= 12390 5590
= 1025 137
imp 12391 12392
+ 1 7385
= 12394 13
= 7385 5
imp 12395 12396
all 12397
spec 46 862 2248
spec 12398 122 12399
spec 12393 137 12400
= 1026 1
+ 4839 862
+ 7096 1025
= 12404 1
* 235 25
* 372 145
= 12407 1
= 12407 1027
refl 12406
law 12410
subst 12409 25 5 2248 12411
subst 12408 859 10928 2248 12412
= 1 12407
* 372 123
+ 7096 1027
= 12415 12416
* 459 8
+ 2290 2292
= 12418 12419
all 12420
spec 74 235 2248
spec 12421 17 12422
spec 12417 1 12423
subst 12414 12406 12403 12424 12411
subst 12405 12406 10928 12413 12425
= 1026 12390
= 1 7096
refl 4839
law 12429
subst 12428 4839 137 2248 12430
refl 10570
law 12432
subst 12427 137 4839 12431 12433
subst 12402 12403 10928 12426 12434
mp 12389 12401 12435
mp 7981 12388 12436
intro 12437
mp 12387 2248 12438
intro 12439
gen 12440
mp 117 2248 12441
intro 12442
dne 12443
mp 7984 2248 12444
intro 12445
mp 210 12383 12446
intro 12447
dne 12448
mp 7984 2248 12449
intro 12450
gen 12451
mp 12144 2248 12452
intro 12453
dne 12454
mp 7980 2248 12455
intro 12456
gen 12457
mp 730 2248 12458
intro 12459
dne 12460
intro 12461
intro 12462
gen 12463
gen 12464
gen 12465
mp 744 12141 12466
intro 12467
spec 223 0 3916
mp 725 12469 2248
mp 107 12470 4127
intro 12471
gen 12472
mp 727 12468 12473
intro 12474
spec 6864 1 2248
subst 657 5 707 2248 5693
subst 6794 707 5 12477 6814
mp 712 12476 12478
intro 12479
mp 6866 2248 12480
intro 12481
gen 12482
mp 710 2248 12483
intro 12484
dne 12485
intro 12486
mp 716 2248 12487
spec 1275 1 2248
subst 2551 690 5 2248 2553
subst 810 690 707 6814 12490
mp 708 12489 12491
intro 12492
mp 1277 2248 12493
intro 12494
gen 12495
mp 714 2248 12496
intro 12497
dne 12498
intro 12499
mp 717 12488 12500
intro 12501
gen 12502
mp 721 12475 12503
intro 12504
spec 223 51 3916
spec 677 1 2248
spec 676 51 12507
mp 699 2248 2248
intro 12509
intro 12510
mp 701 2248 12511
intro 12512
dne 12513
spec 429 51 2248
mp 685 12514 12515
mp 689 2248 2248
intro 12517
intro 12518
mp 697 12516 12519
intro 12520
dne 12521
mp 689 12508 12522
mp 3376 12506 12523
mp 573 12524 4148
intro 12525
intro 12526
gen 12527
gen 12528
mp 706 12505 12529
intro 12530
+ 8391 1
= 12532 5247
imp 12533 89
all 12534
imp 12535 89
= 11119 18
imp 12537 89
all 12538
imp 12539 89
imp 12540 10675
all 12541
spec 176 5 2248
spec 12542 1 12543
spec 174 51 12544
= 179 5247
imp 12546 89
all 12547
imp 12548 89
= 12532 178
imp 12550 89
all 12551
imp 12552 89
+ 1474 1
= 12554 256
imp 12555 89
all 12556
imp 12557 89
= 12554 5
imp 12559 89
all 12560
imp 12561 89
imp 3841 12562
imp 12558 12563
+ 1480 1
= 12565 17
imp 12566 89
all 12567
imp 12568 89
= 12565 5
imp 12570 89
all 12571
imp 12572 89
imp 118 12573
imp 12569 12574
all 12575
spec 135 5247 2248
spec 12576 6 12577
spec 12564 3479 12578
= 5247 6
imp 8393 12562
spec 120 5247 2248
spec 12581 6 12582
= 1 178
refl 6
law 12585
subst 12584 6 2802 8408 12586
subst 8393 2802 6 12587 8390
mp 12580 12583 12588
mp 12553 12579 12589
= 7 5247
imp 12591 89
all 12592
imp 12593 89
spec 4651 3479 4652
mp 183 12595 2248
= 203 3479
spec 5240 3479 5241
subst 5248 3479 425 5246 5263
subst 5239 425 3479 12599 5273
mp 12597 12598 12600
mp 12594 12596 12601
mp 12549 12590 12602
mp 12536 12545 12603
intro 12604
gen 12605
gen 12606
mp 678 12531 12607
intro 12608
= 580 137
imp 12610 89
imp 579 12611
imp 12612 89
imp 12613 89
all 12614
imp 12615 89
imp 12616 89
all 12617
imp 12618 89
imp 573 12619
spec 592 5 2248
spec 12620 1 12621
mp 573 12622 4148
imp 651 89
all 12624
imp 12625 89
imp 11448 89
all 12627
imp 12628 89
spec 12627 1 2248
imp 610 11448
imp 808 11474
all 12632
imp 11567 11501
all 12634
all 12635
spec 655 122 2248
spec 12636 17 12637
spec 12633 5 12638
spec 12631 1 12639
mp 584 12640 2248
mp 651 12630 12641
intro 12642
mp 12629 2248 12643
intro 12644
gen 12645
mp 586 2248 12646
intro 12647
dne 12648
mp 12626 2248 12649
intro 12650
gen 12651
mp 589 12623 12652
intro 12653
dne 12654
mp 673 2248 12655
intro 12656
= 5 5
imp 201 12658
+ 59 17
= 12660 17
imp 12661 89
all 12662
imp 12663 89
imp 12664 89
imp 196 12665
imp 12666 89
imp 573 12667
imp 12668 89
imp 12659 12669
imp 12670 89
spec 671 5 2248
intro 5693
mp 12659 2248 12673
mp 573 2588 2248
mp 2491 12675 2592
intro 12676
dne 12677
intro 12678
mp 12668 12674 12679
intro 12680
mp 12671 12672 12681
intro 12682
mp 673 2248 12683
intro 12684
mp 202 12657 12685
intro 12686
dne 12687
gen 12688
gen 12689
mp 675 12609 12690
intro 12691
= 425 178
imp 12693 89
all 12694
imp 12695 89
imp 196 573
imp 12696 12697
spec 2533 203 2534
spec 12698 17 12699
spec 8964 1 8965
mp 107 12701 4127
mp 429 12700 12702
mp 579 2248 2248
intro 12704
intro 12705
mp 583 2248 12706
intro 12707
dne 12708
mp 579 12703 12709
mp 600 4709 12710
mp 4708 12711 4716
intro 12712
dne 12713
intro 12714
mp 638 2248 12715
mp 579 2248 12709
spec 642 5 2248
mp 583 2248 11582
intro 12719
dne 12720
mp 581 12718 12721
intro 12722
mp 644 12717 12723
intro 12724
intro 12725
mp 648 12716 12726
intro 12727
intro 12728
gen 12729
gen 12730
gen 12731
gen 12732
mp 656 12692 12733
intro 12734
imp 11387 89
imp 808 89
all 12737
imp 12738 89
imp 6395 12739
imp 12740 89
imp 9062 12741
imp 12742 89
imp 12743 89
all 12744
imp 12745 89
spec 12744 5 2248
imp 610 11557
imp 808 11462
all 12749
imp 11567 11488
all 12751
all 12752
spec 621 122 2248
spec 12753 17 12754
spec 12750 5 12755
spec 12748 1 12756
mp 584 12757 2248
mp 617 12747 12758
intro 12759
mp 12746 2248 12760
intro 12761
gen 12762
mp 586 2248 12763
intro 12764
dne 12765
mp 12736 2248 12766
intro 12767
gen 12768
mp 589 12623 12769
intro 12770
dne 12771
mp 634 2248 12772
intro 12773
imp 201 3575
+ 9361 1
= 12776 17
imp 12777 89
imp 229 12778
imp 12779 89
imp 12780 89
all 12781
imp 12782 89
imp 573 12783
imp 12784 89
imp 12775 12785
imp 12786 89
spec 632 0 2248
mp 12775 2248 9359
mp 12784 12789 12679
intro 12790
mp 12787 12788 12791
intro 12792
mp 634 2248 12793
intro 12794
mp 202 12774 12795
intro 12796
dne 12797
gen 12798
gen 12799
mp 636 12735 12800
intro 12801
mp 596 2248 12715
spec 611 1 2248
mp 584 12804 2248
intro 12805
intro 12806
mp 614 12803 12807
intro 12808
intro 12809
gen 12810
gen 12811
gen 12812
gen 12813
mp 622 12802 12814
intro 12815
spec 574 1 2248
mp 573 12817 2248
imp 11381 89
all 12819
imp 12820 89
imp 11393 89
all 12822
imp 12823 89
subst 657 5 203 2248 5693
+ 11799 5
= 12826 137
imp 12827 89
all 12828
imp 12829 89
imp 12830 89
imp 4095 12831
imp 12832 89
imp 12833 89
all 12834
spec 441 1 2248
spec 440 17 12836
= 7 233
imp 12838 89
all 12839
imp 12840 89
+ 1843 1
= 12842 235
imp 12843 89
imp 12841 12844
imp 12845 89
imp 12846 89
all 12847
imp 12848 89
imp 12849 89
all 12850
imp 12851 89
= 7 236
imp 12853 89
all 12854
imp 12855 89
+ 241 1
= 12857 372
imp 12858 89
imp 12856 12859
imp 12860 89
imp 12861 89
all 12862
imp 12863 89
imp 12864 89
all 12865
imp 12866 89
spec 12865 1 2248
imp 260 12828
imp 12869 89
spec 12847 5 2248
mp 260 2248 2248
mp 12827 12872 2248
intro 12873
mp 12870 12871 12874
intro 12875
mp 12849 12868 12876
intro 12877
mp 12867 2248 12878
intro 12879
gen 12880
mp 12829 2248 12881
intro 12882
dne 12883
intro 12884
mp 12830 2248 2248
intro 12886
intro 12887
mp 12832 2248 12888
intro 12889
dne 12890
mp 12830 12885 12891
intro 12892
mp 4095 2248 2248
intro 12894
intro 12895
mp 12832 2248 12896
intro 12897
dne 12898
mp 4095 12893 12899
intro 12900
mp 12833 12901 2248
mp 12852 2248 12902
intro 12903
gen 12904
mp 12835 12837 12905
intro 12906
dne 12907
subst 12824 203 5 12825 12908
mp 12821 2248 12909
intro 12910
gen 12911
mp 206 12818 12912
intro 12913
dne 12914
intro 12915
gen 12916
gen 12917
mp 593 12816 12918
intro 12919
spec 208 1 2248
mp 202 12921 12677
intro 12922
gen 12923
mp 575 12920 12924
intro 12925
= 17 5422
imp 12927 89
imp 6334 12928
imp 12929 89
imp 12930 89
all 12931
imp 12932 89
= 179 1415
imp 12934 89
all 12935
imp 12936 89
imp 12937 1385
all 12938
all 12939
* 5649 5
s 12941
= 396 12942
imp 12943 89
all 12944
imp 12945 89
* 1 12942
+ 12947 122
= 17 12948
imp 12949 89
all 12950
imp 12951 89
imp 12952 89
imp 12946 12953
imp 12954 89
imp 12955 89
imp 12940 12956
imp 12957 89
imp 12958 89
imp 367 12959
imp 12960 89
imp 12961 89
all 12962
imp 12963 89
imp 12964 89
all 12965
imp 12966 89
= 122 6371
imp 12968 89
imp 12967 12969
imp 12970 89
imp 12971 89
all 12972
imp 12973 89
s 4544
= 7 12975
imp 12976 89
all 12977
imp 12978 89
* 1 12975
+ 12980 5
= 122 12981
imp 12982 89
all 12983
imp 12984 89
imp 12985 89
imp 12979 12986
imp 12987 89
imp 12988 89
all 12989
= 235 295
imp 12991 89
all 12992
imp 12993 89
imp 12994 89
imp 293 12995
imp 12996 89
imp 12997 89
all 12998
imp 12999 89
all 13000
spec 452 5 2248
spec 13001 1 13002
spec 450 122 13003
= 179 1369
imp 13005 89
all 13006
imp 13007 89
* 5 2438
s 13009
+ 13010 1
= 13011 378
imp 13012 89
all 13013
imp 13014 89
+ 383 13009
= 137 13016
imp 13017 89
all 13018
imp 13019 89
imp 13020 89
imp 13015 13021
imp 13022 89
imp 302 13023
imp 13008 13024
all 13025
all 13026
s 511
* 13028 5
s 13029
= 396 13030
imp 13031 89
all 13032
imp 13033 89
* 1 13030
+ 13035 122
= 17 13036
imp 13037 89
all 13038
imp 13039 89
imp 13040 89
imp 13034 13041
imp 13042 89
imp 13043 89
imp 13027 13044
imp 13045 89
imp 13046 89
imp 367 13047
imp 13048 89
imp 13049 89
all 13050
imp 13051 89
imp 13052 89
all 13053
imp 13054 89
= 137 7545
imp 13056 89
imp 13055 13057
imp 13058 89
imp 13059 89
all 13060
imp 13061 89
spec 13060 1 2248
= 137 360
imp 13064 89
all 13065
imp 13066 89
imp 13067 89
imp 358 13068
imp 13069 89
= 372 295
imp 13071 89
all 13072
imp 13073 89
imp 13074 89
imp 293 13075
imp 13076 89
= 372 1423
imp 13078 89
all 13079
imp 13080 89
imp 13081 89
imp 1422 13082
imp 13083 89
imp 13077 13084
imp 2418 13085
all 13086
all 13087
= 179 6309
imp 13089 89
all 13090
imp 13091 89
+ 6314 17
= 137 13093
imp 13094 89
all 13095
imp 13096 89
imp 13097 89
imp 13092 13098
imp 13099 89
imp 13100 89
imp 13088 13101
imp 13102 89
imp 13103 89
imp 13070 13104
imp 13105 89
imp 13106 89
all 13107
imp 13108 89
spec 12965 17 2248
= 352 5223
imp 13111 89
all 13112
imp 13113 89
* 1 5223
+ 13115 51
= 122 13116
imp 13117 89
all 13118
imp 13119 89
imp 13120 89
imp 13114 13121
imp 13122 89
* 178 137
s 13124
= 7 13125
imp 13126 89
all 13127
imp 13128 89
* 1 13125
+ 13130 5
= 235 13131
imp 13132 89
all 13133
imp 13134 89
imp 13135 89
imp 13129 13136
imp 13137 89
* 376 137
s 13139
= 514 13140
imp 13141 89
all 13142
imp 13143 89
* 1 13140
+ 13145 512
= 235 13146
imp 13147 89
all 13148
imp 13149 89
imp 13150 89
imp 13144 13151
imp 13152 89
imp 13138 13153
imp 510 13154
all 13155
all 13156
imp 13157 12989
imp 13158 89
imp 13159 89
imp 13123 13160
imp 13161 89
spec 13107 5 2248
mp 13123 2248 2248
= 396 13028
imp 13165 89
all 13166
imp 13167 89
* 256 235
s 13169
= 7 13170
imp 13171 89
all 13172
imp 13173 89
* 1 13170
+ 13175 5
= 372 13176
imp 13177 89
all 13178
imp 13179 89
imp 13180 89
imp 13174 13181
imp 13182 89
* 1627 235
s 13184
= 1418 13185
imp 13186 89
all 13187
imp 13188 89
* 1 13185
+ 13190 1416
= 372 13191
imp 13192 89
all 13193
imp 13194 89
imp 13195 89
imp 13189 13196
imp 13197 89
imp 13183 13198
imp 13168 13199
s 1415
= 179 13201
imp 13202 89
all 13203
imp 13204 89
* 178 372
s 13206
= 7 13207
imp 13208 89
all 13209
imp 13210 89
* 1 13207
+ 13212 5
= 459 13213
imp 13214 89
all 13215
imp 13216 89
imp 13217 89
imp 13211 13218
imp 13219 89
* 376 372
s 13221
= 1372 13222
imp 13223 89
all 13224
imp 13225 89
* 1 13222
+ 13227 1370
= 459 13228
imp 13229 89
all 13230
imp 13231 89
imp 13232 89
imp 13226 13233
imp 13234 89
imp 13220 13235
imp 13205 13236
all 13237
spec 13238 5 2248
spec 13200 1 13239
= 10383 5649
imp 13241 89
all 13242
imp 13243 89
= 10438 5
imp 13245 89
all 13246
imp 13247 89
imp 13248 3841
imp 9455 13249
spec 3854 372 3855
spec 13250 454 13251
mp 510 13252 2248
spec 112 372 2248
mp 13244 13253 13254
mp 6273 13240 13255
mp 13138 13256 2248
intro 13257
intro 13258
gen 13259
gen 13260
mp 13157 2248 13261
mp 12988 13262 2248
intro 13263
mp 13159 13164 13264
intro 13265
mp 13162 13163 13266
intro 13267
mp 13109 13110 13268
intro 13269
mp 12967 2248 13270
* 6277 17
s 13272
= 375 13273
imp 13274 89
all 13275
imp 13276 89
* 1 13273
+ 13278 373
= 122 13279
imp 13280 89
all 13281
imp 13282 89
imp 13283 89
imp 13277 13284
imp 13285 89
= 234 13273
imp 13287 89
all 13288
imp 13289 89
+ 13278 137
= 122 13291
imp 13292 89
all 13293
imp 13294 89
imp 13295 89
imp 13290 13296
imp 13297 89
s 454
* 13299 122
s 13300
= 1842 13301
imp 13302 89
all 13303
imp 13304 89
* 1 13301
+ 13306 235
= 137 13307
imp 13308 89
all 13309
imp 13310 89
imp 13311 89
imp 13305 13312
imp 13313 89
= 7 13301
imp 13315 89
all 13316
imp 13317 89
+ 13306 5
= 137 13319
imp 13320 89
all 13321
imp 13322 89
imp 13323 89
imp 13318 13324
imp 13325 89
imp 13326 9425
imp 13314 13327
s 5649
* 13329 137
s 13330
= 179 13331
imp 13332 89
all 13333
imp 13334 89
* 1 13331
+ 13336 17
= 235 13337
imp 13338 89
all 13339
imp 13340 89
imp 13341 89
imp 13335 13342
imp 13343 89
= 7 13331
imp 13345 89
all 13346
imp 13347 89
+ 13336 5
= 235 13349
imp 13350 89
all 13351
imp 13352 89
imp 13353 89
imp 13348 13354
imp 13355 89
imp 13356 114
imp 13344 13357
all 13358
= 179 13170
imp 13360 89
all 13361
imp 13362 89
+ 13175 17
= 372 13364
imp 13365 89
all 13366
imp 13367 89
imp 13368 89
imp 13363 13369
imp 13370 89
imp 13183 114
imp 13371 13372
all 13373
all 13374
= 459 324
imp 13376 89
all 13377
imp 13378 89
imp 13379 89
imp 322 13380
imp 13381 89
= 459 336
imp 13383 89
all 13384
imp 13385 89
imp 13386 89
imp 335 13387
imp 13388 89
imp 13389 114
imp 13382 13390
all 13391
all 13392
all 13393
spec 349 17 2248
spec 13394 5 13395
spec 13375 233 13396
spec 13359 122 13397
spec 13328 6371 13398
mp 13298 13399 2248
= 1842 236
imp 13401 89
all 13402
imp 13403 89
= 4486 454
imp 13405 89
all 13406
imp 13407 89
* 454 122
s 13409
= 7 13410
imp 13411 89
all 13412
imp 13413 89
* 1 13410
+ 13415 5
= 137 13416
imp 13417 89
all 13418
imp 13419 89
imp 13420 89
imp 13414 13421
imp 13422 89
= 462 13301
imp 13424 89
all 13425
imp 13426 89
+ 13306 460
= 137 13428
imp 13429 89
all 13430
imp 13431 89
imp 13432 89
imp 13427 13433
imp 13434 89
imp 13423 13435
imp 13408 13436
imp 6273 13154
all 13438
spec 13439 137 2248
spec 13437 1 13440
spec 102 233 2248
mp 13404 13441 13442
mp 12988 13443 2248
mp 13286 13400 13444
mp 12968 13271 13445
intro 13446
mp 12971 13063 13447
intro 13448
mp 13062 2248 13449
intro 13450
gen 13451
mp 12990 13004 13452
intro 13453
dne 13454
intro 13455
mp 494 2248 2248
intro 13457
intro 13458
mp 496 2248 13459
intro 13460
dne 13461
mp 494 13456 13462
intro 13463
mp 478 2248 2248
intro 13465
intro 13466
mp 496 2248 13467
intro 13468
dne 13469
mp 478 13464 13470
intro 13471
mp 497 2248 2248
intro 13473
intro 13474
mp 499 2248 13475
intro 13476
dne 13477
mp 497 13472 13478
intro 13479
mp 367 2248 2248
intro 13481
intro 13482
mp 499 2248 13483
intro 13484
dne 13485
mp 367 13480 13486
intro 13487
mp 500 13488 2248
mp 12974 2248 13489
intro 13490
gen 13491
mp 502 2248 13492
intro 13493
dne 13494
mp 12933 2248 13495
intro 13496
gen 13497
mp 505 2248 13498
intro 13499
dne 13500
intro 13501
gen 13502
gen 13503
gen 13504
mp 569 12926 13505
intro 13506
imp 311 89
all 13508
* 318 1
+ 13510 5
= 13511 17
imp 13512 89
all 13513
imp 13514 89
imp 13515 89
imp 335 13516
imp 13517 89
imp 13518 89
all 13519
imp 13520 89
* 203 5
spec 441 13522 2248
spec 13521 17 13523
imp 343 89
all 13525
imp 13526 89
spec 13525 1 2248
= 13511 235
imp 13529 89
all 13530
imp 13531 89
imp 13532 89
imp 335 13533
imp 13534 89
imp 13535 343
* 178 235
s 13537
= 7 13538
imp 13539 89
all 13540
imp 13541 89
* 13538 1
+ 13543 5
= 13544 372
imp 13545 89
all 13546
imp 13547 89
imp 13548 89
imp 13542 13549
imp 13550 89
* 1 13538
+ 13552 5
= 372 13553
imp 13554 89
all 13555
imp 13556 89
imp 13557 89
imp 13542 13558
imp 13559 89
imp 13551 13560
all 13561
= 304 459
imp 13563 89
all 13564
imp 13565 89
imp 13566 89
imp 293 13567
imp 13568 89
= 459 295
imp 13570 89
all 13571
imp 13572 89
imp 13573 89
imp 293 13574
imp 13575 89
imp 13569 13576
all 13577
all 13578
spec 446 122 2248
spec 13579 17 13580
spec 13562 5 13581
spec 13536 1 13582
mp 311 13583 2248
mp 302 13528 13584
intro 13585
mp 13527 2248 13586
intro 13587
gen 13588
mp 13509 13524 13589
intro 13590
dne 13591
gen 13592
gen 13593
gen 13594
mp 453 13507 13595
intro 13596
mp 293 2248 2248
intro 13598
intro 13599
mp 310 2248 13600
intro 13601
dne 13602
mp 293 2248 13603
mp 308 2248 2248
intro 13605
intro 13606
mp 310 2248 13607
intro 13608
dne 13609
spec 326 1 2248
* 318 5
+ 13612 17
= 13613 42
= 13510 323
spec 66 289 2248
spec 13615 1 13616
refl 304
law 13618
subst 13614 303 294 13617 13619
= 1 13613
subst 13621 304 137 2248 13619
subst 9445 304 295 13620 13622
mp 296 13611 13623
intro 13624
mp 328 2248 13625
intro 13626
gen 13627
mp 307 13610 13628
intro 13629
dne 13630
mp 299 13604 13631
intro 13632
intro 13633
gen 13634
gen 13635
gen 13636
gen 13637
mp 447 13597 13638
intro 13639
= 274 178
imp 13641 89
all 13642
imp 13643 89
imp 13644 89
imp 273 13645
imp 13646 89
imp 13647 89
all 13648
imp 13649 89
imp 440 13650
all 13651
= 12826 0
imp 13653 89
all 13654
imp 13655 89
imp 13656 89
imp 4095 13657
imp 13658 89
imp 13659 89
all 13660
imp 13661 89
ind 440
+ 58 0
= 13664 0
imp 13665 89
all 13666
imp 13667 89
imp 13668 89
imp 429 13669
imp 13670 89
spec 13660 0 2248
spec 429 1 2248
mp 429 2248 13673
* 203 0
+ 13675 0
= 13676 0
spec 13666 0 2248
* 6 0
+ 13679 0
= 13680 1
mul0 203
law 13682
add0 13675
law 13684
subst 13681 13675 0 13683 13685
mp 13677 13678 13686
intro 13687
mp 13668 13674 13688
intro 13689
mp 13671 13672 13690
intro 13691
mp 13662 13663 13692
+ 244 5
= 13694 256
imp 13695 89
all 13696
imp 13697 89
imp 13698 89
imp 12841 13699
imp 13700 89
imp 13701 89
all 13702
imp 13703 89
mp 434 2248 2248
intro 13705
intro 13706
mp 436 2248 13707
intro 13708
dne 13709
* 236 1
+ 13711 5
= 13712 233
imp 13713 89
all 13714
imp 13715 89
imp 13716 89
imp 12856 13717
imp 13718 89
imp 13719 89
all 13720
imp 13721 89
= 6 256
imp 13723 89
= 5724 233
imp 13725 89
all 13726
imp 13727 89
+ 244 178
= 13729 256
imp 13730 89
all 13731
imp 13732 89
imp 13733 89
imp 13728 13734
imp 13735 89
spec 13720 6 2248
= 179 233
imp 13738 89
all 13739
imp 13740 89
imp 8387 89
imp 13742 5820
imp 3841 13743
spec 220 6 2248
spec 13744 256 13745
mp 13741 13746 2248
mp 13724 13747 2248
mp 13728 2248 13748
+ 261 6
= 13750 178
spec 13731 1 2248
+ 241 178
= 13753 1
s 274
+ 241 17
s 13756
= 13757 203
refl 13755
law 13759
subst 13758 274 17 2248 13760
addS 261 5
law 13762
subst 13754 13755 178 13761 13763
mp 13751 13752 13764
intro 13765
mp 13733 13749 13766
intro 13767
mp 13736 13737 13768
intro 13769
mp 13722 2248 13770
intro 13771
+ 244 0
= 13773 256
imp 13774 89
all 13775
imp 13776 89
imp 13777 89
imp 8955 13778
imp 13779 89
spec 13720 0 2248
spec 429 122 2248
mp 8955 2248 13782
* 256 203
+ 13784 0
= 13785 178
spec 13775 203 2248
* 233 6
+ 13788 0
= 13789 1
+ 261 256
+ 241 233
= 13792 1
+ 64 1
+ 64 178
= 13794 13795
= 1 233
subst 12584 6 256 2248 12586
refl 256
law 13799
subst 13797 256 6 13798 13800
+ 58 6
refl 13802
law 13803
subst 13796 6 256 13801 13804
subst 13793 13750 178 13764 13805
mulS 256 1
law 13807
add0 13784
law 13809
subst 13790 13784 13791 13808 13810
subst 13790 13791 178 13806 13811
mp 13786 13787 13812
intro 13813
mp 13777 13783 13814
intro 13815
mp 13780 13781 13816
intro 13817
mp 13722 2248 13818
intro 13819
mp 13724 13772 13820
intro 13821
dne 13822
mp 13722 2248 13823
intro 13824
gen 13825
mp 433 13710 13826
intro 13827
dne 13828
intro 13829
mp 273 2248 2248
intro 13831
intro 13832
mp 436 2248 13833
intro 13834
dne 13835
mp 273 13830 13836
mp 13704 2248 13837
intro 13838
gen 13839
mp 439 2248 13840
intro 13841
dne 13842
intro 13843
gen 13844
mp 13652 13693 13845
gen 13846
mp 442 13640 13847
intro 13848
gen 12702
mp 430 13849 13850
intro 13851
= 234 5223
imp 13853 89
all 13854
imp 13855 89
+ 13115 137
= 122 13857
imp 13858 89
all 13859
imp 13860 89
imp 13861 89
imp 13856 13862
imp 13863 89
= 7 5223
imp 13865 89
all 13866
imp 13867 89
+ 13115 5
= 122 13869
imp 13870 89
all 13871
imp 13872 89
imp 13873 89
imp 13868 13874
imp 13875 89
imp 13876 2214
imp 13864 13877
= 179 5284
imp 13879 89
all 13880
imp 13881 89
* 1 5284
+ 13883 17
= 137 13884
imp 13885 89
all 13886
imp 13887 89
imp 13888 89
imp 13882 13889
imp 13890 89
= 7 5284
imp 13892 89
all 13893
imp 13894 89
+ 13883 5
= 137 13896
imp 13897 89
all 13898
imp 13899 89
imp 13900 89
imp 13895 13901
imp 13902 89
imp 13903 114
imp 13891 13904
all 13905
= 372 324
imp 13907 89
all 13908
imp 13909 89
imp 13910 89
imp 322 13911
imp 13912 89
= 372 336
imp 13914 89
all 13915
imp 13916 89
imp 13917 89
imp 335 13918
imp 13919 89
imp 13920 114
imp 13913 13921
all 13922
all 13923
all 13924
spec 349 5 2248
spec 13925 1 13926
spec 347 0 13927
spec 13906 17 13928
spec 13878 51 13929
mp 408 13930 2248
mp 367 13931 2248
intro 13932
mp 408 2248 2248
intro 13934
intro 13935
mp 410 2248 13936
intro 13937
dne 13938
mp 408 13933 13939
intro 13940
mp 395 2248 2248
intro 13942
intro 13943
mp 410 2248 13944
intro 13945
dne 13946
mp 395 13941 13947
intro 13948
mp 411 2248 2248
intro 13950
intro 13951
mp 413 2248 13952
intro 13953
dne 13954
mp 411 13949 13955
intro 13956
mp 413 2248 13483
intro 13958
dne 13959
mp 367 13957 13960
intro 13961
mp 414 13962 2248
mp 5681 2248 13963
intro 13964
gen 13965
mp 416 2248 13966
intro 13967
dne 13968
mp 1646 2248 13969
intro 13970
gen 13971
mp 419 2248 13972
intro 13973
dne 13974
intro 13975
gen 13976
gen 13977
mp 424 13852 13978
intro 13979
+ 13510 17
= 13981 235
imp 13982 89
all 13983
imp 13984 89
imp 13985 89
imp 322 13986
imp 13987 89
* 233 235
s 13989
= 396 13990
imp 13991 89
all 13992
imp 13993 89
* 13990 1
+ 13995 122
= 13996 372
imp 13997 89
all 13998
imp 13999 89
imp 14000 89
imp 13994 14001
imp 14002 89
= 7 13990
imp 14004 89
all 14005
imp 14006 89
+ 13995 5
= 14008 372
imp 14009 89
all 14010
imp 14011 89
imp 14012 89
imp 14007 14013
imp 14014 89
imp 14015 810
imp 14003 14016
* 236 372
s 14018
= 179 14019
imp 14020 89
all 14021
imp 14022 89
* 14019 1
+ 14024 17
= 14025 459
imp 14026 89
all 14027
imp 14028 89
imp 14029 89
imp 14023 14030
imp 14031 89
= 7 14019
imp 14033 89
all 14034
imp 14035 89
+ 14024 5
= 14037 459
imp 14038 89
all 14039
imp 14040 89
imp 14041 89
imp 14036 14042
imp 14043 89
imp 14044 114
imp 14032 14045
all 14046
= 262 511
imp 14048 89
all 14049
imp 14050 89
imp 14051 89
imp 260 14052
imp 14053 89
= 274 511
imp 14055 89
all 14056
imp 14057 89
imp 14058 89
imp 273 14059
imp 14060 89
imp 14061 114
imp 14054 14062
all 14063
all 14064
spec 286 137 2248
spec 14065 288 14066
spec 14047 5 14067
spec 14017 1 14068
* 1 13990
+ 14070 5
= 372 14071
imp 14072 89
all 14073
imp 14074 89
imp 14075 89
imp 14007 14076
imp 14077 89
imp 14078 14015
* 13207 1
+ 14080 5
= 14081 459
imp 14082 89
all 14083
imp 14084 89
imp 14085 89
imp 13211 14086
imp 14087 89
imp 13220 14088
all 14089
= 511 295
imp 14091 89
all 14092
imp 14093 89
imp 14094 89
imp 293 14095
imp 14096 89
= 304 511
imp 14098 89
all 14099
imp 14100 89
imp 14101 89
imp 293 14102
imp 14103 89
imp 14097 14104
all 14105
all 14106
spec 315 137 2248
spec 14107 122 14108
spec 14090 17 14109
spec 14079 5 14110
mp 331 14111 2248
mp 13988 14069 14112
spec 14079 1 14110
mp 343 14114 2248
mp 13535 14113 14115
intro 14116
intro 14117
gen 14118
gen 14119
gen 14120
gen 14121
gen 14122
mp 350 13980 14123
intro 14124
mp 301 2248 13600
intro 14126
dne 14127
mp 293 2248 14128
mp 299 2248 2248
intro 14130
intro 14131
mp 301 2248 14132
intro 14133
dne 14134
spec 13983 1 2248
= 13613 1
subst 8128 137 295 2248 11902
subst 14137 295 137 14138 13620
mp 305 14136 14139
intro 14140
mp 13985 2248 14141
intro 14142
gen 14143
mp 298 14135 14144
intro 14145
dne 14146
mp 308 14129 14147
intro 14148
intro 14149
gen 14150
gen 14151
gen 14152
gen 14153
mp 316 14125 14154
intro 14155
imp 246 89
all 14157
= 242 13756
= 5590 10182
= 137 122
imp 14160 14161
spec 11894 17 11895
spec 14162 241 14163
+ 4544 137
= 14165 1
= 372 1
+ 13711 122
+ 4544 122
= 14168 14169
= 396 236
imp 14171 89
all 14172
imp 14173 89
= 234 454
imp 14175 89
all 14176
imp 14177 89
+ 531 122
= 14179 372
+ 13711 137
= 14181 372
imp 14182 214
imp 14180 14183
imp 14178 14184
= 1842 5649
imp 14186 89
all 14187
imp 14188 89
+ 6308 137
= 14190 459
* 454 1
+ 14192 235
= 14193 459
imp 14194 214
imp 14191 14195
imp 14189 14196
all 14197
= 4486 13028
imp 14199 89
all 14200
imp 14201 89
+ 12941 235
= 14203 511
* 5649 1
+ 14205 17
= 14206 511
imp 14207 214
imp 14204 14208
imp 14202 14209
all 14210
all 14211
= 234 13201
imp 14213 89
all 14214
imp 14215 89
+ 13029 122
= 14217 1415
* 13028 1
+ 14219 17
= 14220 1415
imp 14221 214
imp 14218 14222
imp 14216 14223
all 14224
all 14225
all 14226
all 11825
spec 254 235 2248
spec 14228 137 14229
spec 14227 17 14230
spec 14212 122 14231
spec 14198 1 14232
spec 14185 5 14233
mp 14174 14234 2248
mp 246 14235 2248
mp 243 14236 2248
mp 118 10523 14237
= 1842 454
imp 14239 89
all 14240
imp 14241 89
= 14165 372
= 14168 372
imp 14244 1894
imp 14243 14245
imp 14242 14246
= 4486 5649
imp 14248 89
all 14249
imp 14250 89
+ 6308 235
= 14252 459
+ 14192 137
= 14254 459
imp 14255 214
imp 14253 14256
imp 14251 14257
all 14258
= 5650 13028
imp 14260 89
all 14261
imp 14262 89
+ 12941 372
= 14264 511
imp 14265 14208
imp 14263 14266
all 14267
all 14268
spec 14227 122 14230
spec 14269 17 14270
spec 14259 5 14271
spec 14247 1 14272
mp 240 14273 2248
mp 243 14274 2248
mp 246 14275 2248
mp 214 14238 14276
subst 657 5 1 14277 5693
subst 680 1 5 14278 2591
refl 13756
law 14280
subst 14170 5 1 14279 14281
= 1 14179
refl 245
law 14284
subst 14283 245 235 2248 14285
subst 14167 245 13756 14282 14286
subst 14166 235 13756 14287 2248
mp 14159 14164 14288
mp 9397 2248 14289
intro 14290
gen 14291
mp 14158 2248 14292
intro 14293
dne 14294
mp 37 2248 14295
intro 14296
gen 14297
mp 265 2248 14298
intro 14299
dne 14300
intro 14301
mp 278 2248 2248
intro 14303
intro 14304
mp 280 2248 14305
intro 14306
dne 14307
mp 278 14302 14308
intro 14309
mp 280 2248 13833
intro 14311
dne 14312
mp 273 14310 14313
intro 14314
mp 281 14315 2248
intro 14316
mp 266 2248 2248
intro 14318
intro 14319
mp 268 2248 14320
intro 14321
dne 14322
mp 266 14317 14323
intro 14324
intro 12872
intro 14326
mp 268 2248 14327
intro 14328
dne 14329
mp 260 14325 14330
intro 14331
mp 269 14332 2248
intro 14333
intro 14334
gen 14335
gen 14336
gen 14337
gen 14338
mp 287 14156 14339
intro 14340
s 14165
+ 14342 1
= 14343 14165
imp 14344 89
all 14345
imp 14346 89
spec 191 242 2248
+ 14179 1
= 14349 14165
imp 14350 89
all 14351
imp 14352 89
= 14343 14179
imp 14354 89
all 14355
imp 14356 89
+ 13409 235
s 14358
+ 14359 1
+ 4557 137
= 14360 14361
imp 14362 89
all 14363
imp 14364 89
+ 14361 1
= 14366 5
imp 14367 89
all 14368
imp 14369 89
= 14360 5
imp 14371 89
all 14372
imp 14373 89
imp 14370 14374
imp 14365 14375
* 5649 137
+ 14377 372
s 14378
+ 14379 1
= 14380 17
imp 14381 89
all 14382
imp 14383 89
= 14380 5
imp 14385 89
all 14386
imp 14387 89
imp 118 14388
imp 14384 14389
all 14390
s 242
spec 135 14392 2248
spec 14391 245 14393
spec 14376 242 14394
+ 4544 236
+ 14396 1
= 14397 14179
imp 14398 89
all 14399
imp 14400 89
= 14343 14396
imp 14402 89
all 14403
imp 14404 89
+ 13409 454
= 14360 14406
imp 14407 89
all 14408
imp 14409 89
+ 14406 1
= 14411 5
imp 14412 89
all 14413
imp 14414 89
imp 14415 14374
imp 14410 14416
spec 14391 13792 14393
spec 14417 245 14418
+ 4544 233
+ 14420 1
= 14421 14396
imp 14422 89
all 14423
imp 14424 89
= 14343 14420
imp 14426 89
all 14427
imp 14428 89
+ 13409 236
= 14360 14430
imp 14431 89
all 14432
imp 14433 89
+ 14430 1
= 14435 5
imp 14436 89
all 14437
imp 14438 89
imp 14439 14374
imp 14434 14440
+ 241 256
spec 14391 14442 14393
spec 14441 13792 14443
= 14392 14442
= 14342 1
imp 14446 14374
spec 120 14392 2248
spec 14447 14442 14448
= 1 14420
addS 241 122
law 14451
refl 14442
law 14453
subst 14450 14442 14392 14452 14454
mp 14445 14449 14455
mp 14429 14444 14456
= 4545 4544
imp 14458 89
all 14459
imp 14460 89
+ 13409 1
= 14462 13409
imp 14463 89
all 14464
imp 14465 89
+ 13409 5
= 14435 14467
imp 14468 89
all 14469
imp 14470 89
imp 4483 14471
imp 14466 14472
+ 14377 1
= 14474 14377
imp 14475 89
all 14476
imp 14477 89
+ 14377 17
+ 14479 1
+ 14377 5
= 14480 14481
imp 14482 89
all 14483
imp 14484 89
imp 118 14485
imp 14478 14486
all 14487
* 13028 235
+ 14489 1
= 14490 122
imp 14491 89
all 14492
imp 14493 89
+ 14489 17
+ 14495 1
= 14496 145
imp 14497 89
all 14498
imp 14499 89
imp 118 14500
imp 14494 14501
all 14502
all 14503
spec 154 241 2248
spec 14504 241 14505
spec 14488 256 14506
spec 14473 233 14507
spec 102 241 2248
mp 14461 14508 14509
mp 240 14510 2248
mp 14425 14457 14511
mp 14405 14419 14512
+ 531 1
= 14514 14179
imp 14515 89
all 14516
imp 14517 89
= 14397 531
imp 14519 89
all 14520
imp 14521 89
= 14411 4557
imp 14523 89
all 14524
imp 14525 89
= 4558 5
imp 14527 89
all 14528
imp 14529 89
imp 14530 14415
imp 14526 14531
+ 14377 5649
+ 14533 1
= 14534 17
imp 14535 89
all 14536
imp 14537 89
= 14534 5
imp 14539 89
all 14540
imp 14541 89
imp 118 14542
imp 14538 14543
all 14544
spec 135 13792 2248
spec 14545 244 14546
spec 14532 245 14547
* 236 178
+ 14549 1
= 14550 531
imp 14551 89
all 14552
imp 14553 89
= 14397 14549
imp 14555 89
all 14556
imp 14557 89
* 454 256
= 14411 14559
imp 14560 89
all 14561
imp 14562 89
+ 14559 1
= 14564 5
imp 14565 89
all 14566
imp 14567 89
imp 14568 14415
imp 14563 14569
spec 14545 13788 14546
spec 14570 244 14571
= 13792 13788
= 14396 1
imp 14574 14415
spec 120 13792 2248
spec 14575 13788 14576
= 1 14549
mulS 233 5
law 14579
refl 13788
law 14581
subst 14578 13788 13792 14580 14582
mp 14573 14577 14583
mp 14558 14572 14584
= 14564 6308
imp 14586 89
all 14587
imp 14588 89
imp 3841 14589
imp 13408 14590
= 5650 5649
imp 14592 89
all 14593
imp 14594 89
= 5656 12941
imp 14596 89
all 14597
imp 14598 89
imp 118 14599
imp 14595 14600
all 14601
+ 13028 1
= 14603 122
imp 14604 89
all 14605
imp 14606 89
* 13028 17
+ 14608 1
= 14609 158
imp 14610 89
all 14611
imp 14612 89
imp 118 14613
imp 14607 14614
all 14615
all 14616
spec 167 233 2248
spec 14617 233 14618
spec 14602 6 14619
spec 14591 1 14620
mp 13404 14621 13442
mp 196 14622 2248
mp 14554 14585 14623
mp 14522 14548 14624
= 245 245
spec 14516 17 2248
mp 14626 14627 14285
intro 14628
mp 14518 14625 14629
mp 14401 14513 14630
mp 14357 14395 14631
= 245 242
= 14179 1
imp 14634 14370
spec 120 245 2248
spec 14635 242 14636
= 1 14165
refl 242
law 14639
subst 14638 242 235 2248 14640
subst 14634 235 242 14641 2248
mp 14633 14637 14642
mp 14353 14632 14643
mp 14347 14348 14644
intro 14645
mp 196 14646 6053
intro 14647
dne 14648
intro 14649
intro 14650
intro 14651
gen 14652
gen 14653
gen 14654
gen 14655
gen 14656
gen 14657
mp 255 14341 14658
intro 14659
mp 214 6125 12370
spec 11342 1 11343
subst 680 1 5 2248 2591
mp 114 14662 14663
mp 118 2248 14664
intro 14665
mp 1540 14661 14666
intro 14667
gen 14668
gen 14669
mp 232 14660 14670
intro 14671
spec 3854 1 3855
spec 4121 5 14673
imp 811 3841
imp 131 14675
spec 220 5 2248
spec 14676 1 14677
mp 118 14678 2248
mp 197 14679 2248
mp 196 14674 14680
mp 214 14681 2248
mp 3828 3829 14682
intro 14683
dne 14684
intro 14685
intro 14686
gen 14687
gen 14688
mp 225 14672 14689
intro 14690
mp 202 12921 2248
spec 1663 1 2248
+ 233 5
= 14694 1
= 1 143
refl 145
law 14697
subst 14696 145 17 2248 14698
subst 637 17 145 14699 4715
= 14694 138
+ 51 10182
+ 122 203
+ 137 6
= 1 14704
= 14704 1
+ 122 425
+ 137 2802
= 14708 1
+ 51 123
+ 51 10734
= 14711 425
spec 5591 1 5592
refl 14710
law 14714
subst 14712 123 10182 14713 14715
+ 137 425
+ 51 138
= 14717 14718
+ 235 8
+ 5 4834
= 14720 14721
all 14722
spec 34 122 2248
spec 14723 51 14724
spec 14719 1 14725
subst 14709 14710 14702 14716 14726
= 14704 138
refl 14703
law 14729
subst 14728 203 425 5273 14730
subst 14706 14707 14702 14727 14731
subst 14705 14703 14702 14732 14730
+ 5561 1
+ 5563 5
= 14735 1
+ 5563 1
= 14737 14718
spec 2806 122 2807
spec 14738 1 14739
subst 14736 14710 14702 14716 14740
= 14694 13
refl 396
law 14743
subst 14742 256 5561 5610 14744
subst 14695 14734 14702 14741 14745
subst 14695 14702 14703 14733 14746
subst 14701 203 5 12825 14747
subst 14695 145 17 14700 14748
mp 4116 14693 14749
intro 14750
mp 1665 2248 14751
intro 14752
gen 14753
mp 206 14692 14754
intro 14755
dne 14756
mp 4119 2248 14757
intro 14758
= 122 123
subst 14760 0 1 2592 10854
subst 2214 25 5 2248 14761
mp 37 2248 14762
intro 14763
dne 14764
mp 4119 2248 14765
intro 14766
mp 202 14759 14767
intro 14768
dne 14769
mp 4119 2248 14770
intro 14771
gen 14772
mp 117 2248 14773
intro 14774
dne 14775
intro 14776
intro 14777
gen 14778
gen 14779
mp 221 14691 14780
intro 14781
= 8 178
imp 14783 89
all 14784
imp 14785 89
imp 1590 14786
all 14787
imp 216 14788
all 14789
imp 107 89
imp 14791 725
all 14792
ind 216
mp 107 2248 4127
intro 14795
dne 14796
intro 14797
gen 14798
mp 14793 14794 14799
= 25 256
imp 14801 89
all 14802
imp 14803 89
= 8 233
imp 14805 89
all 14806
imp 14807 89
spec 185 1 2248
spec 184 17 14809
spec 4863 1 2248
imp 4857 11755
spec 185 17 2248
spec 14812 1 14813
mp 131 14814 2248
subst 3851 203 5 12825 14815
mp 4119 2248 14816
intro 14817
mp 5149 14811 14818
mp 1894 14810 14819
subst 14808 203 5 12825 14820
mp 14804 2248 14821
intro 14822
gen 14823
mp 206 14692 14824
intro 14825
dne 14826
mp 14786 2248 14827
intro 14828
spec 107 6 2248
subst 5825 0 1 2592 14830
mp 14786 2248 14831
intro 14832
mp 202 14829 14833
intro 14834
dne 14835
intro 14836
gen 14837
intro 14838
gen 14839
mp 14790 14800 14840
mp 217 14782 14841
intro 14842
= 203 0
imp 14844 89
= 6 203
imp 14846 89
all 14847
imp 14848 89
imp 14845 14849
imp 208 14850
all 14851
= 0 203
imp 14853 89
all 14854
imp 14855 89
imp 3576 14856
ind 208
mp 14857 14858 3662
= 203 203
spec 14847 1 2248
refl 203
law 14862
mp 14860 14861 14863
intro 14864
intro 14865
intro 14866
gen 14867
mp 14852 14859 14868
mp 209 14843 14869
intro 14870
mp 196 14674 2248
spec 120 1 2248
spec 119 5 14873
mp 680 14874 9959
mp 214 14872 14875
mp 3828 3829 14876
intro 14877
intro 14878
gen 14879
gen 14880
mp 200 14871 14881
intro 14882
nz 1
law 14884
+ 5 203
= 14886 5251
+ 1 6
= 14888 3790
= 6 0
imp 14889 14890
+ 1 178
= 14892 13
= 178 5
imp 14893 14894
all 14895
spec 46 203 2248
spec 14896 0 14897
spec 14891 5 14898
+ 17 6
= 14900 1
+ 178 5
= 14902 1
subst 14903 5 5251 10940 2248
+ 51 13
= 1 14902
+ 8320 5
= 14907 1
+ 51 18
= 14909 425
refl 2804
law 14911
subst 14910 8 13 12132 14912
spec 8345 1 8346
subst 14908 2804 14905 14913 14914
= 14902 13
refl 7
law 14917
subst 14916 6 2802 8408 14918
subst 14903 2803 14905 14915 14919
subst 14906 7 14905 14920 14918
+ 5 425
+ 17 2802
= 14923 1
spec 8333 1 8339
subst 14924 2804 14905 14913 14925
= 14900 25
refl 14886
law 14928
subst 14927 203 425 5273 14929
subst 14901 14922 14905 14926 14930
subst 14901 14905 7 14921 14931
subst 14901 7 5251 14904 14932
mp 14887 14899 14933
mp 14844 14885 14934
mp 89 2248 14935
intro 14936
gen 14937
mp 189 2248 14938
intro 14939
dne 14940
intro 14941
gen 14942
mp 192 14883 14943
intro 14944
spec 4647 1 2248
+ 256 5
= 14947 203
subst 657 5 25 10829 5693
= 14947 1
+ 51 42
s 25
s 145
= 1 14953
= 14953 1
+ 42 51
+ 920 51
= 14957 1
+ 1 8320
= 14922 2804
spec 34 1 2248
spec 33 51 14961
spec 14960 17 14962
+ 1 8391
+ 5 1474
= 14965 8
spec 10183 51 10184
refl 14964
law 14968
subst 14966 8391 8320 14967 14969
= 10619 8335
spec 23 1 2248
spec 22 17 14972
spec 14971 51 14973
subst 14958 14964 14959 14970 14974
subst 14958 14959 14951 14963 14975
s 42
= 1 14957
+ 42 0
s 14979
+ 920 0
s 14981
= 14982 203
add0 42
law 14984
refl 14980
law 14986
subst 14983 14979 42 14985 14987
addS 42 0
law 14989
subst 14958 14980 14977 14988 14990
refl 14956
law 14992
subst 14978 14956 14977 14991 14993
= 14953 203
refl 14952
law 14996
subst 14995 25 42 10185 14997
subst 14955 14977 14956 14994 14998
subst 14955 14956 14951 14976 14999
subst 14954 14952 14951 15000 14997
+ 5561 5
= 15002 1
+ 51 145
= 15004 425
refl 8332
law 15006
subst 15005 25 42 10185 15007
= 14734 14710
spec 2806 17 2807
spec 15009 1 15010
subst 15003 8332 14951 15008 15011
= 14947 13
= 256 1
= 1 1474
= 1474 1
= 5596 203
refl 8395
law 15018
subst 15017 8394 17 9979 15019
addS 17 0
law 15021
subst 15016 8395 178 15020 15022
refl 8391
law 15024
subst 15015 8391 178 15023 15025
subst 15014 8391 8320 14967 15026
refl 179
law 15028
subst 15013 178 8320 15027 15029
subst 14950 8344 14951 15012 15030
subst 14950 14951 14952 15001 15031
subst 14948 25 5 14949 15032
mp 180 14946 15033
intro 15034
mp 4649 2248 15035
intro 15036
gen 15037
mp 117 2248 15038
intro 15039
dne 15040
intro 15041
gen 15042
gen 15043
mp 186 14945 15044
intro 15045
spec 140 1 2248
+ 123 5
= 15048 18
= 11119 123
= 10734 122
imp 15050 15051
= 10742 8
= 10741 5
imp 15053 15054
all 15055
spec 40 123 2248
spec 15056 17 15057
spec 15052 5 15058
+ 10734 17
= 15060 1
+ 1 920
+ 143 5
= 1 15063
= 15063 1
+ 858 5
= 15066 1
+ 5 10182
spec 8337 1 8338
spec 32 122 15069
+ 17 10734
= 15071 25
refl 8335
law 15073
subst 15072 123 10182 14713 15074
+ 17 138
= 10628 15076
spec 8441 122 8442
spec 15077 1 15078
subst 15067 8335 15068 15075 15079
subst 15067 15068 15062 15070 15080
= 15063 13
refl 169
law 15083
subst 15082 145 920 10473 15084
subst 15065 10619 15062 15081 15085
subst 15064 169 15062 15086 15084
+ 10182 5
+ 10524 17
= 15089 1
+ 1 145
+ 5 143
= 15092 8
refl 15091
law 15094
subst 15093 145 920 10473 15095
+ 10524 1
= 15097 11104
spec 22 122 14972
spec 15098 5 15099
subst 15090 15091 15062 15096 15100
= 15060 42
refl 15048
law 15103
subst 15102 123 10182 14713 15104
subst 15061 15088 15062 15101 15105
subst 15061 15062 169 15087 15106
subst 15061 169 18 2248 15107
mp 15049 15059 15108
mp 124 15047 15109
intro 15110
mp 142 2248 15111
intro 15112
gen 15113
mp 172 2248 15114
intro 15115
dne 15116
intro 15117
gen 15118
gen 15119
gen 15120
mp 177 15046 15121
intro 15122
= 5502 156
imp 15124 89
all 15125
imp 15126 89
= 5514 1220
imp 15128 89
all 15129
imp 15130 89
+ 3749 768
+ 1220 15132
= 15133 156
spec 15129 15132 2248
+ 1195 64
+ 5364 15136
= 15137 558
= 1 10751
refl 10743
law 15140
subst 15139 10743 137 2248 15141
subst 8128 137 10743 15142 11902
* 10751 5
+ 1195 15144
+ 5364 15145
* 10751 1
= 15146 15147
= 1 10734
refl 123
law 15150
subst 15149 123 17 2248 15151
subst 637 17 123 15152 4715
= 15146 1
+ 3749 7481
+ 6371 15155
+ 64 15156
* 10743 123
* 10751 10734
= 1 15159
= 15159 1
* 10531 10182
+ 17 372
* 15163 10524
= 15164 1
+ 64 3749
+ 6371 7481
+ 15166 15167
+ 4695 1195
+ 373 7492
+ 15169 15170
= 15171 1
+ 3749 15167
+ 64 15173
+ 1195 15170
+ 4695 15175
= 15176 6913
+ 1195 7631
+ 373 5416
= 15178 15179
+ 7481 8
+ 5 7723
= 15181 15182
all 15183
spec 34 3749 2248
spec 15184 6371 15185
spec 15180 7481 15186
refl 15174
law 15188
subst 15177 15173 15156 15187 15189
+ 15169 1
+ 4695 5416
= 15191 15192
+ 1197 5
+ 15194 1
+ 1197 8
= 15195 15196
all 15197
spec 23 64 2248
spec 15198 3749 15199
spec 15193 15167 15200
subst 15172 15174 15157 15190 15201
* 5 10182
* 235 10182
+ 15203 15204
* 17 10524
* 372 10524
+ 15206 15207
= 15208 1
+ 15166 15204
+ 15169 15207
= 15211 15191
= 15207 1
+ 862 1220
+ 1025 5364
= 15215 1
+ 6371 1220
+ 373 5364
= 15218 7631
spec 7546 122 7547
refl 15217
law 15221
subst 15219 1220 7481 15220 15222
+ 1 5364
= 15215 15224
refl 15214
law 15226
subst 15225 862 6371 7562 15227
subst 15216 15217 15167 15223 15228
* 372 8
+ 1025 1027
= 15230 15231
spec 12421 1 12422
spec 15232 122 15233
subst 15213 15214 15167 15229 15234
refl 15210
law 15236
subst 15212 15204 15167 15235 15237
+ 1 15207
= 15208 15239
= 15206 1
+ 59 3749
+ 69 1195
= 15243 5417
refl 15242
law 15245
subst 15244 59 64 4700 15246
all 6785
spec 74 5 2248
spec 15248 1 15249
spec 72 122 15250
subst 15241 15242 15166 15247 15251
refl 15205
law 15253
subst 15240 15203 15166 15252 15254
subst 15209 15210 15168 15238 15255
* 15163 1
+ 70 1027
= 15257 15258
* 145 1
+ 639 59
= 15260 15261
all 15262
spec 80 5 2248
spec 15263 235 15264
spec 15259 10182 15265
subst 15165 15205 15168 15256 15266
subst 15165 15168 15157 15202 15267
* 10531 123
* 15163 10734
= 15270 15257
refl 15269
law 15272
subst 15271 123 10182 14713 15273
* 1 10734
= 15159 15275
spec 10254 5 10255
refl 15158
law 15278
subst 15276 10743 10531 15277 15279
subst 15161 15269 15162 15274 15280
subst 15161 15162 15157 15268 15281
subst 15160 15158 15157 15282 15279
+ 6371 3749
+ 64 15284
+ 7481 15285
+ 373 1195
+ 4695 15287
+ 7492 15288
= 15289 1
+ 7481 15284
+ 64 15291
+ 7492 15287
+ 4695 15293
= 15294 6913
= 15293 1
+ 7481 3749
+ 6371 15297
+ 7492 1195
+ 373 15299
= 15300 7631
+ 7492 1
+ 1 7492
= 15302 15303
spec 15 7481 2248
spec 15304 3749 15305
refl 15298
law 15307
subst 15301 15297 15155 15306 15308
+ 7492 7631
+ 373 15302
= 15310 15311
* 235 459
+ 15313 8
+ 15313 1
+ 5 15315
= 15314 15316
all 15317
spec 34 7481 2248
spec 15318 6371 15319
spec 15312 3749 15320
subst 15296 15298 15156 15309 15321
refl 15292
law 15323
subst 15295 15291 15156 15322 15324
+ 7492 6913
+ 4695 15302
= 15326 15327
spec 15318 64 15319
spec 15328 15284 15329
subst 15290 15292 15157 15325 15330
* 10743 1
+ 3749 15332
+ 7481 15333
+ 7492 15145
= 15335 15302
= 15145 1
+ 64 6371
+ 3749 15338
+ 4695 373
+ 1195 15340
= 15341 1
+ 3749 6371
+ 64 15343
+ 1195 373
+ 4695 15345
= 15346 6913
spec 5418 6371 5419
refl 15344
law 15349
subst 15347 15343 15284 15348 15350
+ 1195 6913
= 15352 15192
spec 15184 64 15185
spec 15353 6371 15354
subst 15342 15344 15285 15351 15355
= 15145 5416
= 15144 1
* 10531 1
* 15163 5
= 15360 1
+ 59 862
+ 69 1025
= 15363 1
+ 64 862
+ 4695 1025
= 15366 6913
refl 15365
law 15368
subst 15367 862 6371 7562 15369
= 15363 12390
refl 15362
law 15372
subst 15371 59 64 4700 15373
subst 15364 15365 15338 15370 15374
spec 15259 1 15265
subst 15361 15362 15338 15375 15376
= 15144 64
refl 15332
law 15379
subst 15378 10743 10531 15277 15380
subst 15358 15359 15338 15377 15381
refl 15333
law 15383
subst 15357 15332 15338 15382 15384
subst 15337 15339 15285 15356 15385
refl 15334
law 15387
subst 15336 15333 15285 15386 15388
+ 1 15145
= 15146 15390
+ 1220 15333
refl 15392
law 15393
subst 15391 1220 7481 15220 15394
subst 15154 15334 15286 15389 15395
subst 15154 15286 15157 15331 15396
subst 15154 15157 15158 15283 15397
subst 15148 123 17 15153 15398
subst 15138 10743 137 15143 15399
mp 15134 15135 15400
intro 15401
mp 15131 2248 15402
intro 15403
gen 15404
mp 126 2248 15405
intro 15406
dne 15407
mp 15127 2248 15408
intro 15409
gen 15410
mp 141 2248 15411
intro 15412
dne 15413
intro 15414
intro 15415
gen 15416
gen 15417
gen 15418
gen 15419
mp 168 15123 15420
intro 15421
+ 235 122
+ 15423 1
= 15424 143
imp 15425 89
all 15426
imp 15427 89
+ 372 137
+ 15429 1
= 15430 15423
imp 15431 89
all 15432
imp 15433 89
+ 15423 8
= 15435 143
spec 15432 8 2248
+ 15429 18
= 15438 10182
= 15438 10752
= 15438 1
+ 5 11058
+ 1 15442
+ 10743 123
+ 10751 10734
= 1 15445
= 15445 1
+ 10531 10182
+ 15163 10524
= 15449 1
+ 1 11058
+ 5 15451
spec 32 11058 15069
+ 235 10182
+ 5 15454
+ 372 10524
+ 17 15456
= 15457 25
= 15456 1
+ 1 15423
+ 5 15429
= 15461 8
spec 10254 122 10255
refl 15460
law 15464
subst 15462 15423 11058 15463 15465
+ 459 8
+ 5 10383
= 15467 15468
all 15469
spec 34 235 2248
spec 15470 1 15471
spec 10139 122 15472
subst 15459 15460 15451 15466 15473
refl 15455
law 15475
subst 15458 15454 15451 15474 15476
+ 15163 1
+ 17 4952
= 15478 15479
spec 8441 235 8442
spec 15480 10182 15481
subst 15450 15455 15452 15477 15482
subst 15450 15452 15443 15453 15483
+ 10531 123
+ 15163 10734
= 15486 15478
refl 15485
law 15488
subst 15487 123 10182 14713 15489
+ 1 10734
= 15445 15491
refl 15444
law 15493
subst 15492 10743 10531 15277 15494
subst 15447 15485 15448 15490 15495
subst 15447 15448 15443 15484 15496
subst 15446 15444 15443 15497 15494
+ 11058 13
+ 11068 10599
= 15500 1
+ 1 10531
+ 122 15502
+ 5 15163
+ 137 15504
= 15505 1
+ 122 10531
+ 1 15507
+ 137 15163
+ 5 15509
= 15510 8
+ 137 25
= 15512 15076
spec 14723 5 14724
spec 15513 235 15514
refl 15508
law 15516
subst 15511 15507 15442 15515 15517
spec 14723 1 14724
spec 11105 10531 15519
subst 15506 15508 15443 15518 15520
+ 235 13
+ 122 15522
+ 372 10599
+ 137 15524
= 15525 138
= 15524 1
+ 1 10743
+ 5 10751
= 15529 8
refl 15528
law 15531
subst 15530 10743 10531 15277 15532
spec 10139 5 15472
subst 15527 15528 15502 15533 15534
refl 15523
law 15536
subst 15526 15522 15502 15535 15537
+ 11068 1
+ 137 4952
= 15539 15540
= 12173 14720
all 15542
spec 23 122 2248
spec 15543 235 15544
spec 15541 13 15545
subst 15501 15523 15503 15538 15546
subst 15501 15503 15443 15521 15547
+ 11058 8
+ 11068 18
= 15550 15539
refl 15549
law 15552
subst 15551 8 13 12132 15553
+ 1 18
= 15438 15555
refl 15435
law 15557
subst 15556 15423 11058 15463 15558
subst 15441 15549 15499 15554 15559
subst 15441 15499 15443 15548 15560
subst 15441 15443 15444 15498 15561
subst 15440 123 17 15153 15562
subst 15439 10743 137 15143 15563
mp 15436 15437 15564
intro 15565
mp 15434 2248 15566
intro 15567
gen 15568
mp 126 2248 15569
intro 15570
dne 15571
mp 15428 2248 15572
intro 15573
gen 15574
mp 141 2248 15575
intro 15576
dne 15577
intro 15578
intro 15579
gen 15580
gen 15581
gen 15582
gen 15583
mp 155 15422 15584
intro 15585
= 11103 17
spec 4836 8 2248
+ 235 18
= 15589 1
= 15589 13
= 1 10741
refl 10734
law 15593
subst 15592 10734 122 2248 15594
subst 2479 122 10734 15595 2481
+ 1 10524
+ 10741 5
= 1 15598
= 15598 1
+ 10640 5
= 15601 1
+ 5 5590
spec 32 137 15069
+ 17 10743
= 15605 25
spec 7710 1 7711
refl 11104
law 15608
subst 15606 138 5590 15607 15609
+ 17 4834
= 10641 15611
spec 8441 137 8442
spec 15612 1 15613
subst 15602 11104 15603 15610 15614
subst 15602 15603 15597 15604 15615
= 15598 13
spec 7710 5 7711
refl 11119
law 15619
subst 15617 10734 10524 15618 15620
subst 15600 15097 15597 15616 15621
subst 15599 11119 15597 15622 15620
+ 137 13
+ 235 10599
= 15625 1
+ 5 10741
= 15627 8
refl 15491
law 15629
subst 15628 10734 10524 15618 15630
spec 10140 1 10141
spec 14722 5 15632
subst 15626 15491 15597 15631 15633
= 15589 4834
refl 11103
law 15636
subst 15635 8 13 12132 15637
subst 15590 15624 15597 15634 15638
subst 15590 15597 11119 15623 15639
subst 15591 10734 122 15596 15640
subst 15590 123 17 15153 15641
mp 15587 15588 15642
intro 15643
mp 4838 2248 15644
intro 15645
gen 15646
mp 126 2248 15647
intro 15648
dne 15649
mp 10675 2248 15650
intro 15651
gen 15652
mp 126 2248 15653
intro 15654
dne 15655
intro 15656
intro 15657
gen 15658
gen 15659
gen 15660
mp 136 15586 15661
intro 15662
= 5251 1
spec 116 0 2248
= 8394 1
subst 15666 5 1 2248 8398
mp 15664 15665 15667
intro 15668
intro 15669
gen 15670
gen 15671
mp 121 15663 15672
intro 15673
= 3479 203
spec 110 51 2248
= 1 6
subst 15677 203 425 5273 14863
subst 5249 425 203 15678 5246
mp 15675 15676 15679
intro 15680
gen 15681
mp 113 15674 15682
intro 15683
spec 105 1 2248
mp 3 15685 11590
intro 15686
gen 15687
mp 108 15684 15688
intro 15689
= 3790 1
spec 100 0 2248
mp 15691 15692 5255
intro 15693
gen 15694
mp 103 15690 15695
intro 15696
= 3514 0
spec 95 0 2248
mul0 1
law 15700
mp 15698 15699 15701
intro 15702
gen 15703
mp 98 15697 15704
intro 15705
spec 90 51 2248
mp 53 15707 5919
intro 15708
gen 15709
mp 93 15706 15710
intro 15711
* 69 203
* 5 203
* 17 15714
= 15713 15715
imp 84 15716
all 15717
* 59 0
* 5 3514
= 15719 15720
ind 84
* 69 0
= 15723 1
= 9365 70
= 1 9361
refl 3514
law 15727
subst 15726 3514 0 15701 15728
refl 9361
law 15730
subst 15725 0 3514 15729 15731
= 1 9365
subst 15733 9361 0 9370 15731
subst 2491 9361 15720 15732 15734
mul0 59
law 15736
subst 15724 0 15720 15735 15737
mp 15721 15722 15738
* 605 6
= 15740 1
+ 82 69
* 605 5
+ 15743 605
= 15744 1
+ 83 69
* 122 69
+ 15747 605
= 15748 1
+ 59 5
* 17 15750
+ 69 17
* 122 15752
= 15753 639
* 17 6
= 1 15755
mulS 5 1
law 15757
refl 15714
law 15759
subst 15756 15714 15750 15758 15760
refl 15751
law 15762
subst 15754 15750 15714 15761 15763
= 1 15753
* 122 580
+ 15747 639
= 15766 15767
spec 6789 59 6790
spec 15768 5 15769
subst 15765 15751 15746 15770 15763
subst 15749 15751 15715 15764 15771
+ 1 605
= 15744 15773
refl 15742
law 15775
subst 15774 82 83 2248 15776
subst 15745 15746 15715 15772 15777
mulS 69 1
law 15779
subst 15741 15742 15715 15778 15780
intro 15781
gen 15782
mp 15718 15739 15783
gen 15784
gen 15785
mp 87 15712 15786
intro 15787
* 893 5
= 15789 1
* 1 18
* 5 893
= 15792 1
+ 4697 64
+ 3749 4695
= 15795 1
+ 70 64
+ 158 4695
= 15798 11254
spec 66 1 2248
spec 65 5 15800
refl 15797
law 15802
subst 15799 64 59 15801 15803
+ 1 4695
= 15795 15805
spec 65 17 15800
refl 15794
law 15808
subst 15806 4697 70 15807 15809
subst 15796 15797 77 15804 15810
* 5 123
+ 3749 59
= 15812 15813
spec 73 17 5926
spec 15814 5 15815
subst 15793 15794 77 15811 15816
* 893 1
* 1 893
= 15818 15819
spec 66 18 2248
spec 15820 1 15821
subst 15790 15791 77 15817 15822
gen 15823
gen 15824
gen 15825
mp 81 15788 15826
intro 15827
* 17 14886
* 17 203
+ 69 15830
= 15829 15831
imp 72 15832
all 15833
* 5 3790
+ 59 9361
= 15835 15836
ind 72
* 17 5251
= 15839 1
= 69 1
+ 59 0
+ 69 0
= 15843 580
refl 15842
law 15845
subst 15844 0 9361 15734 15846
= 1 15843
add0 59
law 15849
subst 15848 15842 59 15850 15846
subst 15841 15842 15836 15847 15851
= 15839 70
refl 15835
law 15854
subst 15853 3790 1 5255 15855
subst 15840 59 15836 15852 15856
mp 15837 15838 15857
* 122 14900
= 15859 1
* 17 9
s 18
* 122 15862
= 15863 1
+ 68 17
* 122 18
+ 15866 122
= 15867 1
+ 71 17
+ 605 158
+ 15870 122
= 15871 1
+ 70 17
+ 69 15873
+ 158 122
+ 605 15875
= 15876 606
* 122 6
= 1 15878
mulS 17 1
law 15880
refl 15830
law 15882
subst 15879 15830 15873 15881 15883
refl 15874
law 15885
subst 15877 15873 15830 15884 15886
+ 15870 1
+ 605 11254
= 15888 15889
+ 11633 1
+ 794 8
= 15891 15892
all 15893
spec 23 69 2248
spec 15894 70 15895
spec 15890 17 15896
subst 15872 15874 15831 15887 15897
= 15867 10182
refl 15865
law 15900
subst 15899 68 71 2248 15901
subst 15868 15869 15831 15898 15902
mulS 17 8
law 15904
subst 15864 15865 15831 15903 15905
= 15859 639
addS 5 1
law 15908
refl 15829
law 15910
subst 15907 14886 9 15909 15911
subst 15860 15861 15831 15906 15912
intro 15913
gen 15914
mp 15834 15858 15915
gen 15916
gen 15917
mp 75 15828 15918
intro 15919
= 15714 13522
imp 65 15921
all 15922
= 3514 48
ind 65
= 9361 1
subst 6191 48 0 6190 6193
subst 15926 0 48 15927 15701
mp 15924 15925 15928
= 15755 1
= 15752 1
+ 64 5
* 6 17
= 1 15933
spec 62 1 2248
spec 61 5 15935
refl 13522
law 15937
subst 15934 13522 15932 15936 15938
= 15752 42
refl 15750
law 15941
subst 15940 59 64 2248 15942
subst 15931 15932 13522 15939 15943
subst 15930 15750 13522 15944 15758
intro 15945
gen 15946
mp 15923 15929 15947
gen 15948
mp 67 15920 15949
intro 15950
* 6 203
+ 15714 203
= 15952 15953
imp 61 15954
all 15955
+ 3514 0
= 13675 15957
ind 61
= 13679 1
= 1 9362
add0 3514
law 15962
refl 15957
law 15964
subst 15961 15957 3514 15963 15965
subst 2491 3514 15957 15966 15729
subst 15960 0 15957 15967 13683
mp 15958 15959 15968
* 178 6
= 15970 1
+ 11796 178
= 15972 1
+ 60 6
+ 69 5
+ 15975 178
= 15976 1
+ 60 5
s 15978
+ 15975 17
s 15980
= 15981 1
+ 15750 1
s 15983
+ 15752 5
s 15985
= 15986 1
+ 15750 203
+ 15752 6
= 15989 14888
refl 15988
law 15991
subst 15990 15750 15714 15761 15992
= 1 15989
addS 15750 1
law 15995
subst 15994 15988 15984 15996 15992
subst 15987 15988 15953 15993 15997
= 15981 203
+ 15975 1
+ 580 5
= 16000 16001
+ 11588 1
+ 606 5
= 16003 16004
all 16005
spec 29 59 2248
spec 16006 1 16007
spec 16002 5 16008
refl 15979
law 16010
subst 15999 15978 15983 16009 16011
subst 15982 15984 15953 15998 16012
addS 60 5
law 16014
subst 15977 15979 15953 16013 16015
= 15972 14892
subst 16017 58 60 2248 13804
subst 15973 15974 15953 16016 16018
mulS 6 1
law 16020
subst 15971 13802 15953 16019 16021
intro 16022
gen 16023
mp 15956 15969 16024
gen 16025
mp 63 15951 16026
intro 16027
* 51 203
= 16029 203
imp 56 16030
all 16031
* 51 0
= 16033 0
ind 56
mul0 51
law 16036
mp 16034 16035 16037
* 51 6
= 16039 1
+ 55 51
+ 353 51
= 16042 1
+ 55 0
s 16044
+ 353 0
s 16046
= 16047 1
subst 5265 55 1 2248 5268
= 16047 203
add0 55
law 16051
refl 16045
law 16053
subst 16050 16044 55 16052 16054
subst 16048 5235 203 16049 16055
addS 55 0
law 16057
subst 16043 16045 203 16056 16058
mulS 51 1
law 16060
subst 16040 16041 203 16059 16061
intro 16062
gen 16063
mp 16032 16038 16064
mp 57 16028 16065
intro 16066
= 5915 1
+ 3514 1
+ 9361 5
= 16070 1
= 16070 13
refl 16069
law 16073
subst 16072 3514 0 15701 16074
subst 16071 2 1 11590 16075
mulS 1 0
law 16077
subst 16068 16069 1 16076 16078
gen 16079
mp 54 16067 16080
intro 16081
* 0 203
= 16083 0
imp 49 16084
all 16085
= 1576 0
ind 49
mp 16087 16088 6071
* 0 6
= 16090 1
+ 48 0
+ 972 0
= 16093 1
add0 48
law 16095
subst 16094 48 0 2248 16096
mulS 0 1
law 16098
subst 16091 16092 0 16097 16099
intro 16100
gen 16101
mp 16086 16089 16102
mp 50 16082 16103
intro 16104
= 123 25
imp 16106 9397
= 138 8
imp 16108 9467
all 16109
spec 40 17 2248
spec 16110 5 16111
spec 16107 1 16112
= 920 1
spec 14 5 5245
subst 16114 13 8 16115 2248
subst 10836 42 8 16116 10185
mp 36 16113 16117
intro 16118
gen 16119
gen 16120
gen 16121
mp 47 16105 16122
intro 16123
+ 17 203
= 16125 14886
imp 16126 37
imp 38 16127
all 16128
= 5251 3790
imp 16130 114
ind 38
subst 15666 3790 1 5255 2248
subst 810 5251 1 16133 10940
intro 16134
mp 16131 16132 16135
= 14952 9
inj 25 8
law 16138
+ 122 6
= 16140 1
subst 16141 14886 9 15909 2248
= 1 16140
addS 17 1
law 16144
refl 16125
law 16146
subst 16143 16125 14952 16145 16147
subst 14955 16125 9 16142 16148
mp 16137 16139 16149
mp 36 2248 16150
intro 16151
intro 16152
gen 16153
mp 16129 16136 16154
gen 16155
gen 16156
mp 41 16124 16157
intro 16158
+ 122 18
= 16160 1
+ 893 5
= 16162 1
+ 10599 1
+ 17 123
= 910 16165
spec 8441 17 8442
spec 16166 1 16167
= 16162 13
refl 19
law 16170
subst 16169 18 10599 10605 16171
subst 16163 16164 31 16168 16172
= 1 16162
+ 893 1
+ 122 25
= 16175 16176
spec 11121 5 11122
spec 16177 1 16178
subst 16174 19 20 16179 16171
subst 16161 19 31 16173 16180
gen 16181
gen 16182
gen 16183
mp 35 16159 16184
intro 16185
+ 17 13
+ 145 17
= 1 16188
spec 11121 1 11122
spec 8440 5 16190
refl 26
law 16192
subst 16189 26 16187 16191 16193
= 16160 123
refl 20
law 16196
subst 16195 8 13 12132 16197
subst 16161 16187 26 16194 16198
subst 16163 20 26 16199 16179
gen 16200
gen 16201
gen 16202
mp 30 16186 16203
intro 16204
+ 18 203
+ 17 14886
= 16206 16207
imp 21 16208
all 16209
+ 8 0
+ 5 3790
= 16211 16212
ind 21
+ 18 0
= 16215 1
= 18 25
= 1 5251
refl 3790
law 16219
subst 16218 3790 1 5255 16220
subst 16217 1 3790 16221 10942
add0 8
law 16223
subst 16216 8 16212 16222 16224
mp 16213 16214 16225
+ 893 6
= 16227 1
s 19
s 16162
= 16230 1
s 20
s 16160
= 16233 1
+ 17 9
+ 122 15862
= 16236 123
= 1 14900
subst 16238 14886 9 15909 14929
refl 16235
law 16240
subst 16237 9 14886 16239 16241
= 1 16236
addS 17 8
law 16244
subst 16243 16235 16232 16245 16241
subst 16234 16235 16207 16242 16246
= 16230 203
refl 16229
law 16249
subst 16248 19 20 2248 16250
subst 16231 16232 16207 16247 16251
addS 18 1
law 16253
subst 16228 16229 16207 16252 16254
intro 16255
gen 16256
mp 16210 16226 16257
gen 16258
gen 16259
mp 24 16205 16260
intro 16261
+ 203 5
= 14886 16263
imp 14 16264
all 16265
= 3790 2
ind 14
= 1 12163
refl 2
law 16270
subst 16269 2 1 11590 16271
subst 15664 1 2 16272 5255
mp 16267 16268 16273
= 15862 1
s 13
+ 6 17
= 1 16277
spec 11 1 2248
spec 10 5 16279
refl 16263
law 16281
subst 16278 16263 16276 16280 16282
= 15862 203
refl 9
law 16285
subst 16284 8 13 2248 16286
subst 16275 16276 16263 16283 16287
subst 14901 9 16263 16288 15909
intro 16289
gen 16290
mp 16266 16274 16291
gen 16292
mp 16 16262 16293
intro 16294
+ 6 203
s 14886
= 16296 16297
imp 10 16298
all 16299
+ 203 0
= 16301 5250
ind 10
+ 6 0
= 16304 1
subst 14846 1 3790 16221 14863
add0 203
law 16307
subst 16305 203 5250 16306 16308
mp 16302 16303 16309
+ 178 6
= 16311 1
s 7
s 14902
= 16314 1
s 9
s 15862
= 16317 203
refl 16316
law 16319
subst 16318 9 14886 16239 16320
= 16314 203
refl 16313
law 16323
subst 16322 7 9 2248 16324
subst 16315 16316 16297 16321 16325
addS 6 1
law 16327
subst 16312 16313 16297 16326 16328
intro 16329
gen 16330
mp 16300 16310 16331
gen 16332
mp 12 16295 16333
intro 16334
+ 0 203
= 16336 203
imp 3 16337
all 16338
= 6066 0
ind 3
mp 16340 16341 6068
+ 0 6
= 16343 1
s 2
s 12163
= 16346 203
refl 16345
law 16348
subst 16347 2 1 2248 16349
addS 0 1
law 16351
subst 16344 16345 203 16350 16352
intro 16353
gen 16354
mp 16339 16342 16355
mp 4 16335 16356"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (((∀ n1 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False) → (((((((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, ((((n1 * n2) + (n0 * n3)) = ((Nat.succ 0) + (n0 * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n0) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n3 * n4) + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = (n3 + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = (n3 + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → (((((∀ n3 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → (((((∀ n3 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, ((((n1 * n2) + (n0 * n3)) = ((Nat.succ 0) + (n0 * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n0) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n3 * n4) + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = (n3 + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = (n3 + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, ((((n1 * n2) + (n0 * n3)) = ((Nat.succ 0) + (n0 * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n0) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n3 * n4) + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = (n3 + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = (n3 + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False) → (((n0 = (Nat.succ 0)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → (((((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False) → (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → (((((∀ n3 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False))) → ((∀ n0 : Nat, ((((((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) = 0) → ((∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n1 * n2) = 0) → (((n3 * n4) = 0) → (((((n1 * n3) + (n2 * n4)) + 0) = (((n2 * n3) + (n1 * n4)) + (Nat.succ 0))) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((((n5 = 0) → (((n1 + 0) = (n2 + (Nat.succ 0))) → False)) → False) → False) → (((n5 = (Nat.succ 0)) → (((n1 + (Nat.succ 0)) = (n2 + 0)) → False)) → False)) → False)) → False) → False)) → False)))))))) → False)) → False) → False) → ((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) = 0) → False) → (((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0)) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0)) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, ((((n1 * n2) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n3)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0)) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n3 * n4) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n5)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n7)) = (n3 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n8))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n7)) = (n3 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n8))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((n0 = 0) → False) → (n0 = (Nat.succ 0)))) → (((((n0 = 0) → False) → (n0 = (Nat.succ 0))) → (((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) = 0) → ((∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n1 * n2) = 0) → (((n3 * n4) = 0) → (((((n1 * n3) + (n2 * n4)) + 0) = (((n2 * n3) + (n1 * n4)) + (Nat.succ 0))) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((((n5 = 0) → (((n1 + 0) = (n2 + (Nat.succ 0))) → False)) → False) → False) → (((n5 = (Nat.succ 0)) → (((n1 + (Nat.succ 0)) = (n2 + 0)) → False)) → False)) → False)) → False) → False)) → False)))))))) → False)) → False) → False) → ((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) = 0) → False) → (((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0)) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0)) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, ((((n1 * n2) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n3)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0)) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n3 * n4) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n5)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n7)) = (n3 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n8))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n7)) = (n3 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n8))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False)) → ((∀ n0 : Nat, (((∀ n1 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False) → (((∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n1 * n2) + (((Nat.succ (Nat.succ 0)) * n0) * n5)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ 0)) * n0) * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n3 * n4) + (((Nat.succ (Nat.succ 0)) * n0) * n5)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ 0)) * n0) * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((n1 + (n0 * n5)) = (n3 + (n0 * n6))) → False)) → False) → False)) → False) → (n1 = n3)))))))) → ((((∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, ((((n1 * n2) + (n0 * n3)) = ((Nat.succ 0) + (n0 * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n3 * n4) + (((Nat.succ (Nat.succ 0)) * n0) * n5)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ 0)) * n0) * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((∀ n6 : Nat, (((n3 + (n0 * n5)) = (n1 + (n0 * n6))) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + (n0 * n5)) = (n2 + (n0 * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) → ((((((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, ((((n1 * n2) + (((Nat.succ (Nat.succ 0)) * n0) * n3)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ 0)) * n0) * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n3 * n4) + (((Nat.succ (Nat.succ 0)) * n0) * n5)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ 0)) * n0) * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (((Nat.succ (Nat.succ 0)) * n0) * n7)) = (n3 + (((Nat.succ (Nat.succ 0)) * n0) * n8))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (((Nat.succ (Nat.succ 0)) * n0) * n7)) = (n3 + (((Nat.succ (Nat.succ 0)) * n0) * n8))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, ((((n1 * n2) + (n0 * n3)) = ((Nat.succ 0) + (n0 * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n0) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n3 * n4) + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = (n3 + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = (n3 + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, ((((n1 * n2) + (n0 * n3)) = ((Nat.succ 0) + (n0 * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n0) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n3 * n4) + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = (n3 + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = (n3 + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, ((((n1 * n2) + (((Nat.succ (Nat.succ 0)) * n0) * n3)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ 0)) * n0) * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n3 * n4) + (((Nat.succ (Nat.succ 0)) * n0) * n5)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ 0)) * n0) * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (((Nat.succ (Nat.succ 0)) * n0) * n7)) = (n3 + (((Nat.succ (Nat.succ 0)) * n0) * n8))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (((Nat.succ (Nat.succ 0)) * n0) * n7)) = (n3 + (((Nat.succ (Nat.succ 0)) * n0) * n8))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False))) → (∀ n0 : Nat, ((((n0 = 0) → False) → (((n0 = (Nat.succ 0)) → False) → (((n0 = (Nat.succ (Nat.succ 0))) → False) → (((n0 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1)))) → False)) → False) → (((((∀ n4 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n4) + (Nat.succ 0))) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n0 = n3) → False) → (n0 = ((Nat.succ (Nat.succ 0)) * n3))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((((n0 = 0) → ((∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n1 * n2) = 0) → (((n3 * n4) = 0) → (((((n1 * n3) + (n2 * n4)) + 0) = (((n2 * n3) + (n1 * n4)) + (Nat.succ 0))) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((((n5 = 0) → (((n1 + 0) = (n2 + (Nat.succ 0))) → False)) → False) → False) → (((n5 = (Nat.succ 0)) → (((n1 + (Nat.succ 0)) = (n2 + 0)) → False)) → False)) → False)) → False) → False)) → False)))))))) → False)) → False) → False) → ((((n0 = 0) → False) → (((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, ((((n1 * n2) + (n0 * n3)) = ((Nat.succ 0) + (n0 * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n0) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n3 * n4) + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = (n3 + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = (n3 + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, ((∃ n1 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))) → ((((∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((n1 * n2) + (n0 * n3)) = ((Nat.succ 0) + (n0 * n4))))))) ∧ (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ n3) + n5) = n0)) ∧ ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n0)) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((n3 * n4) + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = (n3 + (n0 * n8)))))) → False) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = (n3 + (n0 * n8))))))))))))))) → (∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) ∧ ((∃ n3 : Nat, (n1 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0)))) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0))))))))))))) ∧ ((∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) ∧ ((∃ n3 : Nat, (n1 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0)))) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0)))))))))))) → (∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((n1 * n2) + (n0 * n3)) = ((Nat.succ 0) + (n0 * n4))))))) ∧ (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ n3) + n5) = n0)) ∧ ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n0)) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((n3 * n4) + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = (n3 + (n0 * n8)))))) → False) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = (n3 + (n0 * n8))))))))))))))))) ∧ ((∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((n1 * n2) + (n0 * n3)) = ((Nat.succ 0) + (n0 * n4))))))) ∧ (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ n3) + n5) = n0)) ∧ ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n0)) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((n3 * n4) + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = (n3 + (n0 * n8)))))) → False) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = (n3 + (n0 * n8))))))))))))))) → (((n0 = (Nat.succ 0)) → False) → (∃ n1 : Nat, (∃ n2 : Nat, ((∃ n3 : Nat, ((n1 + n3) = n0)) ∧ ((∃ n3 : Nat, ((n2 + n3) = n0)) ∧ (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) ∧ ((∃ n3 : Nat, (n1 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0)))) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0))))))))))))))))))) → ((∀ n0 : Nat, ((((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) = 0) ∧ (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n1 * n2) = 0) → (((n3 * n4) = 0) → (((((n1 * n3) + (n2 * n4)) + 0) = (((n2 * n3) + (n1 * n4)) + (Nat.succ 0))) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0)))) ∧ ((((n5 = 0) ∧ ((n1 + 0) = (n2 + (Nat.succ 0)))) → False) → ((n5 = (Nat.succ 0)) ∧ ((n1 + (Nat.succ 0)) = (n2 + 0)))))))))))))) → False) → (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) = 0) → False) ∧ (∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ n1) + n3) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0))) ∧ ((∃ n3 : Nat, (((Nat.succ n2) + n3) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0))) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((n1 * n2) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n3)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n4))))))) ∧ (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ n3) + n5) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0))) ∧ ((∃ n5 : Nat, (((Nat.succ n4) + n5) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0))) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((n3 * n4) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n5)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n6))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n7)) = (n3 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n8)))))) → False) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n7)) = (n3 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n8))))))))))))))))) → (((n0 = 0) → False) → (n0 = (Nat.succ 0)))) ∧ ((((n0 = 0) → False) → (n0 = (Nat.succ 0))) → ((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) = 0) ∧ (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n1 * n2) = 0) → (((n3 * n4) = 0) → (((((n1 * n3) + (n2 * n4)) + 0) = (((n2 * n3) + (n1 * n4)) + (Nat.succ 0))) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0)))) ∧ ((((n5 = 0) ∧ ((n1 + 0) = (n2 + (Nat.succ 0)))) → False) → ((n5 = (Nat.succ 0)) ∧ ((n1 + (Nat.succ 0)) = (n2 + 0)))))))))))))) → False) → (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) = 0) → False) ∧ (∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ n1) + n3) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0))) ∧ ((∃ n3 : Nat, (((Nat.succ n2) + n3) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0))) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((n1 * n2) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n3)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n4))))))) ∧ (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ n3) + n5) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0))) ∧ ((∃ n5 : Nat, (((Nat.succ n4) + n5) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0))) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((n3 * n4) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n5)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n6))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n7)) = (n3 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n8)))))) → False) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n7)) = (n3 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) * n8)))))))))))))))))))) → ((∀ n0 : Nat, ((∃ n1 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))) → ((∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ n1) + n5) = ((Nat.succ (Nat.succ 0)) * n0))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = ((Nat.succ (Nat.succ 0)) * n0))) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((n1 * n2) + (((Nat.succ (Nat.succ 0)) * n0) * n5)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ 0)) * n0) * n6))))))) → (((∃ n5 : Nat, (((Nat.succ n3) + n5) = ((Nat.succ (Nat.succ 0)) * n0))) ∧ ((∃ n5 : Nat, (((Nat.succ n4) + n5) = ((Nat.succ (Nat.succ 0)) * n0))) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((n3 * n4) + (((Nat.succ (Nat.succ 0)) * n0) * n5)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ 0)) * n0) * n6))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, ((n1 + (n0 * n5)) = (n3 + (n0 * n6))))) → (n1 = n3)))))))) ∧ ((∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((n1 * n2) + (n0 * n3)) = ((Nat.succ 0) + (n0 * n4))))))) → (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ n3) + n5) = ((Nat.succ (Nat.succ 0)) * n0))) ∧ ((∃ n5 : Nat, (((Nat.succ n4) + n5) = ((Nat.succ (Nat.succ 0)) * n0))) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((n3 * n4) + (((Nat.succ (Nat.succ 0)) * n0) * n5)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ 0)) * n0) * n6))))))) ∧ ((∃ n5 : Nat, (∃ n6 : Nat, ((n3 + (n0 * n5)) = (n1 + (n0 * n6))))) ∧ (∃ n5 : Nat, (∃ n6 : Nat, ((n4 + (n0 * n5)) = (n2 + (n0 * n6)))))))))))) ∧ (((∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ n1) + n3) = ((Nat.succ (Nat.succ 0)) * n0))) ∧ ((∃ n3 : Nat, (((Nat.succ n2) + n3) = ((Nat.succ (Nat.succ 0)) * n0))) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((n1 * n2) + (((Nat.succ (Nat.succ 0)) * n0) * n3)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ 0)) * n0) * n4))))))) ∧ (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ n3) + n5) = ((Nat.succ (Nat.succ 0)) * n0))) ∧ ((∃ n5 : Nat, (((Nat.succ n4) + n5) = ((Nat.succ (Nat.succ 0)) * n0))) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((n3 * n4) + (((Nat.succ (Nat.succ 0)) * n0) * n5)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ 0)) * n0) * n6))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (((Nat.succ (Nat.succ 0)) * n0) * n7)) = (n3 + (((Nat.succ (Nat.succ 0)) * n0) * n8)))))) → False) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (((Nat.succ (Nat.succ 0)) * n0) * n7)) = (n3 + (((Nat.succ (Nat.succ 0)) * n0) * n8))))))))))))))) → (∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((n1 * n2) + (n0 * n3)) = ((Nat.succ 0) + (n0 * n4))))))) ∧ (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ n3) + n5) = n0)) ∧ ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n0)) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((n3 * n4) + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = (n3 + (n0 * n8)))))) → False) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = (n3 + (n0 * n8)))))))))))))))) ∧ ((∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((n1 * n2) + (n0 * n3)) = ((Nat.succ 0) + (n0 * n4))))))) ∧ (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ n3) + n5) = n0)) ∧ ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n0)) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((n3 * n4) + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = (n3 + (n0 * n8)))))) → False) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = (n3 + (n0 * n8))))))))))))))) → (∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ n1) + n3) = ((Nat.succ (Nat.succ 0)) * n0))) ∧ ((∃ n3 : Nat, (((Nat.succ n2) + n3) = ((Nat.succ (Nat.succ 0)) * n0))) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((n1 * n2) + (((Nat.succ (Nat.succ 0)) * n0) * n3)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ 0)) * n0) * n4))))))) ∧ (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ n3) + n5) = ((Nat.succ (Nat.succ 0)) * n0))) ∧ ((∃ n5 : Nat, (((Nat.succ n4) + n5) = ((Nat.succ (Nat.succ 0)) * n0))) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((n3 * n4) + (((Nat.succ (Nat.succ 0)) * n0) * n5)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ 0)) * n0) * n6))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (((Nat.succ (Nat.succ 0)) * n0) * n7)) = (n3 + (((Nat.succ (Nat.succ 0)) * n0) * n8)))))) → False) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (((Nat.succ (Nat.succ 0)) * n0) * n7)) = (n3 + (((Nat.succ (Nat.succ 0)) * n0) * n8))))))))))))))))))))) → (∀ n0 : Nat, ((((n0 = 0) → False) → (((n0 = (Nat.succ 0)) → False) → (((n0 = (Nat.succ (Nat.succ 0))) → False) → (((n0 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False) → (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n1)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1))))) ∧ ((∃ n4 : Nat, (n1 = (((Nat.succ (Nat.succ 0)) * n4) + (Nat.succ 0)))) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) ∧ ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) ∧ (((n0 = n3) → False) → (n0 = ((Nat.succ (Nat.succ 0)) * n3)))))))))))))) → ((((n0 = 0) ∧ (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n1 * n2) = 0) → (((n3 * n4) = 0) → (((((n1 * n3) + (n2 * n4)) + 0) = (((n2 * n3) + (n1 * n4)) + (Nat.succ 0))) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0)))) ∧ ((((n5 = 0) ∧ ((n1 + 0) = (n2 + (Nat.succ 0)))) → False) → ((n5 = (Nat.succ 0)) ∧ ((n1 + (Nat.succ 0)) = (n2 + 0)))))))))))))) → False) → (((n0 = 0) → False) ∧ (∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((n1 * n2) + (n0 * n3)) = ((Nat.succ 0) + (n0 * n4))))))) ∧ (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ n3) + n5) = n0)) ∧ ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n0)) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((n3 * n4) + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = (n3 + (n0 * n8)))))) → False) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = (n3 + (n0 * n8)))))))))))))))))))))) :=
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
