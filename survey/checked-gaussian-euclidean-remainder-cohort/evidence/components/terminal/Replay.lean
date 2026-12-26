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
  peanis_table% "v n11
v n10
* 0 1
z
= 2 3
v n9
v n8
* 5 6
= 7 3
v n7
v n6
* 9 10
= 11 3
v n5
v n4
* 13 14
= 15 3
v n3
v n2
* 17 18
= 19 3
v n1
v n0
* 21 22
= 23 3
* 0 9
* 1 10
+ 25 26
* 6 13
* 5 14
+ 28 29
+ 27 30
+ 31 18
* 1 9
* 0 10
+ 33 34
* 5 13
* 6 14
+ 36 37
+ 35 38
+ 39 17
= 32 40
* 0 13
* 1 14
+ 42 43
* 5 9
* 6 10
+ 45 46
+ 44 47
+ 48 22
* 1 13
* 0 14
+ 50 51
* 6 9
* 5 10
+ 53 54
+ 52 55
+ 56 21
= 49 57
+ 17 18
* 59 59
+ 21 22
* 61 61
+ 60 62
+ 0 1
* 64 64
+ 5 6
* 66 66
+ 65 67
+ 9 10
* 69 69
+ 13 14
* 71 71
+ 70 72
* 68 73
= 63 74
s 3
+ 76 22
+ 6 9
* 78 78
+ 10 13
* 80 80
+ 79 81
= 77 82
bot
imp 83 84
all 85
imp 86 84
v n12
+ 88 0
* 89 89
+ 1 5
* 91 91
+ 90 92
+ 93 22
+ 14 17
* 95 95
+ 18 21
* 97 97
+ 96 98
= 94 99
imp 100 84
all 101
imp 102 84
imp 87 103
imp 104 84
imp 75 105
imp 106 84
imp 58 107
imp 41 108
imp 24 109
imp 20 110
imp 16 111
imp 12 112
imp 8 113
imp 4 114
all 115
all 116
all 117
all 118
all 119
all 120
all 121
all 122
all 123
all 124
all 125
all 126
v n13
* 128 88
= 129 3
+ 92 79
= 77 131
imp 132 84
all 133
imp 134 84
* 128 5
* 88 6
+ 136 137
+ 26 25
+ 138 139
+ 140 14
* 88 5
* 128 6
+ 142 143
+ 34 33
+ 144 145
+ 146 13
= 141 147
* 128 10
* 88 9
+ 149 150
* 0 5
* 1 6
+ 152 153
+ 151 154
+ 155 18
* 88 10
* 128 9
+ 157 158
* 1 5
* 0 6
+ 160 161
+ 159 162
+ 163 17
= 156 164
s 18
+ 166 22
= 167 131
imp 168 84
all 169
imp 170 84
s 21
+ 172 22
= 173 131
imp 174 84
all 175
imp 176 84
s 76
* 178 18
s 179
+ 180 22
= 181 131
imp 182 84
all 183
imp 184 84
= 13 21
= 14 3
imp 187 84
imp 186 188
imp 189 84
imp 185 190
+ 131 22
= 192 179
imp 193 84
all 194
imp 195 84
= 13 3
+ 21 14
+ 67 70
= 198 199
imp 200 84
imp 197 201
imp 202 84
imp 196 203
imp 204 84
imp 191 205
imp 206 84
* 178 21
s 208
+ 209 22
= 210 131
imp 211 84
all 212
imp 213 84
= 17 22
= 18 3
imp 216 84
imp 215 217
imp 218 84
imp 214 219
= 192 208
imp 221 84
all 222
imp 223 84
= 17 3
+ 22 18
= 226 199
imp 227 84
imp 225 228
imp 229 84
imp 224 230
imp 231 84
imp 220 232
imp 233 84
v n14
+ 235 128
* 236 236
+ 237 90
s 238
+ 239 22
= 240 131
imp 241 84
all 242
imp 243 84
imp 234 244
imp 207 245
imp 177 246
imp 171 247
imp 165 248
imp 148 249
imp 135 250
imp 20 251
imp 16 252
imp 12 253
imp 8 254
imp 4 255
imp 130 256
all 257
all 258
all 259
all 260
all 261
all 262
all 263
all 264
all 265
all 266
all 267
all 268
all 269
all 270
imp 127 271"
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
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 8 6
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
+ 127 17
+ 133 1
+ 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 1 0
imp 183 89
s 1
= 5 185
imp 186 89
all 187
imp 188 89
imp 184 189
all 190
imp 108 89
= 8 17
imp 193 89
all 194
imp 195 89
imp 192 196
all 197
all 198
imp 104 89
= 169 5
imp 201 89
all 202
imp 203 89
imp 200 204
imp 108 205
all 206
all 207
= 7 17
imp 209 89
all 210
imp 211 89
imp 192 212
all 213
all 214
s 148
+ 216 1
= 217 69
imp 218 89
all 219
imp 220 89
s 112
+ 222 1
= 223 17
imp 224 89
all 225
imp 226 89
imp 221 227
all 228
all 229
all 230
s 127
+ 232 1
= 233 112
imp 234 89
all 235
imp 236 89
+ 51 1
= 238 17
imp 239 89
all 240
imp 241 89
s 146
+ 243 1
= 244 148
imp 245 89
all 246
imp 247 89
imp 108 248
imp 242 249
imp 237 250
all 251
all 252
all 253
all 254
= 238 5
imp 256 89
all 257
imp 258 89
= 238 69
imp 260 89
all 261
imp 262 89
imp 259 263
imp 242 264
all 265
all 266
= 238 112
imp 268 89
all 269
imp 270 89
s 51
* 272 17
+ 273 1
= 274 112
imp 275 89
all 276
imp 277 89
* 272 5
+ 279 1
= 280 112
imp 281 89
all 282
imp 283 89
* 112 17
* 5 5
* 1 1
+ 286 287
= 285 288
imp 289 237
imp 284 290
imp 278 291
imp 271 292
all 293
all 294
all 295
all 296
imp 204 89
imp 298 196
all 299
all 300
= 223 127
imp 302 89
all 303
imp 304 89
* 272 112
s 306
+ 307 1
= 308 127
imp 309 89
all 310
imp 311 89
= 5 17
imp 313 184
imp 314 89
imp 312 315
= 128 306
imp 317 89
all 318
imp 319 89
= 5 0
= 25 112
imp 322 89
imp 321 323
imp 324 89
imp 320 325
imp 326 89
imp 316 327
imp 328 89
* 272 18
+ 330 1
= 331 127
imp 332 89
all 333
imp 334 89
imp 329 335
imp 305 336
all 337
all 338
all 339
all 340
v n13
v n12
+ 342 343
* 344 344
v n11
v n10
+ 346 347
* 348 348
+ 345 349
v n9
v n8
+ 351 352
* 353 353
v n7
v n6
+ 355 356
* 357 357
+ 354 358
* 350 359
v n5
+ 361 127
* 362 362
+ 112 17
* 364 364
+ 363 365
= 360 366
+ 127 112
* 272 368
+ 369 1
+ 347 351
* 371 371
+ 352 355
* 373 373
+ 372 374
= 370 375
imp 376 89
all 377
imp 378 89
+ 356 361
* 272 380
+ 381 1
= 382 375
imp 383 89
all 384
imp 385 89
= 238 375
imp 387 89
all 388
imp 389 89
+ 349 354
= 238 391
imp 392 89
all 393
imp 394 89
* 272 357
+ 396 1
= 397 391
imp 398 89
all 399
imp 400 89
= 280 391
imp 402 89
all 403
imp 404 89
v n14
+ 406 342
* 407 407
+ 343 346
* 409 409
+ 408 410
* 411 375
* 380 380
+ 413 287
= 412 414
v n15
+ 416 406
* 417 417
+ 418 345
s 419
+ 420 1
= 421 391
imp 422 89
all 423
imp 424 89
imp 415 425
imp 405 426
imp 401 427
imp 395 428
+ 410 372
= 238 430
imp 431 89
all 432
imp 433 89
= 274 430
imp 435 89
all 436
imp 437 89
= 280 430
imp 439 89
all 440
imp 441 89
* 419 391
= 443 288
v n16
+ 445 416
* 446 446
+ 447 408
s 448
+ 449 1
= 450 430
imp 451 89
all 452
imp 453 89
imp 444 454
imp 442 455
imp 438 456
imp 434 457
all 458
* 448 17
= 460 288
v n17
+ 462 445
* 463 463
+ 464 418
s 465
+ 466 1
= 467 112
imp 468 89
all 469
imp 470 89
imp 461 471
imp 284 472
imp 278 473
imp 271 474
all 475
all 476
hyp
spec 296 350 478
spec 477 359 479
spec 459 362 480
spec 429 364 481
mp 390 482 478
s 273
+ 484 1
= 485 375
imp 486 89
all 487
imp 488 89
= 361 5
= 127 0
imp 491 89
imp 490 492
imp 493 89
imp 489 494
+ 375 1
= 496 273
imp 497 89
all 498
imp 499 89
= 361 0
+ 5 127
= 502 359
imp 503 89
imp 501 504
imp 505 89
imp 500 506
imp 507 89
imp 495 508
imp 509 89
= 169 375
imp 511 89
all 512
imp 513 89
= 223 391
imp 515 89
all 516
imp 517 89
= 308 391
imp 519 89
all 520
imp 521 89
= 356 17
imp 523 184
imp 524 89
imp 522 525
+ 391 1
= 527 306
imp 528 89
all 529
imp 530 89
= 356 0
= 25 375
imp 533 89
imp 532 534
imp 535 89
imp 531 536
imp 537 89
imp 526 538
imp 539 89
+ 355 5
* 272 541
+ 542 1
= 543 391
imp 544 89
all 545
imp 546 89
imp 540 547
imp 518 548
= 233 430
imp 550 89
all 551
imp 552 89
* 272 127
s 554
+ 555 1
= 556 430
imp 557 89
all 558
imp 559 89
= 5 112
imp 561 184
imp 562 89
imp 560 563
+ 430 1
= 565 554
imp 566 89
all 567
imp 568 89
= 113 391
imp 570 89
imp 321 571
imp 572 89
imp 569 573
imp 574 89
imp 564 575
imp 576 89
= 331 430
imp 578 89
all 579
imp 580 89
imp 577 581
imp 553 582
all 583
= 223 350
imp 585 89
all 586
imp 587 89
= 308 350
imp 589 89
all 590
imp 591 89
imp 592 315
+ 350 1
= 594 306
imp 595 89
all 596
imp 597 89
= 25 430
imp 599 89
imp 321 600
imp 601 89
imp 598 602
imp 603 89
imp 593 604
imp 605 89
= 331 350
imp 607 89
all 608
imp 609 89
imp 606 610
imp 588 611
all 612
all 613
spec 340 359 478
spec 614 5 615
spec 584 361 616
spec 549 127 617
mp 514 618 478
mp 510 619 478
mp 386 483 620
s 279
+ 622 1
= 623 375
imp 624 89
all 625
imp 626 89
= 112 1
= 17 0
imp 629 89
imp 628 630
imp 631 89
imp 627 632
= 496 279
imp 634 89
all 635
imp 636 89
= 112 0
= 42 359
imp 639 89
imp 638 640
imp 641 89
imp 637 642
imp 643 89
imp 633 644
imp 645 89
= 7 375
imp 647 89
all 648
imp 649 89
= 169 391
imp 651 89
all 652
imp 653 89
= 485 391
imp 655 89
all 656
imp 657 89
= 127 5
imp 659 184
imp 660 89
imp 658 661
= 527 273
imp 663 89
all 664
imp 665 89
= 8 375
imp 667 89
imp 491 668
imp 669 89
imp 666 670
imp 671 89
imp 662 672
imp 673 89
+ 361 5
* 272 675
+ 676 1
= 677 391
imp 678 89
all 679
imp 680 89
imp 674 681
imp 654 682
= 223 430
imp 684 89
all 685
imp 686 89
= 308 430
imp 688 89
all 689
imp 690 89
imp 691 315
= 565 306
imp 693 89
all 694
imp 695 89
= 25 391
imp 697 89
imp 321 698
imp 699 89
imp 696 700
imp 701 89
imp 692 702
imp 703 89
imp 704 581
imp 687 705
all 706
spec 614 1 615
spec 707 112 708
spec 683 17 709
mp 650 710 478
mp 646 711 478
mp 379 621 712
* 368 368
+ 413 714
= 1 715
= 715 1
+ 356 355
* 718 718
+ 354 719
* 350 720
+ 355 352
* 722 722
+ 372 723
* 411 724
= 725 1
* 347 347
* 356 727
* 356 728
* 347 346
* 356 730
* 356 731
* 346 346
* 356 733
* 356 734
* 343 343
* 356 736
* 356 737
* 343 342
* 356 739
* 356 740
* 342 342
* 356 742
* 356 743
* 355 727
* 356 745
* 355 730
* 356 747
* 355 733
* 356 749
* 355 736
* 356 751
* 355 739
* 356 753
* 355 742
* 356 755
* 355 745
* 355 747
* 355 749
* 355 751
* 355 753
* 355 755
* 352 727
* 352 763
* 352 730
* 352 765
* 352 733
* 352 767
* 352 736
* 352 769
* 352 739
* 352 771
* 352 742
* 352 773
* 351 727
* 352 775
* 351 730
* 352 777
* 351 733
* 352 779
* 351 736
* 352 781
* 351 739
* 352 783
* 351 742
* 352 785
* 351 775
* 351 777
* 351 779
* 351 781
* 351 783
* 351 785
+ 791 792
+ 791 793
+ 790 794
+ 789 795
+ 788 796
+ 788 797
+ 787 798
+ 786 799
+ 786 800
+ 784 801
+ 784 802
+ 784 803
+ 784 804
+ 782 805
+ 782 806
+ 780 807
+ 780 808
+ 778 809
+ 778 810
+ 778 811
+ 778 812
+ 776 813
+ 776 814
+ 774 815
+ 772 816
+ 772 817
+ 770 818
+ 768 819
+ 766 820
+ 766 821
+ 764 822
+ 762 823
+ 761 824
+ 761 825
+ 760 826
+ 759 827
+ 758 828
+ 758 829
+ 757 830
+ 756 831
+ 756 832
+ 754 833
+ 754 834
+ 754 835
+ 754 836
+ 752 837
+ 752 838
+ 750 839
+ 750 840
+ 748 841
+ 748 842
+ 748 843
+ 748 844
+ 746 845
+ 746 846
+ 744 847
+ 741 848
+ 741 849
+ 738 850
+ 735 851
+ 732 852
+ 732 853
+ 729 854
= 1 412
= 412 1
+ 739 742
+ 739 858
+ 736 859
+ 733 860
+ 730 861
+ 730 862
+ 727 863
* 356 356
* 356 355
* 355 355
* 352 352
* 352 351
* 351 351
+ 869 870
+ 869 871
+ 868 872
+ 867 873
+ 866 874
+ 866 875
+ 865 876
* 864 877
* 346 343
* 342 406
* 406 406
+ 880 881
+ 880 882
+ 742 883
+ 736 884
+ 879 885
+ 879 886
+ 733 887
* 355 352
* 351 347
+ 890 727
+ 890 891
+ 870 892
+ 868 893
+ 889 894
+ 889 895
+ 867 896
* 888 897
= 898 1
+ 776 787
+ 776 900
+ 764 901
+ 757 902
+ 746 903
+ 746 904
+ 729 905
+ 786 798
+ 786 907
+ 784 908
+ 784 909
+ 784 910
+ 784 911
+ 782 912
+ 782 913
+ 780 914
+ 780 915
+ 778 916
+ 778 917
+ 778 918
+ 778 919
+ 774 920
+ 772 921
+ 772 922
+ 770 923
+ 768 924
+ 766 925
+ 766 926
+ 762 927
+ 761 928
+ 761 929
+ 760 930
+ 759 931
+ 758 932
+ 758 933
+ 756 934
+ 756 935
+ 754 936
+ 754 937
+ 754 938
+ 754 939
+ 752 940
+ 752 941
+ 750 942
+ 750 943
+ 748 944
+ 748 945
+ 748 946
+ 748 947
+ 744 948
+ 741 949
+ 741 950
+ 738 951
+ 735 952
+ 732 953
+ 732 954
+ 906 955
* 355 767
* 347 733
* 351 958
* 347 958
+ 959 960
+ 959 961
+ 789 962
+ 768 963
+ 957 964
+ 957 965
+ 759 966
* 355 879
* 355 968
* 355 880
* 355 970
* 355 881
* 355 972
* 352 879
* 355 974
* 355 769
* 355 773
* 352 880
* 355 978
* 352 881
* 355 980
* 352 974
* 352 978
* 352 980
* 351 879
* 351 985
* 351 880
* 351 987
* 351 881
* 351 989
* 347 879
* 351 991
* 347 736
* 351 993
* 347 742
* 351 995
* 347 880
* 351 997
* 347 881
* 351 999
* 347 991
* 347 993
* 347 995
* 347 997
* 347 999
+ 1004 1005
+ 1004 1006
+ 1003 1007
+ 1002 1008
+ 1001 1009
+ 1001 1010
+ 1000 1011
+ 1000 1012
+ 998 1013
+ 998 1014
+ 998 1015
+ 998 1016
+ 996 1017
+ 996 1018
+ 994 1019
+ 994 1020
+ 992 1021
+ 992 1022
+ 992 1023
+ 992 1024
+ 990 1025
+ 988 1026
+ 988 1027
+ 792 1028
+ 790 1029
+ 986 1030
+ 986 1031
+ 984 1032
+ 983 1033
+ 983 1034
+ 774 1035
+ 770 1036
+ 982 1037
+ 982 1038
+ 981 1039
+ 981 1040
+ 979 1041
+ 979 1042
+ 979 1043
+ 979 1044
+ 977 1045
+ 977 1046
+ 976 1047
+ 976 1048
+ 975 1049
+ 975 1050
+ 975 1051
+ 975 1052
+ 973 1053
+ 971 1054
+ 971 1055
+ 762 1056
+ 760 1057
+ 969 1058
+ 969 1059
+ 967 1060
= 1061 1
+ 905 955
+ 729 1063
+ 966 1060
+ 759 1065
+ 759 1
= 1066 1067
= 1065 1
+ 744 846
+ 741 1070
+ 741 1071
+ 738 1072
+ 735 1073
+ 732 1074
+ 732 1075
+ 746 1076
+ 960 1011
+ 1000 1078
+ 1000 1079
+ 998 1080
+ 998 1081
+ 998 1082
+ 998 1083
+ 996 1084
+ 996 1085
+ 994 1086
+ 994 1087
+ 992 1088
+ 992 1089
+ 992 1090
+ 992 1091
+ 959 1092
+ 959 1093
+ 990 1094
+ 988 1095
+ 988 1096
+ 792 1097
+ 790 1098
+ 986 1099
+ 986 1100
+ 789 1101
+ 984 1102
+ 983 1103
+ 983 1104
+ 774 1105
+ 770 1106
+ 982 1107
+ 982 1108
+ 768 1109
+ 981 1110
+ 981 1111
+ 979 1112
+ 979 1113
+ 979 1114
+ 979 1115
+ 977 1116
+ 977 1117
+ 976 1118
+ 976 1119
+ 975 1120
+ 975 1121
+ 975 1122
+ 975 1123
+ 957 1124
+ 973 1125
+ 971 1126
+ 971 1127
+ 762 1128
+ 760 1129
+ 969 1130
+ 969 1131
+ 957 1132
= 1133 1
+ 746 1075
+ 732 1135
+ 957 1131
+ 969 1137
+ 969 1
= 1138 1139
= 1137 1
+ 746 1074
+ 732 1142
+ 957 1130
+ 969 1144
= 1145 1139
= 1144 1
+ 746 1073
+ 735 1148
+ 957 1129
+ 760 1150
+ 760 1
= 1151 1152
= 1150 1
+ 746 1072
+ 738 1155
+ 957 1128
+ 762 1157
+ 762 1
= 1158 1159
= 1157 1
+ 746 1071
+ 741 1162
+ 957 1127
+ 971 1164
+ 971 1
= 1165 1166
= 1164 1
+ 746 1070
+ 741 1169
+ 957 1126
+ 971 1171
= 1172 1166
+ 973 1
+ 957 1174
+ 957 1
+ 973 1176
= 1175 1177
+ 782 8
+ 782 1
+ 5 1180
= 1179 1181
all 1182
spec 34 746 478
spec 1183 744 1184
spec 1178 846 1185
refl 1170
law 1187
subst 1173 1169 848 1186 1188
+ 957 1166
+ 971 1176
= 1190 1191
spec 1183 741 1184
spec 1192 1070 1193
subst 1168 1170 849 1189 1194
refl 1163
law 1196
subst 1167 1162 849 1195 1197
spec 1192 1071 1193
subst 1161 1163 850 1198 1199
refl 1156
law 1201
subst 1160 1155 850 1200 1202
+ 957 1159
+ 762 1176
= 1204 1205
spec 1183 738 1184
spec 1206 1072 1207
subst 1154 1156 851 1203 1208
refl 1149
law 1210
subst 1153 1148 851 1209 1211
+ 957 1152
+ 760 1176
= 1213 1214
spec 1183 735 1184
spec 1215 1073 1216
subst 1147 1149 852 1212 1217
refl 1143
law 1219
subst 1146 1142 852 1218 1220
+ 957 1139
+ 969 1176
= 1222 1223
spec 1183 732 1184
spec 1224 1074 1225
subst 1141 1143 853 1221 1226
refl 1136
law 1228
subst 1140 1135 853 1227 1229
spec 1224 1075 1225
subst 1134 1136 854 1230 1231
+ 904 955
+ 746 1233
+ 965 1060
+ 957 1235
= 1236 1176
= 1235 1
+ 744 845
+ 741 1239
+ 741 1240
+ 738 1241
+ 735 1242
+ 732 1243
+ 732 1244
+ 746 1245
+ 973 1124
+ 971 1247
+ 971 1248
+ 762 1249
+ 760 1250
+ 969 1251
+ 969 1252
+ 957 1253
= 1254 1
+ 746 1244
+ 732 1256
+ 957 1252
+ 969 1258
= 1259 1139
= 1258 1
+ 746 1243
+ 732 1262
+ 957 1251
+ 969 1264
= 1265 1139
= 1264 1
+ 746 1242
+ 735 1268
+ 957 1250
+ 760 1270
= 1271 1152
= 1270 1
+ 746 1241
+ 738 1274
+ 957 1249
+ 762 1276
= 1277 1159
= 1276 1
+ 746 1240
+ 741 1280
+ 957 1248
+ 971 1282
= 1283 1166
= 1282 1
+ 746 1239
+ 741 1286
+ 957 1247
+ 971 1288
= 1289 1166
spec 1178 845 1185
refl 1287
law 1292
subst 1290 1286 1070 1291 1293
spec 1192 1239 1193
subst 1285 1287 1071 1294 1295
refl 1281
law 1297
subst 1284 1280 1071 1296 1298
spec 1192 1240 1193
subst 1279 1281 1072 1299 1300
refl 1275
law 1302
subst 1278 1274 1072 1301 1303
spec 1206 1241 1207
subst 1273 1275 1073 1304 1305
refl 1269
law 1307
subst 1272 1268 1073 1306 1308
spec 1215 1242 1216
subst 1267 1269 1074 1309 1310
refl 1263
law 1312
subst 1266 1262 1074 1311 1313
spec 1224 1243 1225
subst 1261 1263 1075 1314 1315
refl 1257
law 1317
subst 1260 1256 1075 1316 1318
spec 1224 1244 1225
subst 1255 1257 1076 1319 1320
+ 903 955
+ 746 1322
+ 964 1060
+ 957 1324
= 1325 1176
= 1324 1
+ 756 830
+ 756 1328
+ 754 1329
+ 754 1330
+ 754 1331
+ 754 1332
+ 752 1333
+ 752 1334
+ 750 1335
+ 750 1336
+ 748 1337
+ 748 1338
+ 748 1339
+ 748 1340
+ 744 1341
+ 741 1342
+ 741 1343
+ 738 1344
+ 735 1345
+ 732 1346
+ 732 1347
+ 757 1348
+ 981 1109
+ 981 1350
+ 979 1351
+ 979 1352
+ 979 1353
+ 979 1354
+ 977 1355
+ 977 1356
+ 976 1357
+ 976 1358
+ 975 1359
+ 975 1360
+ 975 1361
+ 975 1362
+ 973 1363
+ 971 1364
+ 971 1365
+ 762 1366
+ 760 1367
+ 969 1368
+ 969 1369
+ 768 1370
= 1371 1
+ 757 1347
+ 732 1373
+ 768 1369
+ 969 1375
= 1376 1139
= 1375 1
+ 757 1346
+ 732 1379
+ 768 1368
+ 969 1381
= 1382 1139
= 1381 1
+ 757 1345
+ 735 1385
+ 768 1367
+ 760 1387
= 1388 1152
= 1387 1
+ 757 1344
+ 738 1391
+ 768 1366
+ 762 1393
= 1394 1159
= 1393 1
+ 757 1343
+ 741 1397
+ 768 1365
+ 971 1399
= 1400 1166
= 1399 1
+ 757 1342
+ 741 1403
+ 768 1364
+ 971 1405
= 1406 1166
= 1405 1
+ 757 1341
+ 744 1409
+ 768 1363
+ 973 1411
= 1412 1174
= 1411 1
+ 757 1340
+ 748 1415
+ 768 1362
+ 975 1417
+ 975 1
= 1418 1419
= 1417 1
+ 757 1339
+ 748 1422
+ 768 1361
+ 975 1424
= 1425 1419
= 1424 1
+ 757 1338
+ 748 1428
+ 768 1360
+ 975 1430
= 1431 1419
= 1430 1
+ 757 1337
+ 748 1434
+ 768 1359
+ 975 1436
= 1437 1419
= 1436 1
+ 757 1336
+ 750 1440
+ 768 1358
+ 976 1442
+ 976 1
= 1443 1444
= 1442 1
+ 757 1335
+ 750 1447
+ 768 1357
+ 976 1449
= 1450 1444
= 1449 1
+ 757 1334
+ 752 1453
+ 768 1356
+ 977 1455
+ 977 1
= 1456 1457
= 1455 1
+ 757 1333
+ 752 1460
+ 768 1355
+ 977 1462
= 1463 1457
= 1462 1
+ 757 1332
+ 754 1466
+ 768 1354
+ 979 1468
+ 979 1
= 1469 1470
= 1468 1
+ 757 1331
+ 754 1473
+ 768 1353
+ 979 1475
= 1476 1470
= 1475 1
+ 757 1330
+ 754 1479
+ 768 1352
+ 979 1481
= 1482 1470
= 1481 1
+ 757 1329
+ 754 1485
+ 768 1351
+ 979 1487
= 1488 1470
= 1487 1
+ 757 1328
+ 756 1491
+ 768 1350
+ 981 1493
+ 981 1
= 1494 1495
+ 768 1495
+ 768 1
+ 981 1498
= 1497 1499
+ 790 8
+ 790 1
+ 5 1502
= 1501 1503
all 1504
spec 34 757 478
spec 1505 756 1506
spec 1500 830 1507
refl 1492
law 1509
subst 1496 1491 832 1508 1510
spec 1500 1328 1507
subst 1490 1492 833 1511 1512
refl 1486
law 1514
subst 1489 1485 833 1513 1515
+ 768 1470
+ 979 1498
= 1517 1518
spec 1505 754 1506
spec 1519 1329 1520
subst 1484 1486 834 1516 1521
refl 1480
law 1523
subst 1483 1479 834 1522 1524
spec 1519 1330 1520
subst 1478 1480 835 1525 1526
refl 1474
law 1528
subst 1477 1473 835 1527 1529
spec 1519 1331 1520
subst 1472 1474 836 1530 1531
refl 1467
law 1533
subst 1471 1466 836 1532 1534
spec 1519 1332 1520
subst 1465 1467 837 1535 1536
refl 1461
law 1538
subst 1464 1460 837 1537 1539
+ 768 1457
+ 977 1498
= 1541 1542
spec 1505 752 1506
spec 1543 1333 1544
subst 1459 1461 838 1540 1545
refl 1454
law 1547
subst 1458 1453 838 1546 1548
spec 1543 1334 1544
subst 1452 1454 839 1549 1550
refl 1448
law 1552
subst 1451 1447 839 1551 1553
+ 768 1444
+ 976 1498
= 1555 1556
spec 1505 750 1506
spec 1557 1335 1558
subst 1446 1448 840 1554 1559
refl 1441
law 1561
subst 1445 1440 840 1560 1562
spec 1557 1336 1558
subst 1439 1441 841 1563 1564
refl 1435
law 1566
subst 1438 1434 841 1565 1567
+ 768 1419
+ 975 1498
= 1569 1570
spec 1505 748 1506
spec 1571 1337 1572
subst 1433 1435 842 1568 1573
refl 1429
law 1575
subst 1432 1428 842 1574 1576
spec 1571 1338 1572
subst 1427 1429 843 1577 1578
refl 1423
law 1580
subst 1426 1422 843 1579 1581
spec 1571 1339 1572
subst 1421 1423 844 1582 1583
refl 1416
law 1585
subst 1420 1415 844 1584 1586
spec 1571 1340 1572
subst 1414 1416 845 1587 1588
refl 1410
law 1590
subst 1413 1409 845 1589 1591
+ 768 1174
+ 973 1498
= 1593 1594
spec 1505 744 1506
spec 1595 1341 1596
subst 1408 1410 1239 1592 1597
refl 1404
law 1599
subst 1407 1403 1239 1598 1600
+ 768 1166
+ 971 1498
= 1602 1603
spec 1505 741 1506
spec 1604 1342 1605
subst 1402 1404 1240 1601 1606
refl 1398
law 1608
subst 1401 1397 1240 1607 1609
spec 1604 1343 1605
subst 1396 1398 1241 1610 1611
refl 1392
law 1613
subst 1395 1391 1241 1612 1614
+ 768 1159
+ 762 1498
= 1616 1617
spec 1505 738 1506
spec 1618 1344 1619
subst 1390 1392 1242 1615 1620
refl 1386
law 1622
subst 1389 1385 1242 1621 1623
+ 768 1152
+ 760 1498
= 1625 1626
spec 1505 735 1506
spec 1627 1345 1628
subst 1384 1386 1243 1624 1629
refl 1380
law 1631
subst 1383 1379 1243 1630 1632
+ 768 1139
+ 969 1498
= 1634 1635
spec 1505 732 1506
spec 1636 1346 1637
subst 1378 1380 1244 1633 1638
refl 1374
law 1640
subst 1377 1373 1244 1639 1641
spec 1636 1347 1637
subst 1372 1374 1245 1642 1643
+ 902 955
+ 757 1645
+ 963 1060
+ 768 1647
= 1648 1498
= 1647 1
+ 762 822
+ 761 1651
+ 761 1652
+ 760 1653
+ 759 1654
+ 758 1655
+ 758 1656
+ 756 1657
+ 756 1658
+ 754 1659
+ 754 1660
+ 754 1661
+ 754 1662
+ 752 1663
+ 752 1664
+ 750 1665
+ 750 1666
+ 748 1667
+ 748 1668
+ 748 1669
+ 748 1670
+ 744 1671
+ 741 1672
+ 741 1673
+ 738 1674
+ 735 1675
+ 732 1676
+ 732 1677
+ 764 1678
+ 984 1101
+ 983 1680
+ 983 1681
+ 774 1682
+ 770 1683
+ 982 1684
+ 982 1685
+ 981 1686
+ 981 1687
+ 979 1688
+ 979 1689
+ 979 1690
+ 979 1691
+ 977 1692
+ 977 1693
+ 976 1694
+ 976 1695
+ 975 1696
+ 975 1697
+ 975 1698
+ 975 1699
+ 973 1700
+ 971 1701
+ 971 1702
+ 762 1703
+ 760 1704
+ 969 1705
+ 969 1706
+ 789 1707
= 1708 1
+ 764 1677
+ 732 1710
+ 789 1706
+ 969 1712
= 1713 1139
= 1712 1
+ 764 1676
+ 732 1716
+ 789 1705
+ 969 1718
= 1719 1139
= 1718 1
+ 764 1675
+ 735 1722
+ 789 1704
+ 760 1724
= 1725 1152
= 1724 1
+ 764 1674
+ 738 1728
+ 789 1703
+ 762 1730
= 1731 1159
= 1730 1
+ 764 1673
+ 741 1734
+ 789 1702
+ 971 1736
= 1737 1166
= 1736 1
+ 764 1672
+ 741 1740
+ 789 1701
+ 971 1742
= 1743 1166
= 1742 1
+ 764 1671
+ 744 1746
+ 789 1700
+ 973 1748
= 1749 1174
= 1748 1
+ 764 1670
+ 748 1752
+ 789 1699
+ 975 1754
= 1755 1419
= 1754 1
+ 764 1669
+ 748 1758
+ 789 1698
+ 975 1760
= 1761 1419
= 1760 1
+ 764 1668
+ 748 1764
+ 789 1697
+ 975 1766
= 1767 1419
= 1766 1
+ 764 1667
+ 748 1770
+ 789 1696
+ 975 1772
= 1773 1419
= 1772 1
+ 764 1666
+ 750 1776
+ 789 1695
+ 976 1778
= 1779 1444
= 1778 1
+ 764 1665
+ 750 1782
+ 789 1694
+ 976 1784
= 1785 1444
= 1784 1
+ 764 1664
+ 752 1788
+ 789 1693
+ 977 1790
= 1791 1457
= 1790 1
+ 764 1663
+ 752 1794
+ 789 1692
+ 977 1796
= 1797 1457
= 1796 1
+ 764 1662
+ 754 1800
+ 789 1691
+ 979 1802
= 1803 1470
= 1802 1
+ 764 1661
+ 754 1806
+ 789 1690
+ 979 1808
= 1809 1470
= 1808 1
+ 764 1660
+ 754 1812
+ 789 1689
+ 979 1814
= 1815 1470
= 1814 1
+ 764 1659
+ 754 1818
+ 789 1688
+ 979 1820
= 1821 1470
= 1820 1
+ 764 1658
+ 756 1824
+ 789 1687
+ 981 1826
= 1827 1495
= 1826 1
+ 764 1657
+ 756 1830
+ 789 1686
+ 981 1832
= 1833 1495
= 1832 1
+ 764 1656
+ 758 1836
+ 789 1685
+ 982 1838
+ 982 1
= 1839 1840
= 1838 1
+ 764 1655
+ 758 1843
+ 789 1684
+ 982 1845
= 1846 1840
= 1845 1
+ 764 1654
+ 759 1849
+ 789 1683
+ 770 1851
+ 770 1
= 1852 1853
= 1851 1
+ 764 1653
+ 760 1856
+ 789 1682
+ 774 1858
+ 774 1
= 1859 1860
= 1858 1
+ 764 1652
+ 761 1863
+ 789 1681
+ 983 1865
+ 983 1
= 1866 1867
= 1865 1
+ 764 1651
+ 761 1870
+ 789 1680
+ 983 1872
= 1873 1867
+ 984 1
+ 789 1875
+ 789 1
+ 984 1877
= 1876 1878
+ 1002 8
+ 1002 1
+ 5 1881
= 1880 1882
all 1883
spec 34 764 478
spec 1884 762 1885
spec 1879 822 1886
refl 1871
law 1888
subst 1874 1870 824 1887 1889
+ 789 1867
+ 983 1877
= 1891 1892
spec 1884 761 1885
spec 1893 1651 1894
subst 1869 1871 825 1890 1895
refl 1864
law 1897
subst 1868 1863 825 1896 1898
spec 1893 1652 1894
subst 1862 1864 826 1899 1900
refl 1857
law 1902
subst 1861 1856 826 1901 1903
+ 789 1860
+ 774 1877
= 1905 1906
spec 1884 760 1885
spec 1907 1653 1908
subst 1855 1857 827 1904 1909
refl 1850
law 1911
subst 1854 1849 827 1910 1912
+ 789 1853
+ 770 1877
= 1914 1915
spec 1884 759 1885
spec 1916 1654 1917
subst 1848 1850 828 1913 1918
refl 1844
law 1920
subst 1847 1843 828 1919 1921
+ 789 1840
+ 982 1877
= 1923 1924
spec 1884 758 1885
spec 1925 1655 1926
subst 1842 1844 829 1922 1927
refl 1837
law 1929
subst 1841 1836 829 1928 1930
spec 1925 1656 1926
subst 1835 1837 830 1931 1932
refl 1831
law 1934
subst 1834 1830 830 1933 1935
+ 789 1495
+ 981 1877
= 1937 1938
spec 1884 756 1885
spec 1939 1657 1940
subst 1829 1831 1328 1936 1941
refl 1825
law 1943
subst 1828 1824 1328 1942 1944
spec 1939 1658 1940
subst 1823 1825 1329 1945 1946
refl 1819
law 1948
subst 1822 1818 1329 1947 1949
+ 789 1470
+ 979 1877
= 1951 1952
spec 1884 754 1885
spec 1953 1659 1954
subst 1817 1819 1330 1950 1955
refl 1813
law 1957
subst 1816 1812 1330 1956 1958
spec 1953 1660 1954
subst 1811 1813 1331 1959 1960
refl 1807
law 1962
subst 1810 1806 1331 1961 1963
spec 1953 1661 1954
subst 1805 1807 1332 1964 1965
refl 1801
law 1967
subst 1804 1800 1332 1966 1968
spec 1953 1662 1954
subst 1799 1801 1333 1969 1970
refl 1795
law 1972
subst 1798 1794 1333 1971 1973
+ 789 1457
+ 977 1877
= 1975 1976
spec 1884 752 1885
spec 1977 1663 1978
subst 1793 1795 1334 1974 1979
refl 1789
law 1981
subst 1792 1788 1334 1980 1982
spec 1977 1664 1978
subst 1787 1789 1335 1983 1984
refl 1783
law 1986
subst 1786 1782 1335 1985 1987
+ 789 1444
+ 976 1877
= 1989 1990
spec 1884 750 1885
spec 1991 1665 1992
subst 1781 1783 1336 1988 1993
refl 1777
law 1995
subst 1780 1776 1336 1994 1996
spec 1991 1666 1992
subst 1775 1777 1337 1997 1998
refl 1771
law 2000
subst 1774 1770 1337 1999 2001
+ 789 1419
+ 975 1877
= 2003 2004
spec 1884 748 1885
spec 2005 1667 2006
subst 1769 1771 1338 2002 2007
refl 1765
law 2009
subst 1768 1764 1338 2008 2010
spec 2005 1668 2006
subst 1763 1765 1339 2011 2012
refl 1759
law 2014
subst 1762 1758 1339 2013 2015
spec 2005 1669 2006
subst 1757 1759 1340 2016 2017
refl 1753
law 2019
subst 1756 1752 1340 2018 2020
spec 2005 1670 2006
subst 1751 1753 1341 2021 2022
refl 1747
law 2024
subst 1750 1746 1341 2023 2025
+ 789 1174
+ 973 1877
= 2027 2028
spec 1884 744 1885
spec 2029 1671 2030
subst 1745 1747 1342 2026 2031
refl 1741
law 2033
subst 1744 1740 1342 2032 2034
+ 789 1166
+ 971 1877
= 2036 2037
spec 1884 741 1885
spec 2038 1672 2039
subst 1739 1741 1343 2035 2040
refl 1735
law 2042
subst 1738 1734 1343 2041 2043
spec 2038 1673 2039
subst 1733 1735 1344 2044 2045
refl 1729
law 2047
subst 1732 1728 1344 2046 2048
+ 789 1159
+ 762 1877
= 2050 2051
spec 1884 738 1885
spec 2052 1674 2053
subst 1727 1729 1345 2049 2054
refl 1723
law 2056
subst 1726 1722 1345 2055 2057
+ 789 1152
+ 760 1877
= 2059 2060
spec 1884 735 1885
spec 2061 1675 2062
subst 1721 1723 1346 2058 2063
refl 1717
law 2065
subst 1720 1716 1346 2064 2066
+ 789 1139
+ 969 1877
= 2068 2069
spec 1884 732 1885
spec 2070 1676 2071
subst 1715 1717 1347 2067 2072
refl 1711
law 2074
subst 1714 1710 1347 2073 2075
spec 2070 1677 2071
subst 1709 1711 1348 2076 2077
+ 901 955
+ 764 2079
+ 962 1060
+ 789 2081
= 2082 1877
= 2081 1
+ 774 814
+ 772 2085
+ 772 2086
+ 770 2087
+ 768 2088
+ 766 2089
+ 766 2090
+ 762 2091
+ 761 2092
+ 761 2093
+ 760 2094
+ 759 2095
+ 758 2096
+ 758 2097
+ 756 2098
+ 756 2099
+ 754 2100
+ 754 2101
+ 754 2102
+ 754 2103
+ 752 2104
+ 752 2105
+ 750 2106
+ 750 2107
+ 748 2108
+ 748 2109
+ 748 2110
+ 748 2111
+ 744 2112
+ 741 2113
+ 741 2114
+ 738 2115
+ 735 2116
+ 732 2117
+ 732 2118
+ 776 2119
+ 990 1093
+ 988 2121
+ 988 2122
+ 792 2123
+ 790 2124
+ 986 2125
+ 986 2126
+ 984 2127
+ 983 2128
+ 983 2129
+ 774 2130
+ 770 2131
+ 982 2132
+ 982 2133
+ 981 2134
+ 981 2135
+ 979 2136
+ 979 2137
+ 979 2138
+ 979 2139
+ 977 2140
+ 977 2141
+ 976 2142
+ 976 2143
+ 975 2144
+ 975 2145
+ 975 2146
+ 975 2147
+ 973 2148
+ 971 2149
+ 971 2150
+ 762 2151
+ 760 2152
+ 969 2153
+ 969 2154
+ 959 2155
= 2156 1
+ 776 2118
+ 732 2158
+ 959 2154
+ 969 2160
= 2161 1139
= 2160 1
+ 776 2117
+ 732 2164
+ 959 2153
+ 969 2166
= 2167 1139
= 2166 1
+ 776 2116
+ 735 2170
+ 959 2152
+ 760 2172
= 2173 1152
= 2172 1
+ 776 2115
+ 738 2176
+ 959 2151
+ 762 2178
= 2179 1159
= 2178 1
+ 776 2114
+ 741 2182
+ 959 2150
+ 971 2184
= 2185 1166
= 2184 1
+ 776 2113
+ 741 2188
+ 959 2149
+ 971 2190
= 2191 1166
= 2190 1
+ 776 2112
+ 744 2194
+ 959 2148
+ 973 2196
= 2197 1174
= 2196 1
+ 776 2111
+ 748 2200
+ 959 2147
+ 975 2202
= 2203 1419
= 2202 1
+ 776 2110
+ 748 2206
+ 959 2146
+ 975 2208
= 2209 1419
= 2208 1
+ 776 2109
+ 748 2212
+ 959 2145
+ 975 2214
= 2215 1419
= 2214 1
+ 776 2108
+ 748 2218
+ 959 2144
+ 975 2220
= 2221 1419
= 2220 1
+ 776 2107
+ 750 2224
+ 959 2143
+ 976 2226
= 2227 1444
= 2226 1
+ 776 2106
+ 750 2230
+ 959 2142
+ 976 2232
= 2233 1444
= 2232 1
+ 776 2105
+ 752 2236
+ 959 2141
+ 977 2238
= 2239 1457
= 2238 1
+ 776 2104
+ 752 2242
+ 959 2140
+ 977 2244
= 2245 1457
= 2244 1
+ 776 2103
+ 754 2248
+ 959 2139
+ 979 2250
= 2251 1470
= 2250 1
+ 776 2102
+ 754 2254
+ 959 2138
+ 979 2256
= 2257 1470
= 2256 1
+ 776 2101
+ 754 2260
+ 959 2137
+ 979 2262
= 2263 1470
= 2262 1
+ 776 2100
+ 754 2266
+ 959 2136
+ 979 2268
= 2269 1470
= 2268 1
+ 776 2099
+ 756 2272
+ 959 2135
+ 981 2274
= 2275 1495
= 2274 1
+ 776 2098
+ 756 2278
+ 959 2134
+ 981 2280
= 2281 1495
= 2280 1
+ 776 2097
+ 758 2284
+ 959 2133
+ 982 2286
= 2287 1840
= 2286 1
+ 776 2096
+ 758 2290
+ 959 2132
+ 982 2292
= 2293 1840
= 2292 1
+ 776 2095
+ 759 2296
+ 959 2131
+ 770 2298
= 2299 1853
= 2298 1
+ 776 2094
+ 760 2302
+ 959 2130
+ 774 2304
= 2305 1860
= 2304 1
+ 776 2093
+ 761 2308
+ 959 2129
+ 983 2310
= 2311 1867
= 2310 1
+ 776 2092
+ 761 2314
+ 959 2128
+ 983 2316
= 2317 1867
= 2316 1
+ 776 2091
+ 762 2320
+ 959 2127
+ 984 2322
= 2323 1875
= 2322 1
+ 776 2090
+ 766 2326
+ 959 2126
+ 986 2328
+ 986 1
= 2329 2330
= 2328 1
+ 776 2089
+ 766 2333
+ 959 2125
+ 986 2335
= 2336 2330
= 2335 1
+ 776 2088
+ 768 2339
+ 959 2124
+ 790 2341
= 2342 1502
= 2341 1
+ 776 2087
+ 770 2345
+ 959 2123
+ 792 2347
+ 792 1
= 2348 2349
= 2347 1
+ 776 2086
+ 772 2352
+ 959 2122
+ 988 2354
+ 988 1
= 2355 2356
= 2354 1
+ 776 2085
+ 772 2359
+ 959 2121
+ 988 2361
= 2362 2356
+ 990 1
+ 959 2364
+ 959 1
+ 990 2366
= 2365 2367
* 346 736
* 347 2369
+ 2370 8
+ 2370 1
+ 5 2372
= 2371 2373
all 2374
spec 34 776 478
spec 2375 774 2376
spec 2368 814 2377
refl 2360
law 2379
subst 2363 2359 816 2378 2380
+ 959 2356
+ 988 2366
= 2382 2383
spec 2375 772 2376
spec 2384 2085 2385
subst 2358 2360 817 2381 2386
refl 2353
law 2388
subst 2357 2352 817 2387 2389
spec 2384 2086 2385
subst 2351 2353 818 2390 2391
refl 2346
law 2393
subst 2350 2345 818 2392 2394
+ 959 2349
+ 792 2366
= 2396 2397
spec 2375 770 2376
spec 2398 2087 2399
subst 2344 2346 819 2395 2400
refl 2340
law 2402
subst 2343 2339 819 2401 2403
+ 959 1502
+ 790 2366
= 2405 2406
spec 2375 768 2376
spec 2407 2088 2408
subst 2338 2340 820 2404 2409
refl 2334
law 2411
subst 2337 2333 820 2410 2412
+ 959 2330
+ 986 2366
= 2414 2415
spec 2375 766 2376
spec 2416 2089 2417
subst 2332 2334 821 2413 2418
refl 2327
law 2420
subst 2331 2326 821 2419 2421
spec 2416 2090 2417
subst 2325 2327 822 2422 2423
refl 2321
law 2425
subst 2324 2320 822 2424 2426
+ 959 1875
+ 984 2366
= 2428 2429
spec 2375 762 2376
spec 2430 2091 2431
subst 2319 2321 1651 2427 2432
refl 2315
law 2434
subst 2318 2314 1651 2433 2435
+ 959 1867
+ 983 2366
= 2437 2438
spec 2375 761 2376
spec 2439 2092 2440
subst 2313 2315 1652 2436 2441
refl 2309
law 2443
subst 2312 2308 1652 2442 2444
spec 2439 2093 2440
subst 2307 2309 1653 2445 2446
refl 2303
law 2448
subst 2306 2302 1653 2447 2449
+ 959 1860
+ 774 2366
= 2451 2452
spec 2375 760 2376
spec 2453 2094 2454
subst 2301 2303 1654 2450 2455
refl 2297
law 2457
subst 2300 2296 1654 2456 2458
+ 959 1853
+ 770 2366
= 2460 2461
spec 2375 759 2376
spec 2462 2095 2463
subst 2295 2297 1655 2459 2464
refl 2291
law 2466
subst 2294 2290 1655 2465 2467
+ 959 1840
+ 982 2366
= 2469 2470
spec 2375 758 2376
spec 2471 2096 2472
subst 2289 2291 1656 2468 2473
refl 2285
law 2475
subst 2288 2284 1656 2474 2476
spec 2471 2097 2472
subst 2283 2285 1657 2477 2478
refl 2279
law 2480
subst 2282 2278 1657 2479 2481
+ 959 1495
+ 981 2366
= 2483 2484
spec 2375 756 2376
spec 2485 2098 2486
subst 2277 2279 1658 2482 2487
refl 2273
law 2489
subst 2276 2272 1658 2488 2490
spec 2485 2099 2486
subst 2271 2273 1659 2491 2492
refl 2267
law 2494
subst 2270 2266 1659 2493 2495
+ 959 1470
+ 979 2366
= 2497 2498
spec 2375 754 2376
spec 2499 2100 2500
subst 2265 2267 1660 2496 2501
refl 2261
law 2503
subst 2264 2260 1660 2502 2504
spec 2499 2101 2500
subst 2259 2261 1661 2505 2506
refl 2255
law 2508
subst 2258 2254 1661 2507 2509
spec 2499 2102 2500
subst 2253 2255 1662 2510 2511
refl 2249
law 2513
subst 2252 2248 1662 2512 2514
spec 2499 2103 2500
subst 2247 2249 1663 2515 2516
refl 2243
law 2518
subst 2246 2242 1663 2517 2519
+ 959 1457
+ 977 2366
= 2521 2522
spec 2375 752 2376
spec 2523 2104 2524
subst 2241 2243 1664 2520 2525
refl 2237
law 2527
subst 2240 2236 1664 2526 2528
spec 2523 2105 2524
subst 2235 2237 1665 2529 2530
refl 2231
law 2532
subst 2234 2230 1665 2531 2533
+ 959 1444
+ 976 2366
= 2535 2536
spec 2375 750 2376
spec 2537 2106 2538
subst 2229 2231 1666 2534 2539
refl 2225
law 2541
subst 2228 2224 1666 2540 2542
spec 2537 2107 2538
subst 2223 2225 1667 2543 2544
refl 2219
law 2546
subst 2222 2218 1667 2545 2547
+ 959 1419
+ 975 2366
= 2549 2550
spec 2375 748 2376
spec 2551 2108 2552
subst 2217 2219 1668 2548 2553
refl 2213
law 2555
subst 2216 2212 1668 2554 2556
spec 2551 2109 2552
subst 2211 2213 1669 2557 2558
refl 2207
law 2560
subst 2210 2206 1669 2559 2561
spec 2551 2110 2552
subst 2205 2207 1670 2562 2563
refl 2201
law 2565
subst 2204 2200 1670 2564 2566
spec 2551 2111 2552
subst 2199 2201 1671 2567 2568
refl 2195
law 2570
subst 2198 2194 1671 2569 2571
+ 959 1174
+ 973 2366
= 2573 2574
spec 2375 744 2376
spec 2575 2112 2576
subst 2193 2195 1672 2572 2577
refl 2189
law 2579
subst 2192 2188 1672 2578 2580
+ 959 1166
+ 971 2366
= 2582 2583
spec 2375 741 2376
spec 2584 2113 2585
subst 2187 2189 1673 2581 2586
refl 2183
law 2588
subst 2186 2182 1673 2587 2589
spec 2584 2114 2585
subst 2181 2183 1674 2590 2591
refl 2177
law 2593
subst 2180 2176 1674 2592 2594
+ 959 1159
+ 762 2366
= 2596 2597
spec 2375 738 2376
spec 2598 2115 2599
subst 2175 2177 1675 2595 2600
refl 2171
law 2602
subst 2174 2170 1675 2601 2603
+ 959 1152
+ 760 2366
= 2605 2606
spec 2375 735 2376
spec 2607 2116 2608
subst 2169 2171 1676 2604 2609
refl 2165
law 2611
subst 2168 2164 1676 2610 2612
+ 959 1139
+ 969 2366
= 2614 2615
spec 2375 732 2376
spec 2616 2117 2617
subst 2163 2165 1677 2613 2618
refl 2159
law 2620
subst 2162 2158 1677 2619 2621
spec 2616 2118 2617
subst 2157 2159 1678 2622 2623
+ 900 955
+ 776 2625
+ 961 1060
+ 959 2627
= 2628 2366
= 2627 1
+ 774 813
+ 772 2631
+ 772 2632
+ 770 2633
+ 768 2634
+ 766 2635
+ 766 2636
+ 762 2637
+ 761 2638
+ 761 2639
+ 760 2640
+ 759 2641
+ 758 2642
+ 758 2643
+ 756 2644
+ 756 2645
+ 754 2646
+ 754 2647
+ 754 2648
+ 754 2649
+ 752 2650
+ 752 2651
+ 750 2652
+ 750 2653
+ 748 2654
+ 748 2655
+ 748 2656
+ 748 2657
+ 744 2658
+ 741 2659
+ 741 2660
+ 738 2661
+ 735 2662
+ 732 2663
+ 732 2664
+ 776 2665
+ 990 1092
+ 988 2667
+ 988 2668
+ 792 2669
+ 790 2670
+ 986 2671
+ 986 2672
+ 984 2673
+ 983 2674
+ 983 2675
+ 774 2676
+ 770 2677
+ 982 2678
+ 982 2679
+ 981 2680
+ 981 2681
+ 979 2682
+ 979 2683
+ 979 2684
+ 979 2685
+ 977 2686
+ 977 2687
+ 976 2688
+ 976 2689
+ 975 2690
+ 975 2691
+ 975 2692
+ 975 2693
+ 973 2694
+ 971 2695
+ 971 2696
+ 762 2697
+ 760 2698
+ 969 2699
+ 969 2700
+ 959 2701
= 2702 1
+ 776 2664
+ 732 2704
+ 959 2700
+ 969 2706
= 2707 1139
= 2706 1
+ 776 2663
+ 732 2710
+ 959 2699
+ 969 2712
= 2713 1139
= 2712 1
+ 776 2662
+ 735 2716
+ 959 2698
+ 760 2718
= 2719 1152
= 2718 1
+ 776 2661
+ 738 2722
+ 959 2697
+ 762 2724
= 2725 1159
= 2724 1
+ 776 2660
+ 741 2728
+ 959 2696
+ 971 2730
= 2731 1166
= 2730 1
+ 776 2659
+ 741 2734
+ 959 2695
+ 971 2736
= 2737 1166
= 2736 1
+ 776 2658
+ 744 2740
+ 959 2694
+ 973 2742
= 2743 1174
= 2742 1
+ 776 2657
+ 748 2746
+ 959 2693
+ 975 2748
= 2749 1419
= 2748 1
+ 776 2656
+ 748 2752
+ 959 2692
+ 975 2754
= 2755 1419
= 2754 1
+ 776 2655
+ 748 2758
+ 959 2691
+ 975 2760
= 2761 1419
= 2760 1
+ 776 2654
+ 748 2764
+ 959 2690
+ 975 2766
= 2767 1419
= 2766 1
+ 776 2653
+ 750 2770
+ 959 2689
+ 976 2772
= 2773 1444
= 2772 1
+ 776 2652
+ 750 2776
+ 959 2688
+ 976 2778
= 2779 1444
= 2778 1
+ 776 2651
+ 752 2782
+ 959 2687
+ 977 2784
= 2785 1457
= 2784 1
+ 776 2650
+ 752 2788
+ 959 2686
+ 977 2790
= 2791 1457
= 2790 1
+ 776 2649
+ 754 2794
+ 959 2685
+ 979 2796
= 2797 1470
= 2796 1
+ 776 2648
+ 754 2800
+ 959 2684
+ 979 2802
= 2803 1470
= 2802 1
+ 776 2647
+ 754 2806
+ 959 2683
+ 979 2808
= 2809 1470
= 2808 1
+ 776 2646
+ 754 2812
+ 959 2682
+ 979 2814
= 2815 1470
= 2814 1
+ 776 2645
+ 756 2818
+ 959 2681
+ 981 2820
= 2821 1495
= 2820 1
+ 776 2644
+ 756 2824
+ 959 2680
+ 981 2826
= 2827 1495
= 2826 1
+ 776 2643
+ 758 2830
+ 959 2679
+ 982 2832
= 2833 1840
= 2832 1
+ 776 2642
+ 758 2836
+ 959 2678
+ 982 2838
= 2839 1840
= 2838 1
+ 776 2641
+ 759 2842
+ 959 2677
+ 770 2844
= 2845 1853
= 2844 1
+ 776 2640
+ 760 2848
+ 959 2676
+ 774 2850
= 2851 1860
= 2850 1
+ 776 2639
+ 761 2854
+ 959 2675
+ 983 2856
= 2857 1867
= 2856 1
+ 776 2638
+ 761 2860
+ 959 2674
+ 983 2862
= 2863 1867
= 2862 1
+ 776 2637
+ 762 2866
+ 959 2673
+ 984 2868
= 2869 1875
= 2868 1
+ 776 2636
+ 766 2872
+ 959 2672
+ 986 2874
= 2875 2330
= 2874 1
+ 776 2635
+ 766 2878
+ 959 2671
+ 986 2880
= 2881 2330
= 2880 1
+ 776 2634
+ 768 2884
+ 959 2670
+ 790 2886
= 2887 1502
= 2886 1
+ 776 2633
+ 770 2890
+ 959 2669
+ 792 2892
= 2893 2349
= 2892 1
+ 776 2632
+ 772 2896
+ 959 2668
+ 988 2898
= 2899 2356
= 2898 1
+ 776 2631
+ 772 2902
+ 959 2667
+ 988 2904
= 2905 2356
spec 2368 813 2377
refl 2903
law 2908
subst 2906 2902 2085 2907 2909
spec 2384 2631 2385
subst 2901 2903 2086 2910 2911
refl 2897
law 2913
subst 2900 2896 2086 2912 2914
spec 2384 2632 2385
subst 2895 2897 2087 2915 2916
refl 2891
law 2918
subst 2894 2890 2087 2917 2919
spec 2398 2633 2399
subst 2889 2891 2088 2920 2921
refl 2885
law 2923
subst 2888 2884 2088 2922 2924
spec 2407 2634 2408
subst 2883 2885 2089 2925 2926
refl 2879
law 2928
subst 2882 2878 2089 2927 2929
spec 2416 2635 2417
subst 2877 2879 2090 2930 2931
refl 2873
law 2933
subst 2876 2872 2090 2932 2934
spec 2416 2636 2417
subst 2871 2873 2091 2935 2936
refl 2867
law 2938
subst 2870 2866 2091 2937 2939
spec 2430 2637 2431
subst 2865 2867 2092 2940 2941
refl 2861
law 2943
subst 2864 2860 2092 2942 2944
spec 2439 2638 2440
subst 2859 2861 2093 2945 2946
refl 2855
law 2948
subst 2858 2854 2093 2947 2949
spec 2439 2639 2440
subst 2853 2855 2094 2950 2951
refl 2849
law 2953
subst 2852 2848 2094 2952 2954
spec 2453 2640 2454
subst 2847 2849 2095 2955 2956
refl 2843
law 2958
subst 2846 2842 2095 2957 2959
spec 2462 2641 2463
subst 2841 2843 2096 2960 2961
refl 2837
law 2963
subst 2840 2836 2096 2962 2964
spec 2471 2642 2472
subst 2835 2837 2097 2965 2966
refl 2831
law 2968
subst 2834 2830 2097 2967 2969
spec 2471 2643 2472
subst 2829 2831 2098 2970 2971
refl 2825
law 2973
subst 2828 2824 2098 2972 2974
spec 2485 2644 2486
subst 2823 2825 2099 2975 2976
refl 2819
law 2978
subst 2822 2818 2099 2977 2979
spec 2485 2645 2486
subst 2817 2819 2100 2980 2981
refl 2813
law 2983
subst 2816 2812 2100 2982 2984
spec 2499 2646 2500
subst 2811 2813 2101 2985 2986
refl 2807
law 2988
subst 2810 2806 2101 2987 2989
spec 2499 2647 2500
subst 2805 2807 2102 2990 2991
refl 2801
law 2993
subst 2804 2800 2102 2992 2994
spec 2499 2648 2500
subst 2799 2801 2103 2995 2996
refl 2795
law 2998
subst 2798 2794 2103 2997 2999
spec 2499 2649 2500
subst 2793 2795 2104 3000 3001
refl 2789
law 3003
subst 2792 2788 2104 3002 3004
spec 2523 2650 2524
subst 2787 2789 2105 3005 3006
refl 2783
law 3008
subst 2786 2782 2105 3007 3009
spec 2523 2651 2524
subst 2781 2783 2106 3010 3011
refl 2777
law 3013
subst 2780 2776 2106 3012 3014
spec 2537 2652 2538
subst 2775 2777 2107 3015 3016
refl 2771
law 3018
subst 2774 2770 2107 3017 3019
spec 2537 2653 2538
subst 2769 2771 2108 3020 3021
refl 2765
law 3023
subst 2768 2764 2108 3022 3024
spec 2551 2654 2552
subst 2763 2765 2109 3025 3026
refl 2759
law 3028
subst 2762 2758 2109 3027 3029
spec 2551 2655 2552
subst 2757 2759 2110 3030 3031
refl 2753
law 3033
subst 2756 2752 2110 3032 3034
spec 2551 2656 2552
subst 2751 2753 2111 3035 3036
refl 2747
law 3038
subst 2750 2746 2111 3037 3039
spec 2551 2657 2552
subst 2745 2747 2112 3040 3041
refl 2741
law 3043
subst 2744 2740 2112 3042 3044
spec 2575 2658 2576
subst 2739 2741 2113 3045 3046
refl 2735
law 3048
subst 2738 2734 2113 3047 3049
spec 2584 2659 2585
subst 2733 2735 2114 3050 3051
refl 2729
law 3053
subst 2732 2728 2114 3052 3054
spec 2584 2660 2585
subst 2727 2729 2115 3055 3056
refl 2723
law 3058
subst 2726 2722 2115 3057 3059
spec 2598 2661 2599
subst 2721 2723 2116 3060 3061
refl 2717
law 3063
subst 2720 2716 2116 3062 3064
spec 2607 2662 2608
subst 2715 2717 2117 3065 3066
refl 2711
law 3068
subst 2714 2710 2117 3067 3069
spec 2616 2663 2617
subst 2709 2711 2118 3070 3071
refl 2705
law 3073
subst 2708 2704 2118 3072 3074
spec 2616 2664 2617
subst 2703 2705 2119 3075 3076
+ 787 955
+ 776 3078
+ 960 1060
+ 959 3080
= 3081 2366
= 3080 1
+ 787 954
+ 732 3084
+ 960 1059
+ 969 3086
= 3087 1139
= 3086 1
+ 787 953
+ 732 3090
+ 960 1058
+ 969 3092
= 3093 1139
= 3092 1
+ 787 952
+ 735 3096
+ 960 1057
+ 760 3098
= 3099 1152
= 3098 1
+ 787 951
+ 738 3102
+ 960 1056
+ 762 3104
= 3105 1159
= 3104 1
+ 787 950
+ 741 3108
+ 960 1055
+ 971 3110
= 3111 1166
= 3110 1
+ 787 949
+ 741 3114
+ 960 1054
+ 971 3116
= 3117 1166
= 3116 1
+ 787 948
+ 744 3120
+ 960 1053
+ 973 3122
= 3123 1174
= 3122 1
+ 787 947
+ 748 3126
+ 960 1052
+ 975 3128
= 3129 1419
= 3128 1
+ 787 946
+ 748 3132
+ 960 1051
+ 975 3134
= 3135 1419
= 3134 1
+ 787 945
+ 748 3138
+ 960 1050
+ 975 3140
= 3141 1419
= 3140 1
+ 787 944
+ 748 3144
+ 960 1049
+ 975 3146
= 3147 1419
= 3146 1
+ 787 943
+ 750 3150
+ 960 1048
+ 976 3152
= 3153 1444
= 3152 1
+ 787 942
+ 750 3156
+ 960 1047
+ 976 3158
= 3159 1444
= 3158 1
+ 787 941
+ 752 3162
+ 960 1046
+ 977 3164
= 3165 1457
= 3164 1
+ 787 940
+ 752 3168
+ 960 1045
+ 977 3170
= 3171 1457
= 3170 1
+ 787 939
+ 754 3174
+ 960 1044
+ 979 3176
= 3177 1470
= 3176 1
+ 787 938
+ 754 3180
+ 960 1043
+ 979 3182
= 3183 1470
= 3182 1
+ 787 937
+ 754 3186
+ 960 1042
+ 979 3188
= 3189 1470
= 3188 1
+ 787 936
+ 754 3192
+ 960 1041
+ 979 3194
= 3195 1470
= 3194 1
+ 787 935
+ 756 3198
+ 960 1040
+ 981 3200
= 3201 1495
= 3200 1
+ 787 934
+ 756 3204
+ 960 1039
+ 981 3206
= 3207 1495
= 3206 1
+ 787 933
+ 758 3210
+ 960 1038
+ 982 3212
= 3213 1840
= 3212 1
+ 787 932
+ 758 3216
+ 960 1037
+ 982 3218
= 3219 1840
= 3218 1
+ 787 931
+ 759 3222
+ 960 1036
+ 770 3224
= 3225 1853
= 3224 1
+ 787 930
+ 760 3228
+ 960 1035
+ 774 3230
= 3231 1860
= 3230 1
+ 787 929
+ 761 3234
+ 960 1034
+ 983 3236
= 3237 1867
= 3236 1
+ 787 928
+ 761 3240
+ 960 1033
+ 983 3242
= 3243 1867
= 3242 1
+ 787 927
+ 762 3246
+ 960 1032
+ 984 3248
= 3249 1875
= 3248 1
+ 787 926
+ 766 3252
+ 960 1031
+ 986 3254
= 3255 2330
= 3254 1
+ 787 925
+ 766 3258
+ 960 1030
+ 986 3260
= 3261 2330
= 3260 1
+ 787 924
+ 768 3264
+ 960 1029
+ 790 3266
= 3267 1502
= 3266 1
+ 787 923
+ 770 3270
+ 960 1028
+ 792 3272
= 3273 2349
= 3272 1
+ 787 922
+ 772 3276
+ 960 1027
+ 988 3278
= 3279 2356
= 3278 1
+ 787 921
+ 772 3282
+ 960 1026
+ 988 3284
= 3285 2356
= 3284 1
+ 787 920
+ 774 3288
+ 960 1025
+ 990 3290
= 3291 2364
= 3290 1
+ 787 919
+ 778 3294
+ 960 1024
+ 992 3296
+ 992 1
= 3297 3298
= 3296 1
+ 787 918
+ 778 3301
+ 960 1023
+ 992 3303
= 3304 3298
= 3303 1
+ 787 917
+ 778 3307
+ 960 1022
+ 992 3309
= 3310 3298
= 3309 1
+ 787 916
+ 778 3313
+ 960 1021
+ 992 3315
= 3316 3298
= 3315 1
+ 787 915
+ 780 3319
+ 960 1020
+ 994 3321
+ 994 1
= 3322 3323
= 3321 1
+ 787 914
+ 780 3326
+ 960 1019
+ 994 3328
= 3329 3323
= 3328 1
+ 787 913
+ 782 3332
+ 960 1018
+ 996 3334
+ 996 1
= 3335 3336
= 3334 1
+ 787 912
+ 782 3339
+ 960 1017
+ 996 3341
= 3342 3336
= 3341 1
+ 787 911
+ 784 3345
+ 960 1016
+ 998 3347
+ 998 1
= 3348 3349
= 3347 1
+ 787 910
+ 784 3352
+ 960 1015
+ 998 3354
= 3355 3349
= 3354 1
+ 787 909
+ 784 3358
+ 960 1014
+ 998 3360
= 3361 3349
= 3360 1
+ 787 908
+ 784 3364
+ 960 1013
+ 998 3366
= 3367 3349
= 3366 1
+ 787 907
+ 786 3370
+ 960 1012
+ 1000 3372
+ 1000 1
= 3373 3374
+ 960 3374
+ 960 1
+ 1000 3377
= 3376 3378
* 346 2369
+ 3380 8
+ 3380 1
+ 5 3382
= 3381 3383
all 3384
spec 34 787 478
spec 3385 786 3386
spec 3379 798 3387
refl 3371
law 3389
subst 3375 3370 800 3388 3390
spec 3379 907 3387
subst 3369 3371 801 3391 3392
refl 3365
law 3394
subst 3368 3364 801 3393 3395
+ 960 3349
+ 998 3377
= 3397 3398
spec 3385 784 3386
spec 3399 908 3400
subst 3363 3365 802 3396 3401
refl 3359
law 3403
subst 3362 3358 802 3402 3404
spec 3399 909 3400
subst 3357 3359 803 3405 3406
refl 3353
law 3408
subst 3356 3352 803 3407 3409
spec 3399 910 3400
subst 3351 3353 804 3410 3411
refl 3346
law 3413
subst 3350 3345 804 3412 3414
spec 3399 911 3400
subst 3344 3346 805 3415 3416
refl 3340
law 3418
subst 3343 3339 805 3417 3419
+ 960 3336
+ 996 3377
= 3421 3422
spec 3385 782 3386
spec 3423 912 3424
subst 3338 3340 806 3420 3425
refl 3333
law 3427
subst 3337 3332 806 3426 3428
spec 3423 913 3424
subst 3331 3333 807 3429 3430
refl 3327
law 3432
subst 3330 3326 807 3431 3433
+ 960 3323
+ 994 3377
= 3435 3436
spec 3385 780 3386
spec 3437 914 3438
subst 3325 3327 808 3434 3439
refl 3320
law 3441
subst 3324 3319 808 3440 3442
spec 3437 915 3438
subst 3318 3320 809 3443 3444
refl 3314
law 3446
subst 3317 3313 809 3445 3447
+ 960 3298
+ 992 3377
= 3449 3450
spec 3385 778 3386
spec 3451 916 3452
subst 3312 3314 810 3448 3453
refl 3308
law 3455
subst 3311 3307 810 3454 3456
spec 3451 917 3452
subst 3306 3308 811 3457 3458
refl 3302
law 3460
subst 3305 3301 811 3459 3461
spec 3451 918 3452
subst 3300 3302 812 3462 3463
refl 3295
law 3465
subst 3299 3294 812 3464 3466
spec 3451 919 3452
subst 3293 3295 813 3467 3468
refl 3289
law 3470
subst 3292 3288 813 3469 3471
+ 960 2364
+ 990 3377
= 3473 3474
spec 3385 774 3386
spec 3475 920 3476
subst 3287 3289 2631 3472 3477
refl 3283
law 3479
subst 3286 3282 2631 3478 3480
+ 960 2356
+ 988 3377
= 3482 3483
spec 3385 772 3386
spec 3484 921 3485
subst 3281 3283 2632 3481 3486
refl 3277
law 3488
subst 3280 3276 2632 3487 3489
spec 3484 922 3485
subst 3275 3277 2633 3490 3491
refl 3271
law 3493
subst 3274 3270 2633 3492 3494
+ 960 2349
+ 792 3377
= 3496 3497
spec 3385 770 3386
spec 3498 923 3499
subst 3269 3271 2634 3495 3500
refl 3265
law 3502
subst 3268 3264 2634 3501 3503
+ 960 1502
+ 790 3377
= 3505 3506
spec 3385 768 3386
spec 3507 924 3508
subst 3263 3265 2635 3504 3509
refl 3259
law 3511
subst 3262 3258 2635 3510 3512
+ 960 2330
+ 986 3377
= 3514 3515
spec 3385 766 3386
spec 3516 925 3517
subst 3257 3259 2636 3513 3518
refl 3253
law 3520
subst 3256 3252 2636 3519 3521
spec 3516 926 3517
subst 3251 3253 2637 3522 3523
refl 3247
law 3525
subst 3250 3246 2637 3524 3526
+ 960 1875
+ 984 3377
= 3528 3529
spec 3385 762 3386
spec 3530 927 3531
subst 3245 3247 2638 3527 3532
refl 3241
law 3534
subst 3244 3240 2638 3533 3535
+ 960 1867
+ 983 3377
= 3537 3538
spec 3385 761 3386
spec 3539 928 3540
subst 3239 3241 2639 3536 3541
refl 3235
law 3543
subst 3238 3234 2639 3542 3544
spec 3539 929 3540
subst 3233 3235 2640 3545 3546
refl 3229
law 3548
subst 3232 3228 2640 3547 3549
+ 960 1860
+ 774 3377
= 3551 3552
spec 3385 760 3386
spec 3553 930 3554
subst 3227 3229 2641 3550 3555
refl 3223
law 3557
subst 3226 3222 2641 3556 3558
+ 960 1853
+ 770 3377
= 3560 3561
spec 3385 759 3386
spec 3562 931 3563
subst 3221 3223 2642 3559 3564
refl 3217
law 3566
subst 3220 3216 2642 3565 3567
+ 960 1840
+ 982 3377
= 3569 3570
spec 3385 758 3386
spec 3571 932 3572
subst 3215 3217 2643 3568 3573
refl 3211
law 3575
subst 3214 3210 2643 3574 3576
spec 3571 933 3572
subst 3209 3211 2644 3577 3578
refl 3205
law 3580
subst 3208 3204 2644 3579 3581
+ 960 1495
+ 981 3377
= 3583 3584
spec 3385 756 3386
spec 3585 934 3586
subst 3203 3205 2645 3582 3587
refl 3199
law 3589
subst 3202 3198 2645 3588 3590
spec 3585 935 3586
subst 3197 3199 2646 3591 3592
refl 3193
law 3594
subst 3196 3192 2646 3593 3595
+ 960 1470
+ 979 3377
= 3597 3598
spec 3385 754 3386
spec 3599 936 3600
subst 3191 3193 2647 3596 3601
refl 3187
law 3603
subst 3190 3186 2647 3602 3604
spec 3599 937 3600
subst 3185 3187 2648 3605 3606
refl 3181
law 3608
subst 3184 3180 2648 3607 3609
spec 3599 938 3600
subst 3179 3181 2649 3610 3611
refl 3175
law 3613
subst 3178 3174 2649 3612 3614
spec 3599 939 3600
subst 3173 3175 2650 3615 3616
refl 3169
law 3618
subst 3172 3168 2650 3617 3619
+ 960 1457
+ 977 3377
= 3621 3622
spec 3385 752 3386
spec 3623 940 3624
subst 3167 3169 2651 3620 3625
refl 3163
law 3627
subst 3166 3162 2651 3626 3628
spec 3623 941 3624
subst 3161 3163 2652 3629 3630
refl 3157
law 3632
subst 3160 3156 2652 3631 3633
+ 960 1444
+ 976 3377
= 3635 3636
spec 3385 750 3386
spec 3637 942 3638
subst 3155 3157 2653 3634 3639
refl 3151
law 3641
subst 3154 3150 2653 3640 3642
spec 3637 943 3638
subst 3149 3151 2654 3643 3644
refl 3145
law 3646
subst 3148 3144 2654 3645 3647
+ 960 1419
+ 975 3377
= 3649 3650
spec 3385 748 3386
spec 3651 944 3652
subst 3143 3145 2655 3648 3653
refl 3139
law 3655
subst 3142 3138 2655 3654 3656
spec 3651 945 3652
subst 3137 3139 2656 3657 3658
refl 3133
law 3660
subst 3136 3132 2656 3659 3661
spec 3651 946 3652
subst 3131 3133 2657 3662 3663
refl 3127
law 3665
subst 3130 3126 2657 3664 3666
spec 3651 947 3652
subst 3125 3127 2658 3667 3668
refl 3121
law 3670
subst 3124 3120 2658 3669 3671
+ 960 1174
+ 973 3377
= 3673 3674
spec 3385 744 3386
spec 3675 948 3676
subst 3119 3121 2659 3672 3677
refl 3115
law 3679
subst 3118 3114 2659 3678 3680
+ 960 1166
+ 971 3377
= 3682 3683
spec 3385 741 3386
spec 3684 949 3685
subst 3113 3115 2660 3681 3686
refl 3109
law 3688
subst 3112 3108 2660 3687 3689
spec 3684 950 3685
subst 3107 3109 2661 3690 3691
refl 3103
law 3693
subst 3106 3102 2661 3692 3694
+ 960 1159
+ 762 3377
= 3696 3697
spec 3385 738 3386
spec 3698 951 3699
subst 3101 3103 2662 3695 3700
refl 3097
law 3702
subst 3100 3096 2662 3701 3703
+ 960 1152
+ 760 3377
= 3705 3706
spec 3385 735 3386
spec 3707 952 3708
subst 3095 3097 2663 3704 3709
refl 3091
law 3711
subst 3094 3090 2663 3710 3712
+ 960 1139
+ 969 3377
= 3714 3715
spec 3385 732 3386
spec 3716 953 3717
subst 3089 3091 2664 3713 3718
refl 3085
law 3720
subst 3088 3084 2664 3719 3721
spec 3716 954 3717
subst 3083 3085 2665 3722 3723
refl 3079
law 3725
subst 3082 3078 2665 3724 3726
+ 961 1
+ 959 3377
= 3728 3729
+ 2370 5
+ 3731 1
= 3732 2371
all 3733
spec 23 776 478
spec 3734 787 3735
spec 3730 955 3736
subst 2630 3079 2666 3727 3737
subst 2630 2666 2119 3077 3738
refl 2626
law 3740
subst 2629 2625 2119 3739 3741
+ 962 1
+ 959 3728
= 3743 3744
spec 3734 900 3735
spec 3745 955 3746
subst 2084 2626 2120 3742 3747
subst 2084 2120 1678 2624 3748
refl 2080
law 3750
subst 2083 2079 1678 3749 3751
+ 963 1
+ 789 3743
= 3753 3754
+ 1002 5
+ 3756 1
= 3757 1880
all 3758
spec 23 764 478
spec 3759 901 3760
spec 3755 955 3761
subst 1650 2080 1679 3752 3762
subst 1650 1679 1348 2078 3763
refl 1646
law 3765
subst 1649 1645 1348 3764 3766
+ 964 1
+ 768 3753
= 3768 3769
+ 790 5
+ 3771 1
= 3772 1501
all 3773
spec 23 757 478
spec 3774 902 3775
spec 3770 955 3776
subst 1327 1646 1349 3767 3777
subst 1327 1349 1245 1644 3778
refl 1323
law 3780
subst 1326 1322 1245 3779 3781
+ 965 1
+ 957 3768
= 3783 3784
+ 782 5
+ 3786 1
= 3787 1179
all 3788
spec 23 746 478
spec 3789 903 3790
spec 3785 955 3791
subst 1238 1323 1246 3782 3792
subst 1238 1246 1076 1321 3793
refl 1234
law 3795
subst 1237 1233 1076 3794 3796
+ 966 1
+ 957 3783
= 3798 3799
spec 3789 904 3790
spec 3800 955 3801
subst 1069 1234 1077 3797 3802
subst 1069 1077 854 1232 3803
refl 1064
law 3805
subst 1068 1063 854 3804 3806
+ 967 1
+ 759 3798
= 3808 3809
+ 770 5
+ 3811 1
+ 770 8
= 3812 3813
all 3814
spec 23 729 478
spec 3815 905 3816
spec 3810 955 3817
subst 1062 1064 855 3807 3818
* 727 877
* 863 877
+ 3820 3821
* 733 897
* 887 897
+ 3823 3824
= 3825 1
+ 906 3821
+ 967 3824
= 3828 3808
= 3824 1
+ 778 788
+ 778 3831
+ 766 3832
+ 758 3833
+ 748 3834
+ 748 3835
+ 732 3836
+ 786 797
+ 786 3838
+ 784 3839
+ 784 3840
+ 784 3841
+ 784 3842
+ 782 3843
+ 782 3844
+ 780 3845
+ 780 3846
+ 778 3847
+ 778 3848
+ 774 3849
+ 772 3850
+ 772 3851
+ 770 3852
+ 768 3853
+ 766 3854
+ 762 3855
+ 761 3856
+ 761 3857
+ 760 3858
+ 759 3859
+ 758 3860
+ 756 3861
+ 756 3862
+ 754 3863
+ 754 3864
+ 754 3865
+ 754 3866
+ 752 3867
+ 752 3868
+ 750 3869
+ 750 3870
+ 748 3871
+ 748 3872
+ 744 3873
+ 741 3874
+ 741 3875
+ 738 3876
+ 735 3877
+ 732 3878
+ 3837 3879
+ 992 1001
+ 992 3881
+ 986 3882
+ 982 3883
+ 975 3884
+ 975 3885
+ 969 3886
+ 1000 1010
+ 1000 3888
+ 998 3889
+ 998 3890
+ 998 3891
+ 998 3892
+ 996 3893
+ 996 3894
+ 994 3895
+ 994 3896
+ 992 3897
+ 992 3898
+ 990 3899
+ 988 3900
+ 988 3901
+ 792 3902
+ 790 3903
+ 986 3904
+ 984 3905
+ 983 3906
+ 983 3907
+ 774 3908
+ 770 3909
+ 982 3910
+ 981 3911
+ 981 3912
+ 979 3913
+ 979 3914
+ 979 3915
+ 979 3916
+ 977 3917
+ 977 3918
+ 976 3919
+ 976 3920
+ 975 3921
+ 975 3922
+ 973 3923
+ 971 3924
+ 971 3925
+ 762 3926
+ 760 3927
+ 969 3928
+ 3887 3929
= 3930 1
+ 3836 3879
+ 732 3932
+ 3886 3929
+ 969 3934
= 3935 1139
= 3934 1
+ 744 947
+ 741 3938
+ 741 3939
+ 738 3940
+ 735 3941
+ 732 3942
+ 748 3943
+ 973 1052
+ 971 3945
+ 971 3946
+ 762 3947
+ 760 3948
+ 969 3949
+ 975 3950
= 3951 1
+ 748 3942
+ 732 3953
+ 975 3949
+ 969 3955
= 3956 1139
= 3955 1
+ 748 3941
+ 735 3959
+ 975 3948
+ 760 3961
= 3962 1152
= 3961 1
+ 748 3940
+ 738 3965
+ 975 3947
+ 762 3967
= 3968 1159
= 3967 1
+ 748 3939
+ 741 3971
+ 975 3946
+ 971 3973
= 3974 1166
= 3973 1
+ 748 3938
+ 741 3977
+ 975 3945
+ 971 3979
= 3980 1166
+ 975 1174
+ 973 1419
= 3982 3983
+ 784 8
+ 784 1
+ 5 3986
= 3985 3987
all 3988
spec 34 748 478
spec 3989 744 3990
spec 3984 947 3991
refl 3978
law 3993
subst 3981 3977 949 3992 3994
+ 975 1166
+ 971 1419
= 3996 3997
spec 3989 741 3990
spec 3998 3938 3999
subst 3976 3978 950 3995 4000
refl 3972
law 4002
subst 3975 3971 950 4001 4003
spec 3998 3939 3999
subst 3970 3972 951 4004 4005
refl 3966
law 4007
subst 3969 3965 951 4006 4008
+ 975 1159
+ 762 1419
= 4010 4011
spec 3989 738 3990
spec 4012 3940 4013
subst 3964 3966 952 4009 4014
refl 3960
law 4016
subst 3963 3959 952 4015 4017
+ 975 1152
+ 760 1419
= 4019 4020
spec 3989 735 3990
spec 4021 3941 4022
subst 3958 3960 953 4018 4023
refl 3954
law 4025
subst 3957 3953 953 4024 4026
+ 975 1139
+ 969 1419
= 4028 4029
spec 3989 732 3990
spec 4030 3942 4031
subst 3952 3954 954 4027 4032
+ 3835 3879
+ 748 4034
+ 3885 3929
+ 975 4036
= 4037 1419
= 4036 1
+ 744 946
+ 741 4040
+ 741 4041
+ 738 4042
+ 735 4043
+ 732 4044
+ 748 4045
+ 973 1051
+ 971 4047
+ 971 4048
+ 762 4049
+ 760 4050
+ 969 4051
+ 975 4052
= 4053 1
+ 748 4044
+ 732 4055
+ 975 4051
+ 969 4057
= 4058 1139
= 4057 1
+ 748 4043
+ 735 4061
+ 975 4050
+ 760 4063
= 4064 1152
= 4063 1
+ 748 4042
+ 738 4067
+ 975 4049
+ 762 4069
= 4070 1159
= 4069 1
+ 748 4041
+ 741 4073
+ 975 4048
+ 971 4075
= 4076 1166
= 4075 1
+ 748 4040
+ 741 4079
+ 975 4047
+ 971 4081
= 4082 1166
spec 3984 946 3991
refl 4080
law 4085
subst 4083 4079 3938 4084 4086
spec 3998 4040 3999
subst 4078 4080 3939 4087 4088
refl 4074
law 4090
subst 4077 4073 3939 4089 4091
spec 3998 4041 3999
subst 4072 4074 3940 4092 4093
refl 4068
law 4095
subst 4071 4067 3940 4094 4096
spec 4012 4042 4013
subst 4066 4068 3941 4097 4098
refl 4062
law 4100
subst 4065 4061 3941 4099 4101
spec 4021 4043 4022
subst 4060 4062 3942 4102 4103
refl 4056
law 4105
subst 4059 4055 3942 4104 4106
spec 4030 4044 4031
subst 4054 4056 3943 4107 4108
+ 3834 3879
+ 748 4110
+ 3884 3929
+ 975 4112
= 4113 1419
= 4112 1
+ 756 933
+ 756 4116
+ 754 4117
+ 754 4118
+ 754 4119
+ 754 4120
+ 752 4121
+ 752 4122
+ 750 4123
+ 750 4124
+ 748 4125
+ 748 4126
+ 744 4127
+ 741 4128
+ 741 4129
+ 738 4130
+ 735 4131
+ 732 4132
+ 758 4133
+ 981 1038
+ 981 4135
+ 979 4136
+ 979 4137
+ 979 4138
+ 979 4139
+ 977 4140
+ 977 4141
+ 976 4142
+ 976 4143
+ 975 4144
+ 975 4145
+ 973 4146
+ 971 4147
+ 971 4148
+ 762 4149
+ 760 4150
+ 969 4151
+ 982 4152
= 4153 1
+ 758 4132
+ 732 4155
+ 982 4151
+ 969 4157
= 4158 1139
= 4157 1
+ 758 4131
+ 735 4161
+ 982 4150
+ 760 4163
= 4164 1152
= 4163 1
+ 758 4130
+ 738 4167
+ 982 4149
+ 762 4169
= 4170 1159
= 4169 1
+ 758 4129
+ 741 4173
+ 982 4148
+ 971 4175
= 4176 1166
= 4175 1
+ 758 4128
+ 741 4179
+ 982 4147
+ 971 4181
= 4182 1166
= 4181 1
+ 758 4127
+ 744 4185
+ 982 4146
+ 973 4187
= 4188 1174
= 4187 1
+ 758 4126
+ 748 4191
+ 982 4145
+ 975 4193
= 4194 1419
= 4193 1
+ 758 4125
+ 748 4197
+ 982 4144
+ 975 4199
= 4200 1419
= 4199 1
+ 758 4124
+ 750 4203
+ 982 4143
+ 976 4205
= 4206 1444
= 4205 1
+ 758 4123
+ 750 4209
+ 982 4142
+ 976 4211
= 4212 1444
= 4211 1
+ 758 4122
+ 752 4215
+ 982 4141
+ 977 4217
= 4218 1457
= 4217 1
+ 758 4121
+ 752 4221
+ 982 4140
+ 977 4223
= 4224 1457
= 4223 1
+ 758 4120
+ 754 4227
+ 982 4139
+ 979 4229
= 4230 1470
= 4229 1
+ 758 4119
+ 754 4233
+ 982 4138
+ 979 4235
= 4236 1470
= 4235 1
+ 758 4118
+ 754 4239
+ 982 4137
+ 979 4241
= 4242 1470
= 4241 1
+ 758 4117
+ 754 4245
+ 982 4136
+ 979 4247
= 4248 1470
= 4247 1
+ 758 4116
+ 756 4251
+ 982 4135
+ 981 4253
= 4254 1495
+ 982 1495
+ 981 1840
= 4256 4257
+ 791 8
+ 791 1
+ 5 4260
= 4259 4261
all 4262
spec 34 758 478
spec 4263 756 4264
spec 4258 933 4265
refl 4252
law 4267
subst 4255 4251 935 4266 4268
spec 4258 4116 4265
subst 4250 4252 936 4269 4270
refl 4246
law 4272
subst 4249 4245 936 4271 4273
+ 982 1470
+ 979 1840
= 4275 4276
spec 4263 754 4264
spec 4277 4117 4278
subst 4244 4246 937 4274 4279
refl 4240
law 4281
subst 4243 4239 937 4280 4282
spec 4277 4118 4278
subst 4238 4240 938 4283 4284
refl 4234
law 4286
subst 4237 4233 938 4285 4287
spec 4277 4119 4278
subst 4232 4234 939 4288 4289
refl 4228
law 4291
subst 4231 4227 939 4290 4292
spec 4277 4120 4278
subst 4226 4228 940 4293 4294
refl 4222
law 4296
subst 4225 4221 940 4295 4297
+ 982 1457
+ 977 1840
= 4299 4300
spec 4263 752 4264
spec 4301 4121 4302
subst 4220 4222 941 4298 4303
refl 4216
law 4305
subst 4219 4215 941 4304 4306
spec 4301 4122 4302
subst 4214 4216 942 4307 4308
refl 4210
law 4310
subst 4213 4209 942 4309 4311
+ 982 1444
+ 976 1840
= 4313 4314
spec 4263 750 4264
spec 4315 4123 4316
subst 4208 4210 943 4312 4317
refl 4204
law 4319
subst 4207 4203 943 4318 4320
spec 4315 4124 4316
subst 4202 4204 944 4321 4322
refl 4198
law 4324
subst 4201 4197 944 4323 4325
+ 982 1419
+ 975 1840
= 4327 4328
spec 4263 748 4264
spec 4329 4125 4330
subst 4196 4198 945 4326 4331
refl 4192
law 4333
subst 4195 4191 945 4332 4334
spec 4329 4126 4330
subst 4190 4192 946 4335 4336
refl 4186
law 4338
subst 4189 4185 946 4337 4339
+ 982 1174
+ 973 1840
= 4341 4342
spec 4263 744 4264
spec 4343 4127 4344
subst 4184 4186 4040 4340 4345
refl 4180
law 4347
subst 4183 4179 4040 4346 4348
+ 982 1166
+ 971 1840
= 4350 4351
spec 4263 741 4264
spec 4352 4128 4353
subst 4178 4180 4041 4349 4354
refl 4174
law 4356
subst 4177 4173 4041 4355 4357
spec 4352 4129 4353
subst 4172 4174 4042 4358 4359
refl 4168
law 4361
subst 4171 4167 4042 4360 4362
+ 982 1159
+ 762 1840
= 4364 4365
spec 4263 738 4264
spec 4366 4130 4367
subst 4166 4168 4043 4363 4368
refl 4162
law 4370
subst 4165 4161 4043 4369 4371
+ 982 1152
+ 760 1840
= 4373 4374
spec 4263 735 4264
spec 4375 4131 4376
subst 4160 4162 4044 4372 4377
refl 4156
law 4379
subst 4159 4155 4044 4378 4380
+ 982 1139
+ 969 1840
= 4382 4383
spec 4263 732 4264
spec 4384 4132 4385
subst 4154 4156 4045 4381 4386
+ 3833 3879
+ 758 4388
+ 3883 3929
+ 982 4390
= 4391 1840
= 4390 1
+ 762 926
+ 761 4394
+ 761 4395
+ 760 4396
+ 759 4397
+ 758 4398
+ 756 4399
+ 756 4400
+ 754 4401
+ 754 4402
+ 754 4403
+ 754 4404
+ 752 4405
+ 752 4406
+ 750 4407
+ 750 4408
+ 748 4409
+ 748 4410
+ 744 4411
+ 741 4412
+ 741 4413
+ 738 4414
+ 735 4415
+ 732 4416
+ 766 4417
+ 984 1031
+ 983 4419
+ 983 4420
+ 774 4421
+ 770 4422
+ 982 4423
+ 981 4424
+ 981 4425
+ 979 4426
+ 979 4427
+ 979 4428
+ 979 4429
+ 977 4430
+ 977 4431
+ 976 4432
+ 976 4433
+ 975 4434
+ 975 4435
+ 973 4436
+ 971 4437
+ 971 4438
+ 762 4439
+ 760 4440
+ 969 4441
+ 986 4442
= 4443 1
+ 766 4416
+ 732 4445
+ 986 4441
+ 969 4447
= 4448 1139
= 4447 1
+ 766 4415
+ 735 4451
+ 986 4440
+ 760 4453
= 4454 1152
= 4453 1
+ 766 4414
+ 738 4457
+ 986 4439
+ 762 4459
= 4460 1159
= 4459 1
+ 766 4413
+ 741 4463
+ 986 4438
+ 971 4465
= 4466 1166
= 4465 1
+ 766 4412
+ 741 4469
+ 986 4437
+ 971 4471
= 4472 1166
= 4471 1
+ 766 4411
+ 744 4475
+ 986 4436
+ 973 4477
= 4478 1174
= 4477 1
+ 766 4410
+ 748 4481
+ 986 4435
+ 975 4483
= 4484 1419
= 4483 1
+ 766 4409
+ 748 4487
+ 986 4434
+ 975 4489
= 4490 1419
= 4489 1
+ 766 4408
+ 750 4493
+ 986 4433
+ 976 4495
= 4496 1444
= 4495 1
+ 766 4407
+ 750 4499
+ 986 4432
+ 976 4501
= 4502 1444
= 4501 1
+ 766 4406
+ 752 4505
+ 986 4431
+ 977 4507
= 4508 1457
= 4507 1
+ 766 4405
+ 752 4511
+ 986 4430
+ 977 4513
= 4514 1457
= 4513 1
+ 766 4404
+ 754 4517
+ 986 4429
+ 979 4519
= 4520 1470
= 4519 1
+ 766 4403
+ 754 4523
+ 986 4428
+ 979 4525
= 4526 1470
= 4525 1
+ 766 4402
+ 754 4529
+ 986 4427
+ 979 4531
= 4532 1470
= 4531 1
+ 766 4401
+ 754 4535
+ 986 4426
+ 979 4537
= 4538 1470
= 4537 1
+ 766 4400
+ 756 4541
+ 986 4425
+ 981 4543
= 4544 1495
= 4543 1
+ 766 4399
+ 756 4547
+ 986 4424
+ 981 4549
= 4550 1495
= 4549 1
+ 766 4398
+ 758 4553
+ 986 4423
+ 982 4555
= 4556 1840
= 4555 1
+ 766 4397
+ 759 4559
+ 986 4422
+ 770 4561
= 4562 1853
= 4561 1
+ 766 4396
+ 760 4565
+ 986 4421
+ 774 4567
= 4568 1860
= 4567 1
+ 766 4395
+ 761 4571
+ 986 4420
+ 983 4573
= 4574 1867
= 4573 1
+ 766 4394
+ 761 4577
+ 986 4419
+ 983 4579
= 4580 1867
+ 986 1875
+ 984 2330
= 4582 4583
* 347 739
* 347 4585
+ 4586 8
+ 4586 1
+ 5 4588
= 4587 4589
all 4590
spec 34 766 478
spec 4591 762 4592
spec 4584 926 4593
refl 4578
law 4595
subst 4581 4577 928 4594 4596
+ 986 1867
+ 983 2330
= 4598 4599
spec 4591 761 4592
spec 4600 4394 4601
subst 4576 4578 929 4597 4602
refl 4572
law 4604
subst 4575 4571 929 4603 4605
spec 4600 4395 4601
subst 4570 4572 930 4606 4607
refl 4566
law 4609
subst 4569 4565 930 4608 4610
+ 986 1860
+ 774 2330
= 4612 4613
spec 4591 760 4592
spec 4614 4396 4615
subst 4564 4566 931 4611 4616
refl 4560
law 4618
subst 4563 4559 931 4617 4619
+ 986 1853
+ 770 2330
= 4621 4622
spec 4591 759 4592
spec 4623 4397 4624
subst 4558 4560 932 4620 4625
refl 4554
law 4627
subst 4557 4553 932 4626 4628
+ 986 1840
+ 982 2330
= 4630 4631
spec 4591 758 4592
spec 4632 4398 4633
subst 4552 4554 933 4629 4634
refl 4548
law 4636
subst 4551 4547 933 4635 4637
+ 986 1495
+ 981 2330
= 4639 4640
spec 4591 756 4592
spec 4641 4399 4642
subst 4546 4548 4116 4638 4643
refl 4542
law 4645
subst 4545 4541 4116 4644 4646
spec 4641 4400 4642
subst 4540 4542 4117 4647 4648
refl 4536
law 4650
subst 4539 4535 4117 4649 4651
+ 986 1470
+ 979 2330
= 4653 4654
spec 4591 754 4592
spec 4655 4401 4656
subst 4534 4536 4118 4652 4657
refl 4530
law 4659
subst 4533 4529 4118 4658 4660
spec 4655 4402 4656
subst 4528 4530 4119 4661 4662
refl 4524
law 4664
subst 4527 4523 4119 4663 4665
spec 4655 4403 4656
subst 4522 4524 4120 4666 4667
refl 4518
law 4669
subst 4521 4517 4120 4668 4670
spec 4655 4404 4656
subst 4516 4518 4121 4671 4672
refl 4512
law 4674
subst 4515 4511 4121 4673 4675
+ 986 1457
+ 977 2330
= 4677 4678
spec 4591 752 4592
spec 4679 4405 4680
subst 4510 4512 4122 4676 4681
refl 4506
law 4683
subst 4509 4505 4122 4682 4684
spec 4679 4406 4680
subst 4504 4506 4123 4685 4686
refl 4500
law 4688
subst 4503 4499 4123 4687 4689
+ 986 1444
+ 976 2330
= 4691 4692
spec 4591 750 4592
spec 4693 4407 4694
subst 4498 4500 4124 4690 4695
refl 4494
law 4697
subst 4497 4493 4124 4696 4698
spec 4693 4408 4694
subst 4492 4494 4125 4699 4700
refl 4488
law 4702
subst 4491 4487 4125 4701 4703
+ 986 1419
+ 975 2330
= 4705 4706
spec 4591 748 4592
spec 4707 4409 4708
subst 4486 4488 4126 4704 4709
refl 4482
law 4711
subst 4485 4481 4126 4710 4712
spec 4707 4410 4708
subst 4480 4482 4127 4713 4714
refl 4476
law 4716
subst 4479 4475 4127 4715 4717
+ 986 1174
+ 973 2330
= 4719 4720
spec 4591 744 4592
spec 4721 4411 4722
subst 4474 4476 4128 4718 4723
refl 4470
law 4725
subst 4473 4469 4128 4724 4726
+ 986 1166
+ 971 2330
= 4728 4729
spec 4591 741 4592
spec 4730 4412 4731
subst 4468 4470 4129 4727 4732
refl 4464
law 4734
subst 4467 4463 4129 4733 4735
spec 4730 4413 4731
subst 4462 4464 4130 4736 4737
refl 4458
law 4739
subst 4461 4457 4130 4738 4740
+ 986 1159
+ 762 2330
= 4742 4743
spec 4591 738 4592
spec 4744 4414 4745
subst 4456 4458 4131 4741 4746
refl 4452
law 4748
subst 4455 4451 4131 4747 4749
+ 986 1152
+ 760 2330
= 4751 4752
spec 4591 735 4592
spec 4753 4415 4754
subst 4450 4452 4132 4750 4755
refl 4446
law 4757
subst 4449 4445 4132 4756 4758
+ 986 1139
+ 969 2330
= 4760 4761
spec 4591 732 4592
spec 4762 4416 4763
subst 4444 4446 4133 4759 4764
+ 3832 3879
+ 766 4766
+ 3882 3929
+ 986 4768
= 4769 2330
= 4768 1
+ 774 919
+ 772 4772
+ 772 4773
+ 770 4774
+ 768 4775
+ 766 4776
+ 762 4777
+ 761 4778
+ 761 4779
+ 760 4780
+ 759 4781
+ 758 4782
+ 756 4783
+ 756 4784
+ 754 4785
+ 754 4786
+ 754 4787
+ 754 4788
+ 752 4789
+ 752 4790
+ 750 4791
+ 750 4792
+ 748 4793
+ 748 4794
+ 744 4795
+ 741 4796
+ 741 4797
+ 738 4798
+ 735 4799
+ 732 4800
+ 778 4801
+ 990 1024
+ 988 4803
+ 988 4804
+ 792 4805
+ 790 4806
+ 986 4807
+ 984 4808
+ 983 4809
+ 983 4810
+ 774 4811
+ 770 4812
+ 982 4813
+ 981 4814
+ 981 4815
+ 979 4816
+ 979 4817
+ 979 4818
+ 979 4819
+ 977 4820
+ 977 4821
+ 976 4822
+ 976 4823
+ 975 4824
+ 975 4825
+ 973 4826
+ 971 4827
+ 971 4828
+ 762 4829
+ 760 4830
+ 969 4831
+ 992 4832
= 4833 1
+ 778 4800
+ 732 4835
+ 992 4831
+ 969 4837
= 4838 1139
= 4837 1
+ 778 4799
+ 735 4841
+ 992 4830
+ 760 4843
= 4844 1152
= 4843 1
+ 778 4798
+ 738 4847
+ 992 4829
+ 762 4849
= 4850 1159
= 4849 1
+ 778 4797
+ 741 4853
+ 992 4828
+ 971 4855
= 4856 1166
= 4855 1
+ 778 4796
+ 741 4859
+ 992 4827
+ 971 4861
= 4862 1166
= 4861 1
+ 778 4795
+ 744 4865
+ 992 4826
+ 973 4867
= 4868 1174
= 4867 1
+ 778 4794
+ 748 4871
+ 992 4825
+ 975 4873
= 4874 1419
= 4873 1
+ 778 4793
+ 748 4877
+ 992 4824
+ 975 4879
= 4880 1419
= 4879 1
+ 778 4792
+ 750 4883
+ 992 4823
+ 976 4885
= 4886 1444
= 4885 1
+ 778 4791
+ 750 4889
+ 992 4822
+ 976 4891
= 4892 1444
= 4891 1
+ 778 4790
+ 752 4895
+ 992 4821
+ 977 4897
= 4898 1457
= 4897 1
+ 778 4789
+ 752 4901
+ 992 4820
+ 977 4903
= 4904 1457
= 4903 1
+ 778 4788
+ 754 4907
+ 992 4819
+ 979 4909
= 4910 1470
= 4909 1
+ 778 4787
+ 754 4913
+ 992 4818
+ 979 4915
= 4916 1470
= 4915 1
+ 778 4786
+ 754 4919
+ 992 4817
+ 979 4921
= 4922 1470
= 4921 1
+ 778 4785
+ 754 4925
+ 992 4816
+ 979 4927
= 4928 1470
= 4927 1
+ 778 4784
+ 756 4931
+ 992 4815
+ 981 4933
= 4934 1495
= 4933 1
+ 778 4783
+ 756 4937
+ 992 4814
+ 981 4939
= 4940 1495
= 4939 1
+ 778 4782
+ 758 4943
+ 992 4813
+ 982 4945
= 4946 1840
= 4945 1
+ 778 4781
+ 759 4949
+ 992 4812
+ 770 4951
= 4952 1853
= 4951 1
+ 778 4780
+ 760 4955
+ 992 4811
+ 774 4957
= 4958 1860
= 4957 1
+ 778 4779
+ 761 4961
+ 992 4810
+ 983 4963
= 4964 1867
= 4963 1
+ 778 4778
+ 761 4967
+ 992 4809
+ 983 4969
= 4970 1867
= 4969 1
+ 778 4777
+ 762 4973
+ 992 4808
+ 984 4975
= 4976 1875
= 4975 1
+ 778 4776
+ 766 4979
+ 992 4807
+ 986 4981
= 4982 2330
= 4981 1
+ 778 4775
+ 768 4985
+ 992 4806
+ 790 4987
= 4988 1502
= 4987 1
+ 778 4774
+ 770 4991
+ 992 4805
+ 792 4993
= 4994 2349
= 4993 1
+ 778 4773
+ 772 4997
+ 992 4804
+ 988 4999
= 5000 2356
= 4999 1
+ 778 4772
+ 772 5003
+ 992 4803
+ 988 5005
= 5006 2356
+ 992 2364
+ 990 3298
= 5008 5009
* 346 739
* 347 5011
+ 5012 8
+ 5012 1
+ 5 5014
= 5013 5015
all 5016
spec 34 778 478
spec 5017 774 5018
spec 5010 919 5019
refl 5004
law 5021
subst 5007 5003 921 5020 5022
+ 992 2356
+ 988 3298
= 5024 5025
spec 5017 772 5018
spec 5026 4772 5027
subst 5002 5004 922 5023 5028
refl 4998
law 5030
subst 5001 4997 922 5029 5031
spec 5026 4773 5027
subst 4996 4998 923 5032 5033
refl 4992
law 5035
subst 4995 4991 923 5034 5036
+ 992 2349
+ 792 3298
= 5038 5039
spec 5017 770 5018
spec 5040 4774 5041
subst 4990 4992 924 5037 5042
refl 4986
law 5044
subst 4989 4985 924 5043 5045
+ 992 1502
+ 790 3298
= 5047 5048
spec 5017 768 5018
spec 5049 4775 5050
subst 4984 4986 925 5046 5051
refl 4980
law 5053
subst 4983 4979 925 5052 5054
+ 992 2330
+ 986 3298
= 5056 5057
spec 5017 766 5018
spec 5058 4776 5059
subst 4978 4980 926 5055 5060
refl 4974
law 5062
subst 4977 4973 926 5061 5063
+ 992 1875
+ 984 3298
= 5065 5066
spec 5017 762 5018
spec 5067 4777 5068
subst 4972 4974 4394 5064 5069
refl 4968
law 5071
subst 4971 4967 4394 5070 5072
+ 992 1867
+ 983 3298
= 5074 5075
spec 5017 761 5018
spec 5076 4778 5077
subst 4966 4968 4395 5073 5078
refl 4962
law 5080
subst 4965 4961 4395 5079 5081
spec 5076 4779 5077
subst 4960 4962 4396 5082 5083
refl 4956
law 5085
subst 4959 4955 4396 5084 5086
+ 992 1860
+ 774 3298
= 5088 5089
spec 5017 760 5018
spec 5090 4780 5091
subst 4954 4956 4397 5087 5092
refl 4950
law 5094
subst 4953 4949 4397 5093 5095
+ 992 1853
+ 770 3298
= 5097 5098
spec 5017 759 5018
spec 5099 4781 5100
subst 4948 4950 4398 5096 5101
refl 4944
law 5103
subst 4947 4943 4398 5102 5104
+ 992 1840
+ 982 3298
= 5106 5107
spec 5017 758 5018
spec 5108 4782 5109
subst 4942 4944 4399 5105 5110
refl 4938
law 5112
subst 4941 4937 4399 5111 5113
+ 992 1495
+ 981 3298
= 5115 5116
spec 5017 756 5018
spec 5117 4783 5118
subst 4936 4938 4400 5114 5119
refl 4932
law 5121
subst 4935 4931 4400 5120 5122
spec 5117 4784 5118
subst 4930 4932 4401 5123 5124
refl 4926
law 5126
subst 4929 4925 4401 5125 5127
+ 992 1470
+ 979 3298
= 5129 5130
spec 5017 754 5018
spec 5131 4785 5132
subst 4924 4926 4402 5128 5133
refl 4920
law 5135
subst 4923 4919 4402 5134 5136
spec 5131 4786 5132
subst 4918 4920 4403 5137 5138
refl 4914
law 5140
subst 4917 4913 4403 5139 5141
spec 5131 4787 5132
subst 4912 4914 4404 5142 5143
refl 4908
law 5145
subst 4911 4907 4404 5144 5146
spec 5131 4788 5132
subst 4906 4908 4405 5147 5148
refl 4902
law 5150
subst 4905 4901 4405 5149 5151
+ 992 1457
+ 977 3298
= 5153 5154
spec 5017 752 5018
spec 5155 4789 5156
subst 4900 4902 4406 5152 5157
refl 4896
law 5159
subst 4899 4895 4406 5158 5160
spec 5155 4790 5156
subst 4894 4896 4407 5161 5162
refl 4890
law 5164
subst 4893 4889 4407 5163 5165
+ 992 1444
+ 976 3298
= 5167 5168
spec 5017 750 5018
spec 5169 4791 5170
subst 4888 4890 4408 5166 5171
refl 4884
law 5173
subst 4887 4883 4408 5172 5174
spec 5169 4792 5170
subst 4882 4884 4409 5175 5176
refl 4878
law 5178
subst 4881 4877 4409 5177 5179
+ 992 1419
+ 975 3298
= 5181 5182
spec 5017 748 5018
spec 5183 4793 5184
subst 4876 4878 4410 5180 5185
refl 4872
law 5187
subst 4875 4871 4410 5186 5188
spec 5183 4794 5184
subst 4870 4872 4411 5189 5190
refl 4866
law 5192
subst 4869 4865 4411 5191 5193
+ 992 1174
+ 973 3298
= 5195 5196
spec 5017 744 5018
spec 5197 4795 5198
subst 4864 4866 4412 5194 5199
refl 4860
law 5201
subst 4863 4859 4412 5200 5202
+ 992 1166
+ 971 3298
= 5204 5205
spec 5017 741 5018
spec 5206 4796 5207
subst 4858 4860 4413 5203 5208
refl 4854
law 5210
subst 4857 4853 4413 5209 5211
spec 5206 4797 5207
subst 4852 4854 4414 5212 5213
refl 4848
law 5215
subst 4851 4847 4414 5214 5216
+ 992 1159
+ 762 3298
= 5218 5219
spec 5017 738 5018
spec 5220 4798 5221
subst 4846 4848 4415 5217 5222
refl 4842
law 5224
subst 4845 4841 4415 5223 5225
+ 992 1152
+ 760 3298
= 5227 5228
spec 5017 735 5018
spec 5229 4799 5230
subst 4840 4842 4416 5226 5231
refl 4836
law 5233
subst 4839 4835 4416 5232 5234
+ 992 1139
+ 969 3298
= 5236 5237
spec 5017 732 5018
spec 5238 4800 5239
subst 4834 4836 4417 5235 5240
+ 3831 3879
+ 778 5242
+ 3881 3929
+ 992 5244
= 5245 3298
= 5244 1
+ 774 918
+ 772 5248
+ 772 5249
+ 770 5250
+ 768 5251
+ 766 5252
+ 762 5253
+ 761 5254
+ 761 5255
+ 760 5256
+ 759 5257
+ 758 5258
+ 756 5259
+ 756 5260
+ 754 5261
+ 754 5262
+ 754 5263
+ 754 5264
+ 752 5265
+ 752 5266
+ 750 5267
+ 750 5268
+ 748 5269
+ 748 5270
+ 744 5271
+ 741 5272
+ 741 5273
+ 738 5274
+ 735 5275
+ 732 5276
+ 778 5277
+ 990 1023
+ 988 5279
+ 988 5280
+ 792 5281
+ 790 5282
+ 986 5283
+ 984 5284
+ 983 5285
+ 983 5286
+ 774 5287
+ 770 5288
+ 982 5289
+ 981 5290
+ 981 5291
+ 979 5292
+ 979 5293
+ 979 5294
+ 979 5295
+ 977 5296
+ 977 5297
+ 976 5298
+ 976 5299
+ 975 5300
+ 975 5301
+ 973 5302
+ 971 5303
+ 971 5304
+ 762 5305
+ 760 5306
+ 969 5307
+ 992 5308
= 5309 1
+ 778 5276
+ 732 5311
+ 992 5307
+ 969 5313
= 5314 1139
= 5313 1
+ 778 5275
+ 735 5317
+ 992 5306
+ 760 5319
= 5320 1152
= 5319 1
+ 778 5274
+ 738 5323
+ 992 5305
+ 762 5325
= 5326 1159
= 5325 1
+ 778 5273
+ 741 5329
+ 992 5304
+ 971 5331
= 5332 1166
= 5331 1
+ 778 5272
+ 741 5335
+ 992 5303
+ 971 5337
= 5338 1166
= 5337 1
+ 778 5271
+ 744 5341
+ 992 5302
+ 973 5343
= 5344 1174
= 5343 1
+ 778 5270
+ 748 5347
+ 992 5301
+ 975 5349
= 5350 1419
= 5349 1
+ 778 5269
+ 748 5353
+ 992 5300
+ 975 5355
= 5356 1419
= 5355 1
+ 778 5268
+ 750 5359
+ 992 5299
+ 976 5361
= 5362 1444
= 5361 1
+ 778 5267
+ 750 5365
+ 992 5298
+ 976 5367
= 5368 1444
= 5367 1
+ 778 5266
+ 752 5371
+ 992 5297
+ 977 5373
= 5374 1457
= 5373 1
+ 778 5265
+ 752 5377
+ 992 5296
+ 977 5379
= 5380 1457
= 5379 1
+ 778 5264
+ 754 5383
+ 992 5295
+ 979 5385
= 5386 1470
= 5385 1
+ 778 5263
+ 754 5389
+ 992 5294
+ 979 5391
= 5392 1470
= 5391 1
+ 778 5262
+ 754 5395
+ 992 5293
+ 979 5397
= 5398 1470
= 5397 1
+ 778 5261
+ 754 5401
+ 992 5292
+ 979 5403
= 5404 1470
= 5403 1
+ 778 5260
+ 756 5407
+ 992 5291
+ 981 5409
= 5410 1495
= 5409 1
+ 778 5259
+ 756 5413
+ 992 5290
+ 981 5415
= 5416 1495
= 5415 1
+ 778 5258
+ 758 5419
+ 992 5289
+ 982 5421
= 5422 1840
= 5421 1
+ 778 5257
+ 759 5425
+ 992 5288
+ 770 5427
= 5428 1853
= 5427 1
+ 778 5256
+ 760 5431
+ 992 5287
+ 774 5433
= 5434 1860
= 5433 1
+ 778 5255
+ 761 5437
+ 992 5286
+ 983 5439
= 5440 1867
= 5439 1
+ 778 5254
+ 761 5443
+ 992 5285
+ 983 5445
= 5446 1867
= 5445 1
+ 778 5253
+ 762 5449
+ 992 5284
+ 984 5451
= 5452 1875
= 5451 1
+ 778 5252
+ 766 5455
+ 992 5283
+ 986 5457
= 5458 2330
= 5457 1
+ 778 5251
+ 768 5461
+ 992 5282
+ 790 5463
= 5464 1502
= 5463 1
+ 778 5250
+ 770 5467
+ 992 5281
+ 792 5469
= 5470 2349
= 5469 1
+ 778 5249
+ 772 5473
+ 992 5280
+ 988 5475
= 5476 2356
= 5475 1
+ 778 5248
+ 772 5479
+ 992 5279
+ 988 5481
= 5482 2356
spec 5010 918 5019
refl 5480
law 5485
subst 5483 5479 4772 5484 5486
spec 5026 5248 5027
subst 5478 5480 4773 5487 5488
refl 5474
law 5490
subst 5477 5473 4773 5489 5491
spec 5026 5249 5027
subst 5472 5474 4774 5492 5493
refl 5468
law 5495
subst 5471 5467 4774 5494 5496
spec 5040 5250 5041
subst 5466 5468 4775 5497 5498
refl 5462
law 5500
subst 5465 5461 4775 5499 5501
spec 5049 5251 5050
subst 5460 5462 4776 5502 5503
refl 5456
law 5505
subst 5459 5455 4776 5504 5506
spec 5058 5252 5059
subst 5454 5456 4777 5507 5508
refl 5450
law 5510
subst 5453 5449 4777 5509 5511
spec 5067 5253 5068
subst 5448 5450 4778 5512 5513
refl 5444
law 5515
subst 5447 5443 4778 5514 5516
spec 5076 5254 5077
subst 5442 5444 4779 5517 5518
refl 5438
law 5520
subst 5441 5437 4779 5519 5521
spec 5076 5255 5077
subst 5436 5438 4780 5522 5523
refl 5432
law 5525
subst 5435 5431 4780 5524 5526
spec 5090 5256 5091
subst 5430 5432 4781 5527 5528
refl 5426
law 5530
subst 5429 5425 4781 5529 5531
spec 5099 5257 5100
subst 5424 5426 4782 5532 5533
refl 5420
law 5535
subst 5423 5419 4782 5534 5536
spec 5108 5258 5109
subst 5418 5420 4783 5537 5538
refl 5414
law 5540
subst 5417 5413 4783 5539 5541
spec 5117 5259 5118
subst 5412 5414 4784 5542 5543
refl 5408
law 5545
subst 5411 5407 4784 5544 5546
spec 5117 5260 5118
subst 5406 5408 4785 5547 5548
refl 5402
law 5550
subst 5405 5401 4785 5549 5551
spec 5131 5261 5132
subst 5400 5402 4786 5552 5553
refl 5396
law 5555
subst 5399 5395 4786 5554 5556
spec 5131 5262 5132
subst 5394 5396 4787 5557 5558
refl 5390
law 5560
subst 5393 5389 4787 5559 5561
spec 5131 5263 5132
subst 5388 5390 4788 5562 5563
refl 5384
law 5565
subst 5387 5383 4788 5564 5566
spec 5131 5264 5132
subst 5382 5384 4789 5567 5568
refl 5378
law 5570
subst 5381 5377 4789 5569 5571
spec 5155 5265 5156
subst 5376 5378 4790 5572 5573
refl 5372
law 5575
subst 5375 5371 4790 5574 5576
spec 5155 5266 5156
subst 5370 5372 4791 5577 5578
refl 5366
law 5580
subst 5369 5365 4791 5579 5581
spec 5169 5267 5170
subst 5364 5366 4792 5582 5583
refl 5360
law 5585
subst 5363 5359 4792 5584 5586
spec 5169 5268 5170
subst 5358 5360 4793 5587 5588
refl 5354
law 5590
subst 5357 5353 4793 5589 5591
spec 5183 5269 5184
subst 5352 5354 4794 5592 5593
refl 5348
law 5595
subst 5351 5347 4794 5594 5596
spec 5183 5270 5184
subst 5346 5348 4795 5597 5598
refl 5342
law 5600
subst 5345 5341 4795 5599 5601
spec 5197 5271 5198
subst 5340 5342 4796 5602 5603
refl 5336
law 5605
subst 5339 5335 4796 5604 5606
spec 5206 5272 5207
subst 5334 5336 4797 5607 5608
refl 5330
law 5610
subst 5333 5329 4797 5609 5611
spec 5206 5273 5207
subst 5328 5330 4798 5612 5613
refl 5324
law 5615
subst 5327 5323 4798 5614 5616
spec 5220 5274 5221
subst 5322 5324 4799 5617 5618
refl 5318
law 5620
subst 5321 5317 4799 5619 5621
spec 5229 5275 5230
subst 5316 5318 4800 5622 5623
refl 5312
law 5625
subst 5315 5311 4800 5624 5626
spec 5238 5276 5239
subst 5310 5312 4801 5627 5628
+ 788 3879
+ 778 5630
+ 1001 3929
+ 992 5632
= 5633 3298
= 5632 1
+ 788 3878
+ 732 5636
+ 1001 3928
+ 969 5638
= 5639 1139
= 5638 1
+ 788 3877
+ 735 5642
+ 1001 3927
+ 760 5644
= 5645 1152
= 5644 1
+ 788 3876
+ 738 5648
+ 1001 3926
+ 762 5650
= 5651 1159
= 5650 1
+ 788 3875
+ 741 5654
+ 1001 3925
+ 971 5656
= 5657 1166
= 5656 1
+ 788 3874
+ 741 5660
+ 1001 3924
+ 971 5662
= 5663 1166
= 5662 1
+ 788 3873
+ 744 5666
+ 1001 3923
+ 973 5668
= 5669 1174
= 5668 1
+ 788 3872
+ 748 5672
+ 1001 3922
+ 975 5674
= 5675 1419
= 5674 1
+ 788 3871
+ 748 5678
+ 1001 3921
+ 975 5680
= 5681 1419
= 5680 1
+ 788 3870
+ 750 5684
+ 1001 3920
+ 976 5686
= 5687 1444
= 5686 1
+ 788 3869
+ 750 5690
+ 1001 3919
+ 976 5692
= 5693 1444
= 5692 1
+ 788 3868
+ 752 5696
+ 1001 3918
+ 977 5698
= 5699 1457
= 5698 1
+ 788 3867
+ 752 5702
+ 1001 3917
+ 977 5704
= 5705 1457
= 5704 1
+ 788 3866
+ 754 5708
+ 1001 3916
+ 979 5710
= 5711 1470
= 5710 1
+ 788 3865
+ 754 5714
+ 1001 3915
+ 979 5716
= 5717 1470
= 5716 1
+ 788 3864
+ 754 5720
+ 1001 3914
+ 979 5722
= 5723 1470
= 5722 1
+ 788 3863
+ 754 5726
+ 1001 3913
+ 979 5728
= 5729 1470
= 5728 1
+ 788 3862
+ 756 5732
+ 1001 3912
+ 981 5734
= 5735 1495
= 5734 1
+ 788 3861
+ 756 5738
+ 1001 3911
+ 981 5740
= 5741 1495
= 5740 1
+ 788 3860
+ 758 5744
+ 1001 3910
+ 982 5746
= 5747 1840
= 5746 1
+ 788 3859
+ 759 5750
+ 1001 3909
+ 770 5752
= 5753 1853
= 5752 1
+ 788 3858
+ 760 5756
+ 1001 3908
+ 774 5758
= 5759 1860
= 5758 1
+ 788 3857
+ 761 5762
+ 1001 3907
+ 983 5764
= 5765 1867
= 5764 1
+ 788 3856
+ 761 5768
+ 1001 3906
+ 983 5770
= 5771 1867
= 5770 1
+ 788 3855
+ 762 5774
+ 1001 3905
+ 984 5776
= 5777 1875
= 5776 1
+ 788 3854
+ 766 5780
+ 1001 3904
+ 986 5782
= 5783 2330
= 5782 1
+ 788 3853
+ 768 5786
+ 1001 3903
+ 790 5788
= 5789 1502
= 5788 1
+ 788 3852
+ 770 5792
+ 1001 3902
+ 792 5794
= 5795 2349
= 5794 1
+ 788 3851
+ 772 5798
+ 1001 3901
+ 988 5800
= 5801 2356
= 5800 1
+ 788 3850
+ 772 5804
+ 1001 3900
+ 988 5806
= 5807 2356
= 5806 1
+ 788 3849
+ 774 5810
+ 1001 3899
+ 990 5812
= 5813 2364
= 5812 1
+ 788 3848
+ 778 5816
+ 1001 3898
+ 992 5818
= 5819 3298
= 5818 1
+ 788 3847
+ 778 5822
+ 1001 3897
+ 992 5824
= 5825 3298
= 5824 1
+ 788 3846
+ 780 5828
+ 1001 3896
+ 994 5830
= 5831 3323
= 5830 1
+ 788 3845
+ 780 5834
+ 1001 3895
+ 994 5836
= 5837 3323
= 5836 1
+ 788 3844
+ 782 5840
+ 1001 3894
+ 996 5842
= 5843 3336
= 5842 1
+ 788 3843
+ 782 5846
+ 1001 3893
+ 996 5848
= 5849 3336
= 5848 1
+ 788 3842
+ 784 5852
+ 1001 3892
+ 998 5854
= 5855 3349
= 5854 1
+ 788 3841
+ 784 5858
+ 1001 3891
+ 998 5860
= 5861 3349
= 5860 1
+ 788 3840
+ 784 5864
+ 1001 3890
+ 998 5866
= 5867 3349
= 5866 1
+ 788 3839
+ 784 5870
+ 1001 3889
+ 998 5872
= 5873 3349
= 5872 1
+ 788 3838
+ 786 5876
+ 1001 3888
+ 1000 5878
= 5879 3374
+ 1001 3374
+ 1001 1
+ 1000 5882
= 5881 5883
* 346 5011
+ 5885 8
+ 5885 1
+ 5 5887
= 5886 5888
all 5889
spec 34 788 478
spec 5890 786 5891
spec 5884 797 5892
refl 5877
law 5894
subst 5880 5876 907 5893 5895
spec 5884 3838 5892
subst 5875 5877 908 5896 5897
refl 5871
law 5899
subst 5874 5870 908 5898 5900
+ 1001 3349
+ 998 5882
= 5902 5903
spec 5890 784 5891
spec 5904 3839 5905
subst 5869 5871 909 5901 5906
refl 5865
law 5908
subst 5868 5864 909 5907 5909
spec 5904 3840 5905
subst 5863 5865 910 5910 5911
refl 5859
law 5913
subst 5862 5858 910 5912 5914
spec 5904 3841 5905
subst 5857 5859 911 5915 5916
refl 5853
law 5918
subst 5856 5852 911 5917 5919
spec 5904 3842 5905
subst 5851 5853 912 5920 5921
refl 5847
law 5923
subst 5850 5846 912 5922 5924
+ 1001 3336
+ 996 5882
= 5926 5927
spec 5890 782 5891
spec 5928 3843 5929
subst 5845 5847 913 5925 5930
refl 5841
law 5932
subst 5844 5840 913 5931 5933
spec 5928 3844 5929
subst 5839 5841 914 5934 5935
refl 5835
law 5937
subst 5838 5834 914 5936 5938
+ 1001 3323
+ 994 5882
= 5940 5941
spec 5890 780 5891
spec 5942 3845 5943
subst 5833 5835 915 5939 5944
refl 5829
law 5946
subst 5832 5828 915 5945 5947
spec 5942 3846 5943
subst 5827 5829 916 5948 5949
refl 5823
law 5951
subst 5826 5822 916 5950 5952
+ 1001 3298
+ 992 5882
= 5954 5955
spec 5890 778 5891
spec 5956 3847 5957
subst 5821 5823 917 5953 5958
refl 5817
law 5960
subst 5820 5816 917 5959 5961
spec 5956 3848 5957
subst 5815 5817 918 5962 5963
refl 5811
law 5965
subst 5814 5810 918 5964 5966
+ 1001 2364
+ 990 5882
= 5968 5969
spec 5890 774 5891
spec 5970 3849 5971
subst 5809 5811 5248 5967 5972
refl 5805
law 5974
subst 5808 5804 5248 5973 5975
+ 1001 2356
+ 988 5882
= 5977 5978
spec 5890 772 5891
spec 5979 3850 5980
subst 5803 5805 5249 5976 5981
refl 5799
law 5983
subst 5802 5798 5249 5982 5984
spec 5979 3851 5980
subst 5797 5799 5250 5985 5986
refl 5793
law 5988
subst 5796 5792 5250 5987 5989
+ 1001 2349
+ 792 5882
= 5991 5992
spec 5890 770 5891
spec 5993 3852 5994
subst 5791 5793 5251 5990 5995
refl 5787
law 5997
subst 5790 5786 5251 5996 5998
+ 1001 1502
+ 790 5882
= 6000 6001
spec 5890 768 5891
spec 6002 3853 6003
subst 5785 5787 5252 5999 6004
refl 5781
law 6006
subst 5784 5780 5252 6005 6007
+ 1001 2330
+ 986 5882
= 6009 6010
spec 5890 766 5891
spec 6011 3854 6012
subst 5779 5781 5253 6008 6013
refl 5775
law 6015
subst 5778 5774 5253 6014 6016
+ 1001 1875
+ 984 5882
= 6018 6019
spec 5890 762 5891
spec 6020 3855 6021
subst 5773 5775 5254 6017 6022
refl 5769
law 6024
subst 5772 5768 5254 6023 6025
+ 1001 1867
+ 983 5882
= 6027 6028
spec 5890 761 5891
spec 6029 3856 6030
subst 5767 5769 5255 6026 6031
refl 5763
law 6033
subst 5766 5762 5255 6032 6034
spec 6029 3857 6030
subst 5761 5763 5256 6035 6036
refl 5757
law 6038
subst 5760 5756 5256 6037 6039
+ 1001 1860
+ 774 5882
= 6041 6042
spec 5890 760 5891
spec 6043 3858 6044
subst 5755 5757 5257 6040 6045
refl 5751
law 6047
subst 5754 5750 5257 6046 6048
+ 1001 1853
+ 770 5882
= 6050 6051
spec 5890 759 5891
spec 6052 3859 6053
subst 5749 5751 5258 6049 6054
refl 5745
law 6056
subst 5748 5744 5258 6055 6057
+ 1001 1840
+ 982 5882
= 6059 6060
spec 5890 758 5891
spec 6061 3860 6062
subst 5743 5745 5259 6058 6063
refl 5739
law 6065
subst 5742 5738 5259 6064 6066
+ 1001 1495
+ 981 5882
= 6068 6069
spec 5890 756 5891
spec 6070 3861 6071
subst 5737 5739 5260 6067 6072
refl 5733
law 6074
subst 5736 5732 5260 6073 6075
spec 6070 3862 6071
subst 5731 5733 5261 6076 6077
refl 5727
law 6079
subst 5730 5726 5261 6078 6080
+ 1001 1470
+ 979 5882
= 6082 6083
spec 5890 754 5891
spec 6084 3863 6085
subst 5725 5727 5262 6081 6086
refl 5721
law 6088
subst 5724 5720 5262 6087 6089
spec 6084 3864 6085
subst 5719 5721 5263 6090 6091
refl 5715
law 6093
subst 5718 5714 5263 6092 6094
spec 6084 3865 6085
subst 5713 5715 5264 6095 6096
refl 5709
law 6098
subst 5712 5708 5264 6097 6099
spec 6084 3866 6085
subst 5707 5709 5265 6100 6101
refl 5703
law 6103
subst 5706 5702 5265 6102 6104
+ 1001 1457
+ 977 5882
= 6106 6107
spec 5890 752 5891
spec 6108 3867 6109
subst 5701 5703 5266 6105 6110
refl 5697
law 6112
subst 5700 5696 5266 6111 6113
spec 6108 3868 6109
subst 5695 5697 5267 6114 6115
refl 5691
law 6117
subst 5694 5690 5267 6116 6118
+ 1001 1444
+ 976 5882
= 6120 6121
spec 5890 750 5891
spec 6122 3869 6123
subst 5689 5691 5268 6119 6124
refl 5685
law 6126
subst 5688 5684 5268 6125 6127
spec 6122 3870 6123
subst 5683 5685 5269 6128 6129
refl 5679
law 6131
subst 5682 5678 5269 6130 6132
+ 1001 1419
+ 975 5882
= 6134 6135
spec 5890 748 5891
spec 6136 3871 6137
subst 5677 5679 5270 6133 6138
refl 5673
law 6140
subst 5676 5672 5270 6139 6141
spec 6136 3872 6137
subst 5671 5673 5271 6142 6143
refl 5667
law 6145
subst 5670 5666 5271 6144 6146
+ 1001 1174
+ 973 5882
= 6148 6149
spec 5890 744 5891
spec 6150 3873 6151
subst 5665 5667 5272 6147 6152
refl 5661
law 6154
subst 5664 5660 5272 6153 6155
+ 1001 1166
+ 971 5882
= 6157 6158
spec 5890 741 5891
spec 6159 3874 6160
subst 5659 5661 5273 6156 6161
refl 5655
law 6163
subst 5658 5654 5273 6162 6164
spec 6159 3875 6160
subst 5653 5655 5274 6165 6166
refl 5649
law 6168
subst 5652 5648 5274 6167 6169
+ 1001 1159
+ 762 5882
= 6171 6172
spec 5890 738 5891
spec 6173 3876 6174
subst 5647 5649 5275 6170 6175
refl 5643
law 6177
subst 5646 5642 5275 6176 6178
+ 1001 1152
+ 760 5882
= 6180 6181
spec 5890 735 5891
spec 6182 3877 6183
subst 5641 5643 5276 6179 6184
refl 5637
law 6186
subst 5640 5636 5276 6185 6187
+ 1001 1139
+ 969 5882
= 6189 6190
spec 5890 732 5891
spec 6191 3878 6192
subst 5635 5637 5277 6188 6193
refl 5631
law 6195
subst 5634 5630 5277 6194 6196
+ 3881 1
= 6198 5955
+ 5012 5
+ 6200 1
= 6201 5013
all 6202
spec 23 778 478
spec 6203 788 6204
spec 6199 3879 6205
subst 5247 5631 5278 6197 6206
subst 5247 5278 4801 5629 6207
refl 5243
law 6209
subst 5246 5242 4801 6208 6210
+ 3882 1
+ 992 6198
= 6212 6213
spec 6203 3831 6204
spec 6214 3879 6215
subst 4771 5243 4802 6211 6216
subst 4771 4802 4417 5241 6217
refl 4767
law 6219
subst 4770 4766 4417 6218 6220
+ 3883 1
+ 986 6212
= 6222 6223
+ 4586 5
+ 6225 1
= 6226 4587
all 6227
spec 23 766 478
spec 6228 3832 6229
spec 6224 3879 6230
subst 4393 4767 4418 6221 6231
subst 4393 4418 4133 4765 6232
refl 4389
law 6234
subst 4392 4388 4133 6233 6235
+ 3884 1
+ 982 6222
= 6237 6238
+ 791 5
+ 6240 1
= 6241 4259
all 6242
spec 23 758 478
spec 6243 3833 6244
spec 6239 3879 6245
subst 4115 4389 4134 6236 6246
subst 4115 4134 4045 4387 6247
refl 4111
law 6249
subst 4114 4110 4045 6248 6250
+ 3885 1
+ 975 6237
= 6252 6253
+ 784 5
+ 6255 1
= 6256 3985
all 6257
spec 23 748 478
spec 6258 3834 6259
spec 6254 3879 6260
subst 4039 4111 4046 6251 6261
subst 4039 4046 3943 4109 6262
refl 4035
law 6264
subst 4038 4034 3943 6263 6265
+ 3886 1
+ 975 6252
= 6267 6268
spec 6258 3835 6259
spec 6269 3879 6270
subst 3937 4035 3944 6266 6271
subst 3937 3944 954 4033 6272
refl 3933
law 6274
subst 3936 3932 954 6273 6275
+ 3887 1
+ 969 6267
= 6277 6278
+ 772 5
+ 6280 1
+ 772 8
= 6281 6282
all 6283
spec 23 732 478
spec 6284 3836 6285
spec 6279 3879 6286
subst 3931 3933 955 6276 6287
* 730 877
* 862 877
+ 6289 6290
* 879 897
* 886 897
+ 6292 6293
= 6294 1
+ 3837 6290
+ 3887 6293
= 6297 6277
= 6293 1
+ 786 796
+ 786 6300
+ 784 6301
+ 784 6302
+ 784 6303
+ 784 6304
+ 782 6305
+ 782 6306
+ 780 6307
+ 780 6308
+ 774 6309
+ 772 6310
+ 772 6311
+ 770 6312
+ 768 6313
+ 762 6314
+ 761 6315
+ 761 6316
+ 760 6317
+ 759 6318
+ 756 6319
+ 756 6320
+ 754 6321
+ 754 6322
+ 754 6323
+ 754 6324
+ 752 6325
+ 752 6326
+ 750 6327
+ 750 6328
+ 744 6329
+ 741 6330
+ 741 6331
+ 738 6332
+ 735 6333
+ 3837 6334
+ 1000 1009
+ 1000 6336
+ 998 6337
+ 998 6338
+ 998 6339
+ 998 6340
+ 996 6341
+ 996 6342
+ 994 6343
+ 994 6344
+ 990 6345
+ 988 6346
+ 988 6347
+ 792 6348
+ 790 6349
+ 984 6350
+ 983 6351
+ 983 6352
+ 774 6353
+ 770 6354
+ 981 6355
+ 981 6356
+ 979 6357
+ 979 6358
+ 979 6359
+ 979 6360
+ 977 6361
+ 977 6362
+ 976 6363
+ 976 6364
+ 973 6365
+ 971 6366
+ 971 6367
+ 762 6368
+ 760 6369
+ 3887 6370
= 6371 1
+ 3836 6334
+ 732 6373
+ 3886 6370
+ 969 6375
= 6376 1139
= 6375 1
+ 744 3872
+ 741 6379
+ 741 6380
+ 738 6381
+ 735 6382
+ 748 6383
+ 973 3922
+ 971 6385
+ 971 6386
+ 762 6387
+ 760 6388
+ 975 6389
= 6390 1
+ 748 6382
+ 735 6392
+ 975 6388
+ 760 6394
= 6395 1152
= 6394 1
+ 748 6381
+ 738 6398
+ 975 6387
+ 762 6400
= 6401 1159
= 6400 1
+ 748 6380
+ 741 6404
+ 975 6386
+ 971 6406
= 6407 1166
= 6406 1
+ 748 6379
+ 741 6410
+ 975 6385
+ 971 6412
= 6413 1166
spec 3984 3872 3991
refl 6411
law 6416
subst 6414 6410 3874 6415 6417
spec 3998 6379 3999
subst 6409 6411 3875 6418 6419
refl 6405
law 6421
subst 6408 6404 3875 6420 6422
spec 3998 6380 3999
subst 6403 6405 3876 6423 6424
refl 6399
law 6426
subst 6402 6398 3876 6425 6427
spec 4012 6381 4013
subst 6397 6399 3877 6428 6429
refl 6393
law 6431
subst 6396 6392 3877 6430 6432
spec 4021 6382 4022
subst 6391 6393 3878 6433 6434
+ 3835 6334
+ 748 6436
+ 3885 6370
+ 975 6438
= 6439 1419
= 6438 1
+ 744 3871
+ 741 6442
+ 741 6443
+ 738 6444
+ 735 6445
+ 748 6446
+ 973 3921
+ 971 6448
+ 971 6449
+ 762 6450
+ 760 6451
+ 975 6452
= 6453 1
+ 748 6445
+ 735 6455
+ 975 6451
+ 760 6457
= 6458 1152
= 6457 1
+ 748 6444
+ 738 6461
+ 975 6450
+ 762 6463
= 6464 1159
= 6463 1
+ 748 6443
+ 741 6467
+ 975 6449
+ 971 6469
= 6470 1166
= 6469 1
+ 748 6442
+ 741 6473
+ 975 6448
+ 971 6475
= 6476 1166
spec 3984 3871 3991
refl 6474
law 6479
subst 6477 6473 6379 6478 6480
spec 3998 6442 3999
subst 6472 6474 6380 6481 6482
refl 6468
law 6484
subst 6471 6467 6380 6483 6485
spec 3998 6443 3999
subst 6466 6468 6381 6486 6487
refl 6462
law 6489
subst 6465 6461 6381 6488 6490
spec 4012 6444 4013
subst 6460 6462 6382 6491 6492
refl 6456
law 6494
subst 6459 6455 6382 6493 6495
spec 4021 6445 4022
subst 6454 6456 6383 6496 6497
+ 3834 6334
+ 748 6499
+ 3884 6370
+ 975 6501
= 6502 1419
= 6501 1
+ 756 3860
+ 756 6505
+ 754 6506
+ 754 6507
+ 754 6508
+ 754 6509
+ 752 6510
+ 752 6511
+ 750 6512
+ 750 6513
+ 744 6514
+ 741 6515
+ 741 6516
+ 738 6517
+ 735 6518
+ 758 6519
+ 981 3910
+ 981 6521
+ 979 6522
+ 979 6523
+ 979 6524
+ 979 6525
+ 977 6526
+ 977 6527
+ 976 6528
+ 976 6529
+ 973 6530
+ 971 6531
+ 971 6532
+ 762 6533
+ 760 6534
+ 982 6535
= 6536 1
+ 758 6518
+ 735 6538
+ 982 6534
+ 760 6540
= 6541 1152
= 6540 1
+ 758 6517
+ 738 6544
+ 982 6533
+ 762 6546
= 6547 1159
= 6546 1
+ 758 6516
+ 741 6550
+ 982 6532
+ 971 6552
= 6553 1166
= 6552 1
+ 758 6515
+ 741 6556
+ 982 6531
+ 971 6558
= 6559 1166
= 6558 1
+ 758 6514
+ 744 6562
+ 982 6530
+ 973 6564
= 6565 1174
= 6564 1
+ 758 6513
+ 750 6568
+ 982 6529
+ 976 6570
= 6571 1444
= 6570 1
+ 758 6512
+ 750 6574
+ 982 6528
+ 976 6576
= 6577 1444
= 6576 1
+ 758 6511
+ 752 6580
+ 982 6527
+ 977 6582
= 6583 1457
= 6582 1
+ 758 6510
+ 752 6586
+ 982 6526
+ 977 6588
= 6589 1457
= 6588 1
+ 758 6509
+ 754 6592
+ 982 6525
+ 979 6594
= 6595 1470
= 6594 1
+ 758 6508
+ 754 6598
+ 982 6524
+ 979 6600
= 6601 1470
= 6600 1
+ 758 6507
+ 754 6604
+ 982 6523
+ 979 6606
= 6607 1470
= 6606 1
+ 758 6506
+ 754 6610
+ 982 6522
+ 979 6612
= 6613 1470
= 6612 1
+ 758 6505
+ 756 6616
+ 982 6521
+ 981 6618
= 6619 1495
spec 4258 3860 4265
refl 6617
law 6622
subst 6620 6616 3862 6621 6623
spec 4258 6505 4265
subst 6615 6617 3863 6624 6625
refl 6611
law 6627
subst 6614 6610 3863 6626 6628
spec 4277 6506 4278
subst 6609 6611 3864 6629 6630
refl 6605
law 6632
subst 6608 6604 3864 6631 6633
spec 4277 6507 4278
subst 6603 6605 3865 6634 6635
refl 6599
law 6637
subst 6602 6598 3865 6636 6638
spec 4277 6508 4278
subst 6597 6599 3866 6639 6640
refl 6593
law 6642
subst 6596 6592 3866 6641 6643
spec 4277 6509 4278
subst 6591 6593 3867 6644 6645
refl 6587
law 6647
subst 6590 6586 3867 6646 6648
spec 4301 6510 4302
subst 6585 6587 3868 6649 6650
refl 6581
law 6652
subst 6584 6580 3868 6651 6653
spec 4301 6511 4302
subst 6579 6581 3869 6654 6655
refl 6575
law 6657
subst 6578 6574 3869 6656 6658
spec 4315 6512 4316
subst 6573 6575 3870 6659 6660
refl 6569
law 6662
subst 6572 6568 3870 6661 6663
spec 4315 6513 4316
subst 6567 6569 3871 6664 6665
refl 6563
law 6667
subst 6566 6562 3871 6666 6668
spec 4343 6514 4344
subst 6561 6563 6442 6669 6670
refl 6557
law 6672
subst 6560 6556 6442 6671 6673
spec 4352 6515 4353
subst 6555 6557 6443 6674 6675
refl 6551
law 6677
subst 6554 6550 6443 6676 6678
spec 4352 6516 4353
subst 6549 6551 6444 6679 6680
refl 6545
law 6682
subst 6548 6544 6444 6681 6683
spec 4366 6517 4367
subst 6543 6545 6445 6684 6685
refl 6539
law 6687
subst 6542 6538 6445 6686 6688
spec 4375 6518 4376
subst 6537 6539 6446 6689 6690
+ 3833 6334
+ 758 6692
+ 3883 6370
+ 982 6694
= 6695 1840
= 6694 1
+ 762 3854
+ 761 6698
+ 761 6699
+ 760 6700
+ 759 6701
+ 756 6702
+ 756 6703
+ 754 6704
+ 754 6705
+ 754 6706
+ 754 6707
+ 752 6708
+ 752 6709
+ 750 6710
+ 750 6711
+ 744 6712
+ 741 6713
+ 741 6714
+ 738 6715
+ 735 6716
+ 766 6717
+ 984 3904
+ 983 6719
+ 983 6720
+ 774 6721
+ 770 6722
+ 981 6723
+ 981 6724
+ 979 6725
+ 979 6726
+ 979 6727
+ 979 6728
+ 977 6729
+ 977 6730
+ 976 6731
+ 976 6732
+ 973 6733
+ 971 6734
+ 971 6735
+ 762 6736
+ 760 6737
+ 986 6738
= 6739 1
+ 766 6716
+ 735 6741
+ 986 6737
+ 760 6743
= 6744 1152
= 6743 1
+ 766 6715
+ 738 6747
+ 986 6736
+ 762 6749
= 6750 1159
= 6749 1
+ 766 6714
+ 741 6753
+ 986 6735
+ 971 6755
= 6756 1166
= 6755 1
+ 766 6713
+ 741 6759
+ 986 6734
+ 971 6761
= 6762 1166
= 6761 1
+ 766 6712
+ 744 6765
+ 986 6733
+ 973 6767
= 6768 1174
= 6767 1
+ 766 6711
+ 750 6771
+ 986 6732
+ 976 6773
= 6774 1444
= 6773 1
+ 766 6710
+ 750 6777
+ 986 6731
+ 976 6779
= 6780 1444
= 6779 1
+ 766 6709
+ 752 6783
+ 986 6730
+ 977 6785
= 6786 1457
= 6785 1
+ 766 6708
+ 752 6789
+ 986 6729
+ 977 6791
= 6792 1457
= 6791 1
+ 766 6707
+ 754 6795
+ 986 6728
+ 979 6797
= 6798 1470
= 6797 1
+ 766 6706
+ 754 6801
+ 986 6727
+ 979 6803
= 6804 1470
= 6803 1
+ 766 6705
+ 754 6807
+ 986 6726
+ 979 6809
= 6810 1470
= 6809 1
+ 766 6704
+ 754 6813
+ 986 6725
+ 979 6815
= 6816 1470
= 6815 1
+ 766 6703
+ 756 6819
+ 986 6724
+ 981 6821
= 6822 1495
= 6821 1
+ 766 6702
+ 756 6825
+ 986 6723
+ 981 6827
= 6828 1495
= 6827 1
+ 766 6701
+ 759 6831
+ 986 6722
+ 770 6833
= 6834 1853
= 6833 1
+ 766 6700
+ 760 6837
+ 986 6721
+ 774 6839
= 6840 1860
= 6839 1
+ 766 6699
+ 761 6843
+ 986 6720
+ 983 6845
= 6846 1867
= 6845 1
+ 766 6698
+ 761 6849
+ 986 6719
+ 983 6851
= 6852 1867
spec 4584 3854 4593
refl 6850
law 6855
subst 6853 6849 3856 6854 6856
spec 4600 6698 4601
subst 6848 6850 3857 6857 6858
refl 6844
law 6860
subst 6847 6843 3857 6859 6861
spec 4600 6699 4601
subst 6842 6844 3858 6862 6863
refl 6838
law 6865
subst 6841 6837 3858 6864 6866
spec 4614 6700 4615
subst 6836 6838 3859 6867 6868
refl 6832
law 6870
subst 6835 6831 3859 6869 6871
spec 4623 6701 4624
subst 6830 6832 3860 6872 6873
refl 6826
law 6875
subst 6829 6825 3860 6874 6876
spec 4641 6702 4642
subst 6824 6826 6505 6877 6878
refl 6820
law 6880
subst 6823 6819 6505 6879 6881
spec 4641 6703 4642
subst 6818 6820 6506 6882 6883
refl 6814
law 6885
subst 6817 6813 6506 6884 6886
spec 4655 6704 4656
subst 6812 6814 6507 6887 6888
refl 6808
law 6890
subst 6811 6807 6507 6889 6891
spec 4655 6705 4656
subst 6806 6808 6508 6892 6893
refl 6802
law 6895
subst 6805 6801 6508 6894 6896
spec 4655 6706 4656
subst 6800 6802 6509 6897 6898
refl 6796
law 6900
subst 6799 6795 6509 6899 6901
spec 4655 6707 4656
subst 6794 6796 6510 6902 6903
refl 6790
law 6905
subst 6793 6789 6510 6904 6906
spec 4679 6708 4680
subst 6788 6790 6511 6907 6908
refl 6784
law 6910
subst 6787 6783 6511 6909 6911
spec 4679 6709 4680
subst 6782 6784 6512 6912 6913
refl 6778
law 6915
subst 6781 6777 6512 6914 6916
spec 4693 6710 4694
subst 6776 6778 6513 6917 6918
refl 6772
law 6920
subst 6775 6771 6513 6919 6921
spec 4693 6711 4694
subst 6770 6772 6514 6922 6923
refl 6766
law 6925
subst 6769 6765 6514 6924 6926
spec 4721 6712 4722
subst 6764 6766 6515 6927 6928
refl 6760
law 6930
subst 6763 6759 6515 6929 6931
spec 4730 6713 4731
subst 6758 6760 6516 6932 6933
refl 6754
law 6935
subst 6757 6753 6516 6934 6936
spec 4730 6714 4731
subst 6752 6754 6517 6937 6938
refl 6748
law 6940
subst 6751 6747 6517 6939 6941
spec 4744 6715 4745
subst 6746 6748 6518 6942 6943
refl 6742
law 6945
subst 6745 6741 6518 6944 6946
spec 4753 6716 4754
subst 6740 6742 6519 6947 6948
+ 3832 6334
+ 766 6950
+ 3882 6370
+ 986 6952
= 6953 2330
= 6952 1
+ 774 3848
+ 772 6956
+ 772 6957
+ 770 6958
+ 768 6959
+ 762 6960
+ 761 6961
+ 761 6962
+ 760 6963
+ 759 6964
+ 756 6965
+ 756 6966
+ 754 6967
+ 754 6968
+ 754 6969
+ 754 6970
+ 752 6971
+ 752 6972
+ 750 6973
+ 750 6974
+ 744 6975
+ 741 6976
+ 741 6977
+ 738 6978
+ 735 6979
+ 778 6980
+ 990 3898
+ 988 6982
+ 988 6983
+ 792 6984
+ 790 6985
+ 984 6986
+ 983 6987
+ 983 6988
+ 774 6989
+ 770 6990
+ 981 6991
+ 981 6992
+ 979 6993
+ 979 6994
+ 979 6995
+ 979 6996
+ 977 6997
+ 977 6998
+ 976 6999
+ 976 7000
+ 973 7001
+ 971 7002
+ 971 7003
+ 762 7004
+ 760 7005
+ 992 7006
= 7007 1
+ 778 6979
+ 735 7009
+ 992 7005
+ 760 7011
= 7012 1152
= 7011 1
+ 778 6978
+ 738 7015
+ 992 7004
+ 762 7017
= 7018 1159
= 7017 1
+ 778 6977
+ 741 7021
+ 992 7003
+ 971 7023
= 7024 1166
= 7023 1
+ 778 6976
+ 741 7027
+ 992 7002
+ 971 7029
= 7030 1166
= 7029 1
+ 778 6975
+ 744 7033
+ 992 7001
+ 973 7035
= 7036 1174
= 7035 1
+ 778 6974
+ 750 7039
+ 992 7000
+ 976 7041
= 7042 1444
= 7041 1
+ 778 6973
+ 750 7045
+ 992 6999
+ 976 7047
= 7048 1444
= 7047 1
+ 778 6972
+ 752 7051
+ 992 6998
+ 977 7053
= 7054 1457
= 7053 1
+ 778 6971
+ 752 7057
+ 992 6997
+ 977 7059
= 7060 1457
= 7059 1
+ 778 6970
+ 754 7063
+ 992 6996
+ 979 7065
= 7066 1470
= 7065 1
+ 778 6969
+ 754 7069
+ 992 6995
+ 979 7071
= 7072 1470
= 7071 1
+ 778 6968
+ 754 7075
+ 992 6994
+ 979 7077
= 7078 1470
= 7077 1
+ 778 6967
+ 754 7081
+ 992 6993
+ 979 7083
= 7084 1470
= 7083 1
+ 778 6966
+ 756 7087
+ 992 6992
+ 981 7089
= 7090 1495
= 7089 1
+ 778 6965
+ 756 7093
+ 992 6991
+ 981 7095
= 7096 1495
= 7095 1
+ 778 6964
+ 759 7099
+ 992 6990
+ 770 7101
= 7102 1853
= 7101 1
+ 778 6963
+ 760 7105
+ 992 6989
+ 774 7107
= 7108 1860
= 7107 1
+ 778 6962
+ 761 7111
+ 992 6988
+ 983 7113
= 7114 1867
= 7113 1
+ 778 6961
+ 761 7117
+ 992 6987
+ 983 7119
= 7120 1867
= 7119 1
+ 778 6960
+ 762 7123
+ 992 6986
+ 984 7125
= 7126 1875
= 7125 1
+ 778 6959
+ 768 7129
+ 992 6985
+ 790 7131
= 7132 1502
= 7131 1
+ 778 6958
+ 770 7135
+ 992 6984
+ 792 7137
= 7138 2349
= 7137 1
+ 778 6957
+ 772 7141
+ 992 6983
+ 988 7143
= 7144 2356
= 7143 1
+ 778 6956
+ 772 7147
+ 992 6982
+ 988 7149
= 7150 2356
spec 5010 3848 5019
refl 7148
law 7153
subst 7151 7147 3850 7152 7154
spec 5026 6956 5027
subst 7146 7148 3851 7155 7156
refl 7142
law 7158
subst 7145 7141 3851 7157 7159
spec 5026 6957 5027
subst 7140 7142 3852 7160 7161
refl 7136
law 7163
subst 7139 7135 3852 7162 7164
spec 5040 6958 5041
subst 7134 7136 3853 7165 7166
refl 7130
law 7168
subst 7133 7129 3853 7167 7169
spec 5049 6959 5050
subst 7128 7130 3854 7170 7171
refl 7124
law 7173
subst 7127 7123 3854 7172 7174
spec 5067 6960 5068
subst 7122 7124 6698 7175 7176
refl 7118
law 7178
subst 7121 7117 6698 7177 7179
spec 5076 6961 5077
subst 7116 7118 6699 7180 7181
refl 7112
law 7183
subst 7115 7111 6699 7182 7184
spec 5076 6962 5077
subst 7110 7112 6700 7185 7186
refl 7106
law 7188
subst 7109 7105 6700 7187 7189
spec 5090 6963 5091
subst 7104 7106 6701 7190 7191
refl 7100
law 7193
subst 7103 7099 6701 7192 7194
spec 5099 6964 5100
subst 7098 7100 6702 7195 7196
refl 7094
law 7198
subst 7097 7093 6702 7197 7199
spec 5117 6965 5118
subst 7092 7094 6703 7200 7201
refl 7088
law 7203
subst 7091 7087 6703 7202 7204
spec 5117 6966 5118
subst 7086 7088 6704 7205 7206
refl 7082
law 7208
subst 7085 7081 6704 7207 7209
spec 5131 6967 5132
subst 7080 7082 6705 7210 7211
refl 7076
law 7213
subst 7079 7075 6705 7212 7214
spec 5131 6968 5132
subst 7074 7076 6706 7215 7216
refl 7070
law 7218
subst 7073 7069 6706 7217 7219
spec 5131 6969 5132
subst 7068 7070 6707 7220 7221
refl 7064
law 7223
subst 7067 7063 6707 7222 7224
spec 5131 6970 5132
subst 7062 7064 6708 7225 7226
refl 7058
law 7228
subst 7061 7057 6708 7227 7229
spec 5155 6971 5156
subst 7056 7058 6709 7230 7231
refl 7052
law 7233
subst 7055 7051 6709 7232 7234
spec 5155 6972 5156
subst 7050 7052 6710 7235 7236
refl 7046
law 7238
subst 7049 7045 6710 7237 7239
spec 5169 6973 5170
subst 7044 7046 6711 7240 7241
refl 7040
law 7243
subst 7043 7039 6711 7242 7244
spec 5169 6974 5170
subst 7038 7040 6712 7245 7246
refl 7034
law 7248
subst 7037 7033 6712 7247 7249
spec 5197 6975 5198
subst 7032 7034 6713 7250 7251
refl 7028
law 7253
subst 7031 7027 6713 7252 7254
spec 5206 6976 5207
subst 7026 7028 6714 7255 7256
refl 7022
law 7258
subst 7025 7021 6714 7257 7259
spec 5206 6977 5207
subst 7020 7022 6715 7260 7261
refl 7016
law 7263
subst 7019 7015 6715 7262 7264
spec 5220 6978 5221
subst 7014 7016 6716 7265 7266
refl 7010
law 7268
subst 7013 7009 6716 7267 7269
spec 5229 6979 5230
subst 7008 7010 6717 7270 7271
+ 3831 6334
+ 778 7273
+ 3881 6370
+ 992 7275
= 7276 3298
= 7275 1
+ 774 3847
+ 772 7279
+ 772 7280
+ 770 7281
+ 768 7282
+ 762 7283
+ 761 7284
+ 761 7285
+ 760 7286
+ 759 7287
+ 756 7288
+ 756 7289
+ 754 7290
+ 754 7291
+ 754 7292
+ 754 7293
+ 752 7294
+ 752 7295
+ 750 7296
+ 750 7297
+ 744 7298
+ 741 7299
+ 741 7300
+ 738 7301
+ 735 7302
+ 778 7303
+ 990 3897
+ 988 7305
+ 988 7306
+ 792 7307
+ 790 7308
+ 984 7309
+ 983 7310
+ 983 7311
+ 774 7312
+ 770 7313
+ 981 7314
+ 981 7315
+ 979 7316
+ 979 7317
+ 979 7318
+ 979 7319
+ 977 7320
+ 977 7321
+ 976 7322
+ 976 7323
+ 973 7324
+ 971 7325
+ 971 7326
+ 762 7327
+ 760 7328
+ 992 7329
= 7330 1
+ 778 7302
+ 735 7332
+ 992 7328
+ 760 7334
= 7335 1152
= 7334 1
+ 778 7301
+ 738 7338
+ 992 7327
+ 762 7340
= 7341 1159
= 7340 1
+ 778 7300
+ 741 7344
+ 992 7326
+ 971 7346
= 7347 1166
= 7346 1
+ 778 7299
+ 741 7350
+ 992 7325
+ 971 7352
= 7353 1166
= 7352 1
+ 778 7298
+ 744 7356
+ 992 7324
+ 973 7358
= 7359 1174
= 7358 1
+ 778 7297
+ 750 7362
+ 992 7323
+ 976 7364
= 7365 1444
= 7364 1
+ 778 7296
+ 750 7368
+ 992 7322
+ 976 7370
= 7371 1444
= 7370 1
+ 778 7295
+ 752 7374
+ 992 7321
+ 977 7376
= 7377 1457
= 7376 1
+ 778 7294
+ 752 7380
+ 992 7320
+ 977 7382
= 7383 1457
= 7382 1
+ 778 7293
+ 754 7386
+ 992 7319
+ 979 7388
= 7389 1470
= 7388 1
+ 778 7292
+ 754 7392
+ 992 7318
+ 979 7394
= 7395 1470
= 7394 1
+ 778 7291
+ 754 7398
+ 992 7317
+ 979 7400
= 7401 1470
= 7400 1
+ 778 7290
+ 754 7404
+ 992 7316
+ 979 7406
= 7407 1470
= 7406 1
+ 778 7289
+ 756 7410
+ 992 7315
+ 981 7412
= 7413 1495
= 7412 1
+ 778 7288
+ 756 7416
+ 992 7314
+ 981 7418
= 7419 1495
= 7418 1
+ 778 7287
+ 759 7422
+ 992 7313
+ 770 7424
= 7425 1853
= 7424 1
+ 778 7286
+ 760 7428
+ 992 7312
+ 774 7430
= 7431 1860
= 7430 1
+ 778 7285
+ 761 7434
+ 992 7311
+ 983 7436
= 7437 1867
= 7436 1
+ 778 7284
+ 761 7440
+ 992 7310
+ 983 7442
= 7443 1867
= 7442 1
+ 778 7283
+ 762 7446
+ 992 7309
+ 984 7448
= 7449 1875
= 7448 1
+ 778 7282
+ 768 7452
+ 992 7308
+ 790 7454
= 7455 1502
= 7454 1
+ 778 7281
+ 770 7458
+ 992 7307
+ 792 7460
= 7461 2349
= 7460 1
+ 778 7280
+ 772 7464
+ 992 7306
+ 988 7466
= 7467 2356
= 7466 1
+ 778 7279
+ 772 7470
+ 992 7305
+ 988 7472
= 7473 2356
spec 5010 3847 5019
refl 7471
law 7476
subst 7474 7470 6956 7475 7477
spec 5026 7279 5027
subst 7469 7471 6957 7478 7479
refl 7465
law 7481
subst 7468 7464 6957 7480 7482
spec 5026 7280 5027
subst 7463 7465 6958 7483 7484
refl 7459
law 7486
subst 7462 7458 6958 7485 7487
spec 5040 7281 5041
subst 7457 7459 6959 7488 7489
refl 7453
law 7491
subst 7456 7452 6959 7490 7492
spec 5049 7282 5050
subst 7451 7453 6960 7493 7494
refl 7447
law 7496
subst 7450 7446 6960 7495 7497
spec 5067 7283 5068
subst 7445 7447 6961 7498 7499
refl 7441
law 7501
subst 7444 7440 6961 7500 7502
spec 5076 7284 5077
subst 7439 7441 6962 7503 7504
refl 7435
law 7506
subst 7438 7434 6962 7505 7507
spec 5076 7285 5077
subst 7433 7435 6963 7508 7509
refl 7429
law 7511
subst 7432 7428 6963 7510 7512
spec 5090 7286 5091
subst 7427 7429 6964 7513 7514
refl 7423
law 7516
subst 7426 7422 6964 7515 7517
spec 5099 7287 5100
subst 7421 7423 6965 7518 7519
refl 7417
law 7521
subst 7420 7416 6965 7520 7522
spec 5117 7288 5118
subst 7415 7417 6966 7523 7524
refl 7411
law 7526
subst 7414 7410 6966 7525 7527
spec 5117 7289 5118
subst 7409 7411 6967 7528 7529
refl 7405
law 7531
subst 7408 7404 6967 7530 7532
spec 5131 7290 5132
subst 7403 7405 6968 7533 7534
refl 7399
law 7536
subst 7402 7398 6968 7535 7537
spec 5131 7291 5132
subst 7397 7399 6969 7538 7539
refl 7393
law 7541
subst 7396 7392 6969 7540 7542
spec 5131 7292 5132
subst 7391 7393 6970 7543 7544
refl 7387
law 7546
subst 7390 7386 6970 7545 7547
spec 5131 7293 5132
subst 7385 7387 6971 7548 7549
refl 7381
law 7551
subst 7384 7380 6971 7550 7552
spec 5155 7294 5156
subst 7379 7381 6972 7553 7554
refl 7375
law 7556
subst 7378 7374 6972 7555 7557
spec 5155 7295 5156
subst 7373 7375 6973 7558 7559
refl 7369
law 7561
subst 7372 7368 6973 7560 7562
spec 5169 7296 5170
subst 7367 7369 6974 7563 7564
refl 7363
law 7566
subst 7366 7362 6974 7565 7567
spec 5169 7297 5170
subst 7361 7363 6975 7568 7569
refl 7357
law 7571
subst 7360 7356 6975 7570 7572
spec 5197 7298 5198
subst 7355 7357 6976 7573 7574
refl 7351
law 7576
subst 7354 7350 6976 7575 7577
spec 5206 7299 5207
subst 7349 7351 6977 7578 7579
refl 7345
law 7581
subst 7348 7344 6977 7580 7582
spec 5206 7300 5207
subst 7343 7345 6978 7583 7584
refl 7339
law 7586
subst 7342 7338 6978 7585 7587
spec 5220 7301 5221
subst 7337 7339 6979 7588 7589
refl 7333
law 7591
subst 7336 7332 6979 7590 7592
spec 5229 7302 5230
subst 7331 7333 6980 7593 7594
+ 788 6334
+ 778 7596
+ 1001 6370
+ 992 7598
= 7599 3298
= 7598 1
+ 788 6333
+ 735 7602
+ 1001 6369
+ 760 7604
= 7605 1152
= 7604 1
+ 788 6332
+ 738 7608
+ 1001 6368
+ 762 7610
= 7611 1159
= 7610 1
+ 788 6331
+ 741 7614
+ 1001 6367
+ 971 7616
= 7617 1166
= 7616 1
+ 788 6330
+ 741 7620
+ 1001 6366
+ 971 7622
= 7623 1166
= 7622 1
+ 788 6329
+ 744 7626
+ 1001 6365
+ 973 7628
= 7629 1174
= 7628 1
+ 788 6328
+ 750 7632
+ 1001 6364
+ 976 7634
= 7635 1444
= 7634 1
+ 788 6327
+ 750 7638
+ 1001 6363
+ 976 7640
= 7641 1444
= 7640 1
+ 788 6326
+ 752 7644
+ 1001 6362
+ 977 7646
= 7647 1457
= 7646 1
+ 788 6325
+ 752 7650
+ 1001 6361
+ 977 7652
= 7653 1457
= 7652 1
+ 788 6324
+ 754 7656
+ 1001 6360
+ 979 7658
= 7659 1470
= 7658 1
+ 788 6323
+ 754 7662
+ 1001 6359
+ 979 7664
= 7665 1470
= 7664 1
+ 788 6322
+ 754 7668
+ 1001 6358
+ 979 7670
= 7671 1470
= 7670 1
+ 788 6321
+ 754 7674
+ 1001 6357
+ 979 7676
= 7677 1470
= 7676 1
+ 788 6320
+ 756 7680
+ 1001 6356
+ 981 7682
= 7683 1495
= 7682 1
+ 788 6319
+ 756 7686
+ 1001 6355
+ 981 7688
= 7689 1495
= 7688 1
+ 788 6318
+ 759 7692
+ 1001 6354
+ 770 7694
= 7695 1853
= 7694 1
+ 788 6317
+ 760 7698
+ 1001 6353
+ 774 7700
= 7701 1860
= 7700 1
+ 788 6316
+ 761 7704
+ 1001 6352
+ 983 7706
= 7707 1867
= 7706 1
+ 788 6315
+ 761 7710
+ 1001 6351
+ 983 7712
= 7713 1867
= 7712 1
+ 788 6314
+ 762 7716
+ 1001 6350
+ 984 7718
= 7719 1875
= 7718 1
+ 788 6313
+ 768 7722
+ 1001 6349
+ 790 7724
= 7725 1502
= 7724 1
+ 788 6312
+ 770 7728
+ 1001 6348
+ 792 7730
= 7731 2349
= 7730 1
+ 788 6311
+ 772 7734
+ 1001 6347
+ 988 7736
= 7737 2356
= 7736 1
+ 788 6310
+ 772 7740
+ 1001 6346
+ 988 7742
= 7743 2356
= 7742 1
+ 788 6309
+ 774 7746
+ 1001 6345
+ 990 7748
= 7749 2364
= 7748 1
+ 788 6308
+ 780 7752
+ 1001 6344
+ 994 7754
= 7755 3323
= 7754 1
+ 788 6307
+ 780 7758
+ 1001 6343
+ 994 7760
= 7761 3323
= 7760 1
+ 788 6306
+ 782 7764
+ 1001 6342
+ 996 7766
= 7767 3336
= 7766 1
+ 788 6305
+ 782 7770
+ 1001 6341
+ 996 7772
= 7773 3336
= 7772 1
+ 788 6304
+ 784 7776
+ 1001 6340
+ 998 7778
= 7779 3349
= 7778 1
+ 788 6303
+ 784 7782
+ 1001 6339
+ 998 7784
= 7785 3349
= 7784 1
+ 788 6302
+ 784 7788
+ 1001 6338
+ 998 7790
= 7791 3349
= 7790 1
+ 788 6301
+ 784 7794
+ 1001 6337
+ 998 7796
= 7797 3349
= 7796 1
+ 788 6300
+ 786 7800
+ 1001 6336
+ 1000 7802
= 7803 3374
spec 5884 796 5892
refl 7801
law 7806
subst 7804 7800 3838 7805 7807
spec 5884 6300 5892
subst 7799 7801 3839 7808 7809
refl 7795
law 7811
subst 7798 7794 3839 7810 7812
spec 5904 6301 5905
subst 7793 7795 3840 7813 7814
refl 7789
law 7816
subst 7792 7788 3840 7815 7817
spec 5904 6302 5905
subst 7787 7789 3841 7818 7819
refl 7783
law 7821
subst 7786 7782 3841 7820 7822
spec 5904 6303 5905
subst 7781 7783 3842 7823 7824
refl 7777
law 7826
subst 7780 7776 3842 7825 7827
spec 5904 6304 5905
subst 7775 7777 3843 7828 7829
refl 7771
law 7831
subst 7774 7770 3843 7830 7832
spec 5928 6305 5929
subst 7769 7771 3844 7833 7834
refl 7765
law 7836
subst 7768 7764 3844 7835 7837
spec 5928 6306 5929
subst 7763 7765 3845 7838 7839
refl 7759
law 7841
subst 7762 7758 3845 7840 7842
spec 5942 6307 5943
subst 7757 7759 3846 7843 7844
refl 7753
law 7846
subst 7756 7752 3846 7845 7847
spec 5942 6308 5943
subst 7751 7753 3847 7848 7849
refl 7747
law 7851
subst 7750 7746 3847 7850 7852
spec 5970 6309 5971
subst 7745 7747 7279 7853 7854
refl 7741
law 7856
subst 7744 7740 7279 7855 7857
spec 5979 6310 5980
subst 7739 7741 7280 7858 7859
refl 7735
law 7861
subst 7738 7734 7280 7860 7862
spec 5979 6311 5980
subst 7733 7735 7281 7863 7864
refl 7729
law 7866
subst 7732 7728 7281 7865 7867
spec 5993 6312 5994
subst 7727 7729 7282 7868 7869
refl 7723
law 7871
subst 7726 7722 7282 7870 7872
spec 6002 6313 6003
subst 7721 7723 7283 7873 7874
refl 7717
law 7876
subst 7720 7716 7283 7875 7877
spec 6020 6314 6021
subst 7715 7717 7284 7878 7879
refl 7711
law 7881
subst 7714 7710 7284 7880 7882
spec 6029 6315 6030
subst 7709 7711 7285 7883 7884
refl 7705
law 7886
subst 7708 7704 7285 7885 7887
spec 6029 6316 6030
subst 7703 7705 7286 7888 7889
refl 7699
law 7891
subst 7702 7698 7286 7890 7892
spec 6043 6317 6044
subst 7697 7699 7287 7893 7894
refl 7693
law 7896
subst 7696 7692 7287 7895 7897
spec 6052 6318 6053
subst 7691 7693 7288 7898 7899
refl 7687
law 7901
subst 7690 7686 7288 7900 7902
spec 6070 6319 6071
subst 7685 7687 7289 7903 7904
refl 7681
law 7906
subst 7684 7680 7289 7905 7907
spec 6070 6320 6071
subst 7679 7681 7290 7908 7909
refl 7675
law 7911
subst 7678 7674 7290 7910 7912
spec 6084 6321 6085
subst 7673 7675 7291 7913 7914
refl 7669
law 7916
subst 7672 7668 7291 7915 7917
spec 6084 6322 6085
subst 7667 7669 7292 7918 7919
refl 7663
law 7921
subst 7666 7662 7292 7920 7922
spec 6084 6323 6085
subst 7661 7663 7293 7923 7924
refl 7657
law 7926
subst 7660 7656 7293 7925 7927
spec 6084 6324 6085
subst 7655 7657 7294 7928 7929
refl 7651
law 7931
subst 7654 7650 7294 7930 7932
spec 6108 6325 6109
subst 7649 7651 7295 7933 7934
refl 7645
law 7936
subst 7648 7644 7295 7935 7937
spec 6108 6326 6109
subst 7643 7645 7296 7938 7939
refl 7639
law 7941
subst 7642 7638 7296 7940 7942
spec 6122 6327 6123
subst 7637 7639 7297 7943 7944
refl 7633
law 7946
subst 7636 7632 7297 7945 7947
spec 6122 6328 6123
subst 7631 7633 7298 7948 7949
refl 7627
law 7951
subst 7630 7626 7298 7950 7952
spec 6150 6329 6151
subst 7625 7627 7299 7953 7954
refl 7621
law 7956
subst 7624 7620 7299 7955 7957
spec 6159 6330 6160
subst 7619 7621 7300 7958 7959
refl 7615
law 7961
subst 7618 7614 7300 7960 7962
spec 6159 6331 6160
subst 7613 7615 7301 7963 7964
refl 7609
law 7966
subst 7612 7608 7301 7965 7967
spec 6173 6332 6174
subst 7607 7609 7302 7968 7969
refl 7603
law 7971
subst 7606 7602 7302 7970 7972
spec 6182 6333 6183
subst 7601 7603 7303 7973 7974
refl 7597
law 7976
subst 7600 7596 7303 7975 7977
spec 6199 6334 6205
subst 7278 7597 7304 7978 7979
subst 7278 7304 6980 7595 7980
refl 7274
law 7982
subst 7277 7273 6980 7981 7983
spec 6214 6334 6215
subst 6955 7274 6981 7984 7985
subst 6955 6981 6717 7272 7986
refl 6951
law 7988
subst 6954 6950 6717 7987 7989
spec 6224 6334 6230
subst 6697 6951 6718 7990 7991
subst 6697 6718 6519 6949 7992
refl 6693
law 7994
subst 6696 6692 6519 7993 7995
spec 6239 6334 6245
subst 6504 6693 6520 7996 7997
subst 6504 6520 6446 6691 7998
refl 6500
law 8000
subst 6503 6499 6446 7999 8001
spec 6254 6334 6260
subst 6441 6500 6447 8002 8003
subst 6441 6447 6383 6498 8004
refl 6437
law 8006
subst 6440 6436 6383 8005 8007
spec 6269 6334 6270
subst 6378 6437 6384 8008 8009
subst 6378 6384 3878 6435 8010
refl 6374
law 8012
subst 6377 6373 3878 8011 8013
spec 6279 6334 6286
subst 6372 6374 3879 8014 8015
* 861 877
+ 6289 8017
* 885 897
+ 6292 8019
= 8020 1
+ 3837 8017
+ 3887 8019
= 8023 6277
= 8019 1
+ 780 789
+ 780 8026
+ 768 8027
+ 759 8028
+ 750 8029
+ 750 8030
+ 735 8031
+ 786 795
+ 786 8033
+ 784 8034
+ 784 8035
+ 784 8036
+ 784 8037
+ 782 8038
+ 782 8039
+ 774 8040
+ 772 8041
+ 772 8042
+ 770 8043
+ 762 8044
+ 761 8045
+ 761 8046
+ 760 8047
+ 756 8048
+ 756 8049
+ 754 8050
+ 754 8051
+ 754 8052
+ 754 8053
+ 752 8054
+ 752 8055
+ 744 8056
+ 741 8057
+ 741 8058
+ 738 8059
+ 8032 8060
+ 994 1002
+ 994 8062
+ 790 8063
+ 770 8064
+ 976 8065
+ 976 8066
+ 760 8067
+ 1000 1008
+ 1000 8069
+ 998 8070
+ 998 8071
+ 998 8072
+ 998 8073
+ 996 8074
+ 996 8075
+ 990 8076
+ 988 8077
+ 988 8078
+ 792 8079
+ 984 8080
+ 983 8081
+ 983 8082
+ 774 8083
+ 981 8084
+ 981 8085
+ 979 8086
+ 979 8087
+ 979 8088
+ 979 8089
+ 977 8090
+ 977 8091
+ 973 8092
+ 971 8093
+ 971 8094
+ 762 8095
+ 8068 8096
= 8097 1
+ 8031 8060
+ 735 8099
+ 8067 8096
+ 760 8101
= 8102 1152
= 8101 1
+ 744 6328
+ 741 8105
+ 741 8106
+ 738 8107
+ 750 8108
+ 973 6364
+ 971 8110
+ 971 8111
+ 762 8112
+ 976 8113
= 8114 1
+ 750 8107
+ 738 8116
+ 976 8112
+ 762 8118
= 8119 1159
= 8118 1
+ 750 8106
+ 741 8122
+ 976 8111
+ 971 8124
= 8125 1166
= 8124 1
+ 750 8105
+ 741 8128
+ 976 8110
+ 971 8130
= 8131 1166
+ 976 1174
+ 973 1444
= 8133 8134
+ 786 8
+ 786 1
+ 5 8137
= 8136 8138
all 8139
spec 34 750 478
spec 8140 744 8141
spec 8135 6328 8142
refl 8129
law 8144
subst 8132 8128 6330 8143 8145
+ 976 1166
+ 971 1444
= 8147 8148
spec 8140 741 8141
spec 8149 8105 8150
subst 8127 8129 6331 8146 8151
refl 8123
law 8153
subst 8126 8122 6331 8152 8154
spec 8149 8106 8150
subst 8121 8123 6332 8155 8156
refl 8117
law 8158
subst 8120 8116 6332 8157 8159
+ 976 1159
+ 762 1444
= 8161 8162
spec 8140 738 8141
spec 8163 8107 8164
subst 8115 8117 6333 8160 8165
+ 8030 8060
+ 750 8167
+ 8066 8096
+ 976 8169
= 8170 1444
= 8169 1
+ 744 6327
+ 741 8173
+ 741 8174
+ 738 8175
+ 750 8176
+ 973 6363
+ 971 8178
+ 971 8179
+ 762 8180
+ 976 8181
= 8182 1
+ 750 8175
+ 738 8184
+ 976 8180
+ 762 8186
= 8187 1159
= 8186 1
+ 750 8174
+ 741 8190
+ 976 8179
+ 971 8192
= 8193 1166
= 8192 1
+ 750 8173
+ 741 8196
+ 976 8178
+ 971 8198
= 8199 1166
spec 8135 6327 8142
refl 8197
law 8202
subst 8200 8196 8105 8201 8203
spec 8149 8173 8150
subst 8195 8197 8106 8204 8205
refl 8191
law 8207
subst 8194 8190 8106 8206 8208
spec 8149 8174 8150
subst 8189 8191 8107 8209 8210
refl 8185
law 8212
subst 8188 8184 8107 8211 8213
spec 8163 8175 8164
subst 8183 8185 8108 8214 8215
+ 8029 8060
+ 750 8217
+ 8065 8096
+ 976 8219
= 8220 1444
= 8219 1
+ 756 6318
+ 756 8223
+ 754 8224
+ 754 8225
+ 754 8226
+ 754 8227
+ 752 8228
+ 752 8229
+ 744 8230
+ 741 8231
+ 741 8232
+ 738 8233
+ 759 8234
+ 981 6354
+ 981 8236
+ 979 8237
+ 979 8238
+ 979 8239
+ 979 8240
+ 977 8241
+ 977 8242
+ 973 8243
+ 971 8244
+ 971 8245
+ 762 8246
+ 770 8247
= 8248 1
+ 759 8233
+ 738 8250
+ 770 8246
+ 762 8252
= 8253 1159
= 8252 1
+ 759 8232
+ 741 8256
+ 770 8245
+ 971 8258
= 8259 1166
= 8258 1
+ 759 8231
+ 741 8262
+ 770 8244
+ 971 8264
= 8265 1166
= 8264 1
+ 759 8230
+ 744 8268
+ 770 8243
+ 973 8270
= 8271 1174
= 8270 1
+ 759 8229
+ 752 8274
+ 770 8242
+ 977 8276
= 8277 1457
= 8276 1
+ 759 8228
+ 752 8280
+ 770 8241
+ 977 8282
= 8283 1457
= 8282 1
+ 759 8227
+ 754 8286
+ 770 8240
+ 979 8288
= 8289 1470
= 8288 1
+ 759 8226
+ 754 8292
+ 770 8239
+ 979 8294
= 8295 1470
= 8294 1
+ 759 8225
+ 754 8298
+ 770 8238
+ 979 8300
= 8301 1470
= 8300 1
+ 759 8224
+ 754 8304
+ 770 8237
+ 979 8306
= 8307 1470
= 8306 1
+ 759 8223
+ 756 8310
+ 770 8236
+ 981 8312
= 8313 1495
+ 770 1495
+ 981 1853
= 8315 8316
+ 792 8
+ 5 2349
= 8318 8319
all 8320
spec 34 759 478
spec 8321 756 8322
spec 8317 6318 8323
refl 8311
law 8325
subst 8314 8310 6320 8324 8326
spec 8317 8223 8323
subst 8309 8311 6321 8327 8328
refl 8305
law 8330
subst 8308 8304 6321 8329 8331
+ 770 1470
+ 979 1853
= 8333 8334
spec 8321 754 8322
spec 8335 8224 8336
subst 8303 8305 6322 8332 8337
refl 8299
law 8339
subst 8302 8298 6322 8338 8340
spec 8335 8225 8336
subst 8297 8299 6323 8341 8342
refl 8293
law 8344
subst 8296 8292 6323 8343 8345
spec 8335 8226 8336
subst 8291 8293 6324 8346 8347
refl 8287
law 8349
subst 8290 8286 6324 8348 8350
spec 8335 8227 8336
subst 8285 8287 6325 8351 8352
refl 8281
law 8354
subst 8284 8280 6325 8353 8355
+ 770 1457
+ 977 1853
= 8357 8358
spec 8321 752 8322
spec 8359 8228 8360
subst 8279 8281 6326 8356 8361
refl 8275
law 8363
subst 8278 8274 6326 8362 8364
spec 8359 8229 8360
subst 8273 8275 6327 8365 8366
refl 8269
law 8368
subst 8272 8268 6327 8367 8369
+ 770 1174
+ 973 1853
= 8371 8372
spec 8321 744 8322
spec 8373 8230 8374
subst 8267 8269 8173 8370 8375
refl 8263
law 8377
subst 8266 8262 8173 8376 8378
+ 770 1166
+ 971 1853
= 8380 8381
spec 8321 741 8322
spec 8382 8231 8383
subst 8261 8263 8174 8379 8384
refl 8257
law 8386
subst 8260 8256 8174 8385 8387
spec 8382 8232 8383
subst 8255 8257 8175 8388 8389
refl 8251
law 8391
subst 8254 8250 8175 8390 8392
+ 770 1159
+ 762 1853
= 8394 8395
spec 8321 738 8322
spec 8396 8233 8397
subst 8249 8251 8176 8393 8398
+ 8028 8060
+ 759 8400
+ 8064 8096
+ 770 8402
= 8403 1853
= 8402 1
+ 762 6313
+ 761 8406
+ 761 8407
+ 760 8408
+ 756 8409
+ 756 8410
+ 754 8411
+ 754 8412
+ 754 8413
+ 754 8414
+ 752 8415
+ 752 8416
+ 744 8417
+ 741 8418
+ 741 8419
+ 738 8420
+ 768 8421
+ 984 6349
+ 983 8423
+ 983 8424
+ 774 8425
+ 981 8426
+ 981 8427
+ 979 8428
+ 979 8429
+ 979 8430
+ 979 8431
+ 977 8432
+ 977 8433
+ 973 8434
+ 971 8435
+ 971 8436
+ 762 8437
+ 790 8438
= 8439 1
+ 768 8420
+ 738 8441
+ 790 8437
+ 762 8443
= 8444 1159
= 8443 1
+ 768 8419
+ 741 8447
+ 790 8436
+ 971 8449
= 8450 1166
= 8449 1
+ 768 8418
+ 741 8453
+ 790 8435
+ 971 8455
= 8456 1166
= 8455 1
+ 768 8417
+ 744 8459
+ 790 8434
+ 973 8461
= 8462 1174
= 8461 1
+ 768 8416
+ 752 8465
+ 790 8433
+ 977 8467
= 8468 1457
= 8467 1
+ 768 8415
+ 752 8471
+ 790 8432
+ 977 8473
= 8474 1457
= 8473 1
+ 768 8414
+ 754 8477
+ 790 8431
+ 979 8479
= 8480 1470
= 8479 1
+ 768 8413
+ 754 8483
+ 790 8430
+ 979 8485
= 8486 1470
= 8485 1
+ 768 8412
+ 754 8489
+ 790 8429
+ 979 8491
= 8492 1470
= 8491 1
+ 768 8411
+ 754 8495
+ 790 8428
+ 979 8497
= 8498 1470
= 8497 1
+ 768 8410
+ 756 8501
+ 790 8427
+ 981 8503
= 8504 1495
= 8503 1
+ 768 8409
+ 756 8507
+ 790 8426
+ 981 8509
= 8510 1495
= 8509 1
+ 768 8408
+ 760 8513
+ 790 8425
+ 774 8515
= 8516 1860
= 8515 1
+ 768 8407
+ 761 8519
+ 790 8424
+ 983 8521
= 8522 1867
= 8521 1
+ 768 8406
+ 761 8525
+ 790 8423
+ 983 8527
= 8528 1867
+ 790 1875
+ 984 1502
= 8530 8531
+ 1003 8
+ 1003 1
+ 5 8534
= 8533 8535
all 8536
spec 34 768 478
spec 8537 762 8538
spec 8532 6313 8539
refl 8526
law 8541
subst 8529 8525 6315 8540 8542
+ 790 1867
+ 983 1502
= 8544 8545
spec 8537 761 8538
spec 8546 8406 8547
subst 8524 8526 6316 8543 8548
refl 8520
law 8550
subst 8523 8519 6316 8549 8551
spec 8546 8407 8547
subst 8518 8520 6317 8552 8553
refl 8514
law 8555
subst 8517 8513 6317 8554 8556
+ 790 1860
+ 774 1502
= 8558 8559
spec 8537 760 8538
spec 8560 8408 8561
subst 8512 8514 6318 8557 8562
refl 8508
law 8564
subst 8511 8507 6318 8563 8565
+ 790 1495
+ 981 1502
= 8567 8568
spec 8537 756 8538
spec 8569 8409 8570
subst 8506 8508 8223 8566 8571
refl 8502
law 8573
subst 8505 8501 8223 8572 8574
spec 8569 8410 8570
subst 8500 8502 8224 8575 8576
refl 8496
law 8578
subst 8499 8495 8224 8577 8579
+ 790 1470
+ 979 1502
= 8581 8582
spec 8537 754 8538
spec 8583 8411 8584
subst 8494 8496 8225 8580 8585
refl 8490
law 8587
subst 8493 8489 8225 8586 8588
spec 8583 8412 8584
subst 8488 8490 8226 8589 8590
refl 8484
law 8592
subst 8487 8483 8226 8591 8593
spec 8583 8413 8584
subst 8482 8484 8227 8594 8595
refl 8478
law 8597
subst 8481 8477 8227 8596 8598
spec 8583 8414 8584
subst 8476 8478 8228 8599 8600
refl 8472
law 8602
subst 8475 8471 8228 8601 8603
+ 790 1457
+ 977 1502
= 8605 8606
spec 8537 752 8538
spec 8607 8415 8608
subst 8470 8472 8229 8604 8609
refl 8466
law 8611
subst 8469 8465 8229 8610 8612
spec 8607 8416 8608
subst 8464 8466 8230 8613 8614
refl 8460
law 8616
subst 8463 8459 8230 8615 8617
+ 790 1174
+ 973 1502
= 8619 8620
spec 8537 744 8538
spec 8621 8417 8622
subst 8458 8460 8231 8618 8623
refl 8454
law 8625
subst 8457 8453 8231 8624 8626
+ 790 1166
+ 971 1502
= 8628 8629
spec 8537 741 8538
spec 8630 8418 8631
subst 8452 8454 8232 8627 8632
refl 8448
law 8634
subst 8451 8447 8232 8633 8635
spec 8630 8419 8631
subst 8446 8448 8233 8636 8637
refl 8442
law 8639
subst 8445 8441 8233 8638 8640
+ 790 1159
+ 762 1502
= 8642 8643
spec 8537 738 8538
spec 8644 8420 8645
subst 8440 8442 8234 8641 8646
+ 8027 8060
+ 768 8648
+ 8063 8096
+ 790 8650
= 8651 1502
= 8650 1
+ 774 6308
+ 772 8654
+ 772 8655
+ 770 8656
+ 762 8657
+ 761 8658
+ 761 8659
+ 760 8660
+ 756 8661
+ 756 8662
+ 754 8663
+ 754 8664
+ 754 8665
+ 754 8666
+ 752 8667
+ 752 8668
+ 744 8669
+ 741 8670
+ 741 8671
+ 738 8672
+ 780 8673
+ 990 6344
+ 988 8675
+ 988 8676
+ 792 8677
+ 984 8678
+ 983 8679
+ 983 8680
+ 774 8681
+ 981 8682
+ 981 8683
+ 979 8684
+ 979 8685
+ 979 8686
+ 979 8687
+ 977 8688
+ 977 8689
+ 973 8690
+ 971 8691
+ 971 8692
+ 762 8693
+ 994 8694
= 8695 1
+ 780 8672
+ 738 8697
+ 994 8693
+ 762 8699
= 8700 1159
= 8699 1
+ 780 8671
+ 741 8703
+ 994 8692
+ 971 8705
= 8706 1166
= 8705 1
+ 780 8670
+ 741 8709
+ 994 8691
+ 971 8711
= 8712 1166
= 8711 1
+ 780 8669
+ 744 8715
+ 994 8690
+ 973 8717
= 8718 1174
= 8717 1
+ 780 8668
+ 752 8721
+ 994 8689
+ 977 8723
= 8724 1457
= 8723 1
+ 780 8667
+ 752 8727
+ 994 8688
+ 977 8729
= 8730 1457
= 8729 1
+ 780 8666
+ 754 8733
+ 994 8687
+ 979 8735
= 8736 1470
= 8735 1
+ 780 8665
+ 754 8739
+ 994 8686
+ 979 8741
= 8742 1470
= 8741 1
+ 780 8664
+ 754 8745
+ 994 8685
+ 979 8747
= 8748 1470
= 8747 1
+ 780 8663
+ 754 8751
+ 994 8684
+ 979 8753
= 8754 1470
= 8753 1
+ 780 8662
+ 756 8757
+ 994 8683
+ 981 8759
= 8760 1495
= 8759 1
+ 780 8661
+ 756 8763
+ 994 8682
+ 981 8765
= 8766 1495
= 8765 1
+ 780 8660
+ 760 8769
+ 994 8681
+ 774 8771
= 8772 1860
= 8771 1
+ 780 8659
+ 761 8775
+ 994 8680
+ 983 8777
= 8778 1867
= 8777 1
+ 780 8658
+ 761 8781
+ 994 8679
+ 983 8783
= 8784 1867
= 8783 1
+ 780 8657
+ 762 8787
+ 994 8678
+ 984 8789
= 8790 1875
= 8789 1
+ 780 8656
+ 770 8793
+ 994 8677
+ 792 8795
= 8796 2349
= 8795 1
+ 780 8655
+ 772 8799
+ 994 8676
+ 988 8801
= 8802 2356
= 8801 1
+ 780 8654
+ 772 8805
+ 994 8675
+ 988 8807
= 8808 2356
+ 994 2364
+ 990 3323
= 8810 8811
* 346 742
* 347 8813
+ 8814 8
+ 8814 1
+ 5 8816
= 8815 8817
all 8818
spec 34 780 478
spec 8819 774 8820
spec 8812 6308 8821
refl 8806
law 8823
subst 8809 8805 6310 8822 8824
+ 994 2356
+ 988 3323
= 8826 8827
spec 8819 772 8820
spec 8828 8654 8829
subst 8804 8806 6311 8825 8830
refl 8800
law 8832
subst 8803 8799 6311 8831 8833
spec 8828 8655 8829
subst 8798 8800 6312 8834 8835
refl 8794
law 8837
subst 8797 8793 6312 8836 8838
+ 994 2349
+ 792 3323
= 8840 8841
spec 8819 770 8820
spec 8842 8656 8843
subst 8792 8794 6313 8839 8844
refl 8788
law 8846
subst 8791 8787 6313 8845 8847
+ 994 1875
+ 984 3323
= 8849 8850
spec 8819 762 8820
spec 8851 8657 8852
subst 8786 8788 8406 8848 8853
refl 8782
law 8855
subst 8785 8781 8406 8854 8856
+ 994 1867
+ 983 3323
= 8858 8859
spec 8819 761 8820
spec 8860 8658 8861
subst 8780 8782 8407 8857 8862
refl 8776
law 8864
subst 8779 8775 8407 8863 8865
spec 8860 8659 8861
subst 8774 8776 8408 8866 8867
refl 8770
law 8869
subst 8773 8769 8408 8868 8870
+ 994 1860
+ 774 3323
= 8872 8873
spec 8819 760 8820
spec 8874 8660 8875
subst 8768 8770 8409 8871 8876
refl 8764
law 8878
subst 8767 8763 8409 8877 8879
+ 994 1495
+ 981 3323
= 8881 8882
spec 8819 756 8820
spec 8883 8661 8884
subst 8762 8764 8410 8880 8885
refl 8758
law 8887
subst 8761 8757 8410 8886 8888
spec 8883 8662 8884
subst 8756 8758 8411 8889 8890
refl 8752
law 8892
subst 8755 8751 8411 8891 8893
+ 994 1470
+ 979 3323
= 8895 8896
spec 8819 754 8820
spec 8897 8663 8898
subst 8750 8752 8412 8894 8899
refl 8746
law 8901
subst 8749 8745 8412 8900 8902
spec 8897 8664 8898
subst 8744 8746 8413 8903 8904
refl 8740
law 8906
subst 8743 8739 8413 8905 8907
spec 8897 8665 8898
subst 8738 8740 8414 8908 8909
refl 8734
law 8911
subst 8737 8733 8414 8910 8912
spec 8897 8666 8898
subst 8732 8734 8415 8913 8914
refl 8728
law 8916
subst 8731 8727 8415 8915 8917
+ 994 1457
+ 977 3323
= 8919 8920
spec 8819 752 8820
spec 8921 8667 8922
subst 8726 8728 8416 8918 8923
refl 8722
law 8925
subst 8725 8721 8416 8924 8926
spec 8921 8668 8922
subst 8720 8722 8417 8927 8928
refl 8716
law 8930
subst 8719 8715 8417 8929 8931
+ 994 1174
+ 973 3323
= 8933 8934
spec 8819 744 8820
spec 8935 8669 8936
subst 8714 8716 8418 8932 8937
refl 8710
law 8939
subst 8713 8709 8418 8938 8940
+ 994 1166
+ 971 3323
= 8942 8943
spec 8819 741 8820
spec 8944 8670 8945
subst 8708 8710 8419 8941 8946
refl 8704
law 8948
subst 8707 8703 8419 8947 8949
spec 8944 8671 8945
subst 8702 8704 8420 8950 8951
refl 8698
law 8953
subst 8701 8697 8420 8952 8954
+ 994 1159
+ 762 3323
= 8956 8957
spec 8819 738 8820
spec 8958 8672 8959
subst 8696 8698 8421 8955 8960
+ 8026 8060
+ 780 8962
+ 8062 8096
+ 994 8964
= 8965 3323
= 8964 1
+ 774 6307
+ 772 8968
+ 772 8969
+ 770 8970
+ 762 8971
+ 761 8972
+ 761 8973
+ 760 8974
+ 756 8975
+ 756 8976
+ 754 8977
+ 754 8978
+ 754 8979
+ 754 8980
+ 752 8981
+ 752 8982
+ 744 8983
+ 741 8984
+ 741 8985
+ 738 8986
+ 780 8987
+ 990 6343
+ 988 8989
+ 988 8990
+ 792 8991
+ 984 8992
+ 983 8993
+ 983 8994
+ 774 8995
+ 981 8996
+ 981 8997
+ 979 8998
+ 979 8999
+ 979 9000
+ 979 9001
+ 977 9002
+ 977 9003
+ 973 9004
+ 971 9005
+ 971 9006
+ 762 9007
+ 994 9008
= 9009 1
+ 780 8986
+ 738 9011
+ 994 9007
+ 762 9013
= 9014 1159
= 9013 1
+ 780 8985
+ 741 9017
+ 994 9006
+ 971 9019
= 9020 1166
= 9019 1
+ 780 8984
+ 741 9023
+ 994 9005
+ 971 9025
= 9026 1166
= 9025 1
+ 780 8983
+ 744 9029
+ 994 9004
+ 973 9031
= 9032 1174
= 9031 1
+ 780 8982
+ 752 9035
+ 994 9003
+ 977 9037
= 9038 1457
= 9037 1
+ 780 8981
+ 752 9041
+ 994 9002
+ 977 9043
= 9044 1457
= 9043 1
+ 780 8980
+ 754 9047
+ 994 9001
+ 979 9049
= 9050 1470
= 9049 1
+ 780 8979
+ 754 9053
+ 994 9000
+ 979 9055
= 9056 1470
= 9055 1
+ 780 8978
+ 754 9059
+ 994 8999
+ 979 9061
= 9062 1470
= 9061 1
+ 780 8977
+ 754 9065
+ 994 8998
+ 979 9067
= 9068 1470
= 9067 1
+ 780 8976
+ 756 9071
+ 994 8997
+ 981 9073
= 9074 1495
= 9073 1
+ 780 8975
+ 756 9077
+ 994 8996
+ 981 9079
= 9080 1495
= 9079 1
+ 780 8974
+ 760 9083
+ 994 8995
+ 774 9085
= 9086 1860
= 9085 1
+ 780 8973
+ 761 9089
+ 994 8994
+ 983 9091
= 9092 1867
= 9091 1
+ 780 8972
+ 761 9095
+ 994 8993
+ 983 9097
= 9098 1867
= 9097 1
+ 780 8971
+ 762 9101
+ 994 8992
+ 984 9103
= 9104 1875
= 9103 1
+ 780 8970
+ 770 9107
+ 994 8991
+ 792 9109
= 9110 2349
= 9109 1
+ 780 8969
+ 772 9113
+ 994 8990
+ 988 9115
= 9116 2356
= 9115 1
+ 780 8968
+ 772 9119
+ 994 8989
+ 988 9121
= 9122 2356
spec 8812 6307 8821
refl 9120
law 9125
subst 9123 9119 8654 9124 9126
spec 8828 8968 8829
subst 9118 9120 8655 9127 9128
refl 9114
law 9130
subst 9117 9113 8655 9129 9131
spec 8828 8969 8829
subst 9112 9114 8656 9132 9133
refl 9108
law 9135
subst 9111 9107 8656 9134 9136
spec 8842 8970 8843
subst 9106 9108 8657 9137 9138
refl 9102
law 9140
subst 9105 9101 8657 9139 9141
spec 8851 8971 8852
subst 9100 9102 8658 9142 9143
refl 9096
law 9145
subst 9099 9095 8658 9144 9146
spec 8860 8972 8861
subst 9094 9096 8659 9147 9148
refl 9090
law 9150
subst 9093 9089 8659 9149 9151
spec 8860 8973 8861
subst 9088 9090 8660 9152 9153
refl 9084
law 9155
subst 9087 9083 8660 9154 9156
spec 8874 8974 8875
subst 9082 9084 8661 9157 9158
refl 9078
law 9160
subst 9081 9077 8661 9159 9161
spec 8883 8975 8884
subst 9076 9078 8662 9162 9163
refl 9072
law 9165
subst 9075 9071 8662 9164 9166
spec 8883 8976 8884
subst 9070 9072 8663 9167 9168
refl 9066
law 9170
subst 9069 9065 8663 9169 9171
spec 8897 8977 8898
subst 9064 9066 8664 9172 9173
refl 9060
law 9175
subst 9063 9059 8664 9174 9176
spec 8897 8978 8898
subst 9058 9060 8665 9177 9178
refl 9054
law 9180
subst 9057 9053 8665 9179 9181
spec 8897 8979 8898
subst 9052 9054 8666 9182 9183
refl 9048
law 9185
subst 9051 9047 8666 9184 9186
spec 8897 8980 8898
subst 9046 9048 8667 9187 9188
refl 9042
law 9190
subst 9045 9041 8667 9189 9191
spec 8921 8981 8922
subst 9040 9042 8668 9192 9193
refl 9036
law 9195
subst 9039 9035 8668 9194 9196
spec 8921 8982 8922
subst 9034 9036 8669 9197 9198
refl 9030
law 9200
subst 9033 9029 8669 9199 9201
spec 8935 8983 8936
subst 9028 9030 8670 9202 9203
refl 9024
law 9205
subst 9027 9023 8670 9204 9206
spec 8944 8984 8945
subst 9022 9024 8671 9207 9208
refl 9018
law 9210
subst 9021 9017 8671 9209 9211
spec 8944 8985 8945
subst 9016 9018 8672 9212 9213
refl 9012
law 9215
subst 9015 9011 8672 9214 9216
spec 8958 8986 8959
subst 9010 9012 8673 9217 9218
+ 789 8060
+ 780 9220
+ 1002 8096
+ 994 9222
= 9223 3323
= 9222 1
+ 789 8059
+ 738 9226
+ 1002 8095
+ 762 9228
= 9229 1159
= 9228 1
+ 789 8058
+ 741 9232
+ 1002 8094
+ 971 9234
= 9235 1166
= 9234 1
+ 789 8057
+ 741 9238
+ 1002 8093
+ 971 9240
= 9241 1166
= 9240 1
+ 789 8056
+ 744 9244
+ 1002 8092
+ 973 9246
= 9247 1174
= 9246 1
+ 789 8055
+ 752 9250
+ 1002 8091
+ 977 9252
= 9253 1457
= 9252 1
+ 789 8054
+ 752 9256
+ 1002 8090
+ 977 9258
= 9259 1457
= 9258 1
+ 789 8053
+ 754 9262
+ 1002 8089
+ 979 9264
= 9265 1470
= 9264 1
+ 789 8052
+ 754 9268
+ 1002 8088
+ 979 9270
= 9271 1470
= 9270 1
+ 789 8051
+ 754 9274
+ 1002 8087
+ 979 9276
= 9277 1470
= 9276 1
+ 789 8050
+ 754 9280
+ 1002 8086
+ 979 9282
= 9283 1470
= 9282 1
+ 789 8049
+ 756 9286
+ 1002 8085
+ 981 9288
= 9289 1495
= 9288 1
+ 789 8048
+ 756 9292
+ 1002 8084
+ 981 9294
= 9295 1495
= 9294 1
+ 789 8047
+ 760 9298
+ 1002 8083
+ 774 9300
= 9301 1860
= 9300 1
+ 789 8046
+ 761 9304
+ 1002 8082
+ 983 9306
= 9307 1867
= 9306 1
+ 789 8045
+ 761 9310
+ 1002 8081
+ 983 9312
= 9313 1867
= 9312 1
+ 789 8044
+ 762 9316
+ 1002 8080
+ 984 9318
= 9319 1875
= 9318 1
+ 789 8043
+ 770 9322
+ 1002 8079
+ 792 9324
= 9325 2349
= 9324 1
+ 789 8042
+ 772 9328
+ 1002 8078
+ 988 9330
= 9331 2356
= 9330 1
+ 789 8041
+ 772 9334
+ 1002 8077
+ 988 9336
= 9337 2356
= 9336 1
+ 789 8040
+ 774 9340
+ 1002 8076
+ 990 9342
= 9343 2364
= 9342 1
+ 789 8039
+ 782 9346
+ 1002 8075
+ 996 9348
= 9349 3336
= 9348 1
+ 789 8038
+ 782 9352
+ 1002 8074
+ 996 9354
= 9355 3336
= 9354 1
+ 789 8037
+ 784 9358
+ 1002 8073
+ 998 9360
= 9361 3349
= 9360 1
+ 789 8036
+ 784 9364
+ 1002 8072
+ 998 9366
= 9367 3349
= 9366 1
+ 789 8035
+ 784 9370
+ 1002 8071
+ 998 9372
= 9373 3349
= 9372 1
+ 789 8034
+ 784 9376
+ 1002 8070
+ 998 9378
= 9379 3349
= 9378 1
+ 789 8033
+ 786 9382
+ 1002 8069
+ 1000 9384
= 9385 3374
+ 1002 3374
+ 1000 1881
= 9387 9388
* 346 8813
+ 9390 8
+ 9390 1
+ 5 9392
= 9391 9393
all 9394
spec 34 789 478
spec 9395 786 9396
spec 9389 795 9397
refl 9383
law 9399
subst 9386 9382 6300 9398 9400
spec 9389 8033 9397
subst 9381 9383 6301 9401 9402
refl 9377
law 9404
subst 9380 9376 6301 9403 9405
+ 1002 3349
+ 998 1881
= 9407 9408
spec 9395 784 9396
spec 9409 8034 9410
subst 9375 9377 6302 9406 9411
refl 9371
law 9413
subst 9374 9370 6302 9412 9414
spec 9409 8035 9410
subst 9369 9371 6303 9415 9416
refl 9365
law 9418
subst 9368 9364 6303 9417 9419
spec 9409 8036 9410
subst 9363 9365 6304 9420 9421
refl 9359
law 9423
subst 9362 9358 6304 9422 9424
spec 9409 8037 9410
subst 9357 9359 6305 9425 9426
refl 9353
law 9428
subst 9356 9352 6305 9427 9429
+ 1002 3336
+ 996 1881
= 9431 9432
spec 9395 782 9396
spec 9433 8038 9434
subst 9351 9353 6306 9430 9435
refl 9347
law 9437
subst 9350 9346 6306 9436 9438
spec 9433 8039 9434
subst 9345 9347 6307 9439 9440
refl 9341
law 9442
subst 9344 9340 6307 9441 9443
+ 1002 2364
+ 990 1881
= 9445 9446
spec 9395 774 9396
spec 9447 8040 9448
subst 9339 9341 8968 9444 9449
refl 9335
law 9451
subst 9338 9334 8968 9450 9452
+ 1002 2356
+ 988 1881
= 9454 9455
spec 9395 772 9396
spec 9456 8041 9457
subst 9333 9335 8969 9453 9458
refl 9329
law 9460
subst 9332 9328 8969 9459 9461
spec 9456 8042 9457
subst 9327 9329 8970 9462 9463
refl 9323
law 9465
subst 9326 9322 8970 9464 9466
+ 1002 2349
+ 792 1881
= 9468 9469
spec 9395 770 9396
spec 9470 8043 9471
subst 9321 9323 8971 9467 9472
refl 9317
law 9474
subst 9320 9316 8971 9473 9475
+ 1002 1875
+ 984 1881
= 9477 9478
spec 9395 762 9396
spec 9479 8044 9480
subst 9315 9317 8972 9476 9481
refl 9311
law 9483
subst 9314 9310 8972 9482 9484
+ 1002 1867
+ 983 1881
= 9486 9487
spec 9395 761 9396
spec 9488 8045 9489
subst 9309 9311 8973 9485 9490
refl 9305
law 9492
subst 9308 9304 8973 9491 9493
spec 9488 8046 9489
subst 9303 9305 8974 9494 9495
refl 9299
law 9497
subst 9302 9298 8974 9496 9498
+ 1002 1860
+ 774 1881
= 9500 9501
spec 9395 760 9396
spec 9502 8047 9503
subst 9297 9299 8975 9499 9504
refl 9293
law 9506
subst 9296 9292 8975 9505 9507
+ 1002 1495
+ 981 1881
= 9509 9510
spec 9395 756 9396
spec 9511 8048 9512
subst 9291 9293 8976 9508 9513
refl 9287
law 9515
subst 9290 9286 8976 9514 9516
spec 9511 8049 9512
subst 9285 9287 8977 9517 9518
refl 9281
law 9520
subst 9284 9280 8977 9519 9521
+ 1002 1470
+ 979 1881
= 9523 9524
spec 9395 754 9396
spec 9525 8050 9526
subst 9279 9281 8978 9522 9527
refl 9275
law 9529
subst 9278 9274 8978 9528 9530
spec 9525 8051 9526
subst 9273 9275 8979 9531 9532
refl 9269
law 9534
subst 9272 9268 8979 9533 9535
spec 9525 8052 9526
subst 9267 9269 8980 9536 9537
refl 9263
law 9539
subst 9266 9262 8980 9538 9540
spec 9525 8053 9526
subst 9261 9263 8981 9541 9542
refl 9257
law 9544
subst 9260 9256 8981 9543 9545
+ 1002 1457
+ 977 1881
= 9547 9548
spec 9395 752 9396
spec 9549 8054 9550
subst 9255 9257 8982 9546 9551
refl 9251
law 9553
subst 9254 9250 8982 9552 9554
spec 9549 8055 9550
subst 9249 9251 8983 9555 9556
refl 9245
law 9558
subst 9248 9244 8983 9557 9559
+ 1002 1174
+ 973 1881
= 9561 9562
spec 9395 744 9396
spec 9563 8056 9564
subst 9243 9245 8984 9560 9565
refl 9239
law 9567
subst 9242 9238 8984 9566 9568
+ 1002 1166
+ 971 1881
= 9570 9571
spec 9395 741 9396
spec 9572 8057 9573
subst 9237 9239 8985 9569 9574
refl 9233
law 9576
subst 9236 9232 8985 9575 9577
spec 9572 8058 9573
subst 9231 9233 8986 9578 9579
refl 9227
law 9581
subst 9230 9226 8986 9580 9582
+ 1002 1159
+ 762 1881
= 9584 9585
spec 9395 738 9396
spec 9586 8059 9587
subst 9225 9227 8987 9583 9588
refl 9221
law 9590
subst 9224 9220 8987 9589 9591
+ 8062 1
+ 994 1881
= 9593 9594
+ 8814 5
+ 9596 1
= 9597 8815
all 9598
spec 23 780 478
spec 9599 789 9600
spec 9595 8060 9601
subst 8967 9221 8988 9592 9602
subst 8967 8988 8673 9219 9603
refl 8963
law 9605
subst 8966 8962 8673 9604 9606
+ 8063 1
+ 994 9593
= 9608 9609
spec 9599 8026 9600
spec 9610 8060 9611
subst 8653 8963 8674 9607 9612
subst 8653 8674 8421 8961 9613
refl 8649
law 9615
subst 8652 8648 8421 9614 9616
+ 8064 1
+ 790 9608
= 9618 9619
+ 1003 5
+ 9621 1
= 9622 8533
all 9623
spec 23 768 478
spec 9624 8027 9625
spec 9620 8060 9626
subst 8405 8649 8422 9617 9627
subst 8405 8422 8234 8647 9628
refl 8401
law 9630
subst 8404 8400 8234 9629 9631
+ 8065 1
+ 770 9618
= 9633 9634
+ 792 5
+ 9636 1
= 9637 8318
all 9638
spec 23 759 478
spec 9639 8028 9640
spec 9635 8060 9641
subst 8222 8401 8235 9632 9642
subst 8222 8235 8176 8399 9643
refl 8218
law 9645
subst 8221 8217 8176 9644 9646
+ 8066 1
+ 976 9633
= 9648 9649
+ 786 5
+ 9651 1
= 9652 8136
all 9653
spec 23 750 478
spec 9654 8029 9655
spec 9650 8060 9656
subst 8172 8218 8177 9647 9657
subst 8172 8177 8108 8216 9658
refl 8168
law 9660
subst 8171 8167 8108 9659 9661
+ 8067 1
+ 976 9648
= 9663 9664
spec 9654 8030 9655
spec 9665 8060 9666
subst 8104 8168 8109 9662 9667
subst 8104 8109 6333 8166 9668
refl 8100
law 9670
subst 8103 8099 6333 9669 9671
+ 8068 1
+ 760 9663
= 9673 9674
+ 774 5
+ 9676 1
+ 774 8
= 9677 9678
all 9679
spec 23 735 478
spec 9680 8031 9681
spec 9675 8060 9682
subst 8098 8100 6334 9672 9683
* 733 877
* 860 877
+ 9685 9686
* 736 897
* 884 897
+ 9688 9689
= 9690 1
+ 8032 9686
+ 8068 9689
= 9693 9673
= 9689 1
+ 782 790
+ 782 9696
+ 770 9697
+ 760 9698
+ 752 9699
+ 752 9700
+ 738 9701
+ 786 794
+ 786 9703
+ 784 9704
+ 784 9705
+ 784 9706
+ 784 9707
+ 774 9708
+ 772 9709
+ 772 9710
+ 762 9711
+ 761 9712
+ 761 9713
+ 756 9714
+ 756 9715
+ 754 9716
+ 754 9717
+ 754 9718
+ 754 9719
+ 744 9720
+ 741 9721
+ 741 9722
+ 9702 9723
+ 996 1003
+ 996 9725
+ 792 9726
+ 774 9727
+ 977 9728
+ 977 9729
+ 762 9730
+ 1000 1007
+ 1000 9732
+ 998 9733
+ 998 9734
+ 998 9735
+ 998 9736
+ 990 9737
+ 988 9738
+ 988 9739
+ 984 9740
+ 983 9741
+ 983 9742
+ 981 9743
+ 981 9744
+ 979 9745
+ 979 9746
+ 979 9747
+ 979 9748
+ 973 9749
+ 971 9750
+ 971 9751
+ 9731 9752
= 9753 1
+ 9701 9723
+ 738 9755
+ 9730 9752
+ 762 9757
= 9758 1159
= 9757 1
+ 744 8055
+ 741 9761
+ 741 9762
+ 752 9763
+ 973 8091
+ 971 9765
+ 971 9766
+ 977 9767
= 9768 1
+ 752 9762
+ 741 9770
+ 977 9766
+ 971 9772
= 9773 1166
= 9772 1
+ 752 9761
+ 741 9776
+ 977 9765
+ 971 9778
= 9779 1166
+ 977 1174
+ 973 1457
= 9781 9782
* 352 989
+ 9784 8
+ 9784 1
+ 5 9786
= 9785 9787
all 9788
spec 34 752 478
spec 9789 744 9790
spec 9783 8055 9791
refl 9777
law 9793
subst 9780 9776 8057 9792 9794
+ 977 1166
+ 971 1457
= 9796 9797
spec 9789 741 9790
spec 9798 9761 9799
subst 9775 9777 8058 9795 9800
refl 9771
law 9802
subst 9774 9770 8058 9801 9803
spec 9798 9762 9799
subst 9769 9771 8059 9804 9805
+ 9700 9723
+ 752 9807
+ 9729 9752
+ 977 9809
= 9810 1457
= 9809 1
+ 744 8054
+ 741 9813
+ 741 9814
+ 752 9815
+ 973 8090
+ 971 9817
+ 971 9818
+ 977 9819
= 9820 1
+ 752 9814
+ 741 9822
+ 977 9818
+ 971 9824
= 9825 1166
= 9824 1
+ 752 9813
+ 741 9828
+ 977 9817
+ 971 9830
= 9831 1166
spec 9783 8054 9791
refl 9829
law 9834
subst 9832 9828 9761 9833 9835
spec 9798 9813 9799
subst 9827 9829 9762 9836 9837
refl 9823
law 9839
subst 9826 9822 9762 9838 9840
spec 9798 9814 9799
subst 9821 9823 9763 9841 9842
+ 9699 9723
+ 752 9844
+ 9728 9752
+ 977 9846
= 9847 1457
= 9846 1
+ 756 8047
+ 756 9850
+ 754 9851
+ 754 9852
+ 754 9853
+ 754 9854
+ 744 9855
+ 741 9856
+ 741 9857
+ 760 9858
+ 981 8083
+ 981 9860
+ 979 9861
+ 979 9862
+ 979 9863
+ 979 9864
+ 973 9865
+ 971 9866
+ 971 9867
+ 774 9868
= 9869 1
+ 760 9857
+ 741 9871
+ 774 9867
+ 971 9873
= 9874 1166
= 9873 1
+ 760 9856
+ 741 9877
+ 774 9866
+ 971 9879
= 9880 1166
= 9879 1
+ 760 9855
+ 744 9883
+ 774 9865
+ 973 9885
= 9886 1174
= 9885 1
+ 760 9854
+ 754 9889
+ 774 9864
+ 979 9891
= 9892 1470
= 9891 1
+ 760 9853
+ 754 9895
+ 774 9863
+ 979 9897
= 9898 1470
= 9897 1
+ 760 9852
+ 754 9901
+ 774 9862
+ 979 9903
= 9904 1470
= 9903 1
+ 760 9851
+ 754 9907
+ 774 9861
+ 979 9909
= 9910 1470
= 9909 1
+ 760 9850
+ 756 9913
+ 774 9860
+ 981 9915
= 9916 1495
+ 774 1495
+ 981 1860
= 9918 9919
+ 990 8
+ 5 2364
= 9921 9922
all 9923
spec 34 760 478
spec 9924 756 9925
spec 9920 8047 9926
refl 9914
law 9928
subst 9917 9913 8049 9927 9929
spec 9920 9850 9926
subst 9912 9914 8050 9930 9931
refl 9908
law 9933
subst 9911 9907 8050 9932 9934
+ 774 1470
+ 979 1860
= 9936 9937
spec 9924 754 9925
spec 9938 9851 9939
subst 9906 9908 8051 9935 9940
refl 9902
law 9942
subst 9905 9901 8051 9941 9943
spec 9938 9852 9939
subst 9900 9902 8052 9944 9945
refl 9896
law 9947
subst 9899 9895 8052 9946 9948
spec 9938 9853 9939
subst 9894 9896 8053 9949 9950
refl 9890
law 9952
subst 9893 9889 8053 9951 9953
spec 9938 9854 9939
subst 9888 9890 8054 9954 9955
refl 9884
law 9957
subst 9887 9883 8054 9956 9958
+ 774 1174
+ 973 1860
= 9960 9961
spec 9924 744 9925
spec 9962 9855 9963
subst 9882 9884 9813 9959 9964
refl 9878
law 9966
subst 9881 9877 9813 9965 9967
+ 774 1166
+ 971 1860
= 9969 9970
spec 9924 741 9925
spec 9971 9856 9972
subst 9876 9878 9814 9968 9973
refl 9872
law 9975
subst 9875 9871 9814 9974 9976
spec 9971 9857 9972
subst 9870 9872 9815 9977 9978
+ 9698 9723
+ 760 9980
+ 9727 9752
+ 774 9982
= 9983 1860
= 9982 1
+ 762 8043
+ 761 9986
+ 761 9987
+ 756 9988
+ 756 9989
+ 754 9990
+ 754 9991
+ 754 9992
+ 754 9993
+ 744 9994
+ 741 9995
+ 741 9996
+ 770 9997
+ 984 8079
+ 983 9999
+ 983 10000
+ 981 10001
+ 981 10002
+ 979 10003
+ 979 10004
+ 979 10005
+ 979 10006
+ 973 10007
+ 971 10008
+ 971 10009
+ 792 10010
= 10011 1
+ 770 9996
+ 741 10013
+ 792 10009
+ 971 10015
= 10016 1166
= 10015 1
+ 770 9995
+ 741 10019
+ 792 10008
+ 971 10021
= 10022 1166
= 10021 1
+ 770 9994
+ 744 10025
+ 792 10007
+ 973 10027
= 10028 1174
= 10027 1
+ 770 9993
+ 754 10031
+ 792 10006
+ 979 10033
= 10034 1470
= 10033 1
+ 770 9992
+ 754 10037
+ 792 10005
+ 979 10039
= 10040 1470
= 10039 1
+ 770 9991
+ 754 10043
+ 792 10004
+ 979 10045
= 10046 1470
= 10045 1
+ 770 9990
+ 754 10049
+ 792 10003
+ 979 10051
= 10052 1470
= 10051 1
+ 770 9989
+ 756 10055
+ 792 10002
+ 981 10057
= 10058 1495
= 10057 1
+ 770 9988
+ 756 10061
+ 792 10001
+ 981 10063
= 10064 1495
= 10063 1
+ 770 9987
+ 761 10067
+ 792 10000
+ 983 10069
= 10070 1867
= 10069 1
+ 770 9986
+ 761 10073
+ 792 9999
+ 983 10075
= 10076 1867
+ 792 1875
+ 984 2349
= 10078 10079
+ 1005 8
+ 1005 1
+ 5 10082
= 10081 10083
all 10084
spec 34 770 478
spec 10085 762 10086
spec 10080 8043 10087
refl 10074
law 10089
subst 10077 10073 8045 10088 10090
+ 792 1867
+ 983 2349
= 10092 10093
spec 10085 761 10086
spec 10094 9986 10095
subst 10072 10074 8046 10091 10096
refl 10068
law 10098
subst 10071 10067 8046 10097 10099
spec 10094 9987 10095
subst 10066 10068 8047 10100 10101
refl 10062
law 10103
subst 10065 10061 8047 10102 10104
+ 792 1495
+ 981 2349
= 10106 10107
spec 10085 756 10086
spec 10108 9988 10109
subst 10060 10062 9850 10105 10110
refl 10056
law 10112
subst 10059 10055 9850 10111 10113
spec 10108 9989 10109
subst 10054 10056 9851 10114 10115
refl 10050
law 10117
subst 10053 10049 9851 10116 10118
+ 792 1470
+ 979 2349
= 10120 10121
spec 10085 754 10086
spec 10122 9990 10123
subst 10048 10050 9852 10119 10124
refl 10044
law 10126
subst 10047 10043 9852 10125 10127
spec 10122 9991 10123
subst 10042 10044 9853 10128 10129
refl 10038
law 10131
subst 10041 10037 9853 10130 10132
spec 10122 9992 10123
subst 10036 10038 9854 10133 10134
refl 10032
law 10136
subst 10035 10031 9854 10135 10137
spec 10122 9993 10123
subst 10030 10032 9855 10138 10139
refl 10026
law 10141
subst 10029 10025 9855 10140 10142
+ 792 1174
+ 973 2349
= 10144 10145
spec 10085 744 10086
spec 10146 9994 10147
subst 10024 10026 9856 10143 10148
refl 10020
law 10150
subst 10023 10019 9856 10149 10151
+ 792 1166
+ 971 2349
= 10153 10154
spec 10085 741 10086
spec 10155 9995 10156
subst 10018 10020 9857 10152 10157
refl 10014
law 10159
subst 10017 10013 9857 10158 10160
spec 10155 9996 10156
subst 10012 10014 9858 10161 10162
+ 9697 9723
+ 770 10164
+ 9726 9752
+ 792 10166
= 10167 2349
= 10166 1
+ 774 8039
+ 772 10170
+ 772 10171
+ 762 10172
+ 761 10173
+ 761 10174
+ 756 10175
+ 756 10176
+ 754 10177
+ 754 10178
+ 754 10179
+ 754 10180
+ 744 10181
+ 741 10182
+ 741 10183
+ 782 10184
+ 990 8075
+ 988 10186
+ 988 10187
+ 984 10188
+ 983 10189
+ 983 10190
+ 981 10191
+ 981 10192
+ 979 10193
+ 979 10194
+ 979 10195
+ 979 10196
+ 973 10197
+ 971 10198
+ 971 10199
+ 996 10200
= 10201 1
+ 782 10183
+ 741 10203
+ 996 10199
+ 971 10205
= 10206 1166
= 10205 1
+ 782 10182
+ 741 10209
+ 996 10198
+ 971 10211
= 10212 1166
= 10211 1
+ 782 10181
+ 744 10215
+ 996 10197
+ 973 10217
= 10218 1174
= 10217 1
+ 782 10180
+ 754 10221
+ 996 10196
+ 979 10223
= 10224 1470
= 10223 1
+ 782 10179
+ 754 10227
+ 996 10195
+ 979 10229
= 10230 1470
= 10229 1
+ 782 10178
+ 754 10233
+ 996 10194
+ 979 10235
= 10236 1470
= 10235 1
+ 782 10177
+ 754 10239
+ 996 10193
+ 979 10241
= 10242 1470
= 10241 1
+ 782 10176
+ 756 10245
+ 996 10192
+ 981 10247
= 10248 1495
= 10247 1
+ 782 10175
+ 756 10251
+ 996 10191
+ 981 10253
= 10254 1495
= 10253 1
+ 782 10174
+ 761 10257
+ 996 10190
+ 983 10259
= 10260 1867
= 10259 1
+ 782 10173
+ 761 10263
+ 996 10189
+ 983 10265
= 10266 1867
= 10265 1
+ 782 10172
+ 762 10269
+ 996 10188
+ 984 10271
= 10272 1875
= 10271 1
+ 782 10171
+ 772 10275
+ 996 10187
+ 988 10277
= 10278 2356
= 10277 1
+ 782 10170
+ 772 10281
+ 996 10186
+ 988 10283
= 10284 2356
+ 996 2364
+ 990 3336
= 10286 10287
* 346 881
* 347 10289
+ 10290 8
+ 10290 1
+ 5 10292
= 10291 10293
all 10294
spec 34 782 478
spec 10295 774 10296
spec 10288 8039 10297
refl 10282
law 10299
subst 10285 10281 8041 10298 10300
+ 996 2356
+ 988 3336
= 10302 10303
spec 10295 772 10296
spec 10304 10170 10305
subst 10280 10282 8042 10301 10306
refl 10276
law 10308
subst 10279 10275 8042 10307 10309
spec 10304 10171 10305
subst 10274 10276 8043 10310 10311
refl 10270
law 10313
subst 10273 10269 8043 10312 10314
+ 996 1875
+ 984 3336
= 10316 10317
spec 10295 762 10296
spec 10318 10172 10319
subst 10268 10270 9986 10315 10320
refl 10264
law 10322
subst 10267 10263 9986 10321 10323
+ 996 1867
+ 983 3336
= 10325 10326
spec 10295 761 10296
spec 10327 10173 10328
subst 10262 10264 9987 10324 10329
refl 10258
law 10331
subst 10261 10257 9987 10330 10332
spec 10327 10174 10328
subst 10256 10258 9988 10333 10334
refl 10252
law 10336
subst 10255 10251 9988 10335 10337
+ 996 1495
+ 981 3336
= 10339 10340
spec 10295 756 10296
spec 10341 10175 10342
subst 10250 10252 9989 10338 10343
refl 10246
law 10345
subst 10249 10245 9989 10344 10346
spec 10341 10176 10342
subst 10244 10246 9990 10347 10348
refl 10240
law 10350
subst 10243 10239 9990 10349 10351
+ 996 1470
+ 979 3336
= 10353 10354
spec 10295 754 10296
spec 10355 10177 10356
subst 10238 10240 9991 10352 10357
refl 10234
law 10359
subst 10237 10233 9991 10358 10360
spec 10355 10178 10356
subst 10232 10234 9992 10361 10362
refl 10228
law 10364
subst 10231 10227 9992 10363 10365
spec 10355 10179 10356
subst 10226 10228 9993 10366 10367
refl 10222
law 10369
subst 10225 10221 9993 10368 10370
spec 10355 10180 10356
subst 10220 10222 9994 10371 10372
refl 10216
law 10374
subst 10219 10215 9994 10373 10375
+ 996 1174
+ 973 3336
= 10377 10378
spec 10295 744 10296
spec 10379 10181 10380
subst 10214 10216 9995 10376 10381
refl 10210
law 10383
subst 10213 10209 9995 10382 10384
+ 996 1166
+ 971 3336
= 10386 10387
spec 10295 741 10296
spec 10388 10182 10389
subst 10208 10210 9996 10385 10390
refl 10204
law 10392
subst 10207 10203 9996 10391 10393
spec 10388 10183 10389
subst 10202 10204 9997 10394 10395
+ 9696 9723
+ 782 10397
+ 9725 9752
+ 996 10399
= 10400 3336
= 10399 1
+ 774 8038
+ 772 10403
+ 772 10404
+ 762 10405
+ 761 10406
+ 761 10407
+ 756 10408
+ 756 10409
+ 754 10410
+ 754 10411
+ 754 10412
+ 754 10413
+ 744 10414
+ 741 10415
+ 741 10416
+ 782 10417
+ 990 8074
+ 988 10419
+ 988 10420
+ 984 10421
+ 983 10422
+ 983 10423
+ 981 10424
+ 981 10425
+ 979 10426
+ 979 10427
+ 979 10428
+ 979 10429
+ 973 10430
+ 971 10431
+ 971 10432
+ 996 10433
= 10434 1
+ 782 10416
+ 741 10436
+ 996 10432
+ 971 10438
= 10439 1166
= 10438 1
+ 782 10415
+ 741 10442
+ 996 10431
+ 971 10444
= 10445 1166
= 10444 1
+ 782 10414
+ 744 10448
+ 996 10430
+ 973 10450
= 10451 1174
= 10450 1
+ 782 10413
+ 754 10454
+ 996 10429
+ 979 10456
= 10457 1470
= 10456 1
+ 782 10412
+ 754 10460
+ 996 10428
+ 979 10462
= 10463 1470
= 10462 1
+ 782 10411
+ 754 10466
+ 996 10427
+ 979 10468
= 10469 1470
= 10468 1
+ 782 10410
+ 754 10472
+ 996 10426
+ 979 10474
= 10475 1470
= 10474 1
+ 782 10409
+ 756 10478
+ 996 10425
+ 981 10480
= 10481 1495
= 10480 1
+ 782 10408
+ 756 10484
+ 996 10424
+ 981 10486
= 10487 1495
= 10486 1
+ 782 10407
+ 761 10490
+ 996 10423
+ 983 10492
= 10493 1867
= 10492 1
+ 782 10406
+ 761 10496
+ 996 10422
+ 983 10498
= 10499 1867
= 10498 1
+ 782 10405
+ 762 10502
+ 996 10421
+ 984 10504
= 10505 1875
= 10504 1
+ 782 10404
+ 772 10508
+ 996 10420
+ 988 10510
= 10511 2356
= 10510 1
+ 782 10403
+ 772 10514
+ 996 10419
+ 988 10516
= 10517 2356
spec 10288 8038 10297
refl 10515
law 10520
subst 10518 10514 10170 10519 10521
spec 10304 10403 10305
subst 10513 10515 10171 10522 10523
refl 10509
law 10525
subst 10512 10508 10171 10524 10526
spec 10304 10404 10305
subst 10507 10509 10172 10527 10528
refl 10503
law 10530
subst 10506 10502 10172 10529 10531
spec 10318 10405 10319
subst 10501 10503 10173 10532 10533
refl 10497
law 10535
subst 10500 10496 10173 10534 10536
spec 10327 10406 10328
subst 10495 10497 10174 10537 10538
refl 10491
law 10540
subst 10494 10490 10174 10539 10541
spec 10327 10407 10328
subst 10489 10491 10175 10542 10543
refl 10485
law 10545
subst 10488 10484 10175 10544 10546
spec 10341 10408 10342
subst 10483 10485 10176 10547 10548
refl 10479
law 10550
subst 10482 10478 10176 10549 10551
spec 10341 10409 10342
subst 10477 10479 10177 10552 10553
refl 10473
law 10555
subst 10476 10472 10177 10554 10556
spec 10355 10410 10356
subst 10471 10473 10178 10557 10558
refl 10467
law 10560
subst 10470 10466 10178 10559 10561
spec 10355 10411 10356
subst 10465 10467 10179 10562 10563
refl 10461
law 10565
subst 10464 10460 10179 10564 10566
spec 10355 10412 10356
subst 10459 10461 10180 10567 10568
refl 10455
law 10570
subst 10458 10454 10180 10569 10571
spec 10355 10413 10356
subst 10453 10455 10181 10572 10573
refl 10449
law 10575
subst 10452 10448 10181 10574 10576
spec 10379 10414 10380
subst 10447 10449 10182 10577 10578
refl 10443
law 10580
subst 10446 10442 10182 10579 10581
spec 10388 10415 10389
subst 10441 10443 10183 10582 10583
refl 10437
law 10585
subst 10440 10436 10183 10584 10586
spec 10388 10416 10389
subst 10435 10437 10184 10587 10588
+ 790 9723
+ 782 10590
+ 1003 9752
+ 996 10592
= 10593 3336
= 10592 1
+ 790 9722
+ 741 10596
+ 1003 9751
+ 971 10598
= 10599 1166
= 10598 1
+ 790 9721
+ 741 10602
+ 1003 9750
+ 971 10604
= 10605 1166
= 10604 1
+ 790 9720
+ 744 10608
+ 1003 9749
+ 973 10610
= 10611 1174
= 10610 1
+ 790 9719
+ 754 10614
+ 1003 9748
+ 979 10616
= 10617 1470
= 10616 1
+ 790 9718
+ 754 10620
+ 1003 9747
+ 979 10622
= 10623 1470
= 10622 1
+ 790 9717
+ 754 10626
+ 1003 9746
+ 979 10628
= 10629 1470
= 10628 1
+ 790 9716
+ 754 10632
+ 1003 9745
+ 979 10634
= 10635 1470
= 10634 1
+ 790 9715
+ 756 10638
+ 1003 9744
+ 981 10640
= 10641 1495
= 10640 1
+ 790 9714
+ 756 10644
+ 1003 9743
+ 981 10646
= 10647 1495
= 10646 1
+ 790 9713
+ 761 10650
+ 1003 9742
+ 983 10652
= 10653 1867
= 10652 1
+ 790 9712
+ 761 10656
+ 1003 9741
+ 983 10658
= 10659 1867
= 10658 1
+ 790 9711
+ 762 10662
+ 1003 9740
+ 984 10664
= 10665 1875
= 10664 1
+ 790 9710
+ 772 10668
+ 1003 9739
+ 988 10670
= 10671 2356
= 10670 1
+ 790 9709
+ 772 10674
+ 1003 9738
+ 988 10676
= 10677 2356
= 10676 1
+ 790 9708
+ 774 10680
+ 1003 9737
+ 990 10682
= 10683 2364
= 10682 1
+ 790 9707
+ 784 10686
+ 1003 9736
+ 998 10688
= 10689 3349
= 10688 1
+ 790 9706
+ 784 10692
+ 1003 9735
+ 998 10694
= 10695 3349
= 10694 1
+ 790 9705
+ 784 10698
+ 1003 9734
+ 998 10700
= 10701 3349
= 10700 1
+ 790 9704
+ 784 10704
+ 1003 9733
+ 998 10706
= 10707 3349
= 10706 1
+ 790 9703
+ 786 10710
+ 1003 9732
+ 1000 10712
= 10713 3374
+ 1003 3374
+ 1000 8534
= 10715 10716
* 346 10289
+ 10718 8
+ 10718 1
+ 5 10720
= 10719 10721
all 10722
spec 34 790 478
spec 10723 786 10724
spec 10717 794 10725
refl 10711
law 10727
subst 10714 10710 8033 10726 10728
spec 10717 9703 10725
subst 10709 10711 8034 10729 10730
refl 10705
law 10732
subst 10708 10704 8034 10731 10733
+ 1003 3349
+ 998 8534
= 10735 10736
spec 10723 784 10724
spec 10737 9704 10738
subst 10703 10705 8035 10734 10739
refl 10699
law 10741
subst 10702 10698 8035 10740 10742
spec 10737 9705 10738
subst 10697 10699 8036 10743 10744
refl 10693
law 10746
subst 10696 10692 8036 10745 10747
spec 10737 9706 10738
subst 10691 10693 8037 10748 10749
refl 10687
law 10751
subst 10690 10686 8037 10750 10752
spec 10737 9707 10738
subst 10685 10687 8038 10753 10754
refl 10681
law 10756
subst 10684 10680 8038 10755 10757
+ 1003 2364
+ 990 8534
= 10759 10760
spec 10723 774 10724
spec 10761 9708 10762
subst 10679 10681 10403 10758 10763
refl 10675
law 10765
subst 10678 10674 10403 10764 10766
+ 1003 2356
+ 988 8534
= 10768 10769
spec 10723 772 10724
spec 10770 9709 10771
subst 10673 10675 10404 10767 10772
refl 10669
law 10774
subst 10672 10668 10404 10773 10775
spec 10770 9710 10771
subst 10667 10669 10405 10776 10777
refl 10663
law 10779
subst 10666 10662 10405 10778 10780
+ 1003 1875
+ 984 8534
= 10782 10783
spec 10723 762 10724
spec 10784 9711 10785
subst 10661 10663 10406 10781 10786
refl 10657
law 10788
subst 10660 10656 10406 10787 10789
+ 1003 1867
+ 983 8534
= 10791 10792
spec 10723 761 10724
spec 10793 9712 10794
subst 10655 10657 10407 10790 10795
refl 10651
law 10797
subst 10654 10650 10407 10796 10798
spec 10793 9713 10794
subst 10649 10651 10408 10799 10800
refl 10645
law 10802
subst 10648 10644 10408 10801 10803
+ 1003 1495
+ 981 8534
= 10805 10806
spec 10723 756 10724
spec 10807 9714 10808
subst 10643 10645 10409 10804 10809
refl 10639
law 10811
subst 10642 10638 10409 10810 10812
spec 10807 9715 10808
subst 10637 10639 10410 10813 10814
refl 10633
law 10816
subst 10636 10632 10410 10815 10817
+ 1003 1470
+ 979 8534
= 10819 10820
spec 10723 754 10724
spec 10821 9716 10822
subst 10631 10633 10411 10818 10823
refl 10627
law 10825
subst 10630 10626 10411 10824 10826
spec 10821 9717 10822
subst 10625 10627 10412 10827 10828
refl 10621
law 10830
subst 10624 10620 10412 10829 10831
spec 10821 9718 10822
subst 10619 10621 10413 10832 10833
refl 10615
law 10835
subst 10618 10614 10413 10834 10836
spec 10821 9719 10822
subst 10613 10615 10414 10837 10838
refl 10609
law 10840
subst 10612 10608 10414 10839 10841
+ 1003 1174
+ 973 8534
= 10843 10844
spec 10723 744 10724
spec 10845 9720 10846
subst 10607 10609 10415 10842 10847
refl 10603
law 10849
subst 10606 10602 10415 10848 10850
+ 1003 1166
+ 971 8534
= 10852 10853
spec 10723 741 10724
spec 10854 9721 10855
subst 10601 10603 10416 10851 10856
refl 10597
law 10858
subst 10600 10596 10416 10857 10859
spec 10854 9722 10855
subst 10595 10597 10417 10860 10861
refl 10591
law 10863
subst 10594 10590 10417 10862 10864
+ 9725 1
+ 996 8534
= 10866 10867
+ 10290 5
+ 10869 1
= 10870 10291
all 10871
spec 23 782 478
spec 10872 790 10873
spec 10868 9723 10874
subst 10402 10591 10418 10865 10875
subst 10402 10418 10184 10589 10876
refl 10398
law 10878
subst 10401 10397 10184 10877 10879
+ 9726 1
+ 996 10866
= 10881 10882
spec 10872 9696 10873
spec 10883 9723 10884
subst 10169 10398 10185 10880 10885
subst 10169 10185 9997 10396 10886
refl 10165
law 10888
subst 10168 10164 9997 10887 10889
+ 9727 1
+ 792 10881
= 10891 10892
+ 1005 5
+ 10894 1
= 10895 10081
all 10896
spec 23 770 478
spec 10897 9697 10898
spec 10893 9723 10899
subst 9985 10165 9998 10890 10900
subst 9985 9998 9858 10163 10901
refl 9981
law 10903
subst 9984 9980 9858 10902 10904
+ 9728 1
+ 774 10891
= 10906 10907
+ 990 5
+ 10909 1
= 10910 9921
all 10911
spec 23 760 478
spec 10912 9698 10913
spec 10908 9723 10914
subst 9849 9981 9859 10905 10915
subst 9849 9859 9815 9979 10916
refl 9845
law 10918
subst 9848 9844 9815 10917 10919
+ 9729 1
+ 977 10906
= 10921 10922
+ 9784 5
+ 10924 1
= 10925 9785
all 10926
spec 23 752 478
spec 10927 9699 10928
spec 10923 9723 10929
subst 9812 9845 9816 10920 10930
subst 9812 9816 9763 9843 10931
refl 9808
law 10933
subst 9811 9807 9763 10932 10934
+ 9730 1
+ 977 10921
= 10936 10937
spec 10927 9700 10928
spec 10938 9723 10939
subst 9760 9808 9764 10935 10940
subst 9760 9764 8059 9806 10941
refl 9756
law 10943
subst 9759 9755 8059 10942 10944
+ 9731 1
+ 762 10936
= 10946 10947
+ 984 5
+ 10949 1
+ 984 8
= 10950 10951
all 10952
spec 23 738 478
spec 10953 9701 10954
spec 10948 9723 10955
subst 9754 9756 8060 10945 10956
* 736 877
* 859 877
+ 10958 10959
* 742 897
* 883 897
+ 10961 10962
= 10963 1
+ 9702 10959
+ 9731 10962
= 10966 10946
= 10962 1
+ 784 791
+ 784 10969
+ 772 10970
+ 761 10971
+ 754 10972
+ 754 10973
+ 741 10974
+ 786 793
+ 786 10976
+ 784 10977
+ 784 10978
+ 774 10979
+ 772 10980
+ 762 10981
+ 761 10982
+ 756 10983
+ 756 10984
+ 754 10985
+ 754 10986
+ 744 10987
+ 741 10988
+ 10975 10989
+ 998 1004
+ 998 10991
+ 988 10992
+ 983 10993
+ 979 10994
+ 979 10995
+ 971 10996
+ 1000 1006
+ 1000 10998
+ 998 10999
+ 998 11000
+ 990 11001
+ 988 11002
+ 984 11003
+ 983 11004
+ 981 11005
+ 981 11006
+ 979 11007
+ 979 11008
+ 973 11009
+ 971 11010
+ 10997 11011
= 11012 1
+ 10974 10989
+ 741 11014
+ 10996 11011
+ 971 11016
= 11017 1166
= 11016 1
+ 744 9719
+ 741 11020
+ 754 11021
+ 973 9748
+ 971 11023
+ 979 11024
= 11025 1
+ 754 11020
+ 741 11027
+ 979 11023
+ 971 11029
= 11030 1166
+ 979 1174
+ 973 1470
= 11032 11033
* 406 416
* 351 11035
* 352 11036
+ 11037 8
+ 11037 1
+ 5 11039
= 11038 11040
all 11041
spec 34 754 478
spec 11042 744 11043
spec 11034 9719 11044
refl 11028
law 11046
subst 11031 11027 9721 11045 11047
+ 979 1166
+ 971 1470
= 11049 11050
spec 11042 741 11043
spec 11051 11020 11052
subst 11026 11028 9722 11048 11053
+ 10973 10989
+ 754 11055
+ 10995 11011
+ 979 11057
= 11058 1470
= 11057 1
+ 744 9718
+ 741 11061
+ 754 11062
+ 973 9747
+ 971 11064
+ 979 11065
= 11066 1
+ 754 11061
+ 741 11068
+ 979 11064
+ 971 11070
= 11071 1166
spec 11034 9718 11044
refl 11069
law 11074
subst 11072 11068 11020 11073 11075
spec 11051 11061 11052
subst 11067 11069 11021 11076 11077
+ 10972 10989
+ 754 11079
+ 10994 11011
+ 979 11081
= 11082 1470
= 11081 1
+ 756 9713
+ 756 11085
+ 754 11086
+ 754 11087
+ 744 11088
+ 741 11089
+ 761 11090
+ 981 9742
+ 981 11092
+ 979 11093
+ 979 11094
+ 973 11095
+ 971 11096
+ 983 11097
= 11098 1
+ 761 11089
+ 741 11100
+ 983 11096
+ 971 11102
= 11103 1166
= 11102 1
+ 761 11088
+ 744 11106
+ 983 11095
+ 973 11108
= 11109 1174
= 11108 1
+ 761 11087
+ 754 11112
+ 983 11094
+ 979 11114
= 11115 1470
= 11114 1
+ 761 11086
+ 754 11118
+ 983 11093
+ 979 11120
= 11121 1470
= 11120 1
+ 761 11085
+ 756 11124
+ 983 11092
+ 981 11126
= 11127 1495
+ 983 1495
+ 981 1867
= 11129 11130
* 351 11036
+ 11132 8
+ 11132 1
+ 5 11134
= 11133 11135
all 11136
spec 34 761 478
spec 11137 756 11138
spec 11131 9713 11139
refl 11125
law 11141
subst 11128 11124 9715 11140 11142
spec 11131 11085 11139
subst 11123 11125 9716 11143 11144
refl 11119
law 11146
subst 11122 11118 9716 11145 11147
+ 983 1470
+ 979 1867
= 11149 11150
spec 11137 754 11138
spec 11151 11086 11152
subst 11117 11119 9717 11148 11153
refl 11113
law 11155
subst 11116 11112 9717 11154 11156
spec 11151 11087 11152
subst 11111 11113 9718 11157 11158
refl 11107
law 11160
subst 11110 11106 9718 11159 11161
+ 983 1174
+ 973 1867
= 11163 11164
spec 11137 744 11138
spec 11165 11088 11166
subst 11105 11107 11061 11162 11167
refl 11101
law 11169
subst 11104 11100 11061 11168 11170
+ 983 1166
+ 971 1867
= 11172 11173
spec 11137 741 11138
spec 11174 11089 11175
subst 11099 11101 11062 11171 11176
+ 10971 10989
+ 761 11178
+ 10993 11011
+ 983 11180
= 11181 1867
= 11180 1
+ 762 9710
+ 761 11184
+ 756 11185
+ 756 11186
+ 754 11187
+ 754 11188
+ 744 11189
+ 741 11190
+ 772 11191
+ 984 9739
+ 983 11193
+ 981 11194
+ 981 11195
+ 979 11196
+ 979 11197
+ 973 11198
+ 971 11199
+ 988 11200
= 11201 1
+ 772 11190
+ 741 11203
+ 988 11199
+ 971 11205
= 11206 1166
= 11205 1
+ 772 11189
+ 744 11209
+ 988 11198
+ 973 11211
= 11212 1174
= 11211 1
+ 772 11188
+ 754 11215
+ 988 11197
+ 979 11217
= 11218 1470
= 11217 1
+ 772 11187
+ 754 11221
+ 988 11196
+ 979 11223
= 11224 1470
= 11223 1
+ 772 11186
+ 756 11227
+ 988 11195
+ 981 11229
= 11230 1495
= 11229 1
+ 772 11185
+ 756 11233
+ 988 11194
+ 981 11235
= 11236 1495
= 11235 1
+ 772 11184
+ 761 11239
+ 988 11193
+ 983 11241
= 11242 1867
+ 988 1875
+ 984 2356
= 11244 11245
* 347 11035
* 347 11247
+ 11248 8
+ 11248 1
+ 5 11250
= 11249 11251
all 11252
spec 34 772 478
spec 11253 762 11254
spec 11246 9710 11255
refl 11240
law 11257
subst 11243 11239 9712 11256 11258
+ 988 1867
+ 983 2356
= 11260 11261
spec 11253 761 11254
spec 11262 11184 11263
subst 11238 11240 9713 11259 11264
refl 11234
law 11266
subst 11237 11233 9713 11265 11267
+ 988 1495
+ 981 2356
= 11269 11270
spec 11253 756 11254
spec 11271 11185 11272
subst 11232 11234 11085 11268 11273
refl 11228
law 11275
subst 11231 11227 11085 11274 11276
spec 11271 11186 11272
subst 11226 11228 11086 11277 11278
refl 11222
law 11280
subst 11225 11221 11086 11279 11281
+ 988 1470
+ 979 2356
= 11283 11284
spec 11253 754 11254
spec 11285 11187 11286
subst 11220 11222 11087 11282 11287
refl 11216
law 11289
subst 11219 11215 11087 11288 11290
spec 11285 11188 11286
subst 11214 11216 11088 11291 11292
refl 11210
law 11294
subst 11213 11209 11088 11293 11295
+ 988 1174
+ 973 2356
= 11297 11298
spec 11253 744 11254
spec 11299 11189 11300
subst 11208 11210 11089 11296 11301
refl 11204
law 11303
subst 11207 11203 11089 11302 11304
+ 988 1166
+ 971 2356
= 11306 11307
spec 11253 741 11254
spec 11308 11190 11309
subst 11202 11204 11090 11305 11310
+ 10970 10989
+ 772 11312
+ 10992 11011
+ 988 11314
= 11315 2356
= 11314 1
+ 774 9707
+ 772 11318
+ 762 11319
+ 761 11320
+ 756 11321
+ 756 11322
+ 754 11323
+ 754 11324
+ 744 11325
+ 741 11326
+ 784 11327
+ 990 9736
+ 988 11329
+ 984 11330
+ 983 11331
+ 981 11332
+ 981 11333
+ 979 11334
+ 979 11335
+ 973 11336
+ 971 11337
+ 998 11338
= 11339 1
+ 784 11326
+ 741 11341
+ 998 11337
+ 971 11343
= 11344 1166
= 11343 1
+ 784 11325
+ 744 11347
+ 998 11336
+ 973 11349
= 11350 1174
= 11349 1
+ 784 11324
+ 754 11353
+ 998 11335
+ 979 11355
= 11356 1470
= 11355 1
+ 784 11323
+ 754 11359
+ 998 11334
+ 979 11361
= 11362 1470
= 11361 1
+ 784 11322
+ 756 11365
+ 998 11333
+ 981 11367
= 11368 1495
= 11367 1
+ 784 11321
+ 756 11371
+ 998 11332
+ 981 11373
= 11374 1495
= 11373 1
+ 784 11320
+ 761 11377
+ 998 11331
+ 983 11379
= 11380 1867
= 11379 1
+ 784 11319
+ 762 11383
+ 998 11330
+ 984 11385
= 11386 1875
= 11385 1
+ 784 11318
+ 772 11389
+ 998 11329
+ 988 11391
= 11392 2356
+ 998 2364
+ 990 3349
= 11394 11395
* 346 11035
* 347 11397
+ 11398 8
+ 11398 1
+ 5 11400
= 11399 11401
all 11402
spec 34 784 478
spec 11403 774 11404
spec 11396 9707 11405
refl 11390
law 11407
subst 11393 11389 9709 11406 11408
+ 998 2356
+ 988 3349
= 11410 11411
spec 11403 772 11404
spec 11412 11318 11413
subst 11388 11390 9710 11409 11414
refl 11384
law 11416
subst 11387 11383 9710 11415 11417
+ 998 1875
+ 984 3349
= 11419 11420
spec 11403 762 11404
spec 11421 11319 11422
subst 11382 11384 11184 11418 11423
refl 11378
law 11425
subst 11381 11377 11184 11424 11426
+ 998 1867
+ 983 3349
= 11428 11429
spec 11403 761 11404
spec 11430 11320 11431
subst 11376 11378 11185 11427 11432
refl 11372
law 11434
subst 11375 11371 11185 11433 11435
+ 998 1495
+ 981 3349
= 11437 11438
spec 11403 756 11404
spec 11439 11321 11440
subst 11370 11372 11186 11436 11441
refl 11366
law 11443
subst 11369 11365 11186 11442 11444
spec 11439 11322 11440
subst 11364 11366 11187 11445 11446
refl 11360
law 11448
subst 11363 11359 11187 11447 11449
+ 998 1470
+ 979 3349
= 11451 11452
spec 11403 754 11404
spec 11453 11323 11454
subst 11358 11360 11188 11450 11455
refl 11354
law 11457
subst 11357 11353 11188 11456 11458
spec 11453 11324 11454
subst 11352 11354 11189 11459 11460
refl 11348
law 11462
subst 11351 11347 11189 11461 11463
+ 998 1174
+ 973 3349
= 11465 11466
spec 11403 744 11404
spec 11467 11325 11468
subst 11346 11348 11190 11464 11469
refl 11342
law 11471
subst 11345 11341 11190 11470 11472
+ 998 1166
+ 971 3349
= 11474 11475
spec 11403 741 11404
spec 11476 11326 11477
subst 11340 11342 11191 11473 11478
+ 10969 10989
+ 784 11480
+ 10991 11011
+ 998 11482
= 11483 3349
= 11482 1
+ 774 9706
+ 772 11486
+ 762 11487
+ 761 11488
+ 756 11489
+ 756 11490
+ 754 11491
+ 754 11492
+ 744 11493
+ 741 11494
+ 784 11495
+ 990 9735
+ 988 11497
+ 984 11498
+ 983 11499
+ 981 11500
+ 981 11501
+ 979 11502
+ 979 11503
+ 973 11504
+ 971 11505
+ 998 11506
= 11507 1
+ 784 11494
+ 741 11509
+ 998 11505
+ 971 11511
= 11512 1166
= 11511 1
+ 784 11493
+ 744 11515
+ 998 11504
+ 973 11517
= 11518 1174
= 11517 1
+ 784 11492
+ 754 11521
+ 998 11503
+ 979 11523
= 11524 1470
= 11523 1
+ 784 11491
+ 754 11527
+ 998 11502
+ 979 11529
= 11530 1470
= 11529 1
+ 784 11490
+ 756 11533
+ 998 11501
+ 981 11535
= 11536 1495
= 11535 1
+ 784 11489
+ 756 11539
+ 998 11500
+ 981 11541
= 11542 1495
= 11541 1
+ 784 11488
+ 761 11545
+ 998 11499
+ 983 11547
= 11548 1867
= 11547 1
+ 784 11487
+ 762 11551
+ 998 11498
+ 984 11553
= 11554 1875
= 11553 1
+ 784 11486
+ 772 11557
+ 998 11497
+ 988 11559
= 11560 2356
spec 11396 9706 11405
refl 11558
law 11563
subst 11561 11557 11318 11562 11564
spec 11412 11486 11413
subst 11556 11558 11319 11565 11566
refl 11552
law 11568
subst 11555 11551 11319 11567 11569
spec 11421 11487 11422
subst 11550 11552 11320 11570 11571
refl 11546
law 11573
subst 11549 11545 11320 11572 11574
spec 11430 11488 11431
subst 11544 11546 11321 11575 11576
refl 11540
law 11578
subst 11543 11539 11321 11577 11579
spec 11439 11489 11440
subst 11538 11540 11322 11580 11581
refl 11534
law 11583
subst 11537 11533 11322 11582 11584
spec 11439 11490 11440
subst 11532 11534 11323 11585 11586
refl 11528
law 11588
subst 11531 11527 11323 11587 11589
spec 11453 11491 11454
subst 11526 11528 11324 11590 11591
refl 11522
law 11593
subst 11525 11521 11324 11592 11594
spec 11453 11492 11454
subst 11520 11522 11325 11595 11596
refl 11516
law 11598
subst 11519 11515 11325 11597 11599
spec 11467 11493 11468
subst 11514 11516 11326 11600 11601
refl 11510
law 11603
subst 11513 11509 11326 11602 11604
spec 11476 11494 11477
subst 11508 11510 11327 11605 11606
+ 791 10989
+ 784 11608
+ 1004 11011
+ 998 11610
= 11611 3349
= 11610 1
+ 791 10988
+ 741 11614
+ 1004 11010
+ 971 11616
= 11617 1166
= 11616 1
+ 791 10987
+ 744 11620
+ 1004 11009
+ 973 11622
= 11623 1174
= 11622 1
+ 791 10986
+ 754 11626
+ 1004 11008
+ 979 11628
= 11629 1470
= 11628 1
+ 791 10985
+ 754 11632
+ 1004 11007
+ 979 11634
= 11635 1470
= 11634 1
+ 791 10984
+ 756 11638
+ 1004 11006
+ 981 11640
= 11641 1495
= 11640 1
+ 791 10983
+ 756 11644
+ 1004 11005
+ 981 11646
= 11647 1495
= 11646 1
+ 791 10982
+ 761 11650
+ 1004 11004
+ 983 11652
= 11653 1867
= 11652 1
+ 791 10981
+ 762 11656
+ 1004 11003
+ 984 11658
= 11659 1875
= 11658 1
+ 791 10980
+ 772 11662
+ 1004 11002
+ 988 11664
= 11665 2356
= 11664 1
+ 791 10979
+ 774 11668
+ 1004 11001
+ 990 11670
= 11671 2364
= 11670 1
+ 791 10978
+ 784 11674
+ 1004 11000
+ 998 11676
= 11677 3349
= 11676 1
+ 791 10977
+ 784 11680
+ 1004 10999
+ 998 11682
= 11683 3349
= 11682 1
+ 791 10976
+ 786 11686
+ 1004 10998
+ 1000 11688
= 11689 3374
+ 1004 3374
+ 1004 1
+ 1000 11692
= 11691 11693
* 346 11397
+ 11695 8
+ 11695 1
+ 5 11697
= 11696 11698
all 11699
spec 34 791 478
spec 11700 786 11701
spec 11694 793 11702
refl 11687
law 11704
subst 11690 11686 9703 11703 11705
spec 11694 10976 11702
subst 11685 11687 9704 11706 11707
refl 11681
law 11709
subst 11684 11680 9704 11708 11710
+ 1004 3349
+ 998 11692
= 11712 11713
spec 11700 784 11701
spec 11714 10977 11715
subst 11679 11681 9705 11711 11716
refl 11675
law 11718
subst 11678 11674 9705 11717 11719
spec 11714 10978 11715
subst 11673 11675 9706 11720 11721
refl 11669
law 11723
subst 11672 11668 9706 11722 11724
+ 1004 2364
+ 990 11692
= 11726 11727
spec 11700 774 11701
spec 11728 10979 11729
subst 11667 11669 11486 11725 11730
refl 11663
law 11732
subst 11666 11662 11486 11731 11733
+ 1004 2356
+ 988 11692
= 11735 11736
spec 11700 772 11701
spec 11737 10980 11738
subst 11661 11663 11487 11734 11739
refl 11657
law 11741
subst 11660 11656 11487 11740 11742
+ 1004 1875
+ 984 11692
= 11744 11745
spec 11700 762 11701
spec 11746 10981 11747
subst 11655 11657 11488 11743 11748
refl 11651
law 11750
subst 11654 11650 11488 11749 11751
+ 1004 1867
+ 983 11692
= 11753 11754
spec 11700 761 11701
spec 11755 10982 11756
subst 11649 11651 11489 11752 11757
refl 11645
law 11759
subst 11648 11644 11489 11758 11760
+ 1004 1495
+ 981 11692
= 11762 11763
spec 11700 756 11701
spec 11764 10983 11765
subst 11643 11645 11490 11761 11766
refl 11639
law 11768
subst 11642 11638 11490 11767 11769
spec 11764 10984 11765
subst 11637 11639 11491 11770 11771
refl 11633
law 11773
subst 11636 11632 11491 11772 11774
+ 1004 1470
+ 979 11692
= 11776 11777
spec 11700 754 11701
spec 11778 10985 11779
subst 11631 11633 11492 11775 11780
refl 11627
law 11782
subst 11630 11626 11492 11781 11783
spec 11778 10986 11779
subst 11625 11627 11493 11784 11785
refl 11621
law 11787
subst 11624 11620 11493 11786 11788
+ 1004 1174
+ 973 11692
= 11790 11791
spec 11700 744 11701
spec 11792 10987 11793
subst 11619 11621 11494 11789 11794
refl 11615
law 11796
subst 11618 11614 11494 11795 11797
+ 1004 1166
+ 971 11692
= 11799 11800
spec 11700 741 11701
spec 11801 10988 11802
subst 11613 11615 11495 11798 11803
refl 11609
law 11805
subst 11612 11608 11495 11804 11806
+ 10991 1
= 11808 11713
+ 11398 5
+ 11810 1
= 11811 11399
all 11812
spec 23 784 478
spec 11813 791 11814
spec 11809 10989 11815
subst 11485 11609 11496 11807 11816
subst 11485 11496 11327 11607 11817
refl 11481
law 11819
subst 11484 11480 11327 11818 11820
+ 10992 1
+ 998 11808
= 11822 11823
spec 11813 10969 11814
spec 11824 10989 11825
subst 11317 11481 11328 11821 11826
subst 11317 11328 11191 11479 11827
refl 11313
law 11829
subst 11316 11312 11191 11828 11830
+ 10993 1
+ 988 11822
= 11832 11833
+ 11248 5
+ 11835 1
= 11836 11249
all 11837
spec 23 772 478
spec 11838 10970 11839
spec 11834 10989 11840
subst 11183 11313 11192 11831 11841
subst 11183 11192 11090 11311 11842
refl 11179
law 11844
subst 11182 11178 11090 11843 11845
+ 10994 1
+ 983 11832
= 11847 11848
+ 11132 5
+ 11850 1
= 11851 11133
all 11852
spec 23 761 478
spec 11853 10971 11854
spec 11849 10989 11855
subst 11084 11179 11091 11846 11856
subst 11084 11091 11062 11177 11857
refl 11080
law 11859
subst 11083 11079 11062 11858 11860
+ 10995 1
+ 979 11847
= 11862 11863
+ 11037 5
+ 11865 1
= 11866 11038
all 11867
spec 23 754 478
spec 11868 10972 11869
spec 11864 10989 11870
subst 11060 11080 11063 11861 11871
subst 11060 11063 11021 11078 11872
refl 11056
law 11874
subst 11059 11055 11021 11873 11875
+ 10996 1
+ 979 11862
= 11877 11878
spec 11868 10973 11869
spec 11879 10989 11880
subst 11019 11056 11022 11876 11881
subst 11019 11022 9722 11054 11882
refl 11015
law 11884
subst 11018 11014 9722 11883 11885
+ 10997 1
+ 971 11877
= 11887 11888
* 352 11035
* 352 11890
+ 11891 5
+ 11892 1
+ 11891 8
= 11893 11894
all 11895
spec 23 741 478
spec 11896 10974 11897
spec 11889 10989 11898
subst 11013 11015 9723 11886 11899
* 739 877
* 858 877
+ 11901 11902
* 880 897
* 882 897
+ 11904 11905
= 11906 1
+ 10975 11902
+ 10997 11905
= 11909 11887
= 11905 1
+ 786 792
+ 786 11912
+ 774 11913
+ 762 11914
+ 756 11915
+ 756 11916
+ 744 11917
+ 10975 11918
+ 1000 1005
+ 1000 11920
+ 990 11921
+ 984 11922
+ 981 11923
+ 981 11924
+ 973 11925
+ 10997 11926
= 11927 1
+ 10974 11918
+ 741 11929
+ 10996 11926
+ 971 11931
= 11932 1166
= 11931 1
+ 744 10986
+ 754 11935
spec 11034 10986 11044
+ 10973 11918
+ 754 11938
+ 10995 11926
+ 979 11940
= 11941 1470
= 11940 1
+ 744 10985
+ 754 11944
spec 11034 10985 11044
+ 10972 11918
+ 754 11947
+ 10994 11926
+ 979 11949
= 11950 1470
= 11949 1
+ 756 10982
+ 756 11953
+ 744 11954
+ 761 11955
+ 981 11004
+ 981 11957
+ 973 11958
+ 983 11959
= 11960 1
+ 761 11954
+ 744 11962
+ 983 11958
+ 973 11964
= 11965 1174
= 11964 1
+ 761 11953
+ 756 11968
+ 983 11957
+ 981 11970
= 11971 1495
spec 11131 10982 11139
refl 11969
law 11974
subst 11972 11968 10984 11973 11975
spec 11131 11953 11139
subst 11967 11969 10985 11976 11977
refl 11963
law 11979
subst 11966 11962 10985 11978 11980
spec 11165 11954 11166
subst 11961 11963 11944 11981 11982
+ 10971 11918
+ 761 11984
+ 10993 11926
+ 983 11986
= 11987 1867
= 11986 1
+ 762 10980
+ 756 11990
+ 756 11991
+ 744 11992
+ 772 11993
+ 984 11002
+ 981 11995
+ 981 11996
+ 973 11997
+ 988 11998
= 11999 1
+ 772 11992
+ 744 12001
+ 988 11997
+ 973 12003
= 12004 1174
= 12003 1
+ 772 11991
+ 756 12007
+ 988 11996
+ 981 12009
= 12010 1495
= 12009 1
+ 772 11990
+ 756 12013
+ 988 11995
+ 981 12015
= 12016 1495
spec 11246 10980 11255
refl 12014
law 12019
subst 12017 12013 10982 12018 12020
spec 11271 11990 11272
subst 12012 12014 11953 12021 12022
refl 12008
law 12024
subst 12011 12007 11953 12023 12025
spec 11271 11991 11272
subst 12006 12008 11954 12026 12027
refl 12002
law 12029
subst 12005 12001 11954 12028 12030
spec 11299 11992 11300
subst 12000 12002 11955 12031 12032
+ 10970 11918
+ 772 12034
+ 10992 11926
+ 988 12036
= 12037 2356
= 12036 1
+ 774 10978
+ 762 12040
+ 756 12041
+ 756 12042
+ 744 12043
+ 784 12044
+ 990 11000
+ 984 12046
+ 981 12047
+ 981 12048
+ 973 12049
+ 998 12050
= 12051 1
+ 784 12043
+ 744 12053
+ 998 12049
+ 973 12055
= 12056 1174
= 12055 1
+ 784 12042
+ 756 12059
+ 998 12048
+ 981 12061
= 12062 1495
= 12061 1
+ 784 12041
+ 756 12065
+ 998 12047
+ 981 12067
= 12068 1495
= 12067 1
+ 784 12040
+ 762 12071
+ 998 12046
+ 984 12073
= 12074 1875
spec 11396 10978 11405
refl 12072
law 12077
subst 12075 12071 10980 12076 12078
spec 11421 12040 11422
subst 12070 12072 11990 12079 12080
refl 12066
law 12082
subst 12069 12065 11990 12081 12083
spec 11439 12041 11440
subst 12064 12066 11991 12084 12085
refl 12060
law 12087
subst 12063 12059 11991 12086 12088
spec 11439 12042 11440
subst 12058 12060 11992 12089 12090
refl 12054
law 12092
subst 12057 12053 11992 12091 12093
spec 11467 12043 11468
subst 12052 12054 11993 12094 12095
+ 10969 11918
+ 784 12097
+ 10991 11926
+ 998 12099
= 12100 3349
= 12099 1
+ 774 10977
+ 762 12103
+ 756 12104
+ 756 12105
+ 744 12106
+ 784 12107
+ 990 10999
+ 984 12109
+ 981 12110
+ 981 12111
+ 973 12112
+ 998 12113
= 12114 1
+ 784 12106
+ 744 12116
+ 998 12112
+ 973 12118
= 12119 1174
= 12118 1
+ 784 12105
+ 756 12122
+ 998 12111
+ 981 12124
= 12125 1495
= 12124 1
+ 784 12104
+ 756 12128
+ 998 12110
+ 981 12130
= 12131 1495
= 12130 1
+ 784 12103
+ 762 12134
+ 998 12109
+ 984 12136
= 12137 1875
spec 11396 10977 11405
refl 12135
law 12140
subst 12138 12134 12040 12139 12141
spec 11421 12103 11422
subst 12133 12135 12041 12142 12143
refl 12129
law 12145
subst 12132 12128 12041 12144 12146
spec 11439 12104 11440
subst 12127 12129 12042 12147 12148
refl 12123
law 12150
subst 12126 12122 12042 12149 12151
spec 11439 12105 11440
subst 12121 12123 12043 12152 12153
refl 12117
law 12155
subst 12120 12116 12043 12154 12156
spec 11467 12106 11468
subst 12115 12117 12044 12157 12158
+ 791 11918
+ 784 12160
+ 1004 11926
+ 998 12162
= 12163 3349
= 12162 1
+ 791 11917
+ 744 12166
+ 1004 11925
+ 973 12168
= 12169 1174
= 12168 1
+ 791 11916
+ 756 12172
+ 1004 11924
+ 981 12174
= 12175 1495
= 12174 1
+ 791 11915
+ 756 12178
+ 1004 11923
+ 981 12180
= 12181 1495
= 12180 1
+ 791 11914
+ 762 12184
+ 1004 11922
+ 984 12186
= 12187 1875
= 12186 1
+ 791 11913
+ 774 12190
+ 1004 11921
+ 990 12192
= 12193 2364
= 12192 1
+ 791 11912
+ 786 12196
+ 1004 11920
+ 1000 12198
= 12199 3374
spec 11694 792 11702
refl 12197
law 12202
subst 12200 12196 10976 12201 12203
spec 11694 11912 11702
subst 12195 12197 10977 12204 12205
refl 12191
law 12207
subst 12194 12190 10977 12206 12208
spec 11728 11913 11729
subst 12189 12191 12103 12209 12210
refl 12185
law 12212
subst 12188 12184 12103 12211 12213
spec 11746 11914 11747
subst 12183 12185 12104 12214 12215
refl 12179
law 12217
subst 12182 12178 12104 12216 12218
spec 11764 11915 11765
subst 12177 12179 12105 12219 12220
refl 12173
law 12222
subst 12176 12172 12105 12221 12223
spec 11764 11916 11765
subst 12171 12173 12106 12224 12225
refl 12167
law 12227
subst 12170 12166 12106 12226 12228
spec 11792 11917 11793
subst 12165 12167 12107 12229 12230
refl 12161
law 12232
subst 12164 12160 12107 12231 12233
spec 11809 11918 11815
subst 12102 12161 12108 12234 12235
subst 12102 12108 12044 12159 12236
refl 12098
law 12238
subst 12101 12097 12044 12237 12239
spec 11824 11918 11825
subst 12039 12098 12045 12240 12241
subst 12039 12045 11993 12096 12242
refl 12035
law 12244
subst 12038 12034 11993 12243 12245
spec 11834 11918 11840
subst 11989 12035 11994 12246 12247
subst 11989 11994 11955 12033 12248
refl 11985
law 12250
subst 11988 11984 11955 12249 12251
spec 11849 11918 11855
subst 11952 11985 11956 12252 12253
subst 11952 11956 11944 11983 12254
refl 11948
law 12256
subst 11951 11947 11944 12255 12257
spec 11864 11918 11870
subst 11943 11948 11945 12258 12259
subst 11943 11945 11935 11946 12260
refl 11939
law 12262
subst 11942 11938 11935 12261 12263
spec 11879 11918 11880
subst 11934 11939 11936 12264 12265
subst 11934 11936 10988 11937 12266
refl 11930
law 12268
subst 11933 11929 10988 12267 12269
spec 11889 11918 11898
subst 11928 11930 10989 12270 12271
* 742 877
+ 11901 12273
* 881 897
+ 11904 12275
= 12276 1
+ 10975 12273
+ 10997 12275
= 12279 11887
= 12275 1
* 742 865
* 742 876
+ 12282 12283
* 881 867
* 881 896
+ 12285 12286
= 12287 1
+ 744 12283
+ 973 12286
= 12290 1174
= 12286 1
* 742 866
* 742 875
+ 12293 12294
* 881 889
* 881 895
+ 12296 12297
= 12298 1
+ 756 12294
+ 981 12297
= 12301 1495
= 12297 1
* 742 874
+ 12293 12304
* 881 894
+ 12296 12306
= 12307 1
+ 756 12304
+ 981 12306
= 12310 1495
= 12306 1
* 742 867
* 742 873
+ 12313 12314
* 881 868
* 881 893
+ 12316 12317
= 12318 1
+ 762 12314
+ 984 12317
= 12321 1875
= 12317 1
* 742 868
* 742 872
+ 12324 12325
* 881 870
* 881 892
+ 12327 12328
= 12329 1
+ 774 12325
+ 990 12328
= 12332 2364
= 12328 1
* 742 869
* 742 871
+ 12335 12336
* 881 890
* 881 891
+ 12338 12339
= 12340 1
+ 786 12336
+ 1000 12339
= 12343 3374
= 12339 1
* 742 870
+ 12335 12346
* 881 727
+ 12338 12348
= 12349 1
+ 786 12346
+ 1000 12348
= 12352 3374
= 12348 1
* 351 342
* 351 12355
* 342 12356
* 347 406
* 347 12358
* 406 12359
= 12360 1
* 342 12355
* 351 12362
* 406 12358
* 347 12364
* 347 1
= 12365 12366
= 12364 1
* 12355 342
* 12358 1
* 406 1
* 347 12371
= 12370 12372
* 346 5
* 12374 1
* 346 59
= 12375 12376
all 12377
spec 86 351 478
spec 12378 342 12379
spec 12373 342 12380
* 342 351
* 12382 342
* 406 347
* 12384 406
* 1 406
= 12385 12386
= 12371 12386
spec 66 342 478
spec 12388 351 12389
refl 12383
law 12391
subst 12387 12382 12355 12390 12392
= 1 12385
* 12384 1
* 406 12366
= 12395 12396
* 416 5
* 12398 1
* 416 59
= 12399 12400
all 12401
spec 86 342 478
spec 12402 351 12403
spec 12397 342 12404
subst 12394 12383 12362 12405 12392
subst 12368 12383 12369 12393 12406
subst 12368 12369 785 12381 12407
refl 12363
law 12409
subst 12367 12362 785 12408 12410
* 12355 12355
spec 12373 12355 12380
* 12382 12355
* 12384 12358
* 1 12358
= 12415 12416
refl 12414
law 12418
subst 12417 12382 12355 12390 12419
= 1 12415
spec 12397 12355 12404
subst 12421 12414 12357 12422 12419
subst 12361 12414 12412 12420 12423
subst 12361 12412 12363 12413 12424
subst 12361 12363 792 12411 12425
* 342 870
* 342 12427
* 406 727
* 406 12429
= 12430 12371
= 12429 1
* 351 12382
* 347 12384
= 12434 12366
refl 12433
law 12436
subst 12435 12382 12355 12390 12437
* 12355 351
spec 12373 351 12380
* 12382 351
* 12384 347
* 1 347
= 12442 12443
refl 12441
law 12445
subst 12444 12382 12355 12390 12446
= 1 12442
spec 12397 351 12404
subst 12448 12441 12427 12449 12446
subst 12432 12441 12439 12447 12450
subst 12432 12439 12433 12440 12451
subst 12432 12433 12356 12438 12452
refl 12428
law 12454
subst 12431 12427 12356 12453 12455
* 881 1
* 406 12371
= 12457 12458
spec 12402 342 12403
spec 12459 870 12460
subst 12354 12428 12357 12456 12461
subst 12354 12357 792 12426 12462
refl 12351
law 12464
subst 12353 12346 792 12463 12465
+ 1 12348
= 12349 12467
= 12338 1
* 352 12355
* 342 12470
* 351 12358
* 406 12472
= 12473 1
* 352 12362
* 351 12364
* 351 1
= 12476 12477
refl 12475
law 12479
subst 12478 12362 785 12408 12480
* 352 342
* 12482 12355
* 351 406
* 12484 1
* 351 12371
= 12485 12486
* 347 5
* 12488 1
* 347 59
= 12489 12490
all 12491
spec 86 352 478
spec 12492 342 12493
spec 12487 12355 12494
* 342 352
* 12496 12355
* 406 351
* 12498 12358
= 12499 12416
spec 12388 352 12389
refl 12497
law 12502
subst 12500 12496 12482 12501 12503
= 1 12499
* 12498 1
* 406 12477
= 12506 12507
spec 12402 352 12403
spec 12508 12355 12509
subst 12505 12497 12471 12510 12503
subst 12474 12497 12483 12504 12511
subst 12474 12483 12475 12495 12512
subst 12474 12475 786 12481 12513
* 342 869
* 342 12515
* 406 890
* 406 12517
= 12518 12371
= 12517 1
* 352 12382
* 351 12384
= 12522 12477
refl 12521
law 12524
subst 12523 12382 12355 12390 12525
* 12482 351
spec 12487 351 12494
* 12496 351
* 12498 347
= 12530 12443
refl 12529
law 12532
subst 12531 12496 12482 12501 12533
= 1 12530
spec 12508 351 12509
subst 12535 12529 12515 12536 12533
subst 12520 12529 12527 12534 12537
subst 12520 12527 12521 12528 12538
subst 12520 12521 12470 12526 12539
refl 12516
law 12541
subst 12519 12515 12470 12540 12542
spec 12459 869 12460
subst 12469 12516 12471 12543 12544
subst 12469 12471 786 12514 12545
refl 12347
law 12547
subst 12468 12335 786 12546 12548
subst 12350 12351 11912 12466 12549
+ 890 1
* 881 12551
+ 12338 12457
= 12552 12553
* 416 416
* 12555 8
* 12555 5
* 12555 1
+ 12557 12558
= 12556 12559
all 12560
spec 74 742 478
spec 12561 869 12562
spec 12554 870 12563
subst 12345 12347 11912 12550 12564
refl 12342
law 12566
subst 12344 12336 11912 12565 12567
+ 1 12339
= 12340 12569
refl 12337
law 12571
subst 12570 12335 786 12546 12572
subst 12341 12342 11913 12568 12573
spec 12554 871 12563
subst 12334 12337 11913 12574 12575
refl 12331
law 12577
subst 12333 12325 11913 12576 12578
+ 1 12328
= 12329 12580
= 12327 1
* 352 12482
* 342 12583
* 351 12484
* 406 12585
= 12586 1
* 342 12482
* 352 12588
* 406 12484
* 351 12590
= 12591 12477
= 12590 1
* 12482 342
spec 12487 342 12494
* 12496 342
* 12498 406
= 12597 12386
refl 12596
law 12599
subst 12598 12496 12482 12501 12600
= 1 12597
spec 12508 342 12509
subst 12602 12596 12588 12603 12600
subst 12593 12596 12594 12601 12604
subst 12593 12594 773 12595 12605
refl 12589
law 12607
subst 12592 12588 773 12606 12608
* 12482 12482
spec 12487 12482 12494
* 12496 12482
* 12498 12484
* 1 12484
= 12613 12614
refl 12612
law 12616
subst 12615 12496 12482 12501 12617
= 1 12613
spec 12508 12482 12509
subst 12619 12612 12584 12620 12617
subst 12587 12612 12610 12618 12621
subst 12587 12610 12589 12611 12622
subst 12587 12589 774 12609 12623
* 342 868
* 342 12625
* 406 870
* 406 12627
= 12628 12371
= 12627 1
* 352 12496
* 351 12498
= 12632 12477
refl 12631
law 12634
subst 12633 12496 12482 12501 12635
* 12482 352
spec 12487 352 12494
* 12496 352
* 12498 351
* 1 351
= 12640 12641
refl 12639
law 12643
subst 12642 12496 12482 12501 12644
= 1 12640
spec 12508 352 12509
subst 12646 12639 12625 12647 12644
subst 12630 12639 12637 12645 12648
subst 12630 12637 12631 12638 12649
subst 12630 12631 12583 12636 12650
refl 12626
law 12652
subst 12629 12625 12583 12651 12653
spec 12459 868 12460
subst 12582 12626 12584 12654 12655
subst 12582 12584 774 12624 12656
refl 12326
law 12658
subst 12581 12324 774 12657 12659
subst 12330 12331 11914 12579 12660
+ 870 1
* 881 12662
+ 12327 12457
= 12663 12664
spec 12561 868 12562
spec 12665 872 12666
subst 12323 12326 11914 12661 12667
refl 12320
law 12669
subst 12322 12314 11914 12668 12670
+ 1 12317
= 12318 12672
= 12316 1
* 355 342
* 355 12675
* 342 12676
* 352 406
* 352 12678
* 406 12679
= 12680 1
* 342 12675
* 355 12682
* 406 12678
* 352 12684
* 352 1
= 12685 12686
= 12684 1
* 12675 342
* 12678 1
* 352 12371
= 12690 12691
* 351 5
* 12693 1
* 351 59
= 12694 12695
all 12696
spec 86 355 478
spec 12697 342 12698
spec 12692 342 12699
* 342 355
* 12701 342
* 406 352
* 12703 406
= 12704 12386
spec 12388 355 12389
refl 12702
law 12707
subst 12705 12701 12675 12706 12708
= 1 12704
* 12703 1
* 406 12686
= 12711 12712
spec 12402 355 12403
spec 12713 342 12714
subst 12710 12702 12682 12715 12708
subst 12688 12702 12689 12709 12716
subst 12688 12689 755 12700 12717
refl 12683
law 12719
subst 12687 12682 755 12718 12720
* 12675 12675
spec 12692 12675 12699
* 12701 12675
* 12703 12678
* 1 12678
= 12725 12726
refl 12724
law 12728
subst 12727 12701 12675 12706 12729
= 1 12725
spec 12713 12675 12714
subst 12731 12724 12677 12732 12729
subst 12681 12724 12722 12730 12733
subst 12681 12722 12683 12723 12734
subst 12681 12683 762 12721 12735
* 342 867
* 342 12737
* 406 868
* 406 12739
= 12740 12371
= 12739 1
* 355 12701
* 352 12703
= 12744 12686
refl 12743
law 12746
subst 12745 12701 12675 12706 12747
* 12675 355
spec 12692 355 12699
* 12701 355
* 12703 352
* 1 352
= 12752 12753
refl 12751
law 12755
subst 12754 12701 12675 12706 12756
= 1 12752
spec 12713 355 12714
subst 12758 12751 12737 12759 12756
subst 12742 12751 12749 12757 12760
subst 12742 12749 12743 12750 12761
subst 12742 12743 12676 12748 12762
refl 12738
law 12764
subst 12741 12737 12676 12763 12765
spec 12459 867 12460
subst 12674 12738 12677 12766 12767
subst 12674 12677 762 12736 12768
refl 12315
law 12770
subst 12673 12313 762 12769 12771
subst 12319 12320 11915 12671 12772
+ 868 1
* 881 12774
+ 12316 12457
= 12775 12776
spec 12561 867 12562
spec 12777 873 12778
subst 12312 12315 11915 12773 12779
refl 12309
law 12781
subst 12311 12304 11915 12780 12782
+ 1 12306
= 12307 12784
= 12296 1
* 356 12675
* 342 12787
* 355 12678
* 406 12789
= 12790 1
* 356 12682
* 355 12684
* 355 1
= 12793 12794
refl 12792
law 12796
subst 12795 12682 755 12718 12797
* 356 342
* 12799 12675
* 355 406
* 12801 1
* 355 12371
= 12802 12803
* 352 5
* 12805 1
* 352 59
= 12806 12807
all 12808
spec 86 356 478
spec 12809 342 12810
spec 12804 12675 12811
* 342 356
* 12813 12675
* 406 355
* 12815 12678
= 12816 12726
spec 12388 356 12389
refl 12814
law 12819
subst 12817 12813 12799 12818 12820
= 1 12816
* 12815 1
* 406 12794
= 12823 12824
spec 12402 356 12403
spec 12825 12675 12826
subst 12822 12814 12788 12827 12820
subst 12791 12814 12800 12821 12828
subst 12791 12800 12792 12812 12829
subst 12791 12792 756 12798 12830
* 342 866
* 342 12832
* 406 889
* 406 12834
= 12835 12371
= 12834 1
* 356 12701
* 355 12703
= 12839 12794
refl 12838
law 12841
subst 12840 12701 12675 12706 12842
* 12799 355
spec 12804 355 12811
* 12813 355
* 12815 352
= 12847 12753
refl 12846
law 12849
subst 12848 12813 12799 12818 12850
= 1 12847
spec 12825 355 12826
subst 12852 12846 12832 12853 12850
subst 12837 12846 12844 12851 12854
subst 12837 12844 12838 12845 12855
subst 12837 12838 12787 12843 12856
refl 12833
law 12858
subst 12836 12832 12787 12857 12859
spec 12459 866 12460
subst 12786 12833 12788 12860 12861
subst 12786 12788 756 12831 12862
refl 12305
law 12864
subst 12785 12293 756 12863 12865
subst 12308 12309 11916 12783 12866
+ 889 1
* 881 12868
+ 12296 12457
= 12869 12870
spec 12561 866 12562
spec 12871 874 12872
subst 12303 12305 11916 12867 12873
refl 12300
law 12875
subst 12302 12294 11916 12874 12876
+ 1 12297
= 12298 12878
refl 12295
law 12880
subst 12879 12293 756 12863 12881
subst 12299 12300 11917 12877 12882
spec 12871 875 12872
subst 12292 12295 11917 12883 12884
refl 12289
law 12886
subst 12291 12283 11917 12885 12887
+ 1 12286
= 12287 12889
= 12285 1
* 356 12799
* 342 12892
* 355 12801
* 406 12894
= 12895 1
* 342 12799
* 356 12897
* 406 12801
* 355 12899
= 12900 12794
= 12899 1
* 12799 342
spec 12804 342 12811
* 12813 342
* 12815 406
= 12906 12386
refl 12905
law 12908
subst 12907 12813 12799 12818 12909
= 1 12906
spec 12825 342 12826
subst 12911 12905 12897 12912 12909
subst 12902 12905 12903 12910 12913
subst 12902 12903 743 12904 12914
refl 12898
law 12916
subst 12901 12897 743 12915 12917
* 12799 12799
spec 12804 12799 12811
* 12813 12799
* 12815 12801
* 1 12801
= 12922 12923
refl 12921
law 12925
subst 12924 12813 12799 12818 12926
= 1 12922
spec 12825 12799 12826
subst 12928 12921 12893 12929 12926
subst 12896 12921 12919 12927 12930
subst 12896 12919 12898 12920 12931
subst 12896 12898 744 12918 12932
* 342 865
* 342 12934
* 406 867
* 406 12936
= 12937 12371
= 12936 1
* 356 12813
* 355 12815
= 12941 12794
refl 12940
law 12943
subst 12942 12813 12799 12818 12944
* 12799 356
spec 12804 356 12811
* 12813 356
* 12815 355
* 1 355
= 12949 12950
refl 12948
law 12952
subst 12951 12813 12799 12818 12953
= 1 12949
spec 12825 356 12826
subst 12955 12948 12934 12956 12953
subst 12939 12948 12946 12954 12957
subst 12939 12946 12940 12947 12958
subst 12939 12940 12892 12945 12959
refl 12935
law 12961
subst 12938 12934 12892 12960 12962
spec 12459 865 12460
subst 12891 12935 12893 12963 12964
subst 12891 12893 744 12933 12965
refl 12284
law 12967
subst 12890 12282 744 12966 12968
subst 12288 12289 11918 12888 12969
+ 867 1
* 881 12971
+ 12285 12457
= 12972 12973
spec 12561 865 12562
spec 12974 876 12975
subst 12281 12284 11918 12970 12976
refl 12278
law 12978
subst 12280 12273 11918 12977 12979
+ 1 12275
= 12276 12981
= 11904 1
* 739 865
* 739 876
+ 12984 12985
* 880 867
* 880 896
+ 12987 12988
= 12989 1
+ 741 12985
+ 971 12988
= 12992 1166
= 12988 1
* 739 866
* 739 875
+ 12995 12996
* 880 889
* 880 895
+ 12998 12999
= 13000 1
+ 754 12996
+ 979 12999
= 13003 1470
= 12999 1
* 739 874
+ 12995 13006
* 880 894
+ 12998 13008
= 13009 1
+ 754 13006
+ 979 13008
= 13012 1470
= 13008 1
* 739 867
* 739 873
+ 13015 13016
* 880 868
* 880 893
+ 13018 13019
= 13020 1
+ 761 13016
+ 983 13019
= 13023 1867
= 13019 1
* 739 868
* 739 872
+ 13026 13027
* 880 870
* 880 892
+ 13029 13030
= 13031 1
+ 772 13027
+ 988 13030
= 13034 2356
= 13030 1
* 739 869
* 739 871
+ 13037 13038
* 880 890
* 880 891
+ 13040 13041
= 13042 1
+ 784 13038
+ 998 13041
= 13045 3349
= 13041 1
* 739 870
+ 13037 13048
* 880 727
+ 13040 13050
= 13051 1
+ 784 13048
+ 998 13050
= 13054 3349
= 13050 1
* 343 12356
* 342 12359
= 13058 1
* 343 12355
* 351 13060
* 342 12358
* 347 13062
= 13063 12366
= 13062 1
* 351 343
* 13066 342
* 347 342
* 13068 1
* 342 1
* 347 13070
= 13069 13071
spec 12378 343 12379
spec 13072 342 13073
* 343 351
* 13075 342
* 342 347
* 13077 406
= 13078 12386
* 1 342
= 13070 13080
spec 66 343 478
spec 13081 351 13082
refl 13076
law 13084
subst 13079 13075 13066 13083 13085
= 1 13078
* 13077 1
* 342 12366
= 13088 13089
* 406 5
* 13091 1
* 406 59
= 13092 13093
all 13094
spec 86 343 478
spec 13095 351 13096
spec 13090 342 13097
subst 13087 13076 13060 13098 13085
subst 13065 13076 13067 13086 13099
subst 13065 13067 783 13074 13100
refl 13061
law 13102
subst 13064 13060 783 13101 13103
* 13066 12355
spec 13072 12355 13073
* 13075 12355
* 13077 12358
= 13108 12416
refl 13107
law 13110
subst 13109 13075 13066 13083 13111
= 1 13108
spec 13090 12355 13097
subst 13113 13107 13057 13114 13111
subst 13059 13107 13105 13112 13115
subst 13059 13105 13061 13106 13116
subst 13059 13061 791 13104 13117
* 343 12427
* 342 12429
= 13120 13070
refl 13119
law 13122
subst 13121 12427 12356 12453 13123
* 880 1
* 342 12371
= 13125 13126
spec 13095 342 13096
spec 13127 870 13128
subst 13056 13119 13057 13124 13129
subst 13056 13057 791 13118 13130
refl 13053
law 13132
subst 13055 13048 791 13131 13133
+ 1 13050
= 13051 13135
= 13040 1
* 343 12470
* 342 12472
= 13139 1
* 352 13060
* 351 13062
= 13142 12477
refl 13141
law 13144
subst 13143 13060 783 13101 13145
* 352 343
* 13147 12355
* 12355 1
* 351 13070
= 13149 13150
spec 12492 343 12493
spec 13151 12355 13152
* 343 352
* 13154 12355
* 12382 12358
= 13156 12416
spec 13081 352 13082
refl 13155
law 13159
subst 13157 13154 13147 13158 13160
= 1 13156
* 12382 1
* 342 12477
= 13163 13164
spec 13095 352 13096
spec 13165 12355 13166
subst 13162 13155 13138 13167 13160
subst 13140 13155 13148 13161 13168
subst 13140 13148 13141 13153 13169
subst 13140 13141 784 13146 13170
* 343 12515
* 342 12517
= 13173 13070
refl 13172
law 13175
subst 13174 12515 12470 12540 13176
spec 13127 869 13128
subst 13137 13172 13138 13177 13178
subst 13137 13138 784 13171 13179
refl 13049
law 13181
subst 13136 13037 784 13180 13182
subst 13052 13053 10969 13134 13183
* 880 12551
+ 13040 13125
= 13185 13186
* 11035 8
* 11035 5
* 11035 1
+ 13189 13190
= 13188 13191
all 13192
spec 74 739 478
spec 13193 869 13194
spec 13187 870 13195
subst 13047 13049 10969 13184 13196
refl 13044
law 13198
subst 13046 13038 10969 13197 13199
+ 1 13041
= 13042 13201
refl 13039
law 13203
subst 13202 13037 784 13180 13204
subst 13043 13044 10970 13200 13205
spec 13187 871 13195
subst 13036 13039 10970 13206 13207
refl 13033
law 13209
subst 13035 13027 10970 13208 13210
+ 1 13030
= 13031 13212
= 13029 1
* 343 12583
* 342 12585
= 13216 1
* 343 12482
* 352 13218
* 342 12484
* 351 13220
= 13221 12477
= 13220 1
* 13147 342
spec 13151 342 13152
* 13154 342
* 12382 406
= 13227 12386
refl 13226
law 13229
subst 13228 13154 13147 13158 13230
= 1 13227
spec 13165 342 13166
subst 13232 13226 13218 13233 13230
subst 13223 13226 13224 13231 13234
subst 13223 13224 771 13225 13235
refl 13219
law 13237
subst 13222 13218 771 13236 13238
* 13147 12482
spec 13151 12482 13152
* 13154 12482
* 12382 12484
= 13243 12614
refl 13242
law 13245
subst 13244 13154 13147 13158 13246
= 1 13243
spec 13165 12482 13166
subst 13248 13242 13215 13249 13246
subst 13217 13242 13240 13247 13250
subst 13217 13240 13219 13241 13251
subst 13217 13219 772 13239 13252
* 343 12625
* 342 12627
= 13255 13070
refl 13254
law 13257
subst 13256 12625 12583 12651 13258
spec 13127 868 13128
subst 13214 13254 13215 13259 13260
subst 13214 13215 772 13253 13261
refl 13028
law 13263
subst 13213 13026 772 13262 13264
subst 13032 13033 10971 13211 13265
* 880 12662
+ 13029 13125
= 13267 13268
spec 13193 868 13194
spec 13269 872 13270
subst 13025 13028 10971 13266 13271
refl 13022
law 13273
subst 13024 13016 10971 13272 13274
+ 1 13019
= 13020 13276
= 13018 1
* 343 12676
* 342 12679
= 13280 1
* 343 12675
* 355 13282
* 342 12678
* 352 13284
= 13285 12686
= 13284 1
* 355 343
* 13288 342
* 12482 1
* 352 13070
= 13290 13291
spec 12697 343 12698
spec 13292 342 13293
* 343 355
* 13295 342
* 12496 406
= 13297 12386
spec 13081 355 13082
refl 13296
law 13300
subst 13298 13295 13288 13299 13301
= 1 13297
* 12496 1
* 342 12686
= 13304 13305
spec 13095 355 13096
spec 13306 342 13307
subst 13303 13296 13282 13308 13301
subst 13287 13296 13289 13302 13309
subst 13287 13289 753 13294 13310
refl 13283
law 13312
subst 13286 13282 753 13311 13313
* 13288 12675
spec 13292 12675 13293
* 13295 12675
* 12496 12678
= 13318 12726
refl 13317
law 13320
subst 13319 13295 13288 13299 13321
= 1 13318
spec 13306 12675 13307
subst 13323 13317 13279 13324 13321
subst 13281 13317 13315 13322 13325
subst 13281 13315 13283 13316 13326
subst 13281 13283 761 13314 13327
* 343 12737
* 342 12739
= 13330 13070
refl 13329
law 13332
subst 13331 12737 12676 12763 13333
spec 13127 867 13128
subst 13278 13329 13279 13334 13335
subst 13278 13279 761 13328 13336
refl 13017
law 13338
subst 13277 13015 761 13337 13339
subst 13021 13022 10972 13275 13340
* 880 12774
+ 13018 13125
= 13342 13343
spec 13193 867 13194
spec 13344 873 13345
subst 13014 13017 10972 13341 13346
refl 13011
law 13348
subst 13013 13006 10972 13347 13349
+ 1 13008
= 13009 13351
= 12998 1
* 343 12787
* 342 12789
= 13355 1
* 356 13282
* 355 13284
= 13358 12794
refl 13357
law 13360
subst 13359 13282 753 13311 13361
* 356 343
* 13363 12675
* 12675 1
* 355 13070
= 13365 13366
spec 12809 343 12810
spec 13367 12675 13368
* 343 356
* 13370 12675
* 12701 12678
= 13372 12726
spec 13081 356 13082
refl 13371
law 13375
subst 13373 13370 13363 13374 13376
= 1 13372
* 12701 1
* 342 12794
= 13379 13380
spec 13095 356 13096
spec 13381 12675 13382
subst 13378 13371 13354 13383 13376
subst 13356 13371 13364 13377 13384
subst 13356 13364 13357 13369 13385
subst 13356 13357 754 13362 13386
* 343 12832
* 342 12834
= 13389 13070
refl 13388
law 13391
subst 13390 12832 12787 12857 13392
spec 13127 866 13128
subst 13353 13388 13354 13393 13394
subst 13353 13354 754 13387 13395
refl 13007
law 13397
subst 13352 12995 754 13396 13398
subst 13010 13011 10973 13350 13399
* 880 12868
+ 12998 13125
= 13401 13402
spec 13193 866 13194
spec 13403 874 13404
subst 13005 13007 10973 13400 13405
refl 13002
law 13407
subst 13004 12996 10973 13406 13408
+ 1 12999
= 13000 13410
refl 12997
law 13412
subst 13411 12995 754 13396 13413
subst 13001 13002 10974 13409 13414
spec 13403 875 13404
subst 12994 12997 10974 13415 13416
refl 12991
law 13418
subst 12993 12985 10974 13417 13419
+ 1 12988
= 12989 13421
= 12987 1
* 343 12892
* 342 12894
= 13425 1
* 343 12799
* 356 13427
* 342 12801
* 355 13429
= 13430 12794
= 13429 1
* 13363 342
spec 13367 342 13368
* 13370 342
* 12701 406
= 13436 12386
refl 13435
law 13438
subst 13437 13370 13363 13374 13439
= 1 13436
spec 13381 342 13382
subst 13441 13435 13427 13442 13439
subst 13432 13435 13433 13440 13443
subst 13432 13433 740 13434 13444
refl 13428
law 13446
subst 13431 13427 740 13445 13447
* 13363 12799
spec 13367 12799 13368
* 13370 12799
* 12701 12801
= 13452 12923
refl 13451
law 13454
subst 13453 13370 13363 13374 13455
= 1 13452
spec 13381 12799 13382
subst 13457 13451 13424 13458 13455
subst 13426 13451 13449 13456 13459
subst 13426 13449 13428 13450 13460
subst 13426 13428 741 13448 13461
* 343 12934
* 342 12936
= 13464 13070
refl 13463
law 13466
subst 13465 12934 12892 12960 13467
spec 13127 865 13128
subst 13423 13463 13424 13468 13469
subst 13423 13424 741 13462 13470
refl 12986
law 13472
subst 13422 12984 741 13471 13473
subst 12990 12991 10975 13420 13474
* 880 12971
+ 12987 13125
= 13476 13477
spec 13193 865 13194
spec 13478 876 13479
subst 12983 12986 10975 13475 13480
refl 12274
law 13482
subst 12982 11901 10975 13481 13483
subst 12277 12278 11919 12980 13484
* 882 1
+ 13125 12457
= 13486 13487
+ 11035 5
* 13489 1
+ 13190 59
= 13490 13491
all 13492
spec 80 739 478
spec 13493 742 13494
spec 13488 877 13495
subst 11911 12274 11919 13485 13496
subst 11911 11919 10989 12272 13497
refl 11908
law 13499
subst 11910 11902 10989 13498 13500
+ 1 11905
= 11906 13502
refl 11903
law 13504
subst 13503 11901 10975 13481 13505
subst 11907 11908 10990 13501 13506
* 883 1
+ 13125 13486
= 13508 13509
spec 13493 858 13494
spec 13510 877 13511
subst 10968 11903 10990 13507 13512
subst 10968 10990 9723 11900 13513
refl 10965
law 13515
subst 10967 10959 9723 13514 13516
+ 1 10962
= 10963 13518
= 10961 1
* 736 865
* 736 876
+ 13521 13522
* 742 896
+ 12313 13524
= 13525 1
+ 738 13522
+ 762 13524
= 13528 1159
= 13524 1
* 736 866
* 736 875
+ 13531 13532
* 742 889
* 742 895
+ 13534 13535
= 13536 1
+ 752 13532
+ 977 13535
= 13539 1457
= 13535 1
* 736 874
+ 13531 13542
* 742 894
+ 13534 13544
= 13545 1
+ 752 13542
+ 977 13544
= 13548 1457
= 13544 1
* 736 867
* 736 873
+ 13551 13552
* 742 893
+ 12324 13554
= 13555 1
+ 760 13552
+ 774 13554
= 13558 1860
= 13554 1
* 736 868
* 736 872
+ 13561 13562
* 742 892
+ 12346 13564
= 13565 1
+ 770 13562
+ 792 13564
= 13568 2349
= 13564 1
* 736 869
* 736 871
+ 13571 13572
* 742 890
* 742 891
+ 13574 13575
= 13576 1
+ 782 13572
+ 996 13575
= 13579 3336
= 13575 1
* 736 870
+ 13571 13582
* 742 727
+ 13574 13584
= 13585 1
+ 782 13582
+ 996 13584
= 13588 3336
= 13584 1
* 351 13066
* 343 13591
* 347 13068
* 342 13593
= 13594 1
* 343 13066
* 351 13596
* 342 13068
* 347 13598
= 13599 12366
= 13598 1
* 13066 343
spec 13072 343 13073
* 13075 343
* 13077 342
= 13605 13080
refl 13604
law 13607
subst 13606 13075 13066 13083 13608
= 1 13605
spec 13090 343 13097
subst 13610 13604 13596 13611 13608
subst 13601 13604 13602 13609 13612
subst 13601 13602 781 13603 13613
refl 13597
law 13615
subst 13600 13596 781 13614 13616
* 13066 13066
spec 13072 13066 13073
* 13075 13066
* 13077 13068
* 1 13068
= 13621 13622
refl 13620
law 13624
subst 13623 13075 13066 13083 13625
= 1 13621
spec 13090 13066 13097
subst 13627 13620 13592 13628 13625
subst 13595 13620 13618 13626 13629
subst 13595 13618 13597 13619 13630
subst 13595 13597 790 13617 13631
* 343 870
* 343 13633
* 342 727
* 342 13635
= 13636 13070
= 13635 1
* 351 13075
* 347 13077
= 13640 12366
refl 13639
law 13642
subst 13641 13075 13066 13083 13643
* 13066 351
spec 13072 351 13073
* 13075 351
* 13077 347
= 13648 12443
refl 13647
law 13650
subst 13649 13075 13066 13083 13651
= 1 13648
spec 13090 351 13097
subst 13653 13647 13633 13654 13651
subst 13638 13647 13645 13652 13655
subst 13638 13645 13639 13646 13656
subst 13638 13639 13591 13644 13657
refl 13634
law 13659
subst 13637 13633 13591 13658 13660
* 742 1
* 342 13070
= 13662 13663
spec 13095 343 13096
spec 13664 870 13665
subst 13590 13634 13592 13661 13666
subst 13590 13592 790 13632 13667
refl 13587
law 13669
subst 13589 13582 790 13668 13670
+ 1 13584
= 13585 13672
= 13574 1
* 352 13066
* 343 13675
* 351 13068
* 342 13677
= 13678 1
* 352 13596
* 351 13598
= 13681 12477
refl 13680
law 13683
subst 13682 13596 781 13614 13684
* 13147 13066
spec 13151 13066 13152
* 13154 13066
* 12382 13068
= 13689 13622
refl 13688
law 13691
subst 13690 13154 13147 13158 13692
= 1 13689
spec 13165 13066 13166
subst 13694 13688 13676 13695 13692
subst 13679 13688 13686 13693 13696
subst 13679 13686 13680 13687 13697
subst 13679 13680 782 13685 13698
* 343 869
* 343 13700
* 342 890
* 342 13702
= 13703 13070
= 13702 1
* 352 13075
* 351 13077
= 13707 12477
refl 13706
law 13709
subst 13708 13075 13066 13083 13710
* 13147 351
spec 13151 351 13152
* 13154 351
* 12382 347
= 13715 12443
refl 13714
law 13717
subst 13716 13154 13147 13158 13718
= 1 13715
spec 13165 351 13166
subst 13720 13714 13700 13721 13718
subst 13705 13714 13712 13719 13722
subst 13705 13712 13706 13713 13723
subst 13705 13706 13675 13711 13724
refl 13701
law 13726
subst 13704 13700 13675 13725 13727
spec 13664 869 13665
subst 13674 13701 13676 13728 13729
subst 13674 13676 782 13699 13730
refl 13583
law 13732
subst 13673 13571 782 13731 13733
subst 13586 13587 9696 13671 13734
* 742 12551
+ 13574 13662
= 13736 13737
* 881 8
* 881 5
+ 13740 12457
= 13739 13741
all 13742
spec 74 736 478
spec 13743 869 13744
spec 13738 870 13745
subst 13581 13583 9696 13735 13746
refl 13578
law 13748
subst 13580 13572 9696 13747 13749
+ 1 13575
= 13576 13751
refl 13573
law 13753
subst 13752 13571 782 13731 13754
subst 13577 13578 9697 13750 13755
spec 13738 871 13745
subst 13570 13573 9697 13756 13757
refl 13567
law 13759
subst 13569 13562 9697 13758 13760
+ 1 13564
= 13565 13762
= 12346 1
* 352 13147
* 343 13765
= 12357 1
* 343 13147
* 352 13768
= 12363 12477
= 12362 1
* 13147 343
spec 13151 343 13152
* 13154 343
= 12383 13080
refl 13774
law 13776
subst 13775 13154 13147 13158 13777
= 1 12383
spec 13165 343 13166
subst 13779 13774 13768 13780 13777
subst 13771 13774 13772 13778 13781
subst 13771 13772 769 13773 13782
refl 13769
law 13784
subst 13770 13768 769 13783 13785
* 13147 13147
spec 13151 13147 13152
* 13154 13147
* 1 12355
= 12414 13790
refl 13789
law 13792
subst 13791 13154 13147 13158 13793
= 1 12414
spec 13165 13147 13166
subst 13795 13789 13766 13796 13793
subst 13767 13789 13787 13794 13797
subst 13767 13787 13769 13788 13798
subst 13767 13769 770 13786 13799
* 343 868
* 343 13801
= 12428 13070
= 12427 1
* 352 13154
= 12433 12477
refl 13805
law 13807
subst 13806 13154 13147 13158 13808
* 13147 352
spec 13151 352 13152
* 13154 352
= 12441 12641
refl 13812
law 13814
subst 13813 13154 13147 13158 13815
= 1 12441
spec 13165 352 13166
subst 13817 13812 13801 13818 13815
subst 13804 13812 13810 13816 13819
subst 13804 13810 13805 13811 13820
subst 13804 13805 13765 13809 13821
refl 13802
law 13823
subst 13803 13801 13765 13822 13824
spec 13664 868 13665
subst 13764 13802 13766 13825 13826
subst 13764 13766 770 13800 13827
refl 13563
law 13829
subst 13763 13561 770 13828 13830
subst 13566 13567 9698 13761 13831
* 742 12662
+ 12346 13662
= 13833 13834
spec 13743 868 13744
spec 13835 872 13836
subst 13560 13563 9698 13832 13837
refl 13557
law 13839
subst 13559 13552 9698 13838 13840
+ 1 13554
= 13555 13842
= 12324 1
* 355 13288
* 343 13845
= 12584 1
* 343 13288
* 355 13848
= 12589 12686
= 12588 1
* 13288 343
spec 13292 343 13293
* 13295 343
= 12596 13080
refl 13854
law 13856
subst 13855 13295 13288 13299 13857
= 1 12596
spec 13306 343 13307
subst 13859 13854 13848 13860 13857
subst 13851 13854 13852 13858 13861
subst 13851 13852 751 13853 13862
refl 13849
law 13864
subst 13850 13848 751 13863 13865
* 13288 13288
spec 13292 13288 13293
* 13295 13288
* 1 12482
= 12612 13870
refl 13869
law 13872
subst 13871 13295 13288 13299 13873
= 1 12612
spec 13306 13288 13307
subst 13875 13869 13846 13876 13873
subst 13847 13869 13867 13874 13877
subst 13847 13867 13849 13868 13878
subst 13847 13849 760 13866 13879
* 343 867
* 343 13881
= 12626 13070
= 12625 1
* 355 13295
= 12631 12686
refl 13885
law 13887
subst 13886 13295 13288 13299 13888
* 13288 355
spec 13292 355 13293
* 13295 355
= 12639 12753
refl 13892
law 13894
subst 13893 13295 13288 13299 13895
= 1 12639
spec 13306 355 13307
subst 13897 13892 13881 13898 13895
subst 13884 13892 13890 13896 13899
subst 13884 13890 13885 13891 13900
subst 13884 13885 13845 13889 13901
refl 13882
law 13903
subst 13883 13881 13845 13902 13904
spec 13664 867 13665
subst 13844 13882 13846 13905 13906
subst 13844 13846 760 13880 13907
refl 13553
law 13909
subst 13843 13551 760 13908 13910
subst 13556 13557 9699 13841 13911
* 742 12774
+ 12324 13662
= 13913 13914
spec 13743 867 13744
spec 13915 873 13916
subst 13550 13553 9699 13912 13917
refl 13547
law 13919
subst 13549 13542 9699 13918 13920
+ 1 13544
= 13545 13922
= 13534 1
* 356 13288
* 343 13925
* 355 12482
* 342 13927
= 13928 1
* 356 13848
* 355 12588
= 13931 12794
refl 13930
law 13933
subst 13932 13848 751 13863 13934
* 13363 13288
spec 13367 13288 13368
* 13370 13288
* 12701 12482
= 13939 13870
refl 13938
law 13941
subst 13940 13370 13363 13374 13942
= 1 13939
spec 13381 13288 13382
subst 13944 13938 13926 13945 13942
subst 13929 13938 13936 13943 13946
subst 13929 13936 13930 13937 13947
subst 13929 13930 752 13935 13948
* 343 866
* 343 13950
* 342 889
* 342 13952
= 13953 13070
= 13952 1
* 356 13295
* 355 12496
= 13957 12794
refl 13956
law 13959
subst 13958 13295 13288 13299 13960
* 13363 355
spec 13367 355 13368
* 13370 355
* 12701 352
= 13965 12753
refl 13964
law 13967
subst 13966 13370 13363 13374 13968
= 1 13965
spec 13381 355 13382
subst 13970 13964 13950 13971 13968
subst 13955 13964 13962 13969 13972
subst 13955 13962 13956 13963 13973
subst 13955 13956 13925 13961 13974
refl 13951
law 13976
subst 13954 13950 13925 13975 13977
spec 13664 866 13665
subst 13924 13951 13926 13978 13979
subst 13924 13926 752 13949 13980
refl 13543
law 13982
subst 13923 13531 752 13981 13983
subst 13546 13547 9700 13921 13984
* 742 12868
+ 13534 13662
= 13986 13987
spec 13743 866 13744
spec 13988 874 13989
subst 13541 13543 9700 13985 13990
refl 13538
law 13992
subst 13540 13532 9700 13991 13993
+ 1 13535
= 13536 13995
refl 13533
law 13997
subst 13996 13531 752 13981 13998
subst 13537 13538 9701 13994 13999
spec 13988 875 13989
subst 13530 13533 9701 14000 14001
refl 13527
law 14003
subst 13529 13522 9701 14002 14004
+ 1 13524
= 13525 14006
= 12313 1
* 356 13363
* 343 14009
= 12677 1
* 343 13363
* 356 14012
= 12683 12794
= 12682 1
* 13363 343
spec 13367 343 13368
* 13370 343
= 12702 13080
refl 14018
law 14020
subst 14019 13370 13363 13374 14021
= 1 12702
spec 13381 343 13382
subst 14023 14018 14012 14024 14021
subst 14015 14018 14016 14022 14025
subst 14015 14016 737 14017 14026
refl 14013
law 14028
subst 14014 14012 737 14027 14029
* 13363 13363
spec 13367 13363 13368
* 13370 13363
* 1 12675
= 12724 14034
refl 14033
law 14036
subst 14035 13370 13363 13374 14037
= 1 12724
spec 13381 13363 13382
subst 14039 14033 14010 14040 14037
subst 14011 14033 14031 14038 14041
subst 14011 14031 14013 14032 14042
subst 14011 14013 738 14030 14043
* 343 865
* 343 14045
= 12738 13070
= 12737 1
* 356 13370
= 12743 12794
refl 14049
law 14051
subst 14050 13370 13363 13374 14052
* 13363 356
spec 13367 356 13368
* 13370 356
= 12751 12950
refl 14056
law 14058
subst 14057 13370 13363 13374 14059
= 1 12751
spec 13381 356 13382
subst 14061 14056 14045 14062 14059
subst 14048 14056 14054 14060 14063
subst 14048 14054 14049 14055 14064
subst 14048 14049 14009 14053 14065
refl 14046
law 14067
subst 14047 14045 14009 14066 14068
spec 13664 865 13665
subst 14008 14046 14010 14069 14070
subst 14008 14010 738 14044 14071
refl 13523
law 14073
subst 14007 13521 738 14072 14074
subst 13526 13527 9702 14005 14075
* 742 12971
+ 12313 13662
= 14077 14078
spec 13743 865 13744
spec 14079 876 14080
subst 13520 13523 9702 14076 14081
refl 10960
law 14083
subst 13519 10958 9702 14082 14084
subst 10964 10965 9724 13517 14085
* 884 1
+ 13662 13508
= 14087 14088
+ 881 5
* 14090 1
+ 12457 59
= 14091 14092
all 14093
spec 80 736 478
spec 14094 859 14095
spec 14089 877 14096
subst 9695 10960 9724 14086 14097
subst 9695 9724 8060 10957 14098
refl 9692
law 14100
subst 9694 9686 8060 14099 14101
+ 1 9689
= 9690 14103
= 9688 1
* 733 865
* 733 876
+ 14106 14107
* 736 896
+ 13551 14109
= 14110 1
+ 735 14107
+ 760 14109
= 14113 1152
= 14109 1
* 733 866
* 733 875
+ 14116 14117
* 736 889
* 736 895
+ 14119 14120
= 14121 1
+ 750 14117
+ 976 14120
= 14124 1444
= 14120 1
* 733 874
+ 14116 14127
* 736 894
+ 14119 14129
= 14130 1
+ 750 14127
+ 976 14129
= 14133 1444
= 14129 1
* 733 867
* 733 873
+ 14136 14137
* 736 893
+ 13561 14139
= 14140 1
+ 759 14137
+ 770 14139
= 14143 1853
= 14139 1
* 733 868
* 733 872
+ 14146 14147
* 736 892
+ 13582 14149
= 14150 1
+ 768 14147
+ 790 14149
= 14153 1502
= 14149 1
* 733 869
* 733 871
+ 14156 14157
* 736 890
* 736 891
+ 14159 14160
= 14161 1
+ 780 14157
+ 994 14160
= 14164 3323
= 14160 1
* 733 870
+ 14156 14167
* 736 727
+ 14159 14169
= 14170 1
+ 780 14167
+ 994 14169
= 14173 3323
= 14169 1
* 351 346
* 351 14176
* 346 14177
* 347 343
* 347 14179
* 343 14180
= 14181 1
* 346 14176
* 351 14183
* 343 14179
* 347 14185
= 14186 12366
= 14185 1
* 14176 346
* 14179 1
* 343 1
* 347 14191
= 14190 14192
spec 12378 346 12379
spec 14193 346 14194
* 346 351
* 14196 346
* 343 347
* 14198 343
* 1 343
= 14199 14200
= 14191 14200
spec 66 346 478
spec 14202 351 14203
refl 14197
law 14205
subst 14201 14196 14176 14204 14206
= 1 14199
* 14198 1
* 343 12366
= 14209 14210
* 342 5
* 14212 1
* 342 59
= 14213 14214
all 14215
spec 86 346 478
spec 14216 351 14217
spec 14211 346 14218
subst 14208 14197 14183 14219 14206
subst 14188 14197 14189 14207 14220
subst 14188 14189 779 14195 14221
refl 14184
law 14223
subst 14187 14183 779 14222 14224
* 14176 14176
spec 14193 14176 14194
* 14196 14176
* 14198 14179
* 1 14179
= 14229 14230
refl 14228
law 14232
subst 14231 14196 14176 14204 14233
= 1 14229
spec 14211 14176 14218
subst 14235 14228 14178 14236 14233
subst 14182 14228 14226 14234 14237
subst 14182 14226 14184 14227 14238
subst 14182 14184 789 14225 14239
* 346 870
* 346 14241
* 343 727
* 343 14243
= 14244 14191
= 14243 1
* 351 14196
* 347 14198
= 14248 12366
refl 14247
law 14250
subst 14249 14196 14176 14204 14251
* 14176 351
spec 14193 351 14194
* 14196 351
* 14198 347
= 14256 12443
refl 14255
law 14258
subst 14257 14196 14176 14204 14259
= 1 14256
spec 14211 351 14218
subst 14261 14255 14241 14262 14259
subst 14246 14255 14253 14260 14263
subst 14246 14253 14247 14254 14264
subst 14246 14247 14177 14252 14265
refl 14242
law 14267
subst 14245 14241 14177 14266 14268
* 736 1
* 343 14191
= 14270 14271
spec 14216 346 14217
spec 14272 870 14273
subst 14175 14242 14178 14269 14274
subst 14175 14178 789 14240 14275
refl 14172
law 14277
subst 14174 14167 789 14276 14278
+ 1 14169
= 14170 14280
= 14159 1
* 352 14176
* 346 14283
* 351 14179
* 343 14285
= 14286 1
* 352 14183
* 351 14185
= 14289 12477
refl 14288
law 14291
subst 14290 14183 779 14222 14292
* 352 346
* 14294 14176
* 13066 1
* 351 14191
= 14296 14297
spec 12492 346 12493
spec 14298 14176 14299
* 346 352
* 14301 14176
* 13075 14179
= 14303 14230
spec 14202 352 14203
refl 14302
law 14306
subst 14304 14301 14294 14305 14307
= 1 14303
* 13075 1
* 343 12477
= 14310 14311
spec 14216 352 14217
spec 14312 14176 14313
subst 14309 14302 14284 14314 14307
subst 14287 14302 14295 14308 14315
subst 14287 14295 14288 14300 14316
subst 14287 14288 780 14293 14317
* 346 869
* 346 14319
* 343 890
* 343 14321
= 14322 14191
= 14321 1
* 352 14196
* 351 14198
= 14326 12477
refl 14325
law 14328
subst 14327 14196 14176 14204 14329
* 14294 351
spec 14298 351 14299
* 14301 351
* 13075 347
= 14334 12443
refl 14333
law 14336
subst 14335 14301 14294 14305 14337
= 1 14334
spec 14312 351 14313
subst 14339 14333 14319 14340 14337
subst 14324 14333 14331 14338 14341
subst 14324 14331 14325 14332 14342
subst 14324 14325 14283 14330 14343
refl 14320
law 14345
subst 14323 14319 14283 14344 14346
spec 14272 869 14273
subst 14282 14320 14284 14347 14348
subst 14282 14284 780 14318 14349
refl 14168
law 14351
subst 14281 14156 780 14350 14352
subst 14171 14172 8026 14279 14353
* 736 12551
+ 14159 14270
= 14355 14356
* 742 8
* 742 5
+ 14359 13662
= 14358 14360
all 14361
spec 74 733 478
spec 14362 869 14363
spec 14357 870 14364
subst 14166 14168 8026 14354 14365
refl 14163
law 14367
subst 14165 14157 8026 14366 14368
+ 1 14160
= 14161 14370
refl 14158
law 14372
subst 14371 14156 780 14350 14373
subst 14162 14163 8027 14369 14374
spec 14357 871 14364
subst 14155 14158 8027 14375 14376
refl 14152
law 14378
subst 14154 14147 8027 14377 14379
+ 1 14149
= 14150 14381
= 13582 1
* 352 14294
* 346 14384
= 13592 1
* 346 14294
* 352 14387
= 13597 12477
= 13596 1
* 14294 346
spec 14298 346 14299
* 14301 346
= 13604 14200
refl 14393
law 14395
subst 14394 14301 14294 14305 14396
= 1 13604
spec 14312 346 14313
subst 14398 14393 14387 14399 14396
subst 14390 14393 14391 14397 14400
subst 14390 14391 767 14392 14401
refl 14388
law 14403
subst 14389 14387 767 14402 14404
* 14294 14294
spec 14298 14294 14299
* 14301 14294
* 1 13066
= 13620 14409
refl 14408
law 14411
subst 14410 14301 14294 14305 14412
= 1 13620
spec 14312 14294 14313
subst 14414 14408 14385 14415 14412
subst 14386 14408 14406 14413 14416
subst 14386 14406 14388 14407 14417
subst 14386 14388 768 14405 14418
* 346 868
* 346 14420
= 13634 14191
= 13633 1
* 352 14301
= 13639 12477
refl 14424
law 14426
subst 14425 14301 14294 14305 14427
* 14294 352
spec 14298 352 14299
* 14301 352
= 13647 12641
refl 14431
law 14433
subst 14432 14301 14294 14305 14434
= 1 13647
spec 14312 352 14313
subst 14436 14431 14420 14437 14434
subst 14423 14431 14429 14435 14438
subst 14423 14429 14424 14430 14439
subst 14423 14424 14384 14428 14440
refl 14421
law 14442
subst 14422 14420 14384 14441 14443
spec 14272 868 14273
subst 14383 14421 14385 14444 14445
subst 14383 14385 768 14419 14446
refl 14148
law 14448
subst 14382 14146 768 14447 14449
subst 14151 14152 8028 14380 14450
* 736 12662
+ 13582 14270
= 14452 14453
spec 14362 868 14363
spec 14454 872 14455
subst 14145 14148 8028 14451 14456
refl 14142
law 14458
subst 14144 14137 8028 14457 14459
+ 1 14139
= 14140 14461
= 13561 1
* 355 346
* 355 14464
* 346 14465
= 13766 1
* 346 14464
* 355 14468
= 13769 12686
= 13768 1
* 14464 346
* 13147 1
* 352 14191
= 14473 14474
spec 12697 346 12698
spec 14475 346 14476
* 346 355
* 14478 346
= 13774 14200
spec 14202 355 14203
refl 14479
law 14482
subst 14480 14478 14464 14481 14483
= 1 13774
* 13154 1
* 343 12686
= 14486 14487
spec 14216 355 14217
spec 14488 346 14489
subst 14485 14479 14468 14490 14483
subst 14471 14479 14472 14484 14491
subst 14471 14472 749 14477 14492
refl 14469
law 14494
subst 14470 14468 749 14493 14495
* 14464 14464
spec 14475 14464 14476
* 14478 14464
* 1 13147
= 13789 14500
refl 14499
law 14502
subst 14501 14478 14464 14481 14503
= 1 13789
spec 14488 14464 14489
subst 14505 14499 14466 14506 14503
subst 14467 14499 14497 14504 14507
subst 14467 14497 14469 14498 14508
subst 14467 14469 759 14496 14509
* 346 867
* 346 14511
= 13802 14191
= 13801 1
* 355 14478
= 13805 12686
refl 14515
law 14517
subst 14516 14478 14464 14481 14518
* 14464 355
spec 14475 355 14476
* 14478 355
= 13812 12753
refl 14522
law 14524
subst 14523 14478 14464 14481 14525
= 1 13812
spec 14488 355 14489
subst 14527 14522 14511 14528 14525
subst 14514 14522 14520 14526 14529
subst 14514 14520 14515 14521 14530
subst 14514 14515 14465 14519 14531
refl 14512
law 14533
subst 14513 14511 14465 14532 14534
spec 14272 867 14273
subst 14463 14512 14466 14535 14536
subst 14463 14466 759 14510 14537
refl 14138
law 14539
subst 14462 14136 759 14538 14540
subst 14141 14142 8029 14460 14541
* 736 12774
+ 13561 14270
= 14543 14544
spec 14362 867 14363
spec 14545 873 14546
subst 14135 14138 8029 14542 14547
refl 14132
law 14549
subst 14134 14127 8029 14548 14550
+ 1 14129
= 14130 14552
= 14119 1
* 356 14464
* 346 14555
* 355 13147
* 343 14557
= 14558 1
* 356 14468
* 355 13768
= 14561 12794
refl 14560
law 14563
subst 14562 14468 749 14493 14564
* 356 346
* 14566 14464
* 13288 1
* 355 14191
= 14568 14569
spec 12809 346 12810
spec 14570 14464 14571
* 346 356
* 14573 14464
* 13295 13147
= 14575 14500
spec 14202 356 14203
refl 14574
law 14578
subst 14576 14573 14566 14577 14579
= 1 14575
* 13295 1
* 343 12794
= 14582 14583
spec 14216 356 14217
spec 14584 14464 14585
subst 14581 14574 14556 14586 14579
subst 14559 14574 14567 14580 14587
subst 14559 14567 14560 14572 14588
subst 14559 14560 750 14565 14589
* 346 866
* 346 14591
* 343 889
* 343 14593
= 14594 14191
= 14593 1
* 356 14478
* 355 13154
= 14598 12794
refl 14597
law 14600
subst 14599 14478 14464 14481 14601
* 14566 355
spec 14570 355 14571
* 14573 355
* 13295 352
= 14606 12753
refl 14605
law 14608
subst 14607 14573 14566 14577 14609
= 1 14606
spec 14584 355 14585
subst 14611 14605 14591 14612 14609
subst 14596 14605 14603 14610 14613
subst 14596 14603 14597 14604 14614
subst 14596 14597 14555 14602 14615
refl 14592
law 14617
subst 14595 14591 14555 14616 14618
spec 14272 866 14273
subst 14554 14592 14556 14619 14620
subst 14554 14556 750 14590 14621
refl 14128
law 14623
subst 14553 14116 750 14622 14624
subst 14131 14132 8030 14551 14625
* 736 12868
+ 14119 14270
= 14627 14628
spec 14362 866 14363
spec 14629 874 14630
subst 14126 14128 8030 14626 14631
refl 14123
law 14633
subst 14125 14117 8030 14632 14634
+ 1 14120
= 14121 14636
refl 14118
law 14638
subst 14637 14116 750 14622 14639
subst 14122 14123 8031 14635 14640
spec 14629 875 14630
subst 14115 14118 8031 14641 14642
refl 14112
law 14644
subst 14114 14107 8031 14643 14645
+ 1 14109
= 14110 14647
= 13551 1
* 356 14566
* 346 14650
= 13846 1
* 346 14566
* 356 14653
= 13849 12794
= 13848 1
* 14566 346
spec 14570 346 14571
* 14573 346
= 13854 14200
refl 14659
law 14661
subst 14660 14573 14566 14577 14662
= 1 13854
spec 14584 346 14585
subst 14664 14659 14653 14665 14662
subst 14656 14659 14657 14663 14666
subst 14656 14657 734 14658 14667
refl 14654
law 14669
subst 14655 14653 734 14668 14670
* 14566 14566
spec 14570 14566 14571
* 14573 14566
* 1 13288
= 13869 14675
refl 14674
law 14677
subst 14676 14573 14566 14577 14678
= 1 13869
spec 14584 14566 14585
subst 14680 14674 14651 14681 14678
subst 14652 14674 14672 14679 14682
subst 14652 14672 14654 14673 14683
subst 14652 14654 735 14671 14684
* 346 865
* 346 14686
= 13882 14191
= 13881 1
* 356 14573
= 13885 12794
refl 14690
law 14692
subst 14691 14573 14566 14577 14693
* 14566 356
spec 14570 356 14571
* 14573 356
= 13892 12950
refl 14697
law 14699
subst 14698 14573 14566 14577 14700
= 1 13892
spec 14584 356 14585
subst 14702 14697 14686 14703 14700
subst 14689 14697 14695 14701 14704
subst 14689 14695 14690 14696 14705
subst 14689 14690 14650 14694 14706
refl 14687
law 14708
subst 14688 14686 14650 14707 14709
spec 14272 865 14273
subst 14649 14687 14651 14710 14711
subst 14649 14651 735 14685 14712
refl 14108
law 14714
subst 14648 14106 735 14713 14715
subst 14111 14112 8032 14646 14716
* 736 12971
+ 13551 14270
= 14718 14719
spec 14362 865 14363
spec 14720 876 14721
subst 14105 14108 8032 14717 14722
refl 9687
law 14724
subst 14104 9685 8032 14723 14725
subst 9691 9692 8061 14102 14726
* 885 1
+ 14270 14087
= 14728 14729
+ 742 5
* 14731 1
+ 13662 59
= 14732 14733
all 14734
spec 80 733 478
spec 14735 860 14736
spec 14730 877 14737
subst 8025 9687 8061 14727 14738
subst 8025 8061 6334 9684 14739
refl 8022
law 14741
subst 8024 8017 6334 14740 14742
+ 1 8019
= 8020 14744
= 6292 1
* 730 865
* 730 876
+ 14747 14748
* 879 867
* 879 896
+ 14750 14751
= 14752 1
+ 732 14748
+ 969 14751
= 14755 1139
= 14751 1
* 730 866
* 730 875
+ 14758 14759
* 879 889
* 879 895
+ 14761 14762
= 14763 1
+ 748 14759
+ 975 14762
= 14766 1419
= 14762 1
* 730 874
+ 14758 14769
* 879 894
+ 14761 14771
= 14772 1
+ 748 14769
+ 975 14771
= 14775 1419
= 14771 1
* 730 867
* 730 873
+ 14778 14779
* 879 868
* 879 893
+ 14781 14782
= 14783 1
+ 758 14779
+ 982 14782
= 14786 1840
= 14782 1
* 730 868
* 730 872
+ 14789 14790
* 879 870
* 879 892
+ 14792 14793
= 14794 1
+ 766 14790
+ 986 14793
= 14797 2330
= 14793 1
* 730 869
* 730 871
+ 14800 14801
* 879 890
* 879 891
+ 14803 14804
= 14805 1
+ 778 14801
+ 992 14804
= 14808 3298
= 14804 1
* 730 870
+ 14800 14811
* 879 727
+ 14803 14813
= 14814 1
+ 778 14811
+ 992 14813
= 14817 3298
= 14813 1
* 347 14177
* 346 14180
= 14821 1
* 347 14176
* 351 14823
* 346 14179
* 347 14825
= 14826 12366
= 14825 1
* 890 346
* 730 1
* 346 1
* 347 14831
= 14830 14832
spec 12378 347 12379
spec 14833 346 14834
* 347 351
* 14836 346
* 346 347
* 14838 343
= 14839 14200
* 1 346
= 14831 14841
spec 66 347 478
spec 14842 351 14843
refl 14837
law 14845
subst 14840 14836 890 14844 14846
= 1 14839
* 14838 1
* 346 12366
= 14849 14850
* 343 5
* 14852 1
* 343 59
= 14853 14854
all 14855
spec 86 347 478
spec 14856 351 14857
spec 14851 346 14858
subst 14848 14837 14823 14859 14846
subst 14828 14837 14829 14847 14860
subst 14828 14829 777 14835 14861
refl 14824
law 14863
subst 14827 14823 777 14862 14864
* 890 14176
spec 14833 14176 14834
* 14836 14176
* 14838 14179
= 14869 14230
refl 14868
law 14871
subst 14870 14836 890 14844 14872
= 1 14869
spec 14851 14176 14858
subst 14874 14868 14820 14875 14872
subst 14822 14868 14866 14873 14876
subst 14822 14866 14824 14867 14877
subst 14822 14824 788 14865 14878
* 347 14241
* 346 14243
= 14881 14831
refl 14880
law 14883
subst 14882 14241 14177 14266 14884
* 879 1
* 346 14191
= 14886 14887
spec 14856 346 14857
spec 14888 870 14889
subst 14819 14880 14820 14885 14890
subst 14819 14820 788 14879 14891
refl 14816
law 14893
subst 14818 14811 788 14892 14894
+ 1 14813
= 14814 14896
= 14803 1
* 347 14283
* 346 14285
= 14900 1
* 352 14823
* 351 14825
= 14903 12477
refl 14902
law 14905
subst 14904 14823 777 14862 14906
* 352 347
* 14908 14176
* 14176 1
* 351 14831
= 14910 14911
spec 12492 347 12493
spec 14912 14176 14913
* 347 352
* 14915 14176
* 14196 14179
= 14917 14230
spec 14842 352 14843
refl 14916
law 14920
subst 14918 14915 14908 14919 14921
= 1 14917
* 14196 1
* 346 12477
= 14924 14925
spec 14856 352 14857
spec 14926 14176 14927
subst 14923 14916 14899 14928 14921
subst 14901 14916 14909 14922 14929
subst 14901 14909 14902 14914 14930
subst 14901 14902 778 14907 14931
* 347 14319
* 346 14321
= 14934 14831
refl 14933
law 14936
subst 14935 14319 14283 14344 14937
spec 14888 869 14889
subst 14898 14933 14899 14938 14939
subst 14898 14899 778 14932 14940
refl 14812
law 14942
subst 14897 14800 778 14941 14943
subst 14815 14816 3831 14895 14944
* 879 12551
+ 14803 14886
= 14946 14947
* 739 8
* 739 5
* 739 1
+ 14950 14951
= 14949 14952
all 14953
spec 74 730 478
spec 14954 869 14955
spec 14948 870 14956
subst 14810 14812 3831 14945 14957
refl 14807
law 14959
subst 14809 14801 3831 14958 14960
+ 1 14804
= 14805 14962
refl 14802
law 14964
subst 14963 14800 778 14941 14965
subst 14806 14807 3832 14961 14966
spec 14948 871 14956
subst 14799 14802 3832 14967 14968
refl 14796
law 14970
subst 14798 14790 3832 14969 14971
+ 1 14793
= 14794 14973
= 14792 1
* 347 14384
* 346 13591
= 14977 1
* 347 14294
* 352 14979
* 346 13066
* 351 14981
= 14982 12477
= 14981 1
* 14908 346
spec 14912 346 14913
* 14915 346
* 14196 343
= 14988 14200
refl 14987
law 14990
subst 14989 14915 14908 14919 14991
= 1 14988
spec 14926 346 14927
subst 14993 14987 14979 14994 14991
subst 14984 14987 14985 14992 14995
subst 14984 14985 765 14986 14996
refl 14980
law 14998
subst 14983 14979 765 14997 14999
* 14908 14294
spec 14912 14294 14913
* 14915 14294
* 14196 13066
= 15004 14409
refl 15003
law 15006
subst 15005 14915 14908 14919 15007
= 1 15004
spec 14926 14294 14927
subst 15009 15003 14976 15010 15007
subst 14978 15003 15001 15008 15011
subst 14978 15001 14980 15002 15012
subst 14978 14980 766 15000 15013
* 347 14420
* 346 13633
= 15016 14831
refl 15015
law 15018
subst 15017 14420 14384 14441 15019
spec 14888 868 14889
subst 14975 15015 14976 15020 15021
subst 14975 14976 766 15014 15022
refl 14791
law 15024
subst 14974 14789 766 15023 15025
subst 14795 14796 3833 14972 15026
* 879 12662
+ 14792 14886
= 15028 15029
spec 14954 868 14955
spec 15030 872 15031
subst 14788 14791 3833 15027 15032
refl 14785
law 15034
subst 14787 14779 3833 15033 15035
+ 1 14782
= 14783 15037
= 14781 1
* 347 14465
* 346 13765
= 15041 1
* 347 14464
* 355 15043
* 346 13147
* 352 15045
= 15046 12686
= 15045 1
* 355 347
* 15049 346
* 14294 1
* 352 14831
= 15051 15052
spec 12697 347 12698
spec 15053 346 15054
* 347 355
* 15056 346
* 14301 343
= 15058 14200
spec 14842 355 14843
refl 15057
law 15061
subst 15059 15056 15049 15060 15062
= 1 15058
* 14301 1
* 346 12686
= 15065 15066
spec 14856 355 14857
spec 15067 346 15068
subst 15064 15057 15043 15069 15062
subst 15048 15057 15050 15063 15070
subst 15048 15050 747 15055 15071
refl 15044
law 15073
subst 15047 15043 747 15072 15074
* 15049 14464
spec 15053 14464 15054
* 15056 14464
* 14301 13147
= 15079 14500
refl 15078
law 15081
subst 15080 15056 15049 15060 15082
= 1 15079
spec 15067 14464 15068
subst 15084 15078 15040 15085 15082
subst 15042 15078 15076 15083 15086
subst 15042 15076 15044 15077 15087
subst 15042 15044 758 15075 15088
* 347 14511
* 346 13801
= 15091 14831
refl 15090
law 15093
subst 15092 14511 14465 14532 15094
spec 14888 867 14889
subst 15039 15090 15040 15095 15096
subst 15039 15040 758 15089 15097
refl 14780
law 15099
subst 15038 14778 758 15098 15100
subst 14784 14785 3834 15036 15101
* 879 12774
+ 14781 14886
= 15103 15104
spec 14954 867 14955
spec 15105 873 15106
subst 14777 14780 3834 15102 15107
refl 14774
law 15109
subst 14776 14769 3834 15108 15110
+ 1 14771
= 14772 15112
= 14761 1
* 347 14555
* 346 14557
= 15116 1
* 356 15043
* 355 15045
= 15119 12794
refl 15118
law 15121
subst 15120 15043 747 15072 15122
* 356 347
* 15124 14464
* 14464 1
* 355 14831
= 15126 15127
spec 12809 347 12810
spec 15128 14464 15129
* 347 356
* 15131 14464
* 14478 13147
= 15133 14500
spec 14842 356 14843
refl 15132
law 15136
subst 15134 15131 15124 15135 15137
= 1 15133
* 14478 1
* 346 12794
= 15140 15141
spec 14856 356 14857
spec 15142 14464 15143
subst 15139 15132 15115 15144 15137
subst 15117 15132 15125 15138 15145
subst 15117 15125 15118 15130 15146
subst 15117 15118 748 15123 15147
* 347 14591
* 346 14593
= 15150 14831
refl 15149
law 15152
subst 15151 14591 14555 14616 15153
spec 14888 866 14889
subst 15114 15149 15115 15154 15155
subst 15114 15115 748 15148 15156
refl 14770
law 15158
subst 15113 14758 748 15157 15159
subst 14773 14774 3835 15111 15160
* 879 12868
+ 14761 14886
= 15162 15163
spec 14954 866 14955
spec 15164 874 15165
subst 14768 14770 3835 15161 15166
refl 14765
law 15168
subst 14767 14759 3835 15167 15169
+ 1 14762
= 14763 15171
refl 14760
law 15173
subst 15172 14758 748 15157 15174
subst 14764 14765 3836 15170 15175
spec 15164 875 15165
subst 14757 14760 3836 15176 15177
refl 14754
law 15179
subst 14756 14748 3836 15178 15180
+ 1 14751
= 14752 15182
= 14750 1
* 347 14650
* 346 13845
= 15186 1
* 347 14566
* 356 15188
* 346 13288
* 355 15190
= 15191 12794
= 15190 1
* 15124 346
spec 15128 346 15129
* 15131 346
* 14478 343
= 15197 14200
refl 15196
law 15199
subst 15198 15131 15124 15135 15200
= 1 15197
spec 15142 346 15143
subst 15202 15196 15188 15203 15200
subst 15193 15196 15194 15201 15204
subst 15193 15194 731 15195 15205
refl 15189
law 15207
subst 15192 15188 731 15206 15208
* 15124 14566
spec 15128 14566 15129
* 15131 14566
* 14478 13288
= 15213 14675
refl 15212
law 15215
subst 15214 15131 15124 15135 15216
= 1 15213
spec 15142 14566 15143
subst 15218 15212 15185 15219 15216
subst 15187 15212 15210 15217 15220
subst 15187 15210 15189 15211 15221
subst 15187 15189 732 15209 15222
* 347 14686
* 346 13881
= 15225 14831
refl 15224
law 15227
subst 15226 14686 14650 14707 15228
spec 14888 865 14889
subst 15184 15224 15185 15229 15230
subst 15184 15185 732 15223 15231
refl 14749
law 15233
subst 15183 14747 732 15232 15234
subst 14753 14754 3837 15181 15235
* 879 12971
+ 14750 14886
= 15237 15238
spec 14954 865 14955
spec 15239 876 15240
subst 14746 14749 3837 15236 15241
refl 8018
law 15243
subst 14745 6289 3837 15242 15244
subst 8021 8022 6335 14743 15245
* 886 1
+ 14886 14728
= 15247 15248
+ 739 5
* 15250 1
+ 14951 59
= 15251 15252
all 15253
spec 80 730 478
spec 15254 861 15255
spec 15249 877 15256
subst 6299 8018 6335 15246 15257
subst 6299 6335 3879 8016 15258
refl 6296
law 15260
subst 6298 6290 3879 15259 15261
+ 1 6293
= 6294 15263
refl 6291
law 15265
subst 15264 6289 3837 15242 15266
subst 6295 6296 3880 15262 15267
* 887 1
+ 14886 15247
= 15269 15270
spec 15254 862 15255
spec 15271 877 15272
subst 3830 6291 3880 15268 15273
subst 3830 3880 955 6288 15274
refl 3827
law 15276
subst 3829 3821 955 15275 15277
+ 1 3824
= 3825 15279
= 3823 1
* 727 865
* 727 876
+ 15282 15283
* 733 896
+ 14136 15285
= 15286 1
+ 729 15283
+ 759 15285
= 15289 1067
= 15285 1
* 727 866
* 727 875
+ 15292 15293
* 733 889
* 733 895
+ 15295 15296
= 15297 1
+ 746 15293
+ 957 15296
= 15300 1176
= 15296 1
* 727 874
+ 15292 15303
* 733 894
+ 15295 15305
= 15306 1
+ 746 15303
+ 957 15305
= 15309 1176
= 15305 1
* 727 867
* 727 873
+ 15312 15313
* 733 893
+ 14146 15315
= 15316 1
+ 757 15313
+ 768 15315
= 15319 1498
= 15315 1
* 727 868
* 727 872
+ 15322 15323
* 733 892
+ 14167 15325
= 15326 1
+ 764 15323
+ 789 15325
= 15329 1877
= 15325 1
* 727 869
* 727 871
+ 15332 15333
* 733 890
* 733 891
+ 15335 15336
= 15337 1
+ 776 15333
+ 959 15336
= 15340 2366
= 15336 1
* 727 870
+ 15332 15343
* 733 727
+ 15335 15345
= 15346 1
+ 776 15343
+ 959 15345
= 15349 2366
= 15345 1
* 351 890
* 347 15352
* 347 730
* 346 15354
= 15355 1
* 347 890
* 351 15357
* 346 730
* 347 15359
= 15360 12366
= 15359 1
* 890 347
spec 14833 347 14834
* 14836 347
* 14838 346
= 15366 14841
refl 15365
law 15368
subst 15367 14836 890 14844 15369
= 1 15366
spec 14851 347 14858
subst 15371 15365 15357 15372 15369
subst 15362 15365 15363 15370 15373
subst 15362 15363 775 15364 15374
refl 15358
law 15376
subst 15361 15357 775 15375 15377
* 890 890
spec 14833 890 14834
* 14836 890
* 14838 730
* 1 730
= 15382 15383
refl 15381
law 15385
subst 15384 14836 890 14844 15386
= 1 15382
spec 14851 890 14858
subst 15388 15381 15353 15389 15386
subst 15356 15381 15379 15387 15390
subst 15356 15379 15358 15380 15391
subst 15356 15358 787 15378 15392
* 347 870
* 347 15394
* 346 727
* 346 15396
= 15397 14831
= 15396 1
* 351 14836
* 347 14838
= 15401 12366
refl 15400
law 15403
subst 15402 14836 890 14844 15404
* 890 351
spec 14833 351 14834
* 14836 351
* 14838 347
= 15409 12443
refl 15408
law 15411
subst 15410 14836 890 14844 15412
= 1 15409
spec 14851 351 14858
subst 15414 15408 15394 15415 15412
subst 15399 15408 15406 15413 15416
subst 15399 15406 15400 15407 15417
subst 15399 15400 15352 15405 15418
refl 15395
law 15420
subst 15398 15394 15352 15419 15421
* 733 1
* 346 14831
= 15423 15424
spec 14856 347 14857
spec 15425 870 15426
subst 15351 15395 15353 15422 15427
subst 15351 15353 787 15393 15428
refl 15348
law 15430
subst 15350 15343 787 15429 15431
+ 1 15345
= 15346 15433
= 15335 1
* 352 890
* 347 15436
* 346 777
= 15438 1
* 352 15357
* 351 15359
= 15441 12477
refl 15440
law 15443
subst 15442 15357 775 15375 15444
* 14908 890
spec 14912 890 14913
* 14915 890
* 14196 730
= 15449 15383
refl 15448
law 15451
subst 15450 14915 14908 14919 15452
= 1 15449
spec 14926 890 14927
subst 15454 15448 15437 15455 15452
subst 15439 15448 15446 15453 15456
subst 15439 15446 15440 15447 15457
subst 15439 15440 776 15445 15458
* 347 869
* 347 15460
* 346 890
* 346 15462
= 15463 14831
= 15462 1
* 352 14836
* 351 14838
= 15467 12477
refl 15466
law 15469
subst 15468 14836 890 14844 15470
* 14908 351
spec 14912 351 14913
* 14915 351
* 14196 347
= 15475 12443
refl 15474
law 15477
subst 15476 14915 14908 14919 15478
= 1 15475
spec 14926 351 14927
subst 15480 15474 15460 15481 15478
subst 15465 15474 15472 15479 15482
subst 15465 15472 15466 15473 15483
subst 15465 15466 15436 15471 15484
refl 15461
law 15486
subst 15464 15460 15436 15485 15487
spec 15425 869 15426
subst 15435 15461 15437 15488 15489
subst 15435 15437 776 15459 15490
refl 15344
law 15492
subst 15434 15332 776 15491 15493
subst 15347 15348 900 15432 15494
* 733 12551
+ 15335 15423
= 15496 15497
* 736 8
* 736 5
+ 15500 14270
= 15499 15501
all 15502
spec 74 727 478
spec 15503 869 15504
spec 15498 870 15505
subst 15342 15344 900 15495 15506
refl 15339
law 15508
subst 15341 15333 900 15507 15509
+ 1 15336
= 15337 15511
refl 15334
law 15513
subst 15512 15332 776 15491 15514
subst 15338 15339 901 15510 15515
spec 15498 871 15505
subst 15331 15334 901 15516 15517
refl 15328
law 15519
subst 15330 15323 901 15518 15520
+ 1 15325
= 15326 15522
= 14167 1
* 352 14908
* 347 15525
= 14178 1
* 347 14908
* 352 15528
= 14184 12477
= 14183 1
* 14908 347
spec 14912 347 14913
* 14915 347
= 14197 14841
refl 15534
law 15536
subst 15535 14915 14908 14919 15537
= 1 14197
spec 14926 347 14927
subst 15539 15534 15528 15540 15537
subst 15531 15534 15532 15538 15541
subst 15531 15532 763 15533 15542
refl 15529
law 15544
subst 15530 15528 763 15543 15545
* 14908 14908
spec 14912 14908 14913
* 14915 14908
* 1 14176
= 14228 15550
refl 15549
law 15552
subst 15551 14915 14908 14919 15553
= 1 14228
spec 14926 14908 14927
subst 15555 15549 15526 15556 15553
subst 15527 15549 15547 15554 15557
subst 15527 15547 15529 15548 15558
subst 15527 15529 764 15546 15559
* 347 868
* 347 15561
= 14242 14831
= 14241 1
* 352 14915
= 14247 12477
refl 15565
law 15567
subst 15566 14915 14908 14919 15568
* 14908 352
spec 14912 352 14913
* 14915 352
= 14255 12641
refl 15572
law 15574
subst 15573 14915 14908 14919 15575
= 1 14255
spec 14926 352 14927
subst 15577 15572 15561 15578 15575
subst 15564 15572 15570 15576 15579
subst 15564 15570 15565 15571 15580
subst 15564 15565 15525 15569 15581
refl 15562
law 15583
subst 15563 15561 15525 15582 15584
spec 15425 868 15426
subst 15524 15562 15526 15585 15586
subst 15524 15526 764 15560 15587
refl 15324
law 15589
subst 15523 15322 764 15588 15590
subst 15327 15328 902 15521 15591
* 733 12662
+ 14167 15423
= 15593 15594
spec 15503 868 15504
spec 15595 872 15596
subst 15321 15324 902 15592 15597
refl 15318
law 15599
subst 15320 15313 902 15598 15600
+ 1 15315
= 15316 15602
= 14146 1
* 355 15049
* 347 15605
= 14385 1
* 347 15049
* 355 15608
= 14388 12686
= 14387 1
* 15049 347
spec 15053 347 15054
* 15056 347
= 14393 14841
refl 15614
law 15616
subst 15615 15056 15049 15060 15617
= 1 14393
spec 15067 347 15068
subst 15619 15614 15608 15620 15617
subst 15611 15614 15612 15618 15621
subst 15611 15612 745 15613 15622
refl 15609
law 15624
subst 15610 15608 745 15623 15625
* 15049 15049
spec 15053 15049 15054
* 15056 15049
* 1 14294
= 14408 15630
refl 15629
law 15632
subst 15631 15056 15049 15060 15633
= 1 14408
spec 15067 15049 15068
subst 15635 15629 15606 15636 15633
subst 15607 15629 15627 15634 15637
subst 15607 15627 15609 15628 15638
subst 15607 15609 757 15626 15639
* 347 867
* 347 15641
= 14421 14831
= 14420 1
* 355 15056
= 14424 12686
refl 15645
law 15647
subst 15646 15056 15049 15060 15648
* 15049 355
spec 15053 355 15054
* 15056 355
= 14431 12753
refl 15652
law 15654
subst 15653 15056 15049 15060 15655
= 1 14431
spec 15067 355 15068
subst 15657 15652 15641 15658 15655
subst 15644 15652 15650 15656 15659
subst 15644 15650 15645 15651 15660
subst 15644 15645 15605 15649 15661
refl 15642
law 15663
subst 15643 15641 15605 15662 15664
spec 15425 867 15426
subst 15604 15642 15606 15665 15666
subst 15604 15606 757 15640 15667
refl 15314
law 15669
subst 15603 15312 757 15668 15670
subst 15317 15318 903 15601 15671
* 733 12774
+ 14146 15423
= 15673 15674
spec 15503 867 15504
spec 15675 873 15676
subst 15311 15314 903 15672 15677
refl 15308
law 15679
subst 15310 15303 903 15678 15680
+ 1 15305
= 15306 15682
= 15295 1
* 356 15049
* 347 15685
* 355 14294
* 346 15687
= 15688 1
* 356 15608
* 355 14387
= 15691 12794
refl 15690
law 15693
subst 15692 15608 745 15623 15694
* 15124 15049
spec 15128 15049 15129
* 15131 15049
* 14478 14294
= 15699 15630
refl 15698
law 15701
subst 15700 15131 15124 15135 15702
= 1 15699
spec 15142 15049 15143
subst 15704 15698 15686 15705 15702
subst 15689 15698 15696 15703 15706
subst 15689 15696 15690 15697 15707
subst 15689 15690 746 15695 15708
* 347 866
* 347 15710
* 346 889
* 346 15712
= 15713 14831
= 15712 1
* 356 15056
* 355 14301
= 15717 12794
refl 15716
law 15719
subst 15718 15056 15049 15060 15720
* 15124 355
spec 15128 355 15129
* 15131 355
* 14478 352
= 15725 12753
refl 15724
law 15727
subst 15726 15131 15124 15135 15728
= 1 15725
spec 15142 355 15143
subst 15730 15724 15710 15731 15728
subst 15715 15724 15722 15729 15732
subst 15715 15722 15716 15723 15733
subst 15715 15716 15685 15721 15734
refl 15711
law 15736
subst 15714 15710 15685 15735 15737
spec 15425 866 15426
subst 15684 15711 15686 15738 15739
subst 15684 15686 746 15709 15740
refl 15304
law 15742
subst 15683 15292 746 15741 15743
subst 15307 15308 904 15681 15744
* 733 12868
+ 15295 15423
= 15746 15747
spec 15503 866 15504
spec 15748 874 15749
subst 15302 15304 904 15745 15750
refl 15299
law 15752
subst 15301 15293 904 15751 15753
+ 1 15296
= 15297 15755
refl 15294
law 15757
subst 15756 15292 746 15741 15758
subst 15298 15299 905 15754 15759
spec 15748 875 15749
subst 15291 15294 905 15760 15761
refl 15288
law 15763
subst 15290 15283 905 15762 15764
+ 1 15285
= 15286 15766
= 14136 1
* 356 15124
* 347 15769
= 14466 1
* 347 15124
* 356 15772
= 14469 12794
= 14468 1
* 15124 347
spec 15128 347 15129
* 15131 347
= 14479 14841
refl 15778
law 15780
subst 15779 15131 15124 15135 15781
= 1 14479
spec 15142 347 15143
subst 15783 15778 15772 15784 15781
subst 15775 15778 15776 15782 15785
subst 15775 15776 728 15777 15786
refl 15773
law 15788
subst 15774 15772 728 15787 15789
* 15124 15124
spec 15128 15124 15129
* 15131 15124
* 1 14464
= 14499 15794
refl 15793
law 15796
subst 15795 15131 15124 15135 15797
= 1 14499
spec 15142 15124 15143
subst 15799 15793 15770 15800 15797
subst 15771 15793 15791 15798 15801
subst 15771 15791 15773 15792 15802
subst 15771 15773 729 15790 15803
* 347 865
* 347 15805
= 14512 14831
= 14511 1
* 356 15131
= 14515 12794
refl 15809
law 15811
subst 15810 15131 15124 15135 15812
* 15124 356
spec 15128 356 15129
* 15131 356
= 14522 12950
refl 15816
law 15818
subst 15817 15131 15124 15135 15819
= 1 14522
spec 15142 356 15143
subst 15821 15816 15805 15822 15819
subst 15808 15816 15814 15820 15823
subst 15808 15814 15809 15815 15824
subst 15808 15809 15769 15813 15825
refl 15806
law 15827
subst 15807 15805 15769 15826 15828
spec 15425 865 15426
subst 15768 15806 15770 15829 15830
subst 15768 15770 729 15804 15831
refl 15284
law 15833
subst 15767 15282 729 15832 15834
subst 15287 15288 906 15765 15835
* 733 12971
+ 14136 15423
= 15837 15838
spec 15503 865 15504
spec 15839 876 15840
subst 15281 15284 906 15836 15841
refl 3822
law 15843
subst 15280 3820 906 15842 15844
subst 3826 3827 956 15278 15845
* 888 1
+ 15423 15269
= 15847 15848
+ 736 5
* 15850 1
+ 14270 59
= 15851 15852
all 15853
spec 80 727 478
spec 15854 863 15855
spec 15849 877 15856
subst 899 3822 956 15846 15857
subst 899 956 855 3819 15858
* 864 359
* 888 375
= 15861 15847
= 375 1
+ 866 867
+ 866 15864
+ 865 15865
+ 873 15866
+ 889 868
+ 889 15868
+ 867 15869
+ 893 15870
= 15871 1
+ 867 872
+ 866 15873
+ 866 15874
+ 865 15875
+ 868 15876
+ 868 892
+ 889 15878
+ 889 15879
+ 867 15880
+ 870 15881
= 15882 1
+ 868 15875
+ 865 15884
+ 870 15880
+ 867 15886
= 15887 12971
= 15886 1
+ 868 15874
+ 866 15890
+ 870 15879
+ 889 15892
= 15893 12868
= 15892 1
+ 868 15873
+ 866 15896
+ 870 15878
+ 889 15898
= 15899 12868
+ 870 12774
+ 868 12662
= 15901 15902
+ 727 8
+ 727 1
+ 5 15905
= 15904 15906
all 15907
spec 34 868 478
spec 15908 867 15909
spec 15903 872 15910
refl 15897
law 15912
subst 15900 15896 874 15911 15913
+ 870 12868
+ 889 12662
= 15915 15916
spec 15908 866 15909
spec 15917 15873 15918
subst 15895 15897 875 15914 15919
refl 15891
law 15921
subst 15894 15890 875 15920 15922
spec 15917 15874 15918
subst 15889 15891 876 15923 15924
refl 15885
law 15926
subst 15888 15884 876 15925 15927
+ 870 12971
+ 867 12662
= 15929 15930
spec 15908 865 15909
spec 15931 15875 15932
subst 15883 15885 877 15928 15933
+ 872 15866
+ 868 15935
+ 892 15870
+ 870 15937
= 15938 12662
= 15937 1
+ 867 871
+ 866 15941
+ 866 15942
+ 865 15943
+ 869 15944
+ 868 891
+ 889 15946
+ 889 15947
+ 867 15948
+ 890 15949
= 15950 1
+ 869 15943
+ 865 15952
+ 890 15948
+ 867 15954
= 15955 12971
= 15954 1
+ 869 15942
+ 866 15958
+ 890 15947
+ 889 15960
= 15961 12868
= 15960 1
+ 869 15941
+ 866 15964
+ 890 15946
+ 889 15966
= 15967 12868
+ 890 12774
+ 868 12551
= 15969 15970
+ 730 8
+ 730 1
+ 5 15973
= 15972 15974
all 15975
spec 34 869 478
spec 15976 867 15977
spec 15971 871 15978
refl 15965
law 15980
subst 15968 15964 15873 15979 15981
+ 890 12868
+ 889 12551
= 15983 15984
spec 15976 866 15977
spec 15985 15941 15986
subst 15963 15965 15874 15982 15987
refl 15959
law 15989
subst 15962 15958 15874 15988 15990
spec 15985 15942 15986
subst 15957 15959 15875 15991 15992
refl 15953
law 15994
subst 15956 15952 15875 15993 15995
+ 890 12971
+ 867 12551
= 15997 15998
spec 15976 865 15977
spec 15999 15943 16000
subst 15951 15953 15876 15996 16001
+ 871 15866
+ 869 16003
+ 891 15870
+ 890 16005
= 16006 12551
= 16005 1
+ 867 870
+ 866 16009
+ 866 16010
+ 865 16011
+ 869 16012
+ 868 727
+ 889 16014
+ 889 16015
+ 867 16016
+ 890 16017
= 16018 1
+ 869 16011
+ 865 16020
+ 890 16016
+ 867 16022
= 16023 12971
= 16022 1
+ 869 16010
+ 866 16026
+ 890 16015
+ 889 16028
= 16029 12868
= 16028 1
+ 869 16009
+ 866 16032
+ 890 16014
+ 889 16034
= 16035 12868
spec 15971 870 15978
refl 16033
law 16038
subst 16036 16032 15941 16037 16039
spec 15985 16009 15986
subst 16031 16033 15942 16040 16041
refl 16027
law 16043
subst 16030 16026 15942 16042 16044
spec 15985 16010 15986
subst 16025 16027 15943 16045 16046
refl 16021
law 16048
subst 16024 16020 15943 16047 16049
spec 15999 16011 16000
subst 16019 16021 15944 16050 16051
+ 870 15866
+ 869 16053
+ 727 15870
+ 890 16055
= 16056 12551
= 16055 1
+ 870 15865
+ 865 16059
+ 727 15869
+ 867 16061
= 16062 12971
= 16061 1
+ 870 15864
+ 866 16065
+ 727 15868
+ 889 16067
= 16068 12868
= 16067 1
+ 870 867
+ 866 16071
+ 727 868
+ 889 16073
= 16074 12868
+ 1 727
= 15905 16076
spec 15 870 478
spec 16077 867 16078
refl 16072
law 16080
subst 16075 16071 16009 16079 16081
+ 727 12868
+ 889 15905
= 16083 16084
+ 733 8
+ 733 1
+ 5 16087
= 16086 16088
all 16089
spec 34 870 478
spec 16090 866 16091
spec 16085 867 16092
subst 16070 16072 16010 16082 16093
refl 16066
law 16095
subst 16069 16065 16010 16094 16096
spec 16085 15864 16092
subst 16064 16066 16011 16097 16098
refl 16060
law 16100
subst 16063 16059 16011 16099 16101
+ 727 12971
+ 867 15905
= 16103 16104
spec 16090 865 16091
spec 16105 15865 16106
subst 16058 16060 16012 16102 16107
refl 16054
law 16109
subst 16057 16053 16012 16108 16110
+ 891 1
+ 890 15905
= 16112 16113
+ 730 5
+ 16115 1
= 16116 15972
all 16117
spec 23 869 478
spec 16118 870 16119
spec 16114 15866 16120
subst 16008 16054 16013 16111 16121
subst 16008 16013 15944 16052 16122
refl 16004
law 16124
subst 16007 16003 15944 16123 16125
+ 892 1
+ 890 16112
= 16127 16128
spec 16118 871 16119
spec 16129 15866 16130
subst 15940 16004 15945 16126 16131
subst 15940 15945 15876 16002 16132
refl 15936
law 16134
subst 15939 15935 15876 16133 16135
+ 893 1
+ 870 16127
= 16137 16138
+ 727 5
+ 16140 1
= 16141 15904
all 16142
spec 23 868 478
spec 16143 872 16144
spec 16139 15866 16145
subst 15872 15936 15877 16136 16146
subst 15872 15877 877 15934 16147
+ 873 358
+ 893 374
= 16150 16137
= 374 1
= 723 1
+ 865 866
+ 16154 15864
+ 867 889
+ 16156 1
+ 867 12868
= 16157 16158
+ 868 5
+ 16160 1
+ 868 8
= 16161 16162
all 16163
spec 23 865 478
spec 16164 866 16165
spec 16159 15864 16166
* 356 718
* 355 718
+ 16168 16169
* 355 722
* 352 722
+ 16171 16172
= 16173 1
+ 16154 16169
+ 16156 16172
= 16176 16157
= 16172 1
* 355 356
+ 16179 867
* 352 355
+ 16181 868
+ 1 868
= 16182 16183
= 12686 12753
spec 66 355 478
spec 16185 356 16186
refl 16180
law 16188
subst 16184 16179 866 16187 16189
+ 355 1
* 352 16191
+ 16181 12686
= 16192 16193
* 351 8
+ 12693 12477
= 16195 16196
all 16197
spec 74 355 478
spec 16198 356 16199
spec 16194 355 16200
subst 16178 16180 15864 16190 16201
refl 16175
law 16203
subst 16177 16169 15864 16202 16204
+ 1 16172
= 16173 16206
* 355 16191
+ 867 12794
= 16208 16209
* 352 8
+ 12805 12686
= 16211 16212
all 16213
spec 74 356 478
spec 16214 356 16215
spec 16210 355 16216
refl 16170
law 16218
subst 16207 16168 16154 16217 16219
subst 16174 16175 16155 16205 16220
* 722 1
+ 12794 12686
= 16222 16223
+ 352 5
* 16225 1
+ 12686 59
= 16226 16227
all 16228
spec 80 356 478
spec 16229 355 16230
spec 16224 718 16231
subst 16153 16170 16155 16221 16232
subst 16153 16155 15866 16167 16233
* 718 357
* 722 373
= 16236 16222
+ 352 1
+ 1 352
= 16238 16239
spec 15 355 478
spec 16240 356 16241
refl 16235
law 16243
subst 16237 357 718 16242 16244
* 1 373
= 374 16246
refl 358
law 16248
subst 16247 357 718 16242 16249
subst 16152 16235 719 16245 16250
subst 16152 719 15866 16234 16251
refl 16149
law 16253
subst 16151 358 15866 16252 16254
+ 1 374
= 375 16256
= 372 1
+ 352 351
* 16259 16259
+ 351 347
* 16261 16261
= 16262 1
+ 868 869
+ 16264 871
+ 870 890
+ 16266 1
+ 870 12551
= 16267 16268
spec 16143 869 16144
spec 16269 871 16270
* 352 16259
* 351 16259
+ 16272 16273
* 351 16261
* 347 16261
+ 16275 16276
= 16277 1
+ 16264 16273
+ 16266 16276
= 16280 16267
= 16276 1
* 351 352
+ 16283 870
+ 14836 727
= 16285 16076
= 12366 12443
spec 66 351 478
spec 16287 352 16288
refl 16284
law 16290
subst 16286 16283 869 16289 16291
+ 351 1
* 347 16293
+ 14836 12366
= 16294 16295
* 346 8
+ 12374 14831
= 16297 16298
all 16299
spec 74 351 478
spec 16300 352 16301
spec 16296 351 16302
subst 16282 16284 871 16292 16303
refl 16279
law 16305
subst 16281 16273 871 16304 16306
+ 1 16276
= 16277 16308
* 351 16293
+ 870 12477
= 16310 16311
* 347 8
+ 12488 12366
= 16313 16314
all 16315
spec 74 352 478
spec 16316 352 16317
spec 16312 351 16318
refl 16274
law 16320
subst 16309 16272 16264 16319 16321
subst 16278 16279 16265 16307 16322
* 16261 1
+ 12477 12366
= 16324 16325
+ 347 5
* 16327 1
+ 12366 59
= 16328 16329
all 16330
spec 80 352 478
spec 16331 351 16332
spec 16326 16259 16333
subst 16263 16274 16265 16323 16334
subst 16263 16265 873 16271 16335
* 16259 353
* 16261 371
= 16338 16324
+ 347 1
+ 1 347
= 16340 16341
spec 15 351 478
spec 16342 352 16343
refl 16337
law 16345
subst 16339 353 16259 16344 16346
* 1 371
= 372 16348
refl 354
law 16350
subst 16349 353 16259 16344 16351
subst 16258 16337 16260 16347 16352
subst 16258 16260 873 16336 16353
refl 359
law 16355
subst 16257 354 873 16354 16356
subst 15863 16149 15867 16255 16357
subst 15863 15867 877 16148 16358
refl 15860
law 16360
subst 15862 359 877 16359 16361
* 1 375
= 412 16363
= 411 1
+ 730 733
+ 730 16366
+ 727 16367
+ 860 16368
+ 879 736
+ 879 16370
+ 733 16371
+ 884 16372
= 16373 1
+ 733 859
+ 730 16375
+ 730 16376
+ 727 16377
+ 736 16378
+ 736 883
+ 879 16380
+ 879 16381
+ 733 16382
+ 742 16383
= 16384 1
+ 736 16377
+ 727 16386
+ 742 16382
+ 733 16388
= 16389 16087
= 16388 1
+ 736 16376
+ 730 16392
+ 742 16381
+ 879 16394
+ 879 1
= 16395 16396
= 16394 1
+ 736 16375
+ 730 16399
+ 742 16380
+ 879 16401
= 16402 16396
+ 736 1
+ 742 16404
+ 742 1
+ 736 16406
= 16405 16407
+ 881 8
+ 881 1
+ 5 16410
= 16409 16411
all 16412
spec 34 736 478
spec 16413 733 16414
spec 16408 859 16415
refl 16400
law 16417
subst 16403 16399 861 16416 16418
+ 742 16396
+ 879 16406
= 16420 16421
spec 16413 730 16414
spec 16422 16375 16423
subst 16398 16400 862 16419 16424
refl 16393
law 16426
subst 16397 16392 862 16425 16427
spec 16422 16376 16423
subst 16391 16393 863 16428 16429
refl 16387
law 16431
subst 16390 16386 863 16430 16432
+ 742 16087
+ 733 16406
= 16434 16435
spec 16413 727 16414
spec 16436 16377 16437
subst 16385 16387 864 16433 16438
+ 859 16368
+ 736 16440
+ 883 16372
+ 742 16442
= 16443 16406
= 16442 1
+ 733 858
+ 730 16446
+ 730 16447
+ 727 16448
+ 739 16449
+ 736 882
+ 879 16451
+ 879 16452
+ 733 16453
+ 880 16454
= 16455 1
+ 739 16448
+ 727 16457
+ 880 16453
+ 733 16459
= 16460 16087
= 16459 1
+ 739 16447
+ 730 16463
+ 880 16452
+ 879 16465
= 16466 16396
= 16465 1
+ 739 16446
+ 730 16469
+ 880 16451
+ 879 16471
= 16472 16396
+ 880 16404
+ 880 1
+ 736 16475
= 16474 16476
+ 11035 8
+ 11035 1
+ 5 16479
= 16478 16480
all 16481
spec 34 739 478
spec 16482 733 16483
spec 16477 858 16484
refl 16470
law 16486
subst 16473 16469 16375 16485 16487
+ 880 16396
+ 879 16475
= 16489 16490
spec 16482 730 16483
spec 16491 16446 16492
subst 16468 16470 16376 16488 16493
refl 16464
law 16495
subst 16467 16463 16376 16494 16496
spec 16491 16447 16492
subst 16462 16464 16377 16497 16498
refl 16458
law 16500
subst 16461 16457 16377 16499 16501
+ 880 16087
+ 733 16475
= 16503 16504
spec 16482 727 16483
spec 16505 16448 16506
subst 16456 16458 16378 16502 16507
+ 858 16368
+ 739 16509
+ 882 16372
+ 880 16511
= 16512 16475
= 16511 1
+ 733 742
+ 730 16515
+ 730 16516
+ 727 16517
+ 739 16518
+ 736 881
+ 879 16520
+ 879 16521
+ 733 16522
+ 880 16523
= 16524 1
+ 739 16517
+ 727 16526
+ 880 16522
+ 733 16528
= 16529 16087
= 16528 1
+ 739 16516
+ 730 16532
+ 880 16521
+ 879 16534
= 16535 16396
= 16534 1
+ 739 16515
+ 730 16538
+ 880 16520
+ 879 16540
= 16541 16396
spec 16477 742 16484
refl 16539
law 16544
subst 16542 16538 16446 16543 16545
spec 16491 16515 16492
subst 16537 16539 16447 16546 16547
refl 16533
law 16549
subst 16536 16532 16447 16548 16550
spec 16491 16516 16492
subst 16531 16533 16448 16551 16552
refl 16527
law 16554
subst 16530 16526 16448 16553 16555
spec 16505 16517 16506
subst 16525 16527 16449 16556 16557
+ 742 16368
+ 739 16559
+ 881 16372
+ 880 16561
= 16562 16475
= 16561 1
+ 742 16367
+ 727 16565
+ 881 16371
+ 733 16567
= 16568 16087
= 16567 1
+ 742 16366
+ 730 16571
+ 881 16370
+ 879 16573
= 16574 16396
= 16573 1
+ 742 733
+ 730 16577
+ 881 736
+ 879 16579
= 16580 16396
+ 1 881
= 16410 16582
spec 15 742 478
spec 16583 733 16584
refl 16578
law 16586
subst 16581 16577 16515 16585 16587
+ 881 16396
+ 879 16410
= 16589 16590
+ 12555 8
+ 12555 1
+ 5 16593
= 16592 16594
all 16595
spec 34 742 478
spec 16596 730 16597
spec 16591 733 16598
subst 16576 16578 16516 16588 16599
refl 16572
law 16601
subst 16575 16571 16516 16600 16602
spec 16591 16366 16598
subst 16570 16572 16517 16603 16604
refl 16566
law 16606
subst 16569 16565 16517 16605 16607
+ 881 16087
+ 733 16410
= 16609 16610
spec 16596 727 16597
spec 16611 16367 16612
subst 16564 16566 16518 16608 16613
refl 16560
law 16615
subst 16563 16559 16518 16614 16616
+ 882 1
+ 880 16410
= 16618 16619
+ 13489 1
= 16621 16478
all 16622
spec 23 739 478
spec 16623 742 16624
spec 16620 16368 16625
subst 16514 16560 16519 16617 16626
subst 16514 16519 16449 16558 16627
refl 16510
law 16629
subst 16513 16509 16449 16628 16630
+ 883 1
+ 880 16618
= 16632 16633
spec 16623 858 16624
spec 16634 16368 16635
subst 16445 16510 16450 16631 16636
subst 16445 16450 16378 16508 16637
refl 16441
law 16639
subst 16444 16440 16378 16638 16640
+ 884 1
+ 742 16632
= 16642 16643
+ 14090 1
= 16645 16409
all 16646
spec 23 736 478
spec 16647 859 16648
spec 16644 16368 16649
subst 16374 16441 16379 16641 16650
subst 16374 16379 864 16439 16651
+ 860 349
+ 884 410
= 16654 16642
= 410 1
+ 347 346
* 16657 16657
+ 346 343
* 16659 16659
= 16660 1
+ 727 730
+ 16662 16366
+ 733 879
+ 16664 1
+ 733 16396
= 16665 16666
+ 15850 1
+ 736 8
= 16668 16669
all 16670
spec 23 727 478
spec 16671 730 16672
spec 16667 16366 16673
* 347 16657
* 346 16657
+ 16675 16676
* 346 16659
* 343 16659
+ 16678 16679
= 16680 1
+ 16662 16676
+ 16664 16679
= 16683 16665
= 16679 1
+ 14838 733
* 343 346
+ 16687 736
+ 1 736
= 16688 16689
spec 14202 347 14203
refl 16686
law 16692
subst 16690 14838 730 16691 16693
+ 346 1
* 343 16695
+ 16687 14191
= 16696 16697
* 342 8
+ 14212 13070
= 16699 16700
all 16701
spec 74 346 478
spec 16702 347 16703
spec 16698 346 16704
subst 16685 16686 16366 16694 16705
refl 16682
law 16707
subst 16684 16676 16366 16706 16708
+ 1 16679
= 16680 16710
* 346 16695
+ 733 14831
= 16712 16713
* 343 8
+ 14852 14191
= 16715 16716
all 16717
spec 74 347 478
spec 16718 347 16719
spec 16714 346 16720
refl 16677
law 16722
subst 16711 16675 16662 16721 16723
subst 16681 16682 16663 16709 16724
* 16659 1
+ 14831 14191
= 16726 16727
+ 343 5
* 16729 1
+ 14191 59
= 16730 16731
all 16732
spec 80 347 478
spec 16733 346 16734
spec 16728 16657 16735
subst 16661 16677 16663 16725 16736
subst 16661 16663 16368 16674 16737
* 16657 348
* 16659 409
= 16740 16726
+ 343 1
+ 1 343
= 16742 16743
spec 15 346 478
spec 16744 347 16745
refl 16739
law 16747
subst 16741 348 16657 16746 16748
* 1 409
= 410 16750
refl 349
law 16752
subst 16751 348 16657 16746 16753
subst 16656 16739 16658 16749 16754
subst 16656 16658 16368 16738 16755
refl 16653
law 16757
subst 16655 349 16368 16756 16758
+ 1 410
= 411 16760
= 408 1
+ 343 342
* 16763 16763
+ 342 406
* 16765 16765
= 16766 1
+ 736 739
+ 16768 858
+ 742 880
+ 16770 1
+ 742 16475
= 16771 16772
spec 16647 739 16648
spec 16773 858 16774
* 343 16763
* 342 16763
+ 16776 16777
* 342 16765
* 406 16765
+ 16779 16780
= 16781 1
+ 16768 16777
+ 16770 16780
= 16784 16771
= 16780 1
* 342 343
+ 16787 742
* 406 342
+ 16789 881
= 16790 16582
spec 12388 343 12389
refl 16788
law 16793
subst 16791 16787 739 16792 16794
+ 342 1
* 406 16796
+ 16789 12371
= 16797 16798
* 416 8
* 416 1
+ 12398 16801
= 16800 16802
all 16803
spec 74 342 478
spec 16804 343 16805
spec 16799 342 16806
subst 16786 16788 858 16795 16807
refl 16783
law 16809
subst 16785 16777 858 16808 16810
+ 1 16780
= 16781 16812
* 342 16796
+ 742 13070
= 16814 16815
* 406 8
+ 13091 12371
= 16817 16818
all 16819
spec 74 343 478
spec 16820 343 16821
spec 16816 342 16822
refl 16778
law 16824
subst 16813 16776 16768 16823 16825
subst 16782 16783 16769 16811 16826
* 16765 1
+ 13070 12371
= 16828 16829
+ 406 5
* 16831 1
+ 12371 59
= 16832 16833
all 16834
spec 80 343 478
spec 16835 342 16836
spec 16830 16763 16837
subst 16767 16778 16769 16827 16838
subst 16767 16769 860 16775 16839
* 16763 344
* 16765 407
= 16842 16828
+ 406 1
+ 1 406
= 16844 16845
spec 15 342 478
spec 16846 343 16847
refl 16841
law 16849
subst 16843 344 16763 16848 16850
* 1 407
= 408 16852
refl 345
law 16854
subst 16853 344 16763 16848 16855
subst 16762 16841 16764 16851 16856
subst 16762 16764 860 16840 16857
refl 350
law 16859
subst 16761 345 860 16858 16860
subst 16365 16653 16369 16759 16861
subst 16365 16369 864 16652 16862
refl 360
law 16864
subst 16364 350 864 16863 16865
subst 857 15860 878 16362 16866
subst 857 878 855 15859 16867
subst 856 360 855 16868 16865
* 864 720
* 888 724
= 16871 15847
= 724 1
+ 873 719
+ 893 723
= 16875 16137
refl 16874
law 16877
subst 16876 719 15866 16234 16878
+ 1 723
= 724 16880
refl 720
law 16882
subst 16881 354 873 16354 16883
subst 16873 16874 15867 16879 16884
subst 16873 15867 877 16148 16885
refl 16870
law 16887
subst 16872 720 877 16886 16888
* 1 724
= 725 16890
refl 721
law 16892
subst 16891 350 864 16863 16893
subst 726 16870 878 16889 16894
subst 726 878 855 15859 16895
subst 726 855 360 16869 16896
= 366 721
= 238 724
imp 16899 89
all 16900
imp 16901 89
+ 411 1
= 16903 715
imp 16904 89
all 16905
imp 16906 89
imp 16902 16907
imp 16908 89
imp 16898 16909
+ 12813 13295
+ 14196 14915
+ 16911 16912
+ 16913 17
+ 13370 12701
+ 14836 14301
+ 16915 16916
+ 16917 112
= 16914 16918
+ 12382 13154
+ 15131 14478
+ 16920 16921
+ 16922 127
+ 13075 12496
+ 14573 15056
+ 16924 16925
+ 16926 361
= 16923 16927
= 285 0
* 361 127
= 16930 0
= 866 0
= 16283 0
= 14838 0
= 16787 0
= 16789 0
= 16687 0
= 14836 0
= 889 0
* 356 361
= 16940 0
* 127 1
= 16942 0
+ 12384 12382
+ 14478 13154
+ 16944 16945
+ 16946 361
+ 13077 12498
+ 13295 14301
+ 16948 16949
+ 16950 356
= 16947 16951
+ 12815 12496
+ 14198 14196
+ 16953 16954
+ 16955 1
+ 12701 12703
+ 14838 13075
+ 16957 16958
+ 16959 127
= 16956 16960
* 128 128
+ 413 16962
= 16963 725
+ 349 16260
= 238 16965
imp 16966 89
all 16967
imp 16968 89
+ 419 1
* 675 675
+ 358 16971
= 16970 16972
imp 16973 89
all 16974
imp 16975 89
imp 16969 16976
imp 16977 89
imp 16964 16978
imp 16979 89
imp 16961 16980
imp 16952 16981
imp 16943 16982
imp 16941 16983
imp 16939 16984
imp 16938 16985
imp 16937 16986
imp 16936 16987
* 416 406
= 16989 0
= 869 0
= 16179 0
= 59 0
* 416 346
+ 16994 12384
+ 13154 12382
+ 16995 16996
+ 16997 356
* 406 346
* 416 347
+ 16999 17000
+ 12496 13075
+ 17001 17002
+ 17003 355
= 16998 17004
* 416 352
+ 17006 12498
* 342 346
+ 17008 14198
+ 17007 17009
+ 17010 1
* 416 351
+ 12703 17012
+ 16687 13077
+ 17013 17014
+ 17015 5
= 17011 17016
* 8 8
+ 358 17018
* 419 16965
= 17019 17020
+ 410 16262
= 238 17022
imp 17023 89
all 17024
imp 17025 89
+ 448 1
* 18 18
+ 374 17028
= 17027 17029
imp 17030 89
all 17031
imp 17032 89
imp 17026 17033
imp 17034 89
imp 17021 17035
imp 17036 89
imp 17017 17037
imp 17005 17038
imp 16993 17039
imp 16992 17040
imp 16991 17041
imp 16934 17042
imp 16935 17043
imp 16990 17044
all 17045
* 445 416
= 17047 0
= 890 0
* 352 17
= 17050 0
* 445 343
+ 17052 16994
+ 12382 12384
+ 17053 17054
+ 17055 17
* 416 343
* 445 346
+ 17057 17058
+ 12498 13077
+ 17059 17060
+ 17061 352
= 17056 17062
* 445 351
+ 17064 17000
* 406 343
+ 17066 17008
+ 17065 17067
+ 17068 1
* 445 347
+ 17012 17070
+ 16787 16999
+ 17071 17072
+ 17073 5
= 17069 17074
+ 352 17
* 17076 17076
+ 17077 17018
* 448 17022
= 17078 17079
+ 345 16658
= 238 17081
imp 17082 89
all 17083
imp 17084 89
+ 465 1
+ 351 112
* 17087 17087
+ 17088 17028
= 17086 17089
imp 17090 89
all 17091
imp 17092 89
imp 17085 17093
imp 17094 89
imp 17080 17095
imp 17096 89
imp 17075 17097
imp 17063 17098
imp 16993 17099
imp 17051 17100
imp 17049 17101
imp 16937 17102
imp 16936 17103
imp 17048 17104
all 17105
all 17106
* 462 445
= 17108 0
= 730 0
* 462 342
+ 17111 17052
+ 12384 16994
+ 17112 17113
+ 17114 17
* 445 342
* 462 343
+ 17116 17117
+ 17000 16999
+ 17118 17119
+ 17120 112
= 17115 17121
* 462 347
+ 17123 17058
* 416 342
+ 17125 17066
+ 17124 17126
+ 17127 1
* 462 346
+ 17070 17129
+ 16789 17057
+ 17130 17131
+ 17132 5
= 17128 17133
+ 365 17018
* 465 17081
= 17135 17136
+ 408 16660
= 238 17138
imp 17139 89
all 17140
imp 17141 89
v n18
+ 17143 462
* 17144 17144
+ 17145 447
+ 17146 1
+ 714 17028
= 17147 17148
imp 17149 89
all 17150
imp 17151 89
imp 17142 17152
imp 17153 89
imp 17137 17154
imp 17155 89
imp 17134 17156
imp 17122 17157
imp 16993 17158
imp 16929 17159
imp 17110 17160
imp 16935 17161
imp 16990 17162
imp 17109 17163
all 17164
all 17165
all 17166
* 17143 462
= 17168 0
* 346 127
= 17170 0
* 17143 406
+ 17172 17111
* 445 127
+ 16994 17174
+ 17173 17175
+ 17176 17
* 462 406
* 17143 342
+ 17178 17179
* 416 127
+ 17058 17181
+ 17180 17182
+ 17183 112
= 17177 17184
* 17143 346
* 462 127
+ 17186 17187
* 445 406
+ 17189 17125
+ 17188 17190
+ 17191 1
* 17143 127
+ 17129 17193
+ 16989 17116
+ 17194 17195
+ 17196 5
= 17192 17197
+ 346 127
* 17199 17199
+ 408 17200
* 17146 17201
= 17135 17202
+ 343 361
* 17204 17204
+ 418 17205
= 238 17206
imp 17207 89
all 17208
imp 17209 89
v n19
+ 17211 17143
* 17212 17212
+ 17213 464
+ 17214 1
= 17215 17148
imp 17216 89
all 17217
imp 17218 89
imp 17210 17219
imp 17220 89
imp 17203 17221
imp 17222 89
imp 17198 17223
imp 17185 17224
imp 16993 17225
imp 16929 17226
imp 17171 17227
imp 16936 17228
imp 17048 17229
imp 17169 17230
all 17231
all 17232
all 17233
all 17234
* 17211 17143
= 17236 0
* 17211 416
+ 17238 17172
* 445 361
+ 17240 17187
+ 17239 17241
+ 17242 17
* 17143 416
* 17211 406
+ 17244 17245
* 462 361
+ 17247 17174
+ 17246 17248
+ 17249 112
= 17243 17250
* 17211 361
+ 17252 17193
* 462 416
+ 17254 17189
+ 17253 17255
+ 17256 1
* 17143 361
* 17211 127
+ 17258 17259
+ 17047 17178
+ 17260 17261
+ 17262 5
= 17257 17263
+ 418 363
* 17214 17265
= 17135 17266
+ 447 413
= 238 17268
imp 17269 89
all 17270
imp 17271 89
v n20
+ 17273 17211
* 17274 17274
+ 17275 17145
+ 17276 1
= 17277 17148
imp 17278 89
all 17279
imp 17280 89
imp 17272 17281
imp 17282 89
imp 17267 17283
imp 17284 89
imp 17264 17285
imp 17251 17286
imp 16993 17287
imp 16929 17288
imp 16931 17289
imp 16990 17290
imp 17109 17291
imp 17237 17292
all 17293
all 17294
all 17295
all 17296
all 17297
* 17273 17211
= 17299 0
* 445 356
= 17301 0
* 17273 445
* 17211 356
+ 17303 17304
+ 17247 17193
+ 17305 17306
+ 17307 17
* 17211 445
* 17273 356
+ 17309 17310
+ 17258 17187
+ 17311 17312
+ 17313 112
= 17308 17314
* 17273 361
+ 17316 17259
* 17143 445
* 462 356
+ 17318 17319
+ 17317 17320
+ 17321 1
* 17273 127
+ 17252 17323
* 17143 356
+ 17108 17325
+ 17324 17326
+ 17327 5
= 17322 17328
+ 445 356
* 17330 17330
+ 17331 363
* 17276 17332
= 17135 17333
+ 462 355
* 17335 17335
+ 17336 413
= 238 17337
imp 17338 89
all 17339
imp 17340 89
v n21
+ 17342 17273
* 17343 17343
+ 17344 17213
+ 17345 1
= 17346 17148
imp 17347 89
all 17348
imp 17349 89
imp 17341 17350
imp 17351 89
imp 17334 17352
imp 17353 89
imp 17329 17354
imp 17315 17355
imp 16993 17356
imp 16929 17357
imp 16931 17358
imp 17302 17359
imp 17169 17360
imp 17300 17361
all 17362
all 17363
all 17364
all 17365
all 17366
all 17367
* 17342 17273
= 17369 0
* 17342 355
+ 17371 17310
+ 17372 17260
+ 17373 17
* 17273 355
* 17342 356
+ 17375 17376
+ 17377 17253
+ 17378 112
= 17374 17379
* 17342 361
+ 17381 17323
* 17211 355
+ 17383 17325
+ 17382 17384
+ 17385 1
* 17342 127
+ 17316 17387
* 17143 355
+ 17389 17304
+ 17388 17390
+ 17391 5
= 17386 17392
+ 358 363
* 17345 17394
= 17135 17395
+ 374 413
= 238 17397
imp 17398 89
all 17399
imp 17400 89
v n22
+ 17402 17342
* 17403 17403
+ 17404 17275
+ 17405 1
= 17406 17148
imp 17407 89
all 17408
imp 17409 89
imp 17401 17410
imp 17411 89
imp 17396 17412
imp 17413 89
imp 17393 17414
imp 17380 17415
imp 16993 17416
imp 16929 17417
imp 16931 17418
imp 16992 17419
imp 17237 17420
imp 17370 17421
all 17422
all 17423
all 17424
all 17425
all 17426
all 17427
all 17428
* 17402 17342
= 17430 0
* 17273 352
= 17432 0
* 17402 355
+ 17434 17376
* 352 361
+ 17436 17323
+ 17435 17437
+ 17438 17
* 17402 356
+ 17371 17440
* 352 127
+ 17316 17442
+ 17441 17443
+ 17444 112
= 17439 17445
* 17402 361
+ 17447 17387
* 352 356
+ 17375 17449
+ 17448 17450
+ 17451 1
* 17402 127
+ 17381 17453
+ 16181 17310
+ 17454 17455
+ 17456 5
= 17452 17457
+ 17273 352
* 17459 17459
+ 17404 17460
* 17461 17394
= 17135 17462
v n23
+ 17464 17402
* 17465 17465
+ 17342 351
* 17467 17467
+ 17466 17468
+ 17469 1
= 17470 17148
imp 17471 89
all 17472
imp 17473 89
imp 17401 17474
imp 17475 89
imp 17463 17476
imp 17477 89
imp 17458 17478
imp 17446 17479
imp 16993 17480
imp 16929 17481
imp 16931 17482
imp 16992 17483
imp 17433 17484
imp 17431 17485
all 17486
all 17487
all 17488
all 17489
all 17490
all 17491
all 17492
all 17493
* 17464 17402
= 17495 0
* 17464 355
+ 17497 17440
* 351 127
+ 17436 17499
+ 17498 17500
+ 17501 17
* 17464 356
+ 17434 17503
* 351 361
+ 17505 17442
+ 17504 17506
+ 17507 112
= 17502 17508
* 17464 361
+ 17510 17453
* 351 355
+ 17512 17449
+ 17511 17513
+ 17514 1
* 17464 127
+ 17447 17516
* 351 356
+ 16181 17518
+ 17517 17519
+ 17520 5
= 17515 17521
+ 17466 354
* 17523 17394
= 17135 17524
v n24
+ 17526 17464
* 17527 17527
+ 17528 372
+ 17529 1
= 17530 17148
imp 17531 89
all 17532
imp 17533 89
imp 17401 17534
imp 17535 89
imp 17525 17536
imp 17537 89
imp 17522 17538
imp 17509 17539
imp 16993 17540
imp 16929 17541
imp 16931 17542
imp 16992 17543
imp 16933 17544
imp 17496 17545
all 17546
all 17547
all 17548
all 17549
all 17550
all 17551
all 17552
all 17553
all 17554
* 17526 347
= 17556 0
* 17526 355
+ 17558 15131
+ 17559 17500
+ 17560 17
* 17526 356
+ 15056 17562
+ 17563 17506
+ 17564 112
= 17561 17565
* 17526 361
* 347 127
+ 17567 17568
+ 17569 17513
+ 17570 1
* 347 361
* 17526 127
+ 17572 17573
+ 17574 17519
+ 17575 5
= 17571 17576
+ 17526 347
* 17578 17578
+ 17579 354
* 17580 17394
= 17135 17581
v n25
+ 17583 346
* 17584 17584
+ 17585 372
+ 17586 1
= 17587 17148
imp 17588 89
all 17589
imp 17590 89
imp 17401 17591
imp 17592 89
imp 17582 17593
imp 17594 89
imp 17577 17595
imp 17566 17596
imp 16993 17597
imp 16929 17598
imp 16931 17599
imp 16992 17600
imp 16933 17601
imp 17557 17602
all 17603
all 17604
all 17605
all 17606
all 17607
all 17608
all 17609
all 17610
all 17611
all 17612
+ 14478 15131
+ 17614 17500
+ 17615 17
+ 15056 14573
+ 17617 17506
+ 17618 112
= 17616 17619
* 346 361
+ 17621 17568
+ 17622 17513
+ 17623 1
+ 17572 17170
+ 17625 17519
+ 17626 5
= 17624 17627
* 391 17394
= 17135 17629
= 565 17148
imp 17631 89
all 17632
imp 17633 89
imp 17401 17634
imp 17635 89
imp 17630 17636
imp 17637 89
imp 17628 17638
imp 17620 17639
imp 16993 17640
imp 16929 17641
imp 16931 17642
imp 16992 17643
imp 16933 17644
imp 16934 17645
all 17646
all 17647
all 17648
all 17649
all 17650
all 17651
all 17652
all 17653
all 17654
all 17655
all 17656
spec 17657 342 478
spec 17613 343 17658
spec 17555 346 17659
spec 17494 347 17660
spec 17429 351 17661
spec 17368 352 17662
spec 17298 356 17663
spec 17235 355 17664
spec 17167 361 17665
spec 17107 127 17666
spec 17046 112 17667
spec 16988 17 17668
mp 16935 17669 478
mp 16934 17670 478
mp 16933 17671 478
= 889 1
= 1 16181
refl 16179
law 17675
subst 17674 16179 866 16187 17676
subst 17673 16179 0 478 17677
mp 16932 17672 17678
mp 16931 17679 478
mp 16929 17680 478
mp 16928 17681 478
mp 16919 17682 478
mp 16898 478 478
intro 17684
intro 17685
mp 16910 17683 17686
intro 17687
dne 17688
subst 717 721 360 16897 17689
refl 366
law 17691
subst 716 366 360 17690 17692
mp 367 713 17693
intro 17694
intro 17695
intro 17696
intro 17697
intro 17698
intro 17699
intro 17700
intro 17701
intro 17702
intro 17703
intro 17704
intro 17705
intro 17706
gen 17707
gen 17708
gen 17709
gen 17710
gen 17711
gen 17712
gen 17713
gen 17714
gen 17715
gen 17716
gen 17717
gen 17718
gen 17719
gen 17720
intro 17721
intro 17722
imp 312 89
= 8 112
imp 17725 89
all 17726
imp 17727 89
+ 5 17
* 272 17729
+ 17730 1
= 17731 361
imp 17732 89
all 17733
imp 17734 89
= 1 17
refl 5
law 17737
subst 17736 5 0 478 17738
+ 5 5
+ 17740 1
= 17741 127
imp 17742 89
all 17743
imp 17744 89
+ 0 5
* 272 17746
+ 17747 1
= 17748 17740
imp 17749 89
all 17750
imp 17751 89
+ 0 17
* 272 17753
+ 17754 1
+ 17 17
= 17755 17756
imp 17757 89
all 17758
imp 17759 89
+ 17756 1
= 17761 5
imp 17762 89
all 17763
imp 17764 89
= 17755 5
imp 17766 89
all 17767
imp 17768 89
imp 17765 17769
imp 17760 17770
+ 0 112
* 272 17772
+ 17773 1
= 17774 17
imp 17775 89
all 17776
imp 17777 89
= 17774 5
imp 17779 89
all 17780
imp 17781 89
imp 108 17782
imp 17778 17783
all 17784
+ 1 1
* 272 2
spec 125 17787 478
spec 17785 17786 17788
spec 17771 112 17789
= 17787 17786
= 17747 1
imp 17792 17769
spec 110 17787 478
spec 17793 17786 17794
+ 51 51
* 17796 1
* 17796 5
= 17798 1
+ 55 55
* 51 5
+ 17801 17801
= 17802 1
+ 1 55
+ 5 17801
= 17805 8
spec 56 1 478
refl 17804
law 17808
subst 17806 55 1 17807 17809
+ 1 17801
= 17802 17811
refl 17800
law 17813
subst 17812 55 1 17807 17814
subst 17803 17804 17786 17810 17815
= 17797 17800
+ 51 5
* 17818 1
+ 55 59
= 17819 17820
all 17821
spec 80 51 478
spec 17822 51 17823
spec 17817 1 17824
subst 17799 17800 17786 17816 17825
* 17796 2
* 17796 17746
= 17828 17797
spec 3 1 478
refl 17827
law 17831
subst 17829 2 1 17830 17832
* 1 17746
= 17747 17834
= 1 17796
= 17796 1
+ 51 0
s 17838
= 17839 185
add0 51
law 17841
refl 17839
law 17843
subst 17840 17838 51 17842 17844
addS 51 0
law 17846
subst 17837 17839 272 17845 17847
refl 17796
law 17849
subst 17836 17796 272 17848 17850
refl 17787
law 17852
subst 17835 272 17796 17851 17853
subst 17792 17827 17797 17833 17854
subst 17792 17797 17786 17826 17855
mp 17791 17795 17856
mp 17752 17790 17857
+ 5 112
+ 17859 1
= 17860 127
imp 17861 89
all 17862
imp 17863 89
= 17741 17859
imp 17865 89
all 17866
imp 17867 89
+ 17 127
= 17761 17869
imp 17870 89
all 17871
imp 17872 89
+ 17869 1
= 17874 5
imp 17875 89
all 17876
imp 17877 89
imp 17878 17765
imp 17873 17879
+ 112 112
+ 17881 1
= 17882 17
imp 17883 89
all 17884
imp 17885 89
= 17882 5
imp 17887 89
all 17888
imp 17889 89
imp 108 17890
imp 17886 17891
all 17892
spec 125 17786 478
spec 17893 42 17894
spec 17880 112 17895
= 25 17
imp 17897 89
all 17898
imp 17899 89
= 17761 18
imp 17901 89
all 17902
imp 17903 89
imp 108 17904
imp 17900 17905
= 113 112
imp 17907 89
all 17908
imp 17909 89
+ 364 1
= 17911 135
imp 17912 89
all 17913
imp 17914 89
imp 108 17915
imp 17910 17916
all 17917
spec 144 1 478
spec 143 1 17919
spec 17918 1 17920
spec 17906 17 17921
spec 92 1 478
mp 92 17922 17923
mp 17728 17924 478
mp 17868 17896 17925
= 42 112
= 17859 1
imp 17928 17878
spec 110 42 478
spec 17929 112 17930
= 1 135
+ 1 112
= 113 17933
spec 15 17 478
spec 17934 1 17935
refl 25
law 17937
subst 17932 25 42 17936 17938
subst 17928 25 112 478 17939
mp 17927 17931 17940
mp 17864 17926 17941
mp 17745 17858 17942
subst 17735 0 5 17739 17943
intro 17944
= 17860 17881
imp 17946 89
all 17947
imp 17948 89
+ 127 5
= 19 17950
imp 17951 89
all 17952
imp 17953 89
= 25 127
imp 17955 89
all 17956
imp 17957 89
imp 17954 17958
spec 166 1 478
spec 165 17 17960
spec 17959 17 17961
= 128 17881
imp 17963 89
all 17964
imp 17965 89
= 17874 361
imp 17967 89
all 17968
imp 17969 89
+ 361 1
= 17971 5
imp 17972 89
all 17973
imp 17974 89
imp 17975 17878
imp 17970 17976
+ 112 361
+ 17978 1
= 17979 17
imp 17980 89
all 17981
imp 17982 89
= 17979 5
imp 17984 89
all 17985
imp 17986 89
imp 108 17987
imp 17983 17988
all 17989
spec 125 42 478
spec 17990 112 17991
spec 17977 17756 17992
mp 17864 17993 17941
+ 306 1
= 17995 17881
imp 17996 89
all 17997
imp 17998 89
= 17971 554
imp 18000 89
all 18001
imp 18002 89
+ 554 1
= 18004 5
imp 18005 89
all 18006
imp 18007 89
imp 18008 17975
imp 18003 18009
+ 356 1
= 18011 17
imp 18012 89
all 18013
imp 18014 89
= 18011 5
imp 18016 89
all 18017
imp 18018 89
imp 108 18019
imp 18015 18020
all 18021
spec 125 112 478
spec 18022 273 18023
spec 18010 17756 18024
mp 320 18025 478
= 273 17756
= 306 1
imp 18028 18008
spec 110 273 478
spec 18029 17756 18030
* 17796 17
* 17796 112
= 18033 1
* 51 17
+ 18035 18035
* 51 112
+ 18037 18037
= 18038 1
+ 17 18035
+ 112 18037
= 18041 113
spec 56 17 478
refl 18040
law 18044
subst 18042 18035 17 18043 18045
+ 1 18037
= 18038 18047
refl 18036
law 18049
subst 18048 18035 17 18043 18050
subst 18039 18040 17756 18046 18051
spec 17817 17 17824
subst 18034 18036 17756 18052 18053
* 1 112
= 306 18055
refl 273
law 18057
subst 18056 272 17796 17851 18058
subst 18028 18032 17756 18054 18059
mp 18027 18031 18060
mp 17999 18026 18061
mp 17966 17994 18062
mp 17949 17962 18063
mp 17728 17945 18064
intro 18065
mp 322 478 478
intro 18067
intro 18068
mp 324 478 18069
intro 18070
dne 18071
mp 322 18066 18072
intro 18073
mp 321 478 478
intro 18075
intro 18076
mp 324 478 18077
intro 18078
dne 18079
mp 321 18074 18080
intro 18081
mp 326 478 478
intro 18083
intro 18084
mp 328 478 18085
intro 18086
dne 18087
mp 320 18088 478
mp 325 18082 18089
intro 18090
= 556 5
imp 18092 89
all 18093
imp 18094 89
imp 18095 89
= 8 554
imp 18097 89
all 18098
imp 18099 89
imp 18096 18100
spec 300 273 478
spec 18101 112 18102
mp 17724 18103 478
mp 320 18091 18104
mp 335 478 18105
intro 18106
subst 17736 5 17 478 17738
* 272 17950
+ 18109 1
= 18110 361
imp 18111 89
all 18112
imp 18113 89
= 1 5
refl 1
law 18116
subst 18115 1 0 478 18117
= 17995 127
imp 18119 89
all 18120
imp 18121 89
+ 112 0
* 272 18123
+ 18124 1
= 18125 306
imp 18126 89
all 18127
imp 18128 89
+ 127 0
* 272 18130
+ 18131 1
= 18132 554
imp 18133 89
all 18134
imp 18135 89
= 18132 5
imp 18137 89
all 18138
imp 18139 89
imp 18008 18140
imp 18136 18141
+ 361 0
* 272 18143
+ 18144 1
= 18145 17
imp 18146 89
all 18147
imp 18148 89
= 18145 5
imp 18150 89
all 18151
imp 18152 89
imp 108 18153
imp 18149 18154
all 18155
+ 17 0
* 272 18157
spec 125 18158 478
spec 18156 273 18159
spec 18142 112 18160
= 18158 273
= 18124 1
imp 18163 18140
spec 110 18158 478
spec 18164 273 18165
= 1 306
subst 18167 273 17756 18060 18058
* 17796 18157
* 17796 18123
= 18170 17797
add0 17
law 18172
refl 18169
law 18174
subst 18171 18157 17 18173 18175
* 1 18123
= 18124 18177
refl 18158
law 18179
subst 18178 272 17796 17851 18180
subst 18163 18169 18032 18176 18181
subst 18163 18032 17756 18054 18182
subst 18163 17756 273 18168 18183
mp 18162 18166 18184
mp 18129 18161 18185
= 128 127
imp 18187 89
all 18188
imp 18189 89
= 18004 361
imp 18191 89
all 18192
imp 18193 89
imp 17975 18008
imp 18194 18195
* 272 361
+ 18197 1
= 18198 17
imp 18199 89
all 18200
imp 18201 89
= 18198 5
imp 18203 89
all 18204
imp 18205 89
imp 108 18206
imp 18202 18207
all 18208
spec 125 273 478
spec 18209 112 18210
spec 18196 112 18211
= 17995 307
imp 18213 89
all 18214
imp 18215 89
= 18004 555
imp 18217 89
all 18218
imp 18219 89
imp 18095 18008
imp 18220 18221
spec 18209 484 18210
spec 18222 112 18223
spec 102 273 478
mp 18216 18224 18225
mp 312 18226 478
mp 18122 18212 18227
= 112 112
= 127 1
imp 18230 17975
spec 110 112 478
spec 18231 112 18232
refl 112
law 18234
mp 18229 18233 18235
mp 18190 18228 18236
mp 18122 18186 18237
subst 18114 0 1 18118 18238
subst 17735 17 5 18108 18239
intro 18240
mp 183 478 478
intro 18242
intro 18243
mp 314 478 18244
intro 18245
dne 18246
mp 183 18241 18247
intro 18248
mp 313 478 478
intro 18250
intro 18251
mp 314 478 18252
intro 18253
dne 18254
mp 313 18249 18255
intro 18256
mp 316 478 478
intro 18258
intro 18259
mp 328 478 18260
intro 18261
dne 18262
mp 312 18263 478
mp 315 18257 18264
mp 335 478 18265
intro 18266
mp 17724 18107 18267
intro 18268
dne 18269
intro 18270
intro 18271
gen 18272
gen 18273
gen 18274
gen 18275
mp 341 17723 18276
intro 18277
imp 196 89
spec 214 1 478
spec 213 5 18280
mp 18279 18281 478
mp 204 478 18282
intro 18283
dne 18284
intro 18285
gen 18286
gen 18287
mp 301 18278 18288
intro 18289
* 127 112
s 18291
+ 18292 1
* 112 112
= 18293 18294
imp 18295 89
all 18296
imp 18297 89
* 361 5
s 18299
+ 18300 1
* 127 5
= 18301 18302
imp 18303 89
all 18304
imp 18305 89
s 361
+ 18307 1
= 18308 127
imp 18309 89
all 18310
imp 18311 89
imp 18306 18312
* 356 5
s 18314
+ 18315 1
= 18316 69
imp 18317 89
all 18318
imp 18319 89
s 356
+ 18321 1
= 18322 17
imp 18323 89
all 18324
imp 18325 89
imp 18320 18326
all 18327
spec 230 112 478
spec 18328 17 18329
spec 18313 17 18330
s 272
s 18332
* 18291 18333
s 18334
+ 18335 1
* 18294 18333
= 18336 18337
imp 18338 89
all 18339
imp 18340 89
* 16930 5
s 18342
+ 18343 1
* 127 127
* 18345 5
= 18344 18346
imp 18347 89
all 18348
imp 18349 89
s 16930
+ 18351 1
= 18352 18345
imp 18353 89
all 18354
imp 18355 89
imp 18350 18356
* 16940 5
s 18358
+ 18359 1
= 18360 69
imp 18361 89
all 18362
imp 18363 89
s 16940
+ 18365 1
= 18366 17
imp 18367 89
all 18368
imp 18369 89
imp 18364 18370
all 18371
* 17 17
spec 230 285 478
spec 18372 18373 18374
spec 18357 18333 18375
* 16930 18333
s 18377
+ 18378 1
= 18379 5
imp 18380 89
all 18381
imp 18382 89
* 18333 18373
* 18373 18333
* 18333 18294
= 18386 1
+ 18373 18373
+ 18373 18388
+ 18373 18389
= 1 18337
= 18337 1
+ 51 17796
+ 51 18393
* 18373 18394
* 18294 18394
= 18396 1
* 18373 51
* 18373 18393
+ 18398 18399
* 18294 51
* 18294 18393
+ 18401 18402
= 18403 1
+ 18373 18399
+ 18294 18402
+ 18294 1
= 18406 18407
= 18402 1
* 18373 17796
+ 18398 18410
* 18294 17796
+ 18401 18412
= 18413 1
+ 18373 18410
+ 18294 18412
= 18416 18407
= 18412 1
+ 18398 18398
+ 18401 18401
= 18420 1
+ 18373 18398
+ 18294 18401
= 18423 18407
spec 53 18373 478
refl 18422
law 18426
subst 18424 18398 18373 18425 18427
+ 1 18401
= 18420 18429
refl 18419
law 18431
subst 18430 18398 18373 18425 18432
subst 18421 18422 18388 18428 18433
* 18294 238
* 18294 1
+ 18401 18436
= 18435 18437
* 18345 8
* 18345 1
+ 18346 18440
= 18439 18441
all 18442
spec 74 18373 478
spec 18443 51 18444
spec 18438 51 18445
subst 18418 18419 18388 18434 18446
refl 18415
law 18448
subst 18417 18410 18388 18447 18449
+ 1 18412
= 18413 18451
refl 18411
law 18453
subst 18452 18398 18373 18425 18454
subst 18414 18415 18389 18450 18455
spec 18438 17796 18445
subst 18409 18411 18389 18456 18457
refl 18405
law 18459
subst 18408 18399 18389 18458 18460
+ 1 18402
= 18403 18462
refl 18400
law 18464
subst 18463 18398 18373 18425 18465
subst 18404 18405 18390 18461 18466
spec 18438 18393 18445
subst 18397 18400 18390 18467 18468
= 18337 18436
= 18333 1
+ 18393 51
= 18472 1
+ 17796 51
+ 51 18474
= 18475 238
+ 17796 1
+ 51 238
= 18477 18478
+ 17818 1
+ 51 8
= 18480 18481
all 18482
spec 23 51 478
spec 18483 51 18484
spec 18479 51 18485
refl 18475
law 18487
subst 18476 18474 18393 18486 18488
+ 18393 1
+ 51 18477
= 18490 18491
spec 18483 17796 18484
spec 18492 51 18493
subst 18473 18475 18394 18489 18494
s 18393
= 1 18472
+ 18393 0
s 18498
= 18499 185
add0 18393
law 18501
refl 18499
law 18503
subst 18500 18498 18393 18502 18504
addS 18393 0
law 18506
subst 18473 18499 18496 18505 18507
refl 18472
law 18509
subst 18497 18472 18496 18508 18510
= 18333 185
= 18332 1
s 17796
= 1 18474
= 18474 1
+ 17796 0
s 18517
= 18518 185
add0 17796
law 18520
refl 18518
law 18522
subst 18519 18517 17796 18521 18523
addS 17796 0
law 18525
subst 18516 18518 18514 18524 18526
refl 18474
law 18528
subst 18515 18474 18514 18527 18529
= 18332 185
refl 18332
law 18532
subst 18531 272 17796 17851 18533
subst 18513 18514 18474 18530 18534
subst 18513 18474 18393 18486 18535
refl 18333
law 18537
subst 18512 18332 18393 18536 18538
subst 18471 18496 18472 18511 18539
subst 18471 18472 18394 18495 18540
refl 18385
law 18542
subst 18470 18333 18394 18541 18543
subst 18392 18395 18390 18469 18544
subst 18391 18385 18390 18545 18543
* 18394 18373
* 18394 18294
= 18548 1
* 51 18373
* 18393 18373
+ 18550 18551
* 51 18294
* 18393 18294
+ 18553 18554
= 18555 1
+ 18373 18551
+ 18294 18554
= 18558 18407
= 18554 1
* 17796 18373
+ 18550 18561
* 17796 18294
+ 18553 18563
= 18564 1
+ 18373 18561
+ 18294 18563
= 18567 18407
= 18563 1
+ 18550 18550
+ 18553 18553
= 18571 1
+ 18373 18550
+ 18294 18553
= 18574 18407
spec 56 18373 478
refl 18573
law 18577
subst 18575 18550 18373 18576 18578
+ 1 18553
= 18571 18580
refl 18570
law 18582
subst 18581 18550 18373 18576 18583
subst 18572 18573 18388 18579 18584
spec 17817 18373 17824
subst 18569 18570 18388 18585 18586
refl 18566
law 18588
subst 18568 18561 18388 18587 18589
+ 1 18563
= 18564 18591
refl 18562
law 18593
subst 18592 18550 18373 18576 18594
subst 18565 18566 18389 18590 18595
* 18393 1
+ 55 17797
= 18597 18598
spec 17822 17796 17823
spec 18599 18373 18600
subst 18560 18562 18389 18596 18601
refl 18557
law 18603
subst 18559 18551 18389 18602 18604
+ 1 18554
= 18555 18606
refl 18552
law 18608
subst 18607 18550 18373 18576 18609
subst 18556 18557 18390 18605 18610
* 18394 1
+ 55 18597
= 18612 18613
spec 17822 18393 17823
spec 18614 18373 18615
subst 18549 18552 18390 18611 18616
* 1 18294
= 18386 18618
refl 18384
law 18620
subst 18619 18333 18394 18541 18621
subst 18387 18547 18390 18617 18622
subst 18387 18390 18385 18546 18623
* 18333 18345
= 7 18625
imp 18626 89
all 18627
imp 18628 89
* 18333 288
* 285 18333
+ 18373 286
* 18333 18632
= 18633 1
* 18333 285
* 18333 18291
= 18636 1
* 17 112
+ 18638 18638
+ 18638 18639
+ 18638 18640
= 1 18334
= 18334 1
* 18638 18394
* 112 127
* 18645 18394
= 18646 1
* 18638 51
* 18638 18393
+ 18648 18649
* 18645 51
* 18645 18393
+ 18651 18652
= 18653 1
+ 18638 18649
+ 18645 18652
+ 18645 1
= 18656 18657
= 18652 1
* 18638 17796
+ 18648 18660
* 18645 17796
+ 18651 18662
= 18663 1
+ 18638 18660
+ 18645 18662
= 18666 18657
= 18662 1
+ 18648 18648
+ 18651 18651
= 18670 1
+ 18638 18648
+ 18645 18651
= 18673 18657
spec 53 18638 478
refl 18672
law 18676
subst 18674 18648 18638 18675 18677
+ 1 18651
= 18670 18679
refl 18669
law 18681
subst 18680 18648 18638 18675 18682
subst 18671 18672 18639 18678 18683
* 18645 238
* 18645 1
+ 18651 18686
= 18685 18687
* 127 361
* 18689 8
* 18689 5
* 18689 1
+ 18691 18692
= 18690 18693
all 18694
spec 74 18638 478
spec 18695 51 18696
spec 18688 51 18697
subst 18668 18669 18639 18684 18698
refl 18665
law 18700
subst 18667 18660 18639 18699 18701
+ 1 18662
= 18663 18703
refl 18661
law 18705
subst 18704 18648 18638 18675 18706
subst 18664 18665 18640 18702 18707
spec 18688 17796 18697
subst 18659 18661 18640 18708 18709
refl 18655
law 18711
subst 18658 18649 18640 18710 18712
+ 1 18652
= 18653 18714
refl 18650
law 18716
subst 18715 18648 18638 18675 18717
subst 18654 18655 18641 18713 18718
spec 18688 18393 18697
subst 18647 18650 18641 18719 18720
* 18638 18333
* 18645 18333
= 18723 18686
refl 18722
law 18725
subst 18724 18333 18394 18541 18726
* 1 18333
= 18334 18728
* 1 127
= 16942 18730
spec 66 112 478
spec 18731 17 18732
refl 18631
law 18734
subst 18729 285 18638 18733 18735
subst 18643 18722 18644 18727 18736
subst 18643 18644 18641 18721 18737
subst 18642 18631 18641 18738 18735
* 18394 18638
* 18394 18645
= 18741 1
* 51 18638
* 18393 18638
+ 18743 18744
* 51 18645
* 18393 18645
+ 18746 18747
= 18748 1
+ 18638 18744
+ 18645 18747
= 18751 18657
= 18747 1
* 17796 18638
+ 18743 18754
* 17796 18645
+ 18746 18756
= 18757 1
+ 18638 18754
+ 18645 18756
= 18760 18657
= 18756 1
+ 18743 18743
+ 18746 18746
= 18764 1
+ 18638 18743
+ 18645 18746
= 18767 18657
spec 56 18638 478
refl 18766
law 18770
subst 18768 18743 18638 18769 18771
+ 1 18746
= 18764 18773
refl 18763
law 18775
subst 18774 18743 18638 18769 18776
subst 18765 18766 18639 18772 18777
spec 17817 18638 17824
subst 18762 18763 18639 18778 18779
refl 18759
law 18781
subst 18761 18754 18639 18780 18782
+ 1 18756
= 18757 18784
refl 18755
law 18786
subst 18785 18743 18638 18769 18787
subst 18758 18759 18640 18783 18788
spec 18599 18638 18600
subst 18753 18755 18640 18789 18790
refl 18750
law 18792
subst 18752 18744 18640 18791 18793
+ 1 18747
= 18748 18795
refl 18745
law 18797
subst 18796 18743 18638 18769 18798
subst 18749 18750 18641 18794 18799
spec 18614 18638 18615
subst 18742 18745 18641 18800 18801
* 18394 285
* 18394 18291
= 18804 18612
refl 18803
law 18806
subst 18805 285 18638 18733 18807
* 1 18291
= 18636 18809
refl 18635
law 18811
subst 18810 18333 18394 18541 18812
subst 18637 18803 18740 18808 18813
subst 18637 18740 18641 18802 18814
subst 18637 18641 18631 18739 18815
* 18333 1
= 18817 18636
= 1 18632
= 1 18291
refl 285
law 18821
subst 18820 285 288 478 18822
refl 288
law 18824
subst 18819 288 285 18823 18825
subst 18818 285 288 18826 18812
subst 18634 18635 18631 18816 18827
* 272 18294
s 18829
+ 18830 1
= 18831 18386
imp 18832 89
all 18833
imp 18834 89
s 18633
+ 18836 1
= 18837 18830
imp 18838 89
all 18839
imp 18840 89
+ 18294 18373
* 18333 18842
s 18843
+ 18844 1
* 272 18345
s 18846
= 18845 18847
imp 18848 89
all 18849
imp 18850 89
+ 18847 1
= 18852 5
imp 18853 89
all 18854
imp 18855 89
= 18845 5
imp 18857 89
all 18858
imp 18859 89
imp 18856 18860
imp 18851 18861
+ 18345 18294
* 18333 18863
s 18864
+ 18865 1
= 18866 17
imp 18867 89
all 18868
imp 18869 89
= 18866 5
imp 18871 89
all 18872
imp 18873 89
imp 108 18874
imp 18870 18875
all 18876
* 272 18373
s 18878
s 18630
spec 125 18880 478
spec 18877 18879 18881
spec 18862 18384 18882
+ 18633 1
= 18884 18829
imp 18885 89
all 18886
imp 18887 89
+ 18843 1
= 18889 5
imp 18890 89
all 18891
imp 18892 89
= 18845 6
imp 18894 89
all 18895
imp 18896 89
imp 18893 18897
spec 175 18630 478
spec 18898 18878 18899
* 273 273
* 279 279
+ 18901 18902
+ 18903 1
= 18904 18829
imp 18905 89
all 18906
imp 18907 89
= 18884 18903
imp 18909 89
all 18910
imp 18911 89
* 306 306
+ 18913 18901
= 18889 18914
imp 18915 89
all 18916
imp 18917 89
+ 18914 1
= 18919 5
imp 18920 89
all 18921
imp 18922 89
imp 18923 18893
imp 18918 18924
+ 18864 1
= 18926 17
imp 18927 89
all 18928
imp 18929 89
= 18926 5
imp 18931 89
all 18932
imp 18933 89
imp 108 18934
imp 18930 18935
all 18936
* 272 1
* 18938 18938
+ 18902 18939
spec 125 18630 478
spec 18937 18940 18941
spec 18925 18878 18942
= 18630 18940
imp 18634 18893
spec 110 18630 478
spec 18945 18940 18946
+ 286 286
+ 286 18948
+ 286 18949
+ 287 18950
+ 287 18951
+ 287 18952
+ 287 18953
= 1 18903
= 18903 1
+ 287 287
+ 287 18957
+ 287 18958
+ 18950 18959
+ 18390 18950
= 18961 1
+ 287 18949
+ 287 18963
+ 287 18964
+ 287 18965
+ 286 18966
+ 286 18389
+ 286 18968
+ 286 18969
+ 286 18970
+ 18373 18971
= 18972 1
+ 286 18965
+ 287 18974
+ 18373 18970
+ 286 18976
+ 286 1
= 18977 18978
= 18976 1
+ 286 18964
+ 287 18981
+ 18373 18969
+ 286 18983
= 18984 18978
= 18983 1
+ 286 18963
+ 287 18987
+ 18373 18968
+ 286 18989
= 18990 18978
+ 18373 18978
+ 18373 1
+ 286 18993
= 18992 18994
+ 18294 8
+ 5 18407
= 18996 18997
all 18998
spec 34 286 478
spec 18999 287 19000
spec 18995 18949 19001
refl 18988
law 19003
subst 18991 18987 18951 19002 19004
spec 18995 18963 19001
subst 18986 18988 18952 19005 19006
refl 18982
law 19008
subst 18985 18981 18952 19007 19009
spec 18995 18964 19001
subst 18980 18982 18953 19010 19011
refl 18975
law 19013
subst 18979 18974 18953 19012 19014
spec 18995 18965 19001
subst 18973 18975 18954 19015 19016
+ 18949 18959
+ 286 19018
+ 18389 18950
+ 18373 19020
= 19021 18993
= 19020 1
+ 287 18948
+ 287 19024
+ 287 19025
+ 287 19026
+ 286 19027
+ 286 18388
+ 286 19029
+ 286 19030
+ 286 19031
+ 18373 19032
= 19033 1
+ 286 19026
+ 287 19035
+ 18373 19031
+ 286 19037
= 19038 18978
= 19037 1
+ 286 19025
+ 287 19041
+ 18373 19030
+ 286 19043
= 19044 18978
= 19043 1
+ 286 19024
+ 287 19047
+ 18373 19029
+ 286 19049
= 19050 18978
spec 18995 18948 19001
refl 19048
law 19053
subst 19051 19047 18963 19052 19054
spec 18995 19024 19001
subst 19046 19048 18964 19055 19056
refl 19042
law 19058
subst 19045 19041 18964 19057 19059
spec 18995 19025 19001
subst 19040 19042 18965 19060 19061
refl 19036
law 19063
subst 19039 19035 18965 19062 19064
spec 18995 19026 19001
subst 19034 19036 18966 19065 19066
+ 18948 18959
+ 286 19068
+ 18388 18950
+ 18373 19070
= 19071 18993
= 19070 1
+ 287 286
+ 287 19074
+ 287 19075
+ 287 19076
+ 286 19077
+ 286 18373
+ 286 19079
+ 286 19080
+ 286 19081
+ 18373 19082
= 19083 1
+ 286 19076
+ 287 19085
+ 18373 19081
+ 286 19087
= 19088 18978
= 19087 1
+ 286 19075
+ 287 19091
+ 18373 19080
+ 286 19093
= 19094 18978
= 19093 1
+ 286 19074
+ 287 19097
+ 18373 19079
+ 286 19099
= 19100 18978
spec 18995 286 19001
refl 19098
law 19103
subst 19101 19097 19024 19102 19104
spec 18995 19074 19001
subst 19096 19098 19025 19105 19106
refl 19092
law 19108
subst 19095 19091 19025 19107 19109
spec 18995 19075 19001
subst 19090 19092 19026 19110 19111
refl 19086
law 19113
subst 19089 19085 19026 19112 19114
spec 18995 19076 19001
subst 19084 19086 19027 19115 19116
+ 286 18959
+ 286 19118
+ 18373 18950
+ 18373 19120
= 19121 18993
= 19120 1
+ 286 18958
+ 287 19124
+ 18373 18949
+ 286 19126
= 19127 18978
= 19126 1
+ 286 18957
+ 287 19130
+ 18373 18948
+ 286 19132
= 19133 18978
= 19132 1
+ 287 288
+ 286 18632
= 19137 18978
+ 1 18373
= 18993 19139
spec 15 286 478
spec 19140 287 19141
refl 19136
law 19143
subst 19138 288 19074 19142 19144
spec 18995 287 19001
subst 19135 19136 19075 19145 19146
refl 19131
law 19148
subst 19134 19130 19075 19147 19149
spec 18995 18957 19001
subst 19129 19131 19076 19150 19151
refl 19125
law 19153
subst 19128 19124 19076 19152 19154
spec 18995 18958 19001
subst 19123 19125 19077 19155 19156
refl 19119
law 19158
subst 19122 19118 19077 19157 19159
+ 18388 1
+ 18373 18993
= 19161 19162
+ 18294 5
+ 19164 1
= 19165 18996
all 19166
spec 23 286 478
spec 19167 286 19168
spec 19163 18959 19169
subst 19073 19119 19078 19160 19170
subst 19073 19078 19027 19117 19171
refl 19069
law 19173
subst 19072 19068 19027 19172 19174
+ 18389 1
+ 18373 19161
= 19176 19177
spec 19167 18948 19168
spec 19178 18959 19179
subst 19023 19069 19028 19175 19180
subst 19023 19028 18966 19067 19181
refl 19019
law 19183
subst 19022 19018 18966 19182 19184
+ 18390 1
+ 18373 19176
= 19186 19187
spec 19167 18949 19168
spec 19188 18959 19189
subst 18962 19019 18967 19185 19190
subst 18962 18967 18954 19017 19191
+ 18950 18939
+ 18390 18902
= 19194 19186
= 18902 1
* 17786 17786
* 17740 17740
= 19198 1
+ 18957 18957
+ 18948 1
+ 286 18978
= 19201 19202
+ 18373 5
+ 19204 1
+ 18373 8
= 19205 19206
all 19207
spec 23 287 478
spec 19208 287 19209
spec 19203 18957 19210
* 1 17786
+ 19212 19212
* 5 17740
+ 19214 19214
= 19215 1
+ 18957 19212
+ 18948 19214
= 19218 19201
* 5 8
+ 286 59
= 19220 19221
spec 74 1 478
spec 73 1 19223
spec 19222 1 19224
refl 19217
law 19226
subst 19219 19212 18957 19225 19227
+ 1 19214
= 19215 19229
refl 19213
law 19231
subst 19230 19212 18957 19225 19232
subst 19216 19217 19200 19228 19233
* 17740 1
+ 59 59
= 19235 19236
spec 80 1 478
spec 79 1 19238
spec 19237 17786 19239
subst 19199 19213 19200 19234 19240
subst 19199 19200 18959 19211 19241
* 17786 18938
* 17740 279
= 19244 19235
= 279 1
= 279 64
refl 18938
law 19248
subst 19247 272 17796 17851 19249
subst 19246 17797 17786 17826 19250
refl 19243
law 19252
subst 19245 18938 17786 19251 19253
* 1 279
= 18902 19255
refl 18939
law 19257
subst 19256 18938 17786 19251 19258
subst 19196 19243 19197 19254 19259
subst 19196 19197 18959 19242 19260
refl 19193
law 19262
subst 19195 18939 18959 19261 19263
+ 1 18902
= 18903 19265
= 18901 1
* 17756 17756
= 19268 1
+ 18948 18948
spec 19163 18948 19169
* 17 17756
+ 19272 19272
= 19273 1
+ 18388 19272
= 19275 19161
* 17 25
+ 18373 70
= 19277 19278
* 112 8
* 112 1
+ 148 19281
= 19280 19282
all 19283
spec 74 5 478
spec 19284 5 19285
spec 19279 5 19286
refl 19218
law 19288
subst 19276 19214 18948 19287 19289
+ 1 19272
= 19273 19291
refl 19215
law 19293
subst 19292 19214 18948 19287 19294
subst 19274 19218 19270 19290 19295
* 17756 1
+ 70 70
= 19297 19298
* 135 1
+ 19281 59
= 19300 19301
all 19302
spec 80 5 478
spec 19303 5 19304
spec 19299 17740 19305
subst 19269 19215 19270 19296 19306
subst 19269 19270 18950 19271 19307
* 17756 273
= 19309 19297
= 273 1
= 18032 1
= 18036 1
= 18040 25
spec 56 5 478
refl 17805
law 19316
subst 19314 17801 5 19315 19317
+ 1 18035
= 18036 19319
refl 17802
law 19321
subst 19320 17801 5 19315 19322
subst 19313 17805 17740 19318 19323
spec 17817 5 17824
subst 19312 17802 17740 19324 19325
* 1 17
= 273 19327
refl 279
law 19329
subst 19328 272 17796 17851 19330
subst 19311 17798 17740 19326 19331
refl 19244
law 19333
subst 19310 279 17740 19332 19334
* 1 273
= 18901 19336
refl 18902
law 19338
subst 19337 279 17740 19332 19339
subst 19267 19244 19198 19335 19340
subst 19267 19198 18950 19308 19341
refl 18940
law 19343
subst 19266 18902 18950 19342 19344
subst 18956 19193 18960 19264 19345
subst 18956 18960 18954 19192 19346
subst 18955 18940 18954 19347 19344
* 18394 19074
* 18394 19079
= 19350 1
+ 19074 18965
+ 19079 18970
= 19353 1
+ 19079 1
= 19355 18994
spec 19208 286 19209
spec 19356 18965 19357
subst 19354 18975 18954 19015 19358
* 51 19074
* 18393 19074
+ 19360 19361
* 51 19079
* 18393 19079
+ 19363 19364
= 19365 1
+ 19074 19361
+ 19079 19364
= 19368 19355
= 19364 1
+ 19074 19025
+ 19079 19030
= 19372 1
spec 19356 19025 19357
subst 19373 19042 18965 19060 19374
* 17796 19074
+ 19360 19376
* 17796 19079
+ 19363 19378
= 19379 1
+ 19074 19376
+ 19079 19378
= 19382 19355
= 19378 1
+ 19074 19074
+ 19079 19079
= 19386 1
spec 19356 19074 19357
subst 19387 19098 19025 19105 19388
+ 19360 19360
+ 19363 19363
= 19391 1
+ 19074 19360
+ 19079 19363
= 19394 19355
= 19363 1
* 51 287
* 51 286
+ 19397 19398
+ 19398 18550
= 19400 1
+ 287 19398
+ 286 18550
= 19403 18978
spec 56 286 478
refl 19402
law 19406
subst 19404 19398 286 19405 19407
+ 1 18550
= 19400 19409
spec 56 287 478
refl 19399
law 19412
subst 19410 19397 287 19411 19413
subst 19401 19402 19074 19408 19414
* 51 18978
+ 19398 55
= 19416 19417
* 51 8
+ 17801 55
= 19419 19420
all 19421
spec 74 51 478
spec 19422 287 19423
spec 19418 286 19424
subst 19396 19399 19074 19415 19425
refl 19393
law 19427
subst 19395 19360 19074 19426 19428
+ 1 19363
= 19391 19430
refl 19390
law 19432
subst 19431 19360 19074 19426 19433
subst 19392 19393 19385 19429 19434
spec 17817 19074 17824
subst 19384 19390 19385 19435 19436
subst 19384 19385 19025 19389 19437
refl 19381
law 19439
subst 19383 19376 19025 19438 19440
+ 1 19378
= 19379 19442
refl 19377
law 19444
subst 19443 19360 19074 19426 19445
subst 19380 19381 19371 19441 19446
spec 18599 19074 18600
subst 19370 19377 19371 19447 19448
subst 19370 19371 18965 19375 19449
refl 19367
law 19451
subst 19369 19361 18965 19450 19452
+ 1 19364
= 19365 19454
refl 19362
law 19456
subst 19455 19360 19074 19426 19457
subst 19366 19367 19352 19453 19458
spec 18614 19074 18615
subst 19351 19362 19352 19459 19460
subst 19351 19352 18954 19359 19461
* 18394 288
* 18394 18632
= 19464 18612
refl 19463
law 19466
subst 19465 288 19074 19142 19467
* 1 18632
= 18633 19469
refl 18630
law 19471
subst 19470 18333 18394 18541 19472
subst 18634 19463 19349 19468 19473
subst 18634 19349 18954 19462 19474
subst 18634 18954 18940 19348 19475
mp 18944 18947 19476
mp 18912 18943 19477
+ 18294 18294
+ 19479 1
= 19480 18829
imp 19481 89
all 19482
imp 19483 89
= 18904 19479
imp 19485 89
all 19486
imp 19487 89
+ 18345 18345
= 18919 19489
imp 19490 89
all 19491
imp 19492 89
+ 19489 1
= 19494 5
imp 19495 89
all 19496
imp 19497 89
imp 19498 18923
imp 19493 19499
* 554 554
+ 19501 18913
+ 19502 1
= 19503 17
imp 19504 89
all 19505
imp 19506 89
= 19503 5
imp 19508 89
all 19509
imp 19510 89
imp 108 19511
imp 19507 19512
all 19513
spec 125 18940 478
spec 19514 18388 19515
spec 19500 18878 19516
+ 18902 1
= 19518 18294
imp 19519 89
all 19520
imp 19521 89
+ 18901 1
= 19523 18294
imp 19524 89
all 19525
imp 19526 89
+ 18913 1
= 19528 18345
imp 19529 89
all 19530
imp 19531 89
= 19523 5
imp 19533 89
all 19534
imp 19535 89
+ 18345 5
= 18919 19537
imp 19538 89
all 19539
imp 19540 89
imp 19536 19541
imp 19532 19542
+ 19501 1
* 361 361
= 19544 19545
imp 19546 89
all 19547
imp 19548 89
+ 19501 17
+ 19550 1
+ 19545 5
= 19551 19552
imp 19553 89
all 19554
imp 19555 89
imp 108 19556
imp 19549 19557
all 19558
* 18197 18197
+ 19560 1
= 19561 112
imp 19562 89
all 19563
imp 19564 89
+ 19560 17
+ 19566 1
= 19567 135
imp 19568 89
all 19569
imp 19570 89
imp 108 19571
imp 19565 19572
all 19573
all 19574
spec 144 18902 478
spec 19575 18373 19576
spec 19559 18939 19577
spec 19543 18373 19578
= 17995 5
imp 19580 89
all 19581
imp 19582 89
= 19528 18302
imp 19584 89
all 19585
imp 19586 89
imp 19583 19587
imp 18122 19588
* 554 17
+ 19590 1
= 19591 18299
imp 19592 89
all 19593
imp 19594 89
imp 108 19595
imp 18194 19596
all 19597
= 18198 112
imp 19599 89
all 19600
imp 19601 89
* 18197 17
+ 19603 1
= 19604 148
imp 19605 89
all 19606
imp 19607 89
imp 108 19608
imp 19602 19609
all 19610
all 19611
spec 157 279 478
spec 19612 17 19613
spec 19598 279 19614
spec 19589 17 19615
mp 278 19616 478
mp 278 19617 478
mp 19527 19579 19618
= 274 127
imp 19620 89
all 19621
imp 19622 89
= 274 5
imp 19624 89
all 19625
imp 19626 89
= 19523 18302
imp 19628 89
all 19629
imp 19630 89
imp 19627 19631
imp 19623 19632
= 17995 361
imp 19634 89
all 19635
imp 19636 89
* 306 17
+ 19638 1
= 19639 18299
imp 19640 89
all 19641
imp 19642 89
imp 108 19643
imp 19637 19644
all 19645
= 18004 112
imp 19647 89
all 19648
imp 19649 89
= 19591 148
imp 19651 89
all 19652
imp 19653 89
imp 108 19654
imp 19650 19655
all 19656
all 19657
spec 157 18938 478
spec 19658 17 19659
spec 19646 18938 19660
spec 19633 17 19661
mp 284 19662 478
mp 284 19663 478
mp 19522 19619 19664
mp 19488 19517 19665
= 18388 18878
= 19479 1
imp 19668 19498
spec 110 18388 478
spec 19669 18878 19670
= 1 18829
= 18829 1
= 18829 18618
refl 18878
law 19675
subst 19674 272 17796 17851 19676
subst 19673 18561 18388 18587 19677
subst 19672 18878 18388 19678 19676
mp 19667 19671 19679
mp 19484 19666 19680
mp 18908 19478 19681
mp 18888 18900 19682
mp 18841 18883 19683
= 18407 18294
imp 19685 89
all 19686
imp 19687 89
= 238 18294
imp 19689 89
all 19690
imp 19691 89
+ 18332 1
= 19693 18333
imp 19694 89
all 19695
imp 19696 89
= 238 18345
imp 19698 89
all 19699
imp 19700 89
+ 18345 1
= 19702 5
imp 19703 89
all 19704
imp 19705 89
* 18333 5
= 18852 19707
imp 19708 89
all 19709
imp 19710 89
imp 19706 19711
imp 19701 19712
imp 19697 19713
= 485 19707
imp 19715 89
all 19716
imp 19717 89
imp 108 19718
imp 242 19719
imp 19697 19720
all 19721
= 19693 112
imp 19723 89
all 19724
imp 19725 89
= 485 148
imp 19727 89
all 19728
imp 19729 89
imp 108 19730
imp 242 19731
imp 19726 19732
all 19733
all 19734
spec 254 272 478
spec 19735 18333 19736
spec 19722 18373 19737
spec 19714 18373 19738
+ 18332 51
= 19740 18333
spec 19695 51 478
= 19740 1
= 1 18333
subst 19744 18333 18394 18541 18538
+ 1 51
= 19740 19746
refl 19740
law 19748
subst 19747 18332 18393 18536 19749
subst 19743 18472 18394 18495 19750
subst 19743 18394 18333 19745 19751
mp 19741 19742 19752
intro 19753
mp 19697 19739 19754
= 238 127
imp 19756 89
all 19757
imp 19758 89
= 238 18302
imp 19760 89
all 19761
imp 19762 89
imp 259 19763
imp 19759 19764
spec 266 17 478
spec 19765 17 19766
mp 271 19767 478
mp 271 19768 478
mp 19692 19755 19769
spec 92 18373 478
mp 19688 19770 19771
mp 18835 19684 19772
subst 18629 18630 18631 18828 19773
subst 18383 18384 18385 18624 19774
mp 18341 18376 19775
mp 18298 18331 19776
intro 19777
intro 19778
intro 19779
intro 19780
gen 19781
gen 19782
gen 19783
gen 19784
mp 297 18290 19785
intro 19786
* 51 51
+ 19788 1
= 19789 69
imp 19790 89
all 19791
imp 19792 89
= 238 19788
imp 19794 89
all 19795
imp 19796 89
= 19789 5
imp 19798 89
all 19799
imp 19800 89
imp 19801 259
imp 19797 19802
imp 108 259
imp 242 19804
all 19805
spec 125 51 478
spec 19806 19788 19807
spec 19803 59 19808
= 51 19788
= 51 1
imp 19811 259
spec 110 51 478
spec 19812 19788 19813
= 1 19788
spec 56 51 478
refl 19788
law 19817
subst 19815 19788 51 19816 19818
mp 19810 19814 19819
mp 19797 19809 19820
= 19789 148
imp 19822 89
all 19823
imp 19824 89
imp 259 19825
imp 271 19826
+ 18035 1
= 19828 18302
imp 19829 89
all 19830
imp 19831 89
imp 108 19832
imp 19759 19833
all 19834
= 19828 148
imp 19836 89
all 19837
imp 19838 89
imp 108 19839
imp 271 19840
all 19841
all 19842
spec 157 51 478
spec 19843 5 19844
spec 19835 51 19845
spec 19827 1 19846
mp 242 19847 478
mp 259 19848 478
mp 19793 19821 19849
intro 19850
intro 19851
gen 19852
gen 19853
mp 267 19787 19854
intro 19855
* 232 17
+ 19857 1
= 19858 148
imp 19859 89
all 19860
imp 19861 89
= 244 19857
imp 19863 89
all 19864
imp 19865 89
* 361 112
s 19867
+ 19868 1
* 18307 112
= 19869 19870
imp 19871 89
all 19872
imp 19873 89
+ 19870 1
= 19875 5
imp 19876 89
all 19877
imp 19878 89
= 19869 5
imp 19880 89
all 19881
imp 19882 89
imp 19879 19883
imp 19874 19884
* 356 127
s 19886
+ 19887 1
= 19888 17
imp 19889 89
all 19890
imp 19891 89
= 19888 5
imp 19893 89
all 19894
imp 19895 89
imp 108 19896
imp 19892 19897
all 19898
* 222 5
spec 125 216 478
spec 19899 19900 19901
spec 19885 70 19902
+ 146 51
+ 19904 1
= 19905 19857
imp 19906 89
all 19907
imp 19908 89
= 244 19904
imp 19910 89
all 19911
imp 19912 89
+ 19867 51
= 19869 19914
imp 19915 89
all 19916
imp 19917 89
+ 19914 1
= 19919 5
imp 19920 89
all 19921
imp 19922 89
imp 19923 19883
imp 19918 19924
+ 148 51
spec 19899 19926 19901
spec 19925 19900 19927
= 216 19926
= 243 1
imp 19930 19883
spec 110 216 478
spec 19931 19926 19932
* 5 112
+ 51 19934
= 1 19904
= 19904 1
+ 19934 51
* 17 127
+ 19939 1
+ 1 19939
= 19940 19941
spec 15 19934 478
spec 19942 51 19943
= 19904 19746
spec 18731 5 18732
refl 19926
law 19947
subst 19945 148 19934 19946 19948
subst 19937 19938 19935 19944 19949
subst 19936 19926 19935 19950 19948
s 19934
+ 19939 51
= 1 19953
= 19953 1
+ 19934 0
s 19956
+ 19939 0
s 19958
= 19959 185
add0 19934
law 19961
refl 19957
law 19963
subst 19960 19956 19934 19962 19964
addS 19934 0
law 19966
subst 19955 19957 19952 19965 19967
refl 19938
law 19969
subst 19954 19938 19952 19968 19970
= 243 185
refl 216
law 19973
subst 19972 148 19934 19946 19974
subst 19930 19952 19938 19971 19975
subst 19930 19938 19935 19944 19976
subst 19930 19935 19926 19951 19977
mp 19929 19933 19978
mp 19913 19928 19979
+ 146 17
+ 19981 1
= 19982 19857
imp 19983 89
all 19984
imp 19985 89
= 19905 19981
imp 19987 89
all 19988
imp 19989 89
+ 19867 112
= 19919 19991
imp 19992 89
all 19993
imp 19994 89
+ 19991 1
= 19996 5
imp 19997 89
all 19998
imp 19999 89
imp 20000 19923
imp 19995 20001
+ 19886 51
+ 20003 1
= 20004 17
imp 20005 89
all 20006
imp 20007 89
= 20004 5
imp 20009 89
all 20010
imp 20011 89
imp 108 20012
imp 20008 20013
all 20014
+ 148 5
spec 125 19926 478
spec 20015 20016 20017
spec 20002 19900 20018
= 147 146
imp 20020 89
all 20021
imp 20022 89
+ 19867 1
= 20024 19867
imp 20025 89
all 20026
imp 20027 89
+ 19867 5
= 19919 20029
imp 20030 89
all 20031
imp 20032 89
imp 259 20033
imp 20028 20034
+ 19886 1
= 20036 19886
imp 20037 89
all 20038
imp 20039 89
+ 19886 17
+ 20041 1
+ 19886 5
= 20042 20043
imp 20044 89
all 20045
imp 20046 89
imp 108 20047
imp 20040 20048
all 20049
* 355 361
+ 20051 1
= 20052 112
imp 20053 89
all 20054
imp 20055 89
+ 20051 17
+ 20057 1
= 20058 135
imp 20059 89
all 20060
imp 20061 89
imp 108 20062
imp 20056 20063
all 20064
all 20065
spec 144 148 478
spec 20066 148 20067
spec 20050 51 20068
spec 20035 5 20069
spec 92 148 478
mp 20023 20070 20071
mp 242 20072 478
mp 19990 20019 20073
= 20016 19900
= 19981 1
imp 20076 20000
spec 110 20016 478
spec 20077 19900 20078
+ 5 19934
= 1 19857
= 19857 1
+ 51 112
* 20083 5
+ 51 127
* 20085 17
= 20086 1
+ 17801 148
+ 18035 146
= 20089 1
+ 5 148
+ 17 146
= 20092 25
refl 20091
law 20094
subst 20093 148 19934 19946 20095
+ 1 146
= 20089 20097
refl 20088
law 20099
subst 20098 17801 5 19315 20100
subst 20090 20091 20080 20096 20101
* 20085 1
+ 55 16942
= 20103 20104
spec 17822 112 17823
spec 20105 5 20106
subst 20087 20088 20080 20102 20107
= 19857 19327
= 232 1
+ 112 51
+ 1 127
= 128 20112
spec 15 112 478
spec 20113 51 20114
+ 127 51
= 1 20116
= 20116 1
s 18123
s 18130
= 20120 185
add0 112
law 20122
refl 20119
law 20124
subst 20121 18123 112 20123 20125
addS 112 0
law 20127
subst 20118 20119 222 20126 20128
refl 20111
law 20130
subst 20117 20111 222 20129 20131
subst 20110 20111 20083 20115 20132
refl 19900
law 20134
subst 20109 222 20083 20133 20135
subst 20082 20084 20080 20108 20136
subst 20081 19900 20080 20137 20135
+ 19934 5
spec 19942 5 19943
= 19981 42
refl 20016
law 20142
subst 20141 148 19934 19946 20143
subst 20076 20139 20080 20140 20144
subst 20076 20080 19900 20138 20145
mp 20075 20079 20146
mp 19986 20074 20147
mp 19909 19980 20148
mp 19866 19903 20149
= 19875 18302
imp 20151 89
all 20152
imp 20153 89
imp 121 20154
imp 18312 20155
= 18322 361
imp 20157 89
all 20158
imp 20159 89
* 18321 17
+ 20161 1
= 20162 18299
imp 20163 89
all 20164
imp 20165 89
imp 108 20166
imp 20160 20167
all 20168
s 355
+ 20170 1
= 20171 112
imp 20172 89
all 20173
imp 20174 89
* 20170 17
+ 20176 1
= 20177 148
imp 20178 89
all 20179
imp 20180 89
imp 108 20181
imp 20175 20182
all 20183
all 20184
spec 157 222 478
spec 20185 17 20186
spec 20169 5 20187
spec 20156 1 20188
mp 237 20189 478
mp 108 20190 478
mp 19862 20150 20191
intro 20192
intro 20193
intro 20194
gen 20195
gen 20196
gen 20197
gen 20198
mp 255 19856 20199
intro 20200
all 323
imp 20202 89
imp 20203 89
imp 121 89
= 7 112
imp 20206 89
all 20207
imp 20208 89
imp 20205 20209
spec 214 5 478
spec 20210 17 20211
= 217 148
imp 20213 89
all 20214
imp 20215 89
spec 181 70 478
+ 69 1
= 20218 148
imp 20219 89
all 20220
imp 20221 89
= 244 285
imp 20223 89
all 20224
imp 20225 89
+ 285 1
= 20227 5
imp 20228 89
all 20229
imp 20230 89
= 244 5
imp 20232 89
all 20233
imp 20234 89
imp 20231 20235
imp 20226 20236
= 19869 17
imp 20238 89
all 20239
imp 20240 89
imp 108 19883
imp 20241 20242
all 20243
s 70
spec 125 20245 478
spec 20244 59 20246
spec 20237 70 20247
mp 221 20248 478
= 113 127
imp 20250 89
all 20251
imp 20252 89
= 20227 18302
imp 20254 89
all 20255
imp 20256 89
imp 108 20257
imp 20253 20258
= 128 361
imp 20260 89
all 20261
imp 20262 89
= 147 18299
imp 20264 89
all 20265
imp 20266 89
imp 108 20267
imp 20263 20268
all 20269
= 17971 112
imp 20271 89
all 20272
imp 20273 89
* 361 17
+ 20275 1
= 20276 148
imp 20277 89
all 20278
imp 20279 89
imp 108 20280
imp 20274 20281
all 20282
all 20283
spec 157 5 478
spec 20284 17 20285
spec 20270 1 20286
spec 20259 1 20287
mp 20203 20288 478
mp 92 20289 17923
mp 20222 20249 20290
mp 20216 20217 20291
intro 20292
mp 20204 20212 20293
intro 20294
gen 20295
gen 20296
gen 20297
mp 231 20201 20298
intro 20299
imp 18115 89
spec 207 1 478
spec 206 5 20302
imp 20205 17728
spec 198 5 478
spec 20304 1 20305
mp 192 20306 478
mp 196 20303 20307
= 17 1
imp 20309 121
spec 110 5 478
spec 20310 1 20311
subst 18115 1 5 478 18117
mp 104 20312 20313
mp 108 478 20314
intro 20315
mp 20301 20308 20316
intro 20317
gen 20318
gen 20319
mp 215 20300 20320
intro 20321
spec 190 1 478
mp 184 20323 478
spec 235 1 478
+ 232 5
= 20326 1
= 1 112
= 1 133
refl 135
law 20330
subst 20329 135 17 478 20331
refl 17
law 20333
subst 20328 17 135 20332 20334
= 20326 128
subst 17736 5 185 478 17738
+ 51 17933
+ 112 185
+ 127 6
= 1 20340
= 20340 1
+ 112 238
+ 127 17818
= 20344 1
+ 51 113
+ 51 17950
= 20347 238
spec 20113 1 20114
refl 20346
law 20350
subst 20348 113 17933 20349 20351
+ 127 238
+ 51 128
= 20353 20354
+ 361 8
+ 5 17971
= 20356 20357
all 20358
spec 34 112 478
spec 20359 51 20360
spec 20355 1 20361
subst 20345 20346 20338 20352 20362
= 20340 128
= 6 1
spec 15 1 478
spec 14 51 20366
+ 5 51
= 1 20368
= 20368 1
+ 1 0
s 20371
+ 5 0
s 20373
= 20374 185
add0 1
law 20376
refl 20372
law 20378
subst 20375 20371 1 20377 20379
addS 1 0
law 20381
subst 20370 20372 185 20380 20382
refl 19746
law 20384
subst 20369 19746 185 20383 20385
subst 20365 19746 238 20367 20386
refl 20339
law 20388
subst 20364 185 238 20387 20389
subst 20342 20343 20338 20363 20390
subst 20341 20339 20338 20391 20389
+ 20083 1
+ 20085 5
= 20394 1
+ 20085 1
= 20396 20354
spec 18483 112 18484
spec 20397 1 20398
subst 20395 20346 20338 20352 20399
= 20326 13
refl 223
law 20402
subst 20401 222 20083 20133 20403
subst 20327 20393 20338 20400 20404
subst 20327 20338 20339 20392 20405
subst 20336 185 5 20337 20406
subst 20327 135 17 20335 20407
mp 224 20325 20408
intro 20409
mp 237 478 20410
intro 20411
gen 20412
mp 188 20324 20413
intro 20414
dne 20415
mp 227 478 20416
intro 20417
= 112 113
= 1 18123
refl 18157
law 20421
subst 20420 18157 17 18173 20422
subst 20419 0 1 18118 20423
subst 628 25 5 478 20424
mp 37 478 20425
intro 20426
dne 20427
mp 227 478 20428
intro 20429
mp 184 20418 20430
intro 20431
dne 20432
mp 227 478 20433
intro 20434
gen 20435
mp 107 478 20436
intro 20437
dne 20438
intro 20439
intro 20440
gen 20441
gen 20442
mp 208 20322 20443
intro 20444
= 8 168
imp 20446 89
all 20447
imp 20448 89
imp 298 20449
all 20450
imp 198 20451
all 20452
imp 97 89
= 8 0
imp 20455 89
all 20456
imp 20457 89
imp 20454 20458
all 20459
ind 198
spec 97 1 478
mp 97 478 20462
intro 20463
dne 20464
intro 20465
gen 20466
mp 20460 20461 20467
= 25 222
imp 20469 89
all 20470
imp 20471 89
= 8 232
imp 20473 89
all 20474
imp 20475 89
spec 175 1 478
spec 174 17 20477
= 128 5
imp 20479 89
all 20480
imp 20481 89
imp 20482 89
= 8 127
imp 20484 89
all 20485
imp 20486 89
imp 20483 20487
spec 20488 1 478
= 233 5
imp 20490 89
all 20491
imp 20492 89
= 233 6
imp 20494 89
all 20495
imp 20496 89
imp 20482 20497
spec 175 17 478
spec 20498 1 20499
mp 121 20500 478
subst 20493 185 5 20337 20501
mp 227 478 20502
intro 20503
mp 20205 20489 20504
mp 17728 20478 20505
subst 20476 185 5 20337 20506
mp 20472 478 20507
intro 20508
gen 20509
mp 188 20324 20510
intro 20511
dne 20512
mp 20449 478 20513
intro 20514
= 8 222
imp 20516 89
all 20517
imp 20518 89
spec 97 6 478
subst 20519 0 1 18118 20520
mp 20449 478 20521
intro 20522
mp 184 20515 20523
intro 20524
dne 20525
intro 20526
gen 20527
intro 20528
gen 20529
mp 20453 20468 20530
mp 199 20445 20531
intro 20532
= 185 0
imp 20534 89
= 6 185
imp 20536 89
all 20537
imp 20538 89
imp 20535 20539
imp 190 20540
all 20541
= 0 0
imp 20543 89
= 0 185
imp 20545 89
all 20546
imp 20547 89
imp 20544 20548
ind 190
refl 0
law 20551
mp 20543 478 20552
intro 20553
dne 20554
intro 20555
mp 20549 20550 20556
= 185 185
spec 20537 1 478
refl 185
law 20560
mp 20558 20559 20561
intro 20562
intro 20563
intro 20564
gen 20565
mp 20542 20557 20566
mp 191 20533 20567
intro 20568
nz 1
law 20570
+ 5 185
= 20572 20373
+ 1 6
= 20574 20371
= 6 0
imp 20575 20576
+ 1 168
= 20578 13
= 168 5
imp 20579 20580
all 20581
spec 46 185 478
spec 20582 0 20583
spec 20577 5 20584
+ 17 6
= 20586 1
+ 168 5
= 20588 1
= 1 18157
add0 5
law 20591
refl 20373
law 20593
subst 20590 20373 5 20592 20594
subst 20589 5 20373 20595 478
+ 51 13
= 1 20588
+ 51 17
+ 20599 5
= 20600 1
+ 51 18
= 20602 238
= 25 42
spec 15 5 478
spec 20604 1 20605
refl 18481
law 20607
subst 20603 8 13 20606 20608
+ 20599 1
+ 51 25
= 20610 20611
spec 18483 5 18484
spec 20612 1 20613
subst 20601 18481 20597 20609 20614
= 20588 13
= 168 1
spec 20604 51 20605
+ 17 51
= 1 20619
= 20619 1
s 18157
= 20622 185
refl 20374
law 20624
subst 20623 20373 5 20592 20625
addS 5 0
law 20627
subst 20621 20374 6 20626 20628
refl 20368
law 20630
subst 20620 20368 6 20629 20631
subst 20617 20368 17818 20618 20632
refl 7
law 20634
subst 20616 6 17818 20633 20635
subst 20589 18480 20597 20615 20636
subst 20598 7 20597 20637 20635
+ 5 238
+ 17 17818
= 20640 1
+ 17 238
= 20642 20611
+ 112 8
+ 5 113
= 20644 20645
all 20646
spec 34 5 478
spec 20647 51 20648
spec 20643 1 20649
subst 20641 18481 20597 20609 20650
= 20586 25
refl 20572
law 20653
subst 20652 185 238 20387 20654
subst 20587 20639 20597 20651 20655
subst 20587 20597 7 20638 20656
subst 20587 7 20373 20596 20657
mp 20573 20585 20658
mp 20534 20571 20659
mp 89 478 20660
intro 20661
gen 20662
mp 179 478 20663
intro 20664
dne 20665
intro 20666
gen 20667
mp 182 20569 20668
intro 20669
= 223 168
imp 20671 89
all 20672
imp 20673 89
spec 20672 1 478
+ 222 5
= 20676 185
subst 17932 25 5 478 17938
subst 17736 5 25 20678 17738
= 20676 1
+ 51 42
s 25
s 135
= 1 20683
= 20683 1
+ 42 51
+ 17859 51
= 20687 1
+ 1 20599
= 20639 18481
spec 34 1 478
spec 33 51 20691
spec 20690 17 20692
+ 1 20619
+ 5 20111
= 20695 8
spec 17934 51 17935
refl 20694
law 20698
subst 20696 20619 20599 20697 20699
= 17860 20645
spec 23 1 478
spec 22 17 20702
spec 20701 51 20703
subst 20688 20694 20689 20700 20704
subst 20688 20689 20681 20693 20705
s 42
= 1 20687
+ 42 0
s 20709
+ 17859 0
s 20711
= 20712 185
add0 42
law 20714
refl 20710
law 20716
subst 20713 20709 42 20715 20717
addS 42 0
law 20719
subst 20688 20710 20707 20718 20720
refl 20686
law 20722
subst 20708 20686 20707 20721 20723
= 20683 185
refl 20682
law 20726
subst 20725 25 42 17936 20727
subst 20685 20707 20686 20724 20728
subst 20685 20686 20681 20706 20729
subst 20684 20682 20681 20730 20727
+ 20083 5
= 20732 1
+ 51 135
= 20734 238
refl 20611
law 20736
subst 20735 25 42 17936 20737
= 20393 20346
spec 18483 17 18484
spec 20739 1 20740
subst 20733 20611 20681 20738 20741
= 20676 13
= 222 1
= 1 20111
= 20111 1
= 20119 185
refl 20622
law 20748
subst 20747 18157 17 18173 20749
addS 17 0
law 20751
subst 20746 20622 168 20750 20752
refl 20619
law 20754
subst 20745 20619 168 20753 20755
subst 20744 20619 20599 20697 20756
refl 169
law 20758
subst 20743 168 20599 20757 20759
subst 20680 20610 20681 20742 20760
subst 20680 20681 20682 20731 20761
subst 20677 25 5 20679 20762
mp 170 20675 20763
intro 20764
mp 20674 478 20765
intro 20766
gen 20767
mp 107 478 20768
intro 20769
dne 20770
intro 20771
gen 20772
gen 20773
mp 176 20670 20774
intro 20775
spec 130 1 478
+ 113 5
= 20778 18
+ 17950 1
= 20780 113
= 17950 112
imp 20781 20782
+ 361 17
+ 20784 1
= 20785 8
= 20784 5
imp 20786 20787
all 20788
spec 40 113 478
spec 20789 17 20790
spec 20783 5 20791
+ 17950 17
= 20793 1
+ 1 17859
+ 133 5
= 1 20796
= 20796 1
+ 17869 5
= 20799 1
+ 5 17933
spec 20647 1 20648
spec 32 112 20802
+ 17 17950
= 20804 25
refl 20645
law 20806
subst 20805 113 17933 20349 20807
+ 17 128
= 17874 20809
= 159 20644
all 20811
spec 23 5 478
spec 20812 112 20813
spec 20810 1 20814
subst 20800 20645 20801 20808 20815
subst 20800 20801 20795 20803 20816
= 20796 13
spec 20113 5 20114
refl 159
law 20820
subst 20818 135 17859 20819 20821
subst 20798 17860 20795 20817 20822
subst 20797 159 20795 20823 20821
+ 17933 5
+ 502 17
= 20826 1
+ 1 135
+ 5 133
= 20829 8
refl 20828
law 20831
subst 20830 135 17859 20819 20832
+ 502 1
+ 5 128
= 20834 20835
spec 22 112 20702
spec 20836 5 20837
subst 20827 20828 20795 20833 20838
= 20793 42
refl 20778
law 20841
subst 20840 113 17933 20349 20842
subst 20794 20825 20795 20839 20843
subst 20794 20795 159 20824 20844
subst 20794 159 18 478 20845
mp 20779 20792 20846
mp 114 20777 20847
intro 20848
mp 132 478 20849
intro 20850
gen 20851
mp 162 478 20852
intro 20853
dne 20854
intro 20855
gen 20856
gen 20857
gen 20858
mp 167 20776 20859
intro 20860
= 20024 146
imp 20862 89
all 20863
imp 20864 89
= 20036 19867
imp 20866 89
all 20867
imp 20868 89
+ 19934 16942
+ 19867 20870
= 20871 146
spec 20867 20870 478
+ 19939 64
+ 19886 20874
= 20875 18055
= 1 361
+ 356 17
= 1 20878
refl 675
law 20880
subst 20879 675 127 478 20881
refl 127
law 20883
subst 20877 127 675 20882 20884
* 20878 5
+ 19939 20886
+ 19886 20887
* 20878 1
= 20888 20889
= 1 17950
refl 113
law 20892
subst 20891 113 17 478 20893
subst 20328 17 113 20894 20334
= 20888 1
* 1 361
* 112 361
+ 19934 20898
+ 20897 20899
+ 64 20900
* 675 113
* 20878 17950
= 1 20903
= 20903 1
+ 5 361
* 20906 17933
+ 17 356
* 20908 502
= 20909 1
+ 64 19934
+ 20897 20898
+ 20911 20912
* 5 17
+ 20914 19939
* 5 356
* 127 356
+ 20916 20917
+ 20915 20918
= 20919 1
+ 19934 20912
+ 64 20921
+ 19939 20918
+ 20914 20923
+ 20914 1
= 20924 20925
+ 20916 1
+ 19939 20927
+ 20916 19940
= 20928 20929
+ 20898 8
+ 20898 1
+ 5 20932
= 20931 20933
all 20934
spec 34 19934 478
spec 20935 20897 20936
spec 20930 20898 20937
refl 20922
law 20939
subst 20926 20921 20900 20938 20940
+ 20915 1
+ 20914 19940
= 20942 20943
+ 18638 5
+ 20945 1
+ 18638 8
= 20946 20947
all 20948
spec 23 64 478
spec 20949 19934 20950
spec 20944 20912 20951
subst 20920 20922 20901 20941 20952
* 5 17933
* 361 17933
+ 20954 20955
* 17 502
* 356 502
+ 20957 20958
= 20959 1
+ 20911 20955
+ 20915 20958
= 20962 20942
= 20958 1
* 361 1
+ 20965 19867
+ 18314 19886
= 20967 1
+ 20897 19867
+ 20916 19886
= 20970 20927
* 356 1
* 1 356
= 20972 20973
spec 66 361 478
spec 20974 112 20975
refl 20969
law 20977
subst 20971 19867 20898 20976 20978
+ 1 19886
= 20967 20980
spec 20974 1 20975
refl 20966
law 20983
subst 20981 20965 20897 20982 20984
subst 20968 20969 20912 20979 20985
* 356 8
+ 18314 20972
= 20987 20988
* 355 8
* 355 5
+ 20991 12794
= 20990 20992
all 20993
spec 74 361 478
spec 20994 1 20995
spec 20989 112 20996
subst 20964 20966 20912 20986 20997
refl 20961
law 20999
subst 20963 20955 20912 20998 21000
+ 1 20958
= 20959 21002
= 20957 1
+ 59 19934
+ 69 19939
= 21006 19941
= 70 19327
spec 66 5 478
spec 21008 1 21009
refl 21005
law 21011
subst 21007 59 64 21010 21012
spec 19284 1 19285
spec 72 112 21014
subst 21004 21005 20911 21013 21015
refl 20956
law 21017
subst 21003 20954 20911 21016 21018
subst 20960 20961 20913 21001 21019
* 20908 1
+ 70 20972
= 21021 21022
spec 19303 361 19304
spec 21023 17933 21024
subst 20910 20956 20913 21020 21025
subst 20910 20913 20901 20953 21026
* 20906 113
* 20908 17950
= 21029 21021
refl 21028
law 21031
subst 21030 113 17933 20349 21032
* 1 17950
= 20903 21034
+ 1 356
= 18011 21036
spec 15 361 478
spec 21037 5 21038
refl 20902
law 21040
subst 21035 675 20906 21039 21041
subst 20905 21028 20907 21033 21042
subst 20905 20907 20901 21027 21043
subst 20904 20902 20901 21044 21041
+ 20897 19934
+ 64 21046
+ 20898 21047
+ 20916 19939
+ 20914 21049
+ 20917 21050
= 21051 1
+ 20898 21046
+ 64 21053
+ 20917 21049
+ 20914 21055
= 21056 20925
= 21055 1
+ 20898 19934
+ 20897 21059
+ 20917 19939
+ 20916 21061
= 21062 20927
+ 20917 1
+ 1 20917
= 21064 21065
spec 15 20898 478
spec 21066 19934 21067
refl 21060
law 21069
subst 21063 21059 20899 21068 21070
+ 20917 20927
+ 20916 21064
= 21072 21073
* 361 355
+ 21075 8
+ 21075 1
+ 5 21077
= 21076 21078
all 21079
spec 34 20898 478
spec 21080 20897 21081
spec 21074 19934 21082
subst 21058 21060 20900 21071 21083
refl 21054
law 21085
subst 21057 21053 20900 21084 21086
+ 20917 20925
+ 20914 21064
= 21088 21089
spec 21080 64 21081
spec 21090 21046 21091
subst 21052 21054 20901 21087 21092
* 675 1
+ 19934 21094
+ 20898 21095
+ 20917 20887
= 21097 21064
= 20887 1
+ 64 20897
+ 19934 21100
+ 20914 20916
+ 19939 21102
= 21103 1
+ 19934 20897
+ 64 21105
+ 19939 20916
+ 20914 21107
= 21108 20925
spec 19942 20897 19943
refl 21106
law 21111
subst 21109 21105 21046 21110 21112
+ 19939 20925
= 21114 20943
spec 20935 64 20936
spec 21115 20897 21116
subst 21104 21106 21047 21113 21117
= 20887 19940
= 20886 1
* 20906 1
* 20908 5
= 21122 1
+ 59 20965
+ 69 18314
= 21125 1
+ 64 20965
+ 20914 18314
= 21128 20925
refl 21127
law 21130
subst 21129 20965 20897 20982 21131
+ 1 18314
= 21125 21133
refl 21124
law 21135
subst 21134 59 64 21010 21136
subst 21126 21127 21100 21132 21137
spec 21023 1 21024
subst 21123 21124 21100 21138 21139
= 20886 64
refl 21094
law 21142
subst 21141 675 20906 21039 21143
subst 21120 21121 21100 21140 21144
refl 21095
law 21146
subst 21119 21094 21100 21145 21147
subst 21099 21101 21047 21118 21148
refl 21096
law 21150
subst 21098 21095 21047 21149 21151
+ 1 20887
= 20888 21153
+ 19867 21095
refl 21155
law 21156
subst 21154 19867 20898 20976 21157
subst 20896 21096 21048 21152 21158
subst 20896 21048 20901 21093 21159
subst 20896 20901 20902 21045 21160
subst 20890 113 17 20895 21161
subst 20876 675 127 20885 21162
mp 20872 20873 21163
intro 21164
mp 20869 478 21165
intro 21166
gen 21167
mp 116 478 21168
intro 21169
dne 21170
mp 20865 478 21171
intro 21172
gen 21173
mp 131 478 21174
intro 21175
dne 21176
intro 21177
intro 21178
gen 21179
gen 21180
gen 21181
gen 21182
mp 158 20861 21183
intro 21184
+ 361 112
+ 21186 1
= 21187 133
imp 21188 89
all 21189
imp 21190 89
+ 356 127
+ 21192 1
= 21193 21186
imp 21194 89
all 21195
imp 21196 89
+ 21186 8
= 21198 133
spec 21195 8 478
+ 21192 18
= 21201 17933
+ 20878 1
= 21201 21203
= 21201 1
+ 5 17978
+ 1 21206
+ 675 113
+ 20878 17950
= 1 21209
= 21209 1
+ 20906 17933
+ 20908 502
= 21213 1
+ 1 17978
+ 5 21215
spec 32 17978 20802
+ 361 17933
+ 5 21218
+ 356 502
+ 17 21220
= 21221 25
= 21220 1
+ 1 21186
+ 5 21192
= 21225 8
spec 21037 112 21038
refl 21224
law 21228
subst 21226 21186 17978 21227 21229
+ 356 8
+ 5 18011
= 21231 21232
+ 355 8
+ 5 16191
= 21234 21235
all 21236
spec 34 361 478
spec 21237 1 21238
spec 21233 112 21239
subst 21223 21224 21215 21230 21240
refl 21219
law 21242
subst 21222 21218 21215 21241 21243
+ 20908 1
+ 17 18011
= 21245 21246
spec 20812 361 20813
spec 21247 17933 21248
subst 21214 21219 21216 21244 21249
subst 21214 21216 21207 21217 21250
+ 20906 113
+ 20908 17950
= 21253 21245
refl 21252
law 21255
subst 21254 113 17933 20349 21256
+ 1 17950
= 21209 21258
refl 21208
law 21260
subst 21259 675 20906 21039 21261
subst 21211 21252 21212 21257 21262
subst 21211 21212 21207 21251 21263
subst 21210 21208 21207 21264 21261
+ 17978 13
+ 127 356
+ 21267 17729
= 21268 1
+ 1 20906
+ 112 21270
+ 5 20908
+ 127 21272
= 21273 1
+ 112 20906
+ 1 21275
+ 127 20908
+ 5 21277
= 21278 8
+ 127 25
= 21280 20809
spec 20359 5 20360
spec 21281 361 21282
refl 21276
law 21284
subst 21279 21275 21206 21283 21285
+ 127 8
= 21287 20835
spec 20359 1 20360
spec 21288 20906 21289
subst 21274 21276 21207 21286 21290
+ 361 13
+ 112 21292
+ 356 17729
+ 127 21294
= 21295 128
= 21294 1
+ 1 675
+ 5 20878
= 21299 8
refl 21298
law 21301
subst 21300 675 20906 21039 21302
spec 21233 5 21239
subst 21297 21298 21270 21303 21304
refl 21293
law 21306
subst 21296 21292 21270 21305 21307
+ 21267 1
+ 127 18011
= 21309 21310
+ 675 1
= 21312 20356
all 21313
spec 23 112 478
spec 21314 361 21315
spec 21311 13 21316
subst 21269 21293 21271 21308 21317
subst 21269 21271 21207 21291 21318
+ 17978 8
+ 21267 18
= 21321 21309
refl 21320
law 21323
subst 21322 8 13 20606 21324
+ 1 18
= 21201 21326
refl 21198
law 21328
subst 21327 21186 17978 21227 21329
subst 21205 21320 21266 21325 21330
subst 21205 21266 21207 21319 21331
subst 21205 21207 21208 21265 21332
subst 21204 113 17 20895 21333
subst 21202 675 127 20885 21334
mp 21199 21200 21335
intro 21336
mp 21197 478 21337
intro 21338
gen 21339
mp 116 478 21340
intro 21341
dne 21342
mp 21191 478 21343
intro 21344
gen 21345
mp 131 478 21346
intro 21347
dne 21348
intro 21349
intro 21350
gen 21351
gen 21352
gen 21353
gen 21354
mp 145 21185 21355
intro 21356
= 128 17
imp 21358 89
all 21359
imp 21360 89
= 21287 17
spec 20272 8 478
+ 361 18
= 21364 1
= 21364 13
= 1 127
= 1 20784
refl 17950
law 21369
subst 21368 17950 112 478 21370
subst 21367 112 17950 21371 18235
+ 1 502
+ 20784 5
= 1 21374
= 21374 1
+ 17 361
+ 21377 5
= 21378 1
+ 5 20112
spec 32 127 20802
+ 17 675
= 21382 25
+ 1 361
= 17971 21384
spec 15 127 478
spec 21385 1 21386
refl 20835
law 21388
subst 21383 128 20112 21387 21389
+ 21377 1
+ 17 17971
= 21391 21392
spec 20812 127 20813
spec 21393 1 21394
subst 21379 20835 21380 21390 21395
subst 21379 21380 21373 21381 21396
= 21374 13
spec 21385 5 21386
refl 20780
law 21400
subst 21398 17950 502 21399 21401
subst 21376 20834 21373 21397 21402
subst 21375 20780 21373 21403 21401
+ 127 13
+ 361 17729
= 21406 1
+ 5 20784
= 21408 8
refl 21258
law 21410
subst 21409 17950 502 21399 21411
all 21233
spec 34 127 478
spec 21413 1 21414
spec 20358 5 21415
subst 21407 21258 21373 21412 21416
= 21364 17971
refl 21287
law 21419
subst 21418 8 13 20606 21420
subst 21365 21405 21373 21417 21421
subst 21365 21373 20780 21404 21422
subst 21366 17950 112 21372 21423
subst 21365 113 17 20895 21424
mp 21362 21363 21425
intro 21426
mp 20274 478 21427
intro 21428
gen 21429
mp 116 478 21430
intro 21431
dne 21432
mp 21361 478 21433
intro 21434
gen 21435
mp 116 478 21436
intro 21437
dne 21438
intro 21439
intro 21440
gen 21441
gen 21442
gen 21443
mp 126 21357 21444
intro 21445
= 20373 1
spec 106 0 478
= 18157 1
subst 21449 5 1 478 20592
mp 21447 21448 21450
intro 21451
intro 21452
gen 21453
gen 21454
mp 111 21446 21455
intro 21456
= 19746 185
spec 100 51 478
= 1 6
subst 21460 185 238 20387 20561
subst 20370 238 185 21461 20367
mp 21458 21459 21462
intro 21463
gen 21464
mp 103 21457 21465
intro 21466
spec 95 1 478
mp 3 21468 17830
intro 21469
gen 21470
mp 98 21467 21471
intro 21472
= 20371 1
spec 90 0 478
mp 21474 21475 20377
intro 21476
gen 21477
mp 93 21473 21478
intro 21479
* 69 185
* 5 185
* 17 21482
= 21481 21483
imp 84 21484
all 21485
* 59 0
* 1 0
* 5 21488
= 21487 21489
ind 84
* 69 0
= 21492 1
= 0 1
* 5 0
* 17 0
= 21496 70
= 1 21495
mul0 1
law 21499
refl 21488
law 21501
subst 21498 21488 0 21500 21502
refl 21495
law 21504
subst 21497 0 21488 21503 21505
= 1 21496
mul0 5
law 21508
subst 21507 21495 0 21509 21505
subst 21494 21495 21489 21506 21510
mul0 59
law 21512
subst 21493 0 21489 21511 21513
mp 21490 21491 21514
* 285 6
= 21516 1
+ 82 69
* 285 5
+ 21519 285
= 21520 1
+ 83 69
* 112 69
+ 21523 285
= 21524 1
+ 59 5
* 17 21526
+ 69 17
* 112 21528
= 21529 19281
* 17 6
= 1 21531
mulS 5 1
law 21533
refl 21482
law 21535
subst 21532 21482 21526 21534 21536
refl 21527
law 21538
subst 21530 21526 21482 21537 21539
= 1 21529
* 112 20218
+ 21523 19281
= 21542 21543
* 127 8
+ 18302 16942
= 21545 21546
all 21547
spec 74 17 478
spec 21548 59 21549
spec 21544 5 21550
subst 21541 21527 21522 21551 21539
subst 21525 21527 21483 21540 21552
+ 1 285
= 21520 21554
refl 21518
law 21556
subst 21555 82 83 478 21557
subst 21521 21522 21483 21553 21558
mulS 69 1
law 21560
subst 21517 21518 21483 21559 21561
intro 21562
gen 21563
mp 21486 21515 21564
gen 21565
gen 21566
mp 87 21480 21567
intro 21568
* 364 5
= 21570 1
* 1 18
* 5 364
= 21573 1
+ 19327 64
+ 19934 20914
= 21576 1
+ 70 64
+ 148 20914
+ 148 1
= 21579 21580
spec 66 1 478
spec 65 5 21582
refl 21578
law 21584
subst 21581 64 59 21583 21585
+ 1 20914
= 21576 21587
spec 65 17 21582
refl 21575
law 21590
subst 21588 19327 70 21589 21591
subst 21577 21578 77 21586 21592
* 5 113
+ 19934 59
= 21594 21595
spec 73 17 19223
spec 21596 5 21597
subst 21574 21575 77 21593 21598
* 364 1
* 1 364
= 21600 21601
spec 66 18 478
spec 21602 1 21603
subst 21571 21572 77 21599 21604
gen 21605
gen 21606
gen 21607
mp 81 21569 21608
intro 21609
* 17 20572
* 17 185
+ 69 21612
= 21611 21613
imp 72 21614
all 21615
* 5 20371
+ 59 21495
= 21617 21618
ind 72
* 17 20373
= 21621 1
= 69 1
+ 59 0
+ 69 0
= 21625 20218
refl 21624
law 21627
subst 21626 0 21495 21510 21628
= 1 21625
add0 59
law 21631
subst 21630 21624 59 21632 21628
subst 21623 21624 21618 21629 21633
= 21621 70
refl 21617
law 21636
subst 21635 20371 1 20377 21637
subst 21622 59 21618 21634 21638
mp 21619 21620 21639
* 112 20586
= 21641 1
* 17 9
s 18
* 112 21644
= 21645 1
+ 68 17
* 112 18
+ 21648 112
= 21649 1
+ 71 17
+ 285 148
+ 21652 112
= 21653 1
+ 70 17
+ 69 21655
+ 148 112
+ 285 21657
= 21658 20227
* 112 6
= 1 21660
mulS 17 1
law 21662
refl 21612
law 21664
subst 21661 21612 21655 21663 21665
refl 21656
law 21667
subst 21659 21655 21612 21666 21668
+ 21652 1
+ 285 21580
= 21670 21671
+ 18291 5
+ 21673 1
+ 18291 8
= 21674 21675
all 21676
spec 23 69 478
spec 21677 70 21678
spec 21672 17 21679
subst 21654 21656 21613 21669 21680
= 21649 17933
refl 21647
law 21683
subst 21682 68 71 478 21684
subst 21650 21651 21613 21681 21685
mulS 17 8
law 21687
subst 21646 21647 21613 21686 21688
= 21641 19281
addS 5 1
law 21691
refl 21611
law 21693
subst 21690 20572 9 21692 21694
subst 21642 21643 21613 21689 21695
intro 21696
gen 21697
mp 21616 21640 21698
gen 21699
gen 21700
mp 75 21610 21701
intro 21702
* 185 5
= 21482 21704
imp 65 21705
all 21706
= 21488 48
ind 65
= 21495 1
* 0 5
= 1 21711
spec 49 1 478
refl 48
law 21714
subst 21712 48 0 21713 21715
subst 21710 0 48 21716 21500
mp 21708 21709 21717
= 21531 1
= 21528 1
+ 64 5
* 6 17
= 1 21722
spec 62 1 478
spec 61 5 21724
refl 21704
law 21726
subst 21723 21704 21721 21725 21727
= 21528 42
refl 21526
law 21730
subst 21729 59 64 478 21731
subst 21720 21721 21704 21728 21732
subst 21719 21526 21704 21733 21534
intro 21734
gen 21735
mp 21707 21718 21736
gen 21737
mp 67 21703 21738
intro 21739
* 6 185
+ 21482 185
= 21741 21742
imp 61 21743
all 21744
* 185 0
+ 21488 0
= 21746 21747
ind 61
* 6 0
= 21750 1
+ 21495 0
= 1 21752
add0 21488
law 21754
refl 21747
law 21756
subst 21753 21747 21488 21755 21757
subst 21494 21488 21747 21758 21503
mul0 185
law 21760
subst 21751 0 21747 21759 21761
mp 21748 21749 21762
* 168 6
= 21764 1
+ 58 6
* 168 5
+ 21767 168
= 21768 1
+ 60 6
+ 69 5
+ 21771 168
= 21772 1
+ 60 5
s 21774
+ 21771 17
s 21776
= 21777 1
+ 21526 1
s 21779
+ 21528 5
s 21781
= 21782 1
+ 21526 185
+ 21528 6
= 21785 20574
refl 21784
law 21787
subst 21786 21526 21482 21537 21788
= 1 21785
addS 21526 1
law 21791
subst 21790 21784 21780 21792 21788
subst 21783 21784 21742 21789 21793
= 21777 185
+ 21771 1
+ 20218 5
= 21796 21797
+ 285 5
+ 21799 1
+ 20227 5
= 21800 21801
all 21802
spec 29 59 478
spec 21803 1 21804
spec 21798 5 21805
refl 21775
law 21807
subst 21795 21774 21779 21806 21808
subst 21778 21780 21742 21794 21809
addS 60 5
law 21811
subst 21773 21775 21742 21810 21812
= 21768 20578
refl 21766
law 21815
subst 21814 58 60 478 21816
subst 21769 21770 21742 21813 21817
mulS 6 1
law 21819
subst 21765 21766 21742 21818 21820
intro 21821
gen 21822
mp 21745 21763 21823
gen 21824
mp 63 21740 21825
intro 21826
* 51 185
= 21828 185
imp 56 21829
all 21830
* 51 0
= 21832 0
ind 56
mul0 51
law 21835
mp 21833 21834 21836
* 51 6
= 21838 1
+ 55 51
+ 17801 51
= 21841 1
+ 55 0
s 21843
+ 17801 0
s 21845
= 21846 1
s 55
s 17801
= 21849 185
refl 21848
law 21851
subst 21850 55 1 478 21852
= 21846 185
add0 55
law 21855
refl 21844
law 21857
subst 21854 21843 55 21856 21858
subst 21847 21848 185 21853 21859
addS 55 0
law 21861
subst 21842 21844 185 21860 21862
mulS 51 1
law 21864
subst 21839 21840 185 21863 21865
intro 21866
gen 21867
mp 21831 21837 21868
mp 57 21827 21869
intro 21870
* 5 51
= 21872 1
+ 21488 1
+ 21495 5
= 21875 1
= 21875 13
refl 21874
law 21878
subst 21877 21488 0 21500 21879
subst 21876 2 1 17830 21880
mulS 1 0
law 21882
subst 21873 21874 1 21881 21883
gen 21884
mp 54 21871 21885
intro 21886
* 0 185
= 21888 0
imp 49 21889
all 21890
* 0 0
= 21892 0
ind 49
mul0 0
law 21895
mp 21893 21894 21896
* 0 6
= 21898 1
+ 48 0
+ 21711 0
= 21901 1
add0 48
law 21903
subst 21902 48 0 478 21904
mulS 0 1
law 21906
subst 21899 21900 0 21905 21907
intro 21908
gen 21909
mp 21891 21897 21910
mp 50 21887 21911
intro 21912
= 113 25
= 112 17
imp 21914 21915
= 128 8
imp 21917 659
all 21918
spec 40 17 478
spec 21919 5 21920
spec 21916 1 21921
= 135 1
spec 14 5 20366
subst 17928 13 8 21924 478
subst 21923 42 8 21925 17936
mp 36 21922 21926
intro 21927
gen 21928
gen 21929
gen 21930
mp 47 21913 21931
intro 21932
+ 17 185
= 21934 20572
imp 21935 37
imp 38 21936
all 21937
= 20373 20371
imp 21939 104
ind 38
subst 21449 20371 1 20377 478
subst 20309 20373 1 21942 20595
intro 21943
mp 21940 21941 21944
= 20682 9
inj 25 8
law 21947
+ 112 6
= 21949 1
subst 21950 20572 9 21692 478
= 1 21949
addS 17 1
law 21953
refl 21934
law 21955
subst 21952 21934 20682 21954 21956
subst 20685 21934 9 21951 21957
mp 21946 21948 21958
mp 36 478 21959
intro 21960
intro 21961
gen 21962
mp 21938 21945 21963
gen 21964
gen 21965
mp 41 21933 21966
intro 21967
+ 112 18
= 21969 1
+ 364 5
= 21971 1
+ 17729 1
+ 17 112
+ 21974 1
+ 17 113
= 21975 21976
spec 20812 17 20813
spec 21977 1 21978
= 21971 13
spec 17934 5 17935
refl 19
law 21982
subst 21980 18 17729 21981 21983
subst 21972 21973 31 21979 21984
= 1 21971
+ 112 25
= 17911 21987
= 20780 21287
all 21989
spec 23 17 478
spec 21990 5 21991
spec 21988 1 21992
subst 21986 19 20 21993 21983
subst 21970 19 31 21985 21994
gen 21995
gen 21996
gen 21997
mp 35 21968 21998
intro 21999
+ 17 13
+ 135 17
= 1 22002
spec 21990 1 21991
spec 20811 5 22004
refl 26
law 22006
subst 22003 26 22001 22005 22007
= 21969 113
refl 20
law 22010
subst 22009 8 13 20606 22011
subst 21970 22001 26 22008 22012
subst 21972 20 26 22013 21993
gen 22014
gen 22015
gen 22016
mp 30 22000 22017
intro 22018
+ 18 185
+ 17 20572
= 22020 22021
imp 21 22022
all 22023
+ 8 0
+ 5 20371
= 22025 22026
ind 21
+ 18 0
= 22029 1
= 18 25
= 1 20373
refl 20371
law 22033
subst 22032 20371 1 20377 22034
refl 8
law 22036
subst 22031 1 20371 22035 22037
add0 8
law 22039
subst 22030 8 22026 22038 22040
mp 22027 22028 22041
+ 364 6
= 22043 1
s 19
s 21971
= 22046 1
s 20
s 21969
= 22049 1
+ 17 9
+ 112 21644
= 22052 113
= 1 20586
subst 22054 20572 9 21692 20654
refl 22051
law 22056
subst 22053 9 20572 22055 22057
= 1 22052
addS 17 8
law 22060
subst 22059 22051 22048 22061 22057
subst 22050 22051 22021 22058 22062
= 22046 185
refl 22045
law 22065
subst 22064 19 20 478 22066
subst 22047 22048 22021 22063 22067
addS 18 1
law 22069
subst 22044 22045 22021 22068 22070
intro 22071
gen 22072
mp 22024 22042 22073
gen 22074
gen 22075
mp 24 22019 22076
intro 22077
+ 185 5
= 20572 22079
imp 14 22080
all 22081
= 20371 2
ind 14
= 1 17746
refl 2
law 22086
subst 22085 2 1 17830 22087
subst 21447 1 2 22088 20377
mp 22083 22084 22089
= 21644 1
s 13
+ 6 17
= 1 22093
spec 11 1 478
spec 10 5 22095
refl 22079
law 22097
subst 22094 22079 22092 22096 22098
= 21644 185
refl 9
law 22101
subst 22100 8 13 478 22102
subst 22091 22092 22079 22099 22103
subst 20587 9 22079 22104 21692
intro 22105
gen 22106
mp 22082 22090 22107
gen 22108
mp 16 22078 22109
intro 22110
+ 6 185
s 20572
= 22112 22113
imp 10 22114
all 22115
+ 185 0
= 22117 20372
ind 10
+ 6 0
= 22120 1
subst 20536 1 20371 22035 20561
add0 185
law 22123
subst 22121 185 20372 22122 22124
mp 22118 22119 22125
+ 168 6
= 22127 1
s 7
s 20588
= 22130 1
s 9
s 21644
= 22133 185
refl 22132
law 22135
subst 22134 9 20572 22055 22136
= 22130 185
refl 22129
law 22139
subst 22138 7 9 478 22140
subst 22131 22132 22113 22137 22141
addS 6 1
law 22143
subst 22128 22129 22113 22142 22144
intro 22145
gen 22146
mp 22116 22126 22147
gen 22148
mp 12 22111 22149
intro 22150
+ 0 185
= 22152 185
imp 3 22153
all 22154
+ 0 0
= 22156 0
ind 3
add0 0
law 22159
mp 22157 22158 22160
+ 0 6
= 22162 1
s 2
s 17746
= 22165 185
refl 22164
law 22167
subst 22166 2 1 478 22168
addS 0 1
law 22170
subst 22163 22164 185 22169 22171
intro 22172
gen 22173
mp 22155 22161 22174
mp 4 22151 22175"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → (((n10 * n11) = 0) → ((((((n0 * n4) + (n1 * n5)) + ((n3 * n6) + (n2 * n7))) + n9) = ((((n1 * n4) + (n0 * n5)) + ((n2 * n6) + (n3 * n7))) + n8)) → ((((((n0 * n6) + (n1 * n7)) + ((n2 * n4) + (n3 * n5))) + n11) = ((((n1 * n6) + (n0 * n7)) + ((n3 * n4) + (n2 * n5))) + n10)) → ((((((n8 + n9) * (n8 + n9)) + ((n10 + n11) * (n10 + n11))) = ((((n0 + n1) * (n0 + n1)) + ((n2 + n3) * (n2 + n3))) * (((n4 + n5) * (n4 + n5)) + ((n6 + n7) * (n6 + n7))))) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (((n4 + n5) * (n4 + n5)) + ((n6 + n7) * (n6 + n7)))) → False)) → False) → ((∀ n12 : Nat, ((((((n0 + n1) * (n0 + n1)) + ((n2 + n3) * (n2 + n3))) + n12) = (((n8 + n9) * (n8 + n9)) + ((n10 + n11) * (n10 + n11)))) → False)) → False)) → False)) → False))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → (((n10 * n11) = 0) → (((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (((n4 + n5) * (n4 + n5)) + ((n6 + n7) * (n6 + n7)))) → False)) → False) → ((((((n0 * n4) + (n1 * n5)) + ((n3 * n7) + (n2 * n6))) + n9) = ((((n1 * n4) + (n0 * n5)) + ((n2 * n7) + (n3 * n6))) + n8)) → ((((((n0 * n7) + (n1 * n6)) + ((n2 * n4) + (n3 * n5))) + n11) = ((((n1 * n7) + (n0 * n6)) + ((n3 * n4) + (n2 * n5))) + n10)) → (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (((n4 + n5) * (n4 + n5)) + ((n6 + n7) * (n6 + n7)))) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (((n4 + n5) * (n4 + n5)) + ((n6 + n7) * (n6 + n7)))) → False)) → False) → ((((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n12)) + n14) = (((n4 + n5) * (n4 + n5)) + ((n6 + n7) * (n6 + n7)))) → False)) → False) → (((n8 = n12) → ((n9 = 0) → False)) → False)) → ((((∀ n14 : Nat, ((((((n4 + n5) * (n4 + n5)) + ((n6 + n7) * (n6 + n7))) + n14) = ((Nat.succ (Nat.succ 0)) * n12)) → False)) → False) → (((n8 = 0) → (((n12 + n9) = (((n4 + n5) * (n4 + n5)) + ((n6 + n7) * (n6 + n7)))) → False)) → False)) → False)) → False) → ((((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n13)) + n14) = (((n4 + n5) * (n4 + n5)) + ((n6 + n7) * (n6 + n7)))) → False)) → False) → (((n10 = n13) → ((n11 = 0) → False)) → False)) → ((((∀ n14 : Nat, ((((((n4 + n5) * (n4 + n5)) + ((n6 + n7) * (n6 + n7))) + n14) = ((Nat.succ (Nat.succ 0)) * n13)) → False)) → False) → (((n10 = 0) → (((n13 + n11) = (((n4 + n5) * (n4 + n5)) + ((n6 + n7) * (n6 + n7)))) → False)) → False)) → False)) → False) → ((∀ n14 : Nat, ((((Nat.succ (((n0 + n1) * (n0 + n1)) + ((n2 + n3) * (n2 + n3)))) + n14) = (((n4 + n5) * (n4 + n5)) + ((n6 + n7) * (n6 + n7)))) → False)) → False))))))))))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → (((n10 * n11) = 0) → ((((((n0 * n4) + (n1 * n5)) + ((n3 * n6) + (n2 * n7))) + n9) = ((((n1 * n4) + (n0 * n5)) + ((n2 * n6) + (n3 * n7))) + n8)) → ((((((n0 * n6) + (n1 * n7)) + ((n2 * n4) + (n3 * n5))) + n11) = ((((n1 * n6) + (n0 * n7)) + ((n3 * n4) + (n2 * n5))) + n10)) → (((((n8 + n9) * (n8 + n9)) + ((n10 + n11) * (n10 + n11))) = ((((n0 + n1) * (n0 + n1)) + ((n2 + n3) * (n2 + n3))) * (((n4 + n5) * (n4 + n5)) + ((n6 + n7) * (n6 + n7))))) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = (((n4 + n5) * (n4 + n5)) + ((n6 + n7) * (n6 + n7))))) → (∃ n12 : Nat, (((((n0 + n1) * (n0 + n1)) + ((n2 + n3) * (n2 + n3))) + n12) = (((n8 + n9) * (n8 + n9)) + ((n10 + n11) * (n10 + n11))))))))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → (((n10 * n11) = 0) → ((∃ n14 : Nat, (((Nat.succ 0) + n14) = (((n4 + n5) * (n4 + n5)) + ((n6 + n7) * (n6 + n7))))) → ((((((n0 * n4) + (n1 * n5)) + ((n3 * n7) + (n2 * n6))) + n9) = ((((n1 * n4) + (n0 * n5)) + ((n2 * n7) + (n3 * n6))) + n8)) → ((((((n0 * n7) + (n1 * n6)) + ((n2 * n4) + (n3 * n5))) + n11) = ((((n1 * n7) + (n0 * n6)) + ((n3 * n4) + (n2 * n5))) + n10)) → ((∃ n14 : Nat, (((Nat.succ n12) + n14) = (((n4 + n5) * (n4 + n5)) + ((n6 + n7) * (n6 + n7))))) → ((∃ n14 : Nat, (((Nat.succ n13) + n14) = (((n4 + n5) * (n4 + n5)) + ((n6 + n7) * (n6 + n7))))) → ((((∃ n14 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n12)) + n14) = (((n4 + n5) * (n4 + n5)) + ((n6 + n7) * (n6 + n7))))) → ((n8 = n12) ∧ (n9 = 0))) ∧ ((∃ n14 : Nat, (((((n4 + n5) * (n4 + n5)) + ((n6 + n7) * (n6 + n7))) + n14) = ((Nat.succ (Nat.succ 0)) * n12))) → ((n8 = 0) ∧ ((n12 + n9) = (((n4 + n5) * (n4 + n5)) + ((n6 + n7) * (n6 + n7))))))) → ((((∃ n14 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n13)) + n14) = (((n4 + n5) * (n4 + n5)) + ((n6 + n7) * (n6 + n7))))) → ((n10 = n13) ∧ (n11 = 0))) ∧ ((∃ n14 : Nat, (((((n4 + n5) * (n4 + n5)) + ((n6 + n7) * (n6 + n7))) + n14) = ((Nat.succ (Nat.succ 0)) * n13))) → ((n10 = 0) ∧ ((n13 + n11) = (((n4 + n5) * (n4 + n5)) + ((n6 + n7) * (n6 + n7))))))) → (∃ n14 : Nat, (((Nat.succ (((n0 + n1) * (n0 + n1)) + ((n2 + n3) * (n2 + n3)))) + n14) = (((n4 + n5) * (n4 + n5)) + ((n6 + n7) * (n6 + n7))))))))))))))))))))))))))))))))) :=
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
