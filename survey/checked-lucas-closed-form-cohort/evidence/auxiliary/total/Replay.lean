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
s 2
v n0
+ 3 4
v n8
* 1 6
s 7
= 5 8
bot
imp 9 10
all 11
imp 12 10
v n9
* 4 8
+ 15 2
= 14 16
imp 17 10
all 18
imp 19 10
imp 20 10
imp 13 21
imp 22 10
+ 2 4
v n6
* 1 25
s 26
= 24 27
imp 28 10
all 29
imp 30 10
v n7
* 4 27
+ 33 1
= 32 34
imp 35 10
all 36
imp 37 10
imp 38 10
imp 31 39
imp 40 10
s 3
s 42
+ 43 4
v n4
* 1 45
s 46
= 44 47
imp 48 10
all 49
imp 50 10
v n5
* 4 47
+ 53 42
= 52 54
imp 55 10
all 56
imp 57 10
imp 58 10
imp 51 59
imp 60 10
s 32
+ 62 4
v n17
= 63 64
imp 65 10
all 66
imp 67 10
s 25
+ 69 4
v n15
* 62 71
s 72
= 70 73
imp 74 10
all 75
imp 76 10
v n16
* 4 73
+ 79 25
= 78 80
imp 81 10
all 82
imp 83 10
imp 84 10
imp 77 85
imp 86 10
s 52
+ 88 4
v n13
* 62 90
s 91
= 89 92
imp 93 10
all 94
imp 95 10
v n14
* 4 92
+ 98 52
= 97 99
imp 100 10
all 101
imp 102 10
imp 103 10
imp 96 104
imp 105 10
s 45
+ 107 4
v n11
* 62 109
s 110
= 108 111
imp 112 10
all 113
imp 114 10
v n12
* 4 111
+ 117 45
= 116 118
imp 119 10
all 120
imp 121 10
imp 122 10
imp 115 123
imp 124 10
v n3
s 126
+ 127 4
s 62
* 129 71
s 130
= 128 131
imp 132 10
all 133
imp 134 10
* 4 131
+ 136 126
= 78 137
imp 138 10
all 139
imp 140 10
imp 141 10
imp 135 142
imp 143 10
v n2
s 145
+ 146 4
* 129 90
s 148
= 147 149
imp 150 10
all 151
imp 152 10
* 4 149
+ 154 145
= 97 155
imp 156 10
all 157
imp 158 10
imp 159 10
imp 153 160
imp 161 10
v n1
s 163
+ 164 4
* 129 109
s 166
= 165 167
imp 168 10
all 169
imp 170 10
* 4 167
+ 172 163
= 116 173
imp 174 10
all 175
imp 176 10
imp 177 10
imp 171 178
imp 179 10
* 52 52
* 45 45
* 3 182
+ 181 183
= 145 184
* 52 45
* 2 186
= 163 187
+ 4 2
* 126 126
= 189 190
imp 191 10
imp 188 192
imp 193 10
imp 194 10
imp 185 195
imp 196 10
imp 180 197
imp 162 198
imp 144 199
imp 125 200
imp 106 201
imp 87 202
imp 68 203
all 204
all 205
all 206
all 207
all 208
all 209
all 210
v n10
s 212
* 213 6
s 214
= 128 215
imp 216 10
all 217
imp 218 10
* 4 215
+ 220 126
= 14 221
imp 222 10
all 223
imp 224 10
imp 225 10
imp 219 226
imp 227 10
* 213 25
s 229
= 147 230
imp 231 10
all 232
imp 233 10
* 4 230
+ 235 145
= 32 236
imp 237 10
all 238
imp 239 10
imp 240 10
imp 234 241
imp 242 10
* 213 45
s 244
= 165 245
imp 246 10
all 247
imp 248 10
* 4 245
+ 250 163
= 52 251
imp 252 10
all 253
imp 254 10
imp 255 10
imp 249 256
imp 257 10
* 145 145
* 163 163
* 3 260
+ 1 261
= 259 262
* 2 145
= 4 264
imp 265 10
imp 263 266
imp 267 10
imp 268 10
imp 258 269
imp 270 10
imp 271 10
imp 243 272
imp 273 10
imp 274 10
imp 228 275
imp 276 10
imp 277 10
imp 211 278
imp 279 10
imp 280 10
imp 61 281
imp 282 10
imp 283 10
imp 41 284
imp 285 10
imp 286 10
imp 23 287
imp 288 10
imp 289 10
all 290
imp 291 10
imp 292 10
all 293
imp 294 10
imp 295 10
all 296
imp 297 10
imp 298 10
all 299
imp 300 10
imp 301 10
all 302
imp 303 10
imp 304 10
all 305
imp 306 10
imp 307 10
all 308
imp 309 10
imp 310 10
all 311
imp 312 10
imp 313 10
all 314
imp 315 10
all 316"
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
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
+ 51 1
= 216 6
imp 217 89
all 218
imp 219 89
all 220
= 216 17
imp 222 89
all 223
imp 224 89
= 216 5
imp 226 89
all 227
imp 228 89
= 216 69
imp 230 89
all 231
imp 232 89
imp 229 233
imp 225 234
all 235
all 236
* 112 1
= 238 17
imp 239 89
all 240
imp 241 89
= 238 69
imp 243 89
all 244
imp 245 89
imp 242 246
all 247
all 248
all 249
imp 173 108
all 251
all 252
= 25 69
imp 254 89
all 255
imp 256 89
imp 229 257
all 258
all 259
= 8 112
imp 261 89
all 262
imp 263 89
= 59 17
imp 265 89
all 266
imp 267 89
imp 264 268
imp 229 269
all 270
imp 121 89
imp 271 272
imp 273 89
imp 274 89
imp 229 275
imp 276 89
imp 277 89
all 278
imp 279 89
all 280
all 281
s 112
= 7 283
imp 284 89
all 285
imp 286 89
* 283 1
+ 288 5
= 289 17
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
imp 296 89
all 297
imp 298 89
all 299
all 300
* 168 112
s 302
= 7 303
imp 304 89
all 305
imp 306 89
* 303 1
+ 308 5
= 309 127
imp 310 89
all 311
imp 312 89
imp 313 89
imp 307 314
imp 315 89
* 1 303
+ 317 5
= 127 318
imp 319 89
all 320
imp 321 89
imp 322 89
imp 307 323
imp 324 89
imp 316 325
all 326
all 327
all 328
all 329
imp 325 89
all 331
imp 332 89
all 333
all 334
all 335
imp 229 197
all 337
* 5 5
* 5 339
s 340
= 58 341
imp 342 89
all 343
imp 344 89
imp 229 345
all 346
* 112 17
* 348 59
* 148 70
= 349 350
all 351
all 352
all 353
all 354
= 216 127
imp 356 89
all 357
imp 358 89
= 8 127
imp 360 89
all 361
imp 362 89
v n5
= 59 364
imp 365 89
all 366
imp 367 89
imp 363 368
imp 229 369
all 370
= 25 112
imp 372 89
all 373
imp 374 89
= 7 17
imp 376 89
all 377
imp 378 89
* 168 364
s 380
* 381 5
* 283 364
s 383
* 384 1
s 385
= 382 386
imp 387 89
all 388
imp 389 89
imp 390 89
all 391
imp 392 89
imp 379 393
imp 375 394
imp 371 395
imp 359 396
all 397
all 398
all 399
all 400
s 70
* 5 402
+ 403 1
* 17 404
s 405
s 69
* 407 402
= 406 408
all 409
all 410
all 411
= 59 112
imp 413 89
all 414
imp 415 89
imp 204 416
imp 229 417
all 418
= 7 112
imp 420 89
all 421
imp 422 89
* 6 127
s 424
* 425 1
* 283 127
s 427
* 428 17
s 429
= 426 430
imp 431 89
all 432
imp 433 89
imp 423 434
all 435
imp 436 89
all 437
imp 438 89
imp 419 439
imp 225 440
all 441
all 442
s 288
+ 348 5
* 444 445
+ 17 446
* 1 445
+ 448 17
* 449 283
+ 450 5
= 447 451
all 452
all 453
all 454
all 455
= 169 428
imp 457 89
all 458
imp 459 89
* 1 428
+ 461 17
= 364 462
imp 463 89
all 464
imp 465 89
imp 466 89
imp 460 467
imp 468 89
* 428 1
= 470 5
imp 471 89
all 472
imp 473 89
+ 364 5
= 475 462
imp 476 89
all 477
imp 478 89
imp 479 89
imp 460 480
imp 481 89
imp 474 482
imp 469 483
all 484
all 485
all 486
all 487
all 488
= 216 112
imp 490 89
all 491
imp 492 89
= 59 127
imp 494 89
all 495
imp 496 89
imp 264 497
imp 229 498
all 499
= 5 462
imp 501 89
all 502
imp 503 89
imp 504 89
imp 460 505
imp 506 89
= 169 364
imp 508 89
all 509
imp 510 89
v n6
* 168 512
s 513
= 7 514
imp 515 89
all 516
imp 517 89
v n7
* 1 514
+ 520 5
= 519 521
imp 522 89
all 523
imp 524 89
imp 525 89
imp 518 526
imp 527 89
= 112 521
imp 529 89
all 530
imp 531 89
imp 532 89
imp 518 533
imp 534 89
imp 528 535
imp 511 536
all 537
all 538
imp 539 89
imp 507 540
imp 541 89
imp 542 89
all 543
imp 544 89
imp 264 545
imp 500 546
imp 493 547
all 548
all 549
all 550
all 551
imp 325 363
all 553
all 554
all 555
all 556
imp 200 379
all 558
all 559
s 127
+ 561 1
s 364
= 562 563
imp 564 89
all 565
imp 566 89
* 561 5
+ 568 112
= 569 364
* 561 1
+ 571 17
= 572 364
imp 573 204
imp 570 574
imp 567 575
all 576
all 577
all 578
all 579
all 580
all 581
= 169 283
imp 583 89
all 584
imp 585 89
+ 288 17
= 587 127
imp 588 89
all 589
imp 590 89
imp 591 89
imp 586 592
imp 593 89
= 289 127
imp 595 89
all 596
imp 597 89
imp 598 89
imp 287 599
imp 600 89
imp 601 104
imp 594 602
all 603
all 604
all 605
all 606
imp 325 316
all 608
all 609
all 610
all 611
= 7 428
imp 613 89
all 614
imp 615 89
+ 461 5
= 364 617
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
imp 624 104
imp 469 625
all 626
all 627
all 628
all 629
all 630
= 128 5
imp 632 89
all 633
imp 634 89
* 168 127
s 636
= 7 637
imp 638 89
all 639
imp 640 89
* 1 637
+ 642 5
= 112 643
imp 644 89
all 645
imp 646 89
imp 647 89
imp 641 648
imp 649 89
imp 528 650
imp 511 651
all 652
all 653
imp 654 89
all 655
imp 656 89
imp 635 657
imp 271 658
imp 229 659
all 660
all 661
all 662
all 663
+ 283 1
s 568
= 665 666
imp 667 89
all 668
imp 669 89
* 1 666
+ 671 112
= 17 672
imp 673 89
all 674
imp 675 89
imp 676 89
imp 670 677
imp 678 89
= 169 512
imp 680 89
all 681
imp 682 89
* 168 519
s 684
= 7 685
imp 686 89
all 687
imp 688 89
v n8
* 1 685
+ 691 5
= 690 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 689 697
imp 698 89
imp 699 325
imp 683 700
all 701
all 702
imp 703 89
imp 679 704
imp 705 89
imp 706 89
all 707
imp 708 89
imp 709 89
all 710
imp 711 89
all 712
all 713
all 714
all 715
* 168 690
s 717
= 7 718
imp 719 89
all 720
imp 721 89
v n9
* 1 718
+ 724 5
= 723 725
imp 726 89
all 727
imp 728 89
imp 729 89
imp 722 730
imp 731 89
imp 732 528
imp 511 733
all 734
all 735
= 169 112
imp 737 89
all 738
imp 739 89
= 364 643
imp 741 89
all 742
imp 743 89
imp 744 89
imp 641 745
imp 746 89
imp 747 528
imp 740 748
imp 736 749
all 750
all 751
all 752
all 753
all 754
all 755
all 756
* 17 17
s 51
s 759
* 760 339
+ 51 761
= 758 762
* 759 17
= 1 764
imp 765 89
imp 763 766
imp 767 89
+ 758 761
= 769 769
* 759 69
= 771 771
* 759 769
+ 773 759
* 1 1
= 774 775
imp 776 89
imp 772 777
imp 778 89
imp 779 89
imp 770 780
imp 781 89
imp 768 782
all 783
all 784
all 785
* 364 364
* 127 127
* 760 788
+ 51 789
= 787 790
* 759 364
= 112 792
imp 793 89
imp 791 794
imp 795 89
+ 787 789
= 17 797
* 364 127
* 759 799
= 5 800
+ 1 759
* 112 112
= 802 803
imp 804 89
imp 801 805
imp 806 89
imp 807 89
imp 798 808
imp 809 89
imp 810 768
imp 796 811
all 812
all 813
all 814
all 815
all 816
all 817
+ 760 1
* 51 690
s 820
= 819 821
imp 822 89
all 823
imp 824 89
* 1 821
+ 826 759
= 723 827
imp 828 89
all 829
imp 830 89
imp 831 89
imp 825 832
imp 833 89
+ 759 1
* 51 512
s 836
= 835 837
imp 838 89
all 839
imp 840 89
* 1 837
+ 842 51
= 519 843
imp 844 89
all 845
imp 846 89
imp 847 89
imp 841 848
imp 849 89
s 760
s 851
+ 852 1
* 51 127
s 854
= 853 855
imp 856 89
all 857
imp 858 89
* 1 855
+ 860 851
= 364 861
imp 862 89
all 863
imp 864 89
imp 865 89
imp 859 866
imp 867 89
s 519
+ 869 1
v n17
= 870 871
imp 872 89
all 873
imp 874 89
s 512
+ 876 1
v n15
* 869 878
s 879
= 877 880
imp 881 89
all 882
imp 883 89
v n16
* 1 880
+ 886 512
= 885 887
imp 888 89
all 889
imp 890 89
imp 891 89
imp 884 892
imp 893 89
+ 563 1
v n13
* 869 896
s 897
= 895 898
imp 899 89
all 900
imp 901 89
v n14
* 1 898
+ 904 364
= 903 905
imp 906 89
all 907
imp 908 89
imp 909 89
imp 902 910
imp 911 89
v n11
* 869 913
s 914
= 562 915
imp 916 89
all 917
imp 918 89
v n12
* 1 915
+ 921 127
= 920 922
imp 923 89
all 924
imp 925 89
imp 926 89
imp 919 927
imp 928 89
s 869
* 930 878
s 931
= 665 932
imp 933 89
all 934
imp 935 89
* 1 932
+ 937 112
= 885 938
imp 939 89
all 940
imp 941 89
imp 942 89
imp 936 943
imp 944 89
* 930 896
s 946
= 169 947
imp 948 89
all 949
imp 950 89
* 1 947
+ 952 17
= 903 953
imp 954 89
all 955
imp 956 89
imp 957 89
imp 951 958
imp 959 89
* 930 913
s 961
= 7 962
imp 963 89
all 964
imp 965 89
* 1 962
+ 967 5
= 920 968
imp 969 89
all 970
imp 971 89
imp 972 89
imp 966 973
imp 974 89
imp 975 810
imp 960 976
imp 945 977
imp 929 978
imp 912 979
imp 894 980
imp 875 981
all 982
all 983
all 984
all 985
all 986
all 987
all 988
v n10
s 990
* 991 690
s 992
= 665 993
imp 994 89
all 995
imp 996 89
* 1 993
+ 998 112
= 723 999
imp 1000 89
all 1001
imp 1002 89
imp 1003 89
imp 997 1004
imp 1005 89
* 991 512
s 1007
= 169 1008
imp 1009 89
all 1010
imp 1011 89
* 1 1008
+ 1013 17
= 519 1014
imp 1015 89
all 1016
imp 1017 89
imp 1018 89
imp 1012 1019
imp 1020 89
* 991 127
s 1022
= 7 1023
imp 1024 89
all 1025
imp 1026 89
* 1 1023
+ 1028 5
= 364 1029
imp 1030 89
all 1031
imp 1032 89
imp 1033 89
imp 1027 1034
imp 1035 89
imp 768 89
imp 1036 1037
imp 1038 89
imp 1039 89
imp 1021 1040
imp 1041 89
imp 1042 89
imp 1006 1043
imp 1044 89
imp 1045 89
imp 989 1046
imp 1047 89
imp 1048 89
imp 868 1049
imp 1050 89
imp 1051 89
imp 850 1052
imp 1053 89
imp 1054 89
imp 834 1055
imp 1056 89
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
all 1061
imp 1062 89
imp 1063 89
all 1064
imp 1065 89
imp 1066 89
all 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
imp 1075 89
all 1076
imp 1077 89
imp 1078 89
all 1079
imp 1080 89
imp 1081 89
all 1082
imp 1083 89
s 871
= 870 1085
imp 1086 89
all 1087
imp 1088 89
imp 1089 981
all 1090
all 1091
all 1092
all 1093
all 1094
all 1095
all 1096
s 991
* 1098 690
s 1099
= 665 1100
imp 1101 89
all 1102
imp 1103 89
* 1 1100
+ 1105 112
= 723 1106
imp 1107 89
all 1108
imp 1109 89
imp 1110 89
imp 1104 1111
imp 1112 89
* 1098 512
s 1114
= 169 1115
imp 1116 89
all 1117
imp 1118 89
* 1 1115
+ 1120 17
= 519 1121
imp 1122 89
all 1123
imp 1124 89
imp 1125 89
imp 1119 1126
imp 1127 89
* 1098 127
s 1129
= 7 1130
imp 1131 89
all 1132
imp 1133 89
* 1 1130
+ 1135 5
= 364 1136
imp 1137 89
all 1138
imp 1139 89
imp 1140 89
imp 1134 1141
imp 1142 89
imp 1143 1037
imp 1144 89
imp 1145 89
imp 1128 1146
imp 1147 89
imp 1148 89
imp 1113 1149
imp 1150 89
imp 1151 89
imp 1097 1152
imp 1153 89
imp 1154 89
imp 868 1155
imp 1156 89
imp 1157 89
imp 850 1158
imp 1159 89
imp 1160 89
imp 834 1161
imp 1162 89
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
all 1170
imp 1171 89
imp 1172 89
all 1173
imp 1174 89
imp 1175 89
all 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
imp 1184 89
all 1185
imp 1186 89
imp 1187 89
all 1188
imp 1189 89
imp 1084 1190
all 1191
= 870 0
imp 1193 89
all 1194
imp 1195 89
imp 1196 981
all 1197
all 1198
all 1199
all 1200
all 1201
all 1202
all 1203
= 665 821
imp 1205 89
all 1206
imp 1207 89
+ 826 112
= 723 1209
imp 1210 89
all 1211
imp 1212 89
imp 1213 89
imp 1208 1214
imp 1215 89
= 169 837
imp 1217 89
all 1218
imp 1219 89
+ 842 17
= 519 1221
imp 1222 89
all 1223
imp 1224 89
imp 1225 89
imp 1220 1226
imp 1227 89
= 7 855
imp 1229 89
all 1230
imp 1231 89
+ 860 5
= 364 1233
imp 1234 89
all 1235
imp 1236 89
imp 1237 89
imp 1232 1238
imp 1239 89
imp 1240 1037
imp 1241 89
imp 1242 89
imp 1228 1243
imp 1244 89
imp 1245 89
imp 1216 1246
imp 1247 89
imp 1248 89
imp 1204 1249
imp 1250 89
imp 1251 89
imp 868 1252
imp 1253 89
imp 1254 89
imp 850 1255
imp 1256 89
imp 1257 89
imp 834 1258
imp 1259 89
imp 1260 89
all 1261
imp 1262 89
imp 1263 89
all 1264
imp 1265 89
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
all 1270
imp 1271 89
imp 1272 89
all 1273
imp 1274 89
imp 1275 89
all 1276
imp 1277 89
imp 1278 89
all 1279
imp 1280 89
imp 1281 89
all 1282
imp 1283 89
imp 1284 89
all 1285
imp 1286 89
ind 1084
= 759 827
imp 1289 89
all 1290
imp 1291 89
imp 1292 89
imp 825 1293
imp 1294 89
= 759 887
imp 1296 89
all 1297
imp 1298 89
imp 1299 89
imp 884 1300
imp 1301 89
= 759 938
imp 1303 89
all 1304
imp 1305 89
imp 1306 89
imp 936 1307
imp 1308 89
imp 1309 977
imp 929 1310
imp 912 1311
imp 1302 1312
imp 1196 1313
all 1314
all 1315
all 1316
all 1317
all 1318
all 1319
all 1320
= 759 1209
imp 1322 89
all 1323
imp 1324 89
imp 1325 89
imp 1208 1326
imp 1327 89
imp 1328 1246
imp 1329 89
imp 1330 89
imp 1321 1331
imp 1332 89
imp 1333 89
imp 868 1334
imp 1335 89
imp 1336 89
imp 850 1337
imp 1338 89
imp 1339 89
imp 1295 1340
imp 1341 89
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
imp 1348 89
all 1349
imp 1350 89
imp 1351 89
all 1352
imp 1353 89
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
all 1361
imp 1362 89
imp 1363 89
all 1364
imp 1365 89
hyp
spec 1285 759 1367
* 51 759
s 1369
= 819 1370
imp 1371 89
all 1372
imp 1373 89
* 1 1370
+ 1375 759
= 759 1376
imp 1377 89
all 1378
imp 1379 89
imp 1380 89
imp 1374 1381
imp 1382 89
* 869 759
s 1384
= 877 1385
imp 1386 89
all 1387
imp 1388 89
* 1 1385
+ 1390 512
= 759 1391
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
imp 1389 1396
imp 1397 89
* 930 759
s 1399
= 665 1400
imp 1401 89
all 1402
imp 1403 89
* 1 1400
+ 1405 112
= 759 1406
imp 1407 89
all 1408
imp 1409 89
imp 1410 89
imp 1404 1411
imp 1412 89
imp 1413 977
imp 929 1414
imp 912 1415
imp 1398 1416
imp 1196 1417
all 1418
all 1419
all 1420
all 1421
all 1422
all 1423
all 1424
= 665 1370
imp 1426 89
all 1427
imp 1428 89
+ 1375 112
= 759 1430
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
imp 1429 1435
imp 1436 89
imp 1437 1246
imp 1438 89
imp 1439 89
imp 1425 1440
imp 1441 89
imp 1442 89
imp 868 1443
imp 1444 89
imp 1445 89
imp 850 1446
imp 1447 89
imp 1448 89
imp 1383 1449
imp 1450 89
imp 1451 89
all 1452
imp 1453 89
imp 1454 89
all 1455
imp 1456 89
imp 1457 89
all 1458
imp 1459 89
imp 1460 89
all 1461
imp 1462 89
imp 1463 89
all 1464
imp 1465 89
imp 1466 89
all 1467
imp 1468 89
imp 1469 89
all 1470
imp 1471 89
spec 1364 759 1367
= 51 843
imp 1474 89
all 1475
imp 1476 89
imp 1477 89
imp 841 1478
imp 1479 89
= 51 905
imp 1481 89
all 1482
imp 1483 89
imp 1484 89
imp 902 1485
imp 1486 89
= 51 953
imp 1488 89
all 1489
imp 1490 89
imp 1491 89
imp 951 1492
imp 1493 89
imp 1494 976
imp 1413 1495
imp 929 1496
imp 1487 1497
imp 1398 1498
imp 1196 1499
all 1500
all 1501
all 1502
all 1503
all 1504
all 1505
all 1506
= 51 1221
imp 1508 89
all 1509
imp 1510 89
imp 1511 89
imp 1220 1512
imp 1513 89
imp 1514 1243
imp 1515 89
imp 1516 89
imp 1437 1517
imp 1518 89
imp 1519 89
imp 1507 1520
imp 1521 89
imp 1522 89
imp 868 1523
imp 1524 89
imp 1525 89
imp 1480 1526
imp 1527 89
imp 1528 89
imp 1383 1529
imp 1530 89
imp 1531 89
all 1532
imp 1533 89
imp 1534 89
all 1535
imp 1536 89
imp 1537 89
all 1538
imp 1539 89
imp 1540 89
all 1541
imp 1542 89
imp 1543 89
all 1544
imp 1545 89
imp 1546 89
all 1547
imp 1548 89
spec 1470 51 1367
* 51 51
s 1551
= 835 1552
imp 1553 89
all 1554
imp 1555 89
* 1 1552
+ 1557 51
= 51 1558
imp 1559 89
all 1560
imp 1561 89
imp 1562 89
imp 1556 1563
imp 1564 89
* 869 51
s 1566
= 895 1567
imp 1568 89
all 1569
imp 1570 89
* 1 1567
+ 1572 364
= 51 1573
imp 1574 89
all 1575
imp 1576 89
imp 1577 89
imp 1571 1578
imp 1579 89
* 930 51
s 1581
= 169 1582
imp 1583 89
all 1584
imp 1585 89
* 1 1582
+ 1587 17
= 51 1588
imp 1589 89
all 1590
imp 1591 89
imp 1592 89
imp 1586 1593
imp 1594 89
imp 1595 976
imp 1413 1596
imp 929 1597
imp 1580 1598
imp 1398 1599
imp 1196 1600
all 1601
all 1602
all 1603
all 1604
all 1605
all 1606
all 1607
= 169 1552
imp 1609 89
all 1610
imp 1611 89
+ 1557 17
= 51 1613
imp 1614 89
all 1615
imp 1616 89
imp 1617 89
imp 1612 1618
imp 1619 89
imp 1620 1243
imp 1621 89
imp 1622 89
imp 1437 1623
imp 1624 89
imp 1625 89
imp 1608 1626
imp 1627 89
imp 1628 89
imp 868 1629
imp 1630 89
imp 1631 89
imp 1565 1632
imp 1633 89
imp 1634 89
imp 1383 1635
imp 1636 89
imp 1637 89
all 1638
imp 1639 89
imp 1640 89
all 1641
imp 1642 89
imp 1643 89
all 1644
imp 1645 89
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
spec 1547 51 1367
= 851 861
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
imp 859 1658
imp 1659 89
= 851 922
imp 1661 89
all 1662
imp 1663 89
imp 1664 89
imp 919 1665
imp 1666 89
= 851 968
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
imp 966 1672
imp 1673 89
imp 1674 810
imp 1595 1675
imp 1413 1676
imp 1667 1677
imp 1580 1678
imp 1398 1679
imp 1196 1680
all 1681
all 1682
all 1683
all 1684
all 1685
all 1686
all 1687
= 851 1233
imp 1689 89
all 1690
imp 1691 89
imp 1692 89
imp 1232 1693
imp 1694 89
imp 1695 1037
imp 1696 89
imp 1697 89
imp 1620 1698
imp 1699 89
imp 1700 89
imp 1437 1701
imp 1702 89
imp 1703 89
imp 1688 1704
imp 1705 89
imp 1706 89
imp 1660 1707
imp 1708 89
imp 1709 89
imp 1565 1710
imp 1711 89
imp 1712 89
imp 1383 1713
imp 1714 89
imp 1715 89
all 1716
imp 1717 89
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
all 1722
imp 1723 89
imp 1724 89
all 1725
imp 1726 89
spec 1650 851 1367
* 51 851
s 1729
= 853 1730
imp 1731 89
all 1732
imp 1733 89
* 1 1730
+ 1735 851
= 851 1736
imp 1737 89
all 1738
imp 1739 89
imp 1740 89
imp 1734 1741
imp 1742 89
* 869 851
s 1744
= 562 1745
imp 1746 89
all 1747
imp 1748 89
* 1 1745
+ 1750 127
= 851 1751
imp 1752 89
all 1753
imp 1754 89
imp 1755 89
imp 1749 1756
imp 1757 89
* 930 851
s 1759
= 7 1760
imp 1761 89
all 1762
imp 1763 89
* 1 1760
+ 1765 5
= 851 1766
imp 1767 89
all 1768
imp 1769 89
imp 1770 89
imp 1764 1771
imp 1772 89
imp 1773 810
imp 1595 1774
imp 1413 1775
imp 1758 1776
imp 1580 1777
imp 1398 1778
imp 1196 1779
all 1780
all 1781
all 1782
all 1783
all 1784
all 1785
all 1786
= 7 1730
imp 1788 89
all 1789
imp 1790 89
+ 1735 5
= 851 1792
imp 1793 89
all 1794
imp 1795 89
imp 1796 89
imp 1791 1797
imp 1798 89
imp 1799 1037
imp 1800 89
imp 1801 89
imp 1620 1802
imp 1803 89
imp 1804 89
imp 1437 1805
imp 1806 89
imp 1807 89
imp 1787 1808
imp 1809 89
imp 1810 89
imp 1743 1811
imp 1812 89
imp 1813 89
imp 1565 1814
imp 1815 89
imp 1816 89
imp 1383 1817
imp 1818 89
imp 1819 89
all 1820
imp 1821 89
imp 1822 89
all 1823
imp 1824 89
imp 1825 89
all 1826
imp 1827 89
spec 1725 851 1367
* 759 759
= 1830 762
= 1 1830
imp 1832 89
imp 1831 1833
imp 1834 89
imp 1835 89
imp 1799 1836
imp 1837 89
imp 1838 89
imp 1620 1839
imp 1840 89
imp 1841 89
imp 1383 1842
imp 1843 89
imp 1844 89
imp 1787 1845
imp 1846 89
imp 1847 89
imp 1743 1848
imp 1849 89
imp 1850 89
imp 1565 1851
imp 1852 89
imp 1853 89
imp 1383 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
spec 1826 759 1367
* 760 1551
+ 51 1864
= 1830 1865
imp 1866 1833
imp 1867 89
imp 1868 89
imp 1799 1869
imp 1870 89
imp 1871 89
imp 1565 1872
imp 1873 89
imp 1874 89
imp 1383 1875
imp 1876 89
imp 1877 89
imp 1787 1878
imp 1879 89
imp 1880 89
imp 1743 1881
imp 1882 89
imp 1883 89
imp 1565 1884
imp 1885 89
imp 1886 89
imp 1383 1887
imp 1888 89
imp 1889 89
all 1890
imp 1891 89
spec 1860 51 1367
= 851 1830
imp 1894 89
imp 1866 1895
imp 1896 89
imp 1897 89
imp 1743 1898
imp 1899 89
imp 1900 89
imp 1565 1901
imp 1902 89
imp 1903 89
imp 1383 1904
imp 1905 89
imp 1906 89
imp 1787 1907
imp 1908 89
imp 1909 89
imp 1743 1910
imp 1911 89
imp 1912 89
imp 1565 1913
imp 1914 89
imp 1915 89
imp 1383 1916
imp 1917 89
spec 1890 851 1367
+ 760 0
= 1920 1370
spec 1372 0 1367
= 1920 1
+ 51 51
+ 51 1924
= 1 1370
= 1370 1
+ 1924 51
+ 1924 1
+ 51 216
= 1929 1930
+ 51 5
+ 1932 1
+ 51 8
= 1933 1934
all 1935
spec 23 51 1367
spec 1936 51 1937
spec 1931 51 1938
s 1924
= 1 1928
= 1928 1
+ 1924 0
s 1943
= 1944 193
add0 1924
law 1946
refl 1944
law 1948
subst 1945 1943 1924 1947 1949
addS 1924 0
law 1951
subst 1942 1944 1940 1950 1952
refl 1928
law 1954
subst 1941 1928 1940 1953 1955
= 1370 193
= 1369 1
* 51 1924
= 1959 1
+ 1551 1551
= 1961 1
+ 51 1551
= 1963 216
spec 56 51 1367
refl 1963
law 1966
subst 1964 1551 51 1965 1967
+ 1 1551
= 1961 1969
refl 1961
law 1971
subst 1970 1551 51 1965 1972
subst 1962 1963 1924 1968 1973
* 51 216
+ 1551 55
= 1975 1976
* 51 8
* 51 5
+ 1979 55
= 1978 1980
all 1981
spec 74 51 1367
spec 1982 51 1983
spec 1977 51 1984
subst 1960 1961 1924 1974 1985
= 1369 55
= 1 1924
= 1924 1
+ 51 0
s 1990
= 1991 193
add0 51
law 1993
refl 1991
law 1995
subst 1992 1990 51 1994 1996
addS 51 0
law 1998
subst 1989 1991 759 1997 1999
refl 1924
law 2001
subst 1988 1924 759 2000 2002
refl 1369
law 2004
subst 1987 759 1924 2003 2005
subst 1958 1959 1924 1986 2006
refl 1370
law 2008
subst 1957 1369 1924 2007 2009
subst 1927 1940 1928 1956 2010
subst 1927 1928 1925 1939 2011
subst 1926 1370 1925 2012 2009
+ 1925 0
add0 1925
law 2015
+ 1 0
= 1920 2017
= 760 1
= 760 193
refl 760
law 2021
subst 2020 759 1924 2003 2022
subst 2019 1940 1928 1956 2023
subst 2019 1928 1925 1939 2024
refl 1920
law 2026
subst 2018 760 1925 2025 2027
subst 1923 2014 1925 2016 2028
subst 1923 1925 1370 2013 2029
mp 1921 1922 2030
intro 2031
mp 1374 1367 2032
* 0 1370
+ 2034 759
= 759 2035
spec 1378 0 1367
= 759 1
= 1 2035
= 2035 1
+ 0 1924
spec 3 1924 1367
+ 0 759
= 2043 2
refl 2043
law 2045
subst 2044 759 1924 2003 2046
= 2035 802
= 2034 1
* 0 1925
spec 49 1925 1367
= 2034 48
refl 2034
law 2053
subst 2052 1370 1925 2012 2054
subst 2049 2050 0 2051 2055
refl 2035
law 2057
subst 2048 2034 0 2056 2058
subst 2040 2043 2041 2047 2059
subst 2040 2041 1924 2042 2060
subst 2039 2035 1924 2061 2058
subst 2038 1924 2035 2062 2003
mp 2036 2037 2063
intro 2064
mp 1380 2033 2065
intro 2066
mp 1383 1367 2067
+ 759 0
= 2069 1552
spec 1554 0 1367
= 2069 1
= 1 1552
= 1552 1
= 1552 193
refl 1552
law 2076
subst 2075 1551 51 1965 2077
subst 2074 759 1924 2003 2078
subst 2073 1552 1924 2079 2077
= 2069 2017
refl 2069
law 2082
subst 2081 759 1924 2003 2083
subst 2072 1943 1924 1947 2084
subst 2072 1924 1552 2080 2085
mp 2070 2071 2086
intro 2087
mp 1556 1367 2088
* 0 1552
+ 2090 51
= 51 2091
spec 1560 0 1367
= 1 2091
= 2091 1
+ 0 51
spec 3 51 1367
+ 1 51
= 2091 2098
= 2090 1
* 0 1924
spec 49 1924 1367
= 2090 48
refl 2090
law 2104
subst 2103 1552 1924 2079 2105
subst 2100 2101 0 2102 2106
refl 2091
law 2108
subst 2099 2090 0 2107 2109
subst 2095 2096 51 2097 2110
subst 2094 2091 51 2111 2109
mp 2092 2093 2112
intro 2113
mp 1562 2089 2114
intro 2115
mp 1565 1367 2116
+ 852 0
= 2118 1730
spec 1732 0 1367
= 2118 1
+ 51 1925
+ 51 2122
= 1 1730
= 1730 1
+ 2122 51
= 2126 1
+ 1925 51
+ 51 2128
= 2129 216
= 2128 1
+ 51 1928
= 2132 216
refl 2132
law 2134
subst 2133 1928 1925 1939 2135
+ 1925 1
+ 51 1929
= 2137 2138
spec 1936 1924 1937
spec 2139 51 2140
subst 2131 2132 2122 2136 2141
refl 2129
law 2143
subst 2130 2128 2122 2142 2144
+ 2122 1
+ 51 2137
= 2146 2147
spec 1936 1925 1937
spec 2148 51 2149
subst 2127 2129 2123 2145 2150
s 2122
= 1 2126
+ 2122 0
s 2154
= 2155 193
add0 2122
law 2157
refl 2155
law 2159
subst 2156 2154 2122 2158 2160
addS 2122 0
law 2162
subst 2127 2155 2152 2161 2163
refl 2126
law 2165
subst 2153 2126 2152 2164 2166
= 1730 193
= 1729 1
* 51 2122
= 2170 1
* 51 1925
+ 1551 2172
= 2173 1
+ 51 2172
= 2175 216
= 2172 1
+ 1551 1959
= 2178 1
+ 51 1959
= 2180 216
refl 2180
law 2182
subst 2181 1959 1924 1986 2183
+ 1 1959
= 2178 2185
refl 2178
law 2187
subst 2186 1551 51 1965 2188
subst 2179 2180 1925 2184 2189
spec 1977 1924 1984
subst 2177 2178 1925 2190 2191
refl 2175
law 2193
subst 2176 2172 1925 2192 2194
+ 1 2172
= 2173 2196
refl 2173
law 2198
subst 2197 1551 51 1965 2199
subst 2174 2175 2122 2195 2200
spec 1977 1925 1984
subst 2171 2173 2122 2201 2202
= 1729 55
= 851 1
s 1925
= 1 2128
s 2014
= 2208 193
refl 2208
law 2210
subst 2209 2014 1925 2016 2211
addS 1925 0
law 2213
subst 2131 2208 2206 2212 2214
refl 2128
law 2216
subst 2207 2128 2206 2215 2217
= 851 193
refl 851
law 2220
subst 2219 760 1925 2025 2221
subst 2205 2206 2128 2218 2222
subst 2205 2128 2122 2142 2223
refl 1729
law 2225
subst 2204 851 2122 2224 2226
subst 2169 2170 2122 2203 2227
refl 1730
law 2229
subst 2168 1729 2122 2228 2230
subst 2125 2152 2126 2167 2231
subst 2125 2126 2123 2151 2232
subst 2124 1730 2123 2233 2230
+ 2123 0
add0 2123
law 2236
= 2118 2017
= 852 1
= 852 193
refl 852
law 2241
subst 2240 851 2122 2224 2242
subst 2239 2152 2126 2167 2243
subst 2239 2126 2123 2151 2244
refl 2118
law 2246
subst 2238 852 2123 2245 2247
subst 2121 2235 2123 2237 2248
subst 2121 2123 1730 2234 2249
mp 2119 2120 2250
intro 2251
mp 1734 1367 2252
* 0 1730
+ 2254 851
= 851 2255
spec 1738 0 1367
= 1 2255
= 2255 1
+ 0 2122
spec 3 2122 1367
+ 0 851
= 2262 2
refl 2262
law 2264
subst 2263 851 2122 2224 2265
+ 1 851
= 2255 2267
= 2254 1
* 0 2123
spec 49 2123 1367
= 2254 48
refl 2254
law 2273
subst 2272 1730 2123 2233 2274
subst 2269 2270 0 2271 2275
refl 2255
law 2277
subst 2268 2254 0 2276 2278
subst 2259 2262 2260 2266 2279
subst 2259 2260 2122 2261 2280
subst 2258 2255 2122 2281 2278
subst 2205 2122 2255 2282 2224
mp 2256 2257 2283
intro 2284
mp 1740 2253 2285
intro 2286
mp 1743 1367 2287
= 870 519
imp 2289 89
all 2290
imp 2291 89
spec 181 512 1367
= 2 519
imp 2294 89
all 2295
imp 2296 89
s 690
+ 2298 1
= 2299 0
imp 2300 89
all 2301
imp 2302 89
= 2299 5
imp 2304 89
all 2305
imp 2306 89
imp 97 2307
imp 2303 2308
s 723
+ 2310 1
= 2311 17
imp 2312 89
all 2313
imp 2314 89
= 2311 5
imp 2316 89
all 2317
imp 2318 89
imp 108 2319
imp 2315 2320
all 2321
spec 125 876 1367
spec 2322 0 2323
spec 2309 512 2324
mp 1196 2325 1367
spec 97 512 1367
mp 2297 2326 2327
mp 2292 2293 2328
intro 2329
dne 2330
intro 2331
intro 2332
intro 2333
intro 2334
intro 2335
intro 2336
intro 2337
gen 2338
gen 2339
gen 2340
gen 2341
gen 2342
gen 2343
gen 2344
mp 1787 1367 2345
= 1830 1
= 1 1865
= 1865 216
= 1864 1
* 1925 51
= 2351 1
* 1924 51
+ 1551 2353
= 2354 1
+ 51 2353
= 2356 216
= 2353 1
* 1924 1
+ 55 55
= 2359 2360
* 1932 1
+ 55 59
= 2362 2363
all 2364
spec 80 51 1367
spec 2365 51 2366
spec 2361 51 2367
subst 2358 1961 1924 1974 2368
refl 2356
law 2370
subst 2357 2353 1924 2369 2371
+ 1 2353
= 2354 2373
refl 2354
law 2375
subst 2374 1551 51 1965 2376
subst 2355 2356 1925 2372 2377
* 1925 1
+ 55 2359
= 2379 2380
spec 2365 1924 2366
spec 2381 51 2382
subst 2352 2354 1925 2378 2383
* 1925 1551
= 2385 2379
refl 2385
law 2387
subst 2386 1551 51 1965 2388
* 1 1551
= 1864 2390
refl 1864
law 2392
subst 2391 760 1925 2025 2393
subst 2350 2385 2351 2389 2394
subst 2350 2351 1925 2384 2395
refl 1865
law 2397
subst 2349 1864 1925 2396 2398
subst 2348 1865 2122 2399 2398
* 1924 1924
= 2401 1
+ 1924 1924
spec 1931 1924 1938
+ 1959 1959
= 2405 1
+ 1924 1959
= 2407 1929
refl 2407
law 2409
subst 2408 1959 1924 1986 2410
= 2405 2185
refl 2405
law 2413
subst 2412 1959 1924 1986 2414
subst 2406 2407 2403 2411 2415
spec 2361 1924 2367
subst 2402 2405 2403 2416 2417
subst 2402 2403 2122 2404 2418
* 1924 759
= 2420 2359
refl 2420
law 2422
subst 2421 759 1924 2003 2423
* 1 759
= 1830 2425
refl 1830
law 2427
subst 2426 759 1924 2003 2428
subst 2347 2420 2401 2424 2429
subst 2347 2401 2122 2419 2430
subst 2347 2122 1865 2400 2431
mp 1866 1367 2432
subst 1832 1830 2122 2431 2428
subst 2205 2122 1830 2434 2224
mp 1894 2433 2435
intro 2436
mp 1897 2288 2437
intro 2438
mp 1900 2117 2439
intro 2440
mp 1903 2068 2441
intro 2442
mp 1906 2346 2443
intro 2444
mp 1909 2288 2445
intro 2446
mp 1912 2117 2447
intro 2448
mp 1915 2068 2449
intro 2450
mp 1918 1919 2451
intro 2452
mp 1892 1893 2453
intro 2454
mp 1862 1863 2455
intro 2456
mp 1828 1829 2457
intro 2458
mp 1727 1728 2459
intro 2460
mp 1652 1653 2461
intro 2462
mp 1549 1550 2463
intro 2464
mp 1472 1473 2465
intro 2466
mp 1366 1368 2467
intro 2468
mp 1287 1288 2469
v n18
s 2471
= 870 2472
imp 2473 89
all 2474
imp 2475 89
imp 2476 981
all 2477
all 2478
all 2479
all 2480
all 2481
all 2482
all 2483
s 913
s 2485
* 2486 690
s 2487
= 665 2488
imp 2489 89
all 2490
imp 2491 89
* 1 2488
+ 2493 112
= 723 2494
imp 2495 89
all 2496
imp 2497 89
imp 2498 89
imp 2492 2499
imp 2500 89
* 2486 512
s 2502
= 169 2503
imp 2504 89
all 2505
imp 2506 89
* 1 2503
+ 2508 17
= 519 2509
imp 2510 89
all 2511
imp 2512 89
imp 2513 89
imp 2507 2514
imp 2515 89
* 2486 127
s 2517
= 7 2518
imp 2519 89
all 2520
imp 2521 89
* 1 2518
+ 2523 5
= 364 2524
imp 2525 89
all 2526
imp 2527 89
imp 2528 89
imp 2522 2529
imp 2530 89
imp 2531 1037
imp 2532 89
imp 2533 89
imp 2516 2534
imp 2535 89
imp 2536 89
imp 2501 2537
imp 2538 89
imp 2539 89
imp 2484 2540
imp 2541 89
imp 2542 89
imp 868 2543
imp 2544 89
imp 2545 89
imp 850 2546
imp 2547 89
imp 2548 89
imp 834 2549
imp 2550 89
imp 2551 89
all 2552
imp 2553 89
imp 2554 89
all 2555
imp 2556 89
imp 2557 89
all 2558
imp 2559 89
imp 2560 89
all 2561
imp 2562 89
imp 2563 89
all 2564
imp 2565 89
imp 2566 89
all 2567
imp 2568 89
imp 2569 89
all 2570
imp 2571 89
imp 2572 89
all 2573
imp 2574 89
imp 2575 89
all 2576
imp 2577 89
v n19
s 2579
= 870 2580
imp 2581 89
all 2582
imp 2583 89
imp 2584 981
all 2585
all 2586
all 2587
all 2588
all 2589
all 2590
all 2591
s 920
s 2593
* 2594 690
s 2595
= 665 2596
imp 2597 89
all 2598
imp 2599 89
* 1 2596
+ 2601 112
= 723 2602
imp 2603 89
all 2604
imp 2605 89
imp 2606 89
imp 2600 2607
imp 2608 89
* 2594 512
s 2610
= 169 2611
imp 2612 89
all 2613
imp 2614 89
* 1 2611
+ 2616 17
= 519 2617
imp 2618 89
all 2619
imp 2620 89
imp 2621 89
imp 2615 2622
imp 2623 89
* 2594 127
s 2625
= 7 2626
imp 2627 89
all 2628
imp 2629 89
* 1 2626
+ 2631 5
= 364 2632
imp 2633 89
all 2634
imp 2635 89
imp 2636 89
imp 2630 2637
imp 2638 89
imp 2639 1037
imp 2640 89
imp 2641 89
imp 2624 2642
imp 2643 89
imp 2644 89
imp 2609 2645
imp 2646 89
imp 2647 89
imp 2592 2648
imp 2649 89
imp 2650 89
imp 868 2651
imp 2652 89
imp 2653 89
imp 850 2654
imp 2655 89
imp 2656 89
imp 834 2657
imp 2658 89
imp 2659 89
all 2660
imp 2661 89
imp 2662 89
all 2663
imp 2664 89
imp 2665 89
all 2666
imp 2667 89
imp 2668 89
all 2669
imp 2670 89
imp 2671 89
all 2672
imp 2673 89
imp 2674 89
all 2675
imp 2676 89
imp 2677 89
all 2678
imp 2679 89
imp 2680 89
all 2681
imp 2682 89
imp 2683 89
all 2684
imp 2685 89
v n20
s 2687
= 870 2688
imp 2689 89
all 2690
imp 2691 89
imp 2692 981
all 2693
all 2694
all 2695
all 2696
all 2697
all 2698
all 2699
s 896
s 2701
* 2702 690
s 2703
= 665 2704
imp 2705 89
all 2706
imp 2707 89
* 1 2704
+ 2709 112
= 723 2710
imp 2711 89
all 2712
imp 2713 89
imp 2714 89
imp 2708 2715
imp 2716 89
* 2702 512
s 2718
= 169 2719
imp 2720 89
all 2721
imp 2722 89
* 1 2719
+ 2724 17
= 519 2725
imp 2726 89
all 2727
imp 2728 89
imp 2729 89
imp 2723 2730
imp 2731 89
* 2702 127
s 2733
= 7 2734
imp 2735 89
all 2736
imp 2737 89
* 1 2734
+ 2739 5
= 364 2740
imp 2741 89
all 2742
imp 2743 89
imp 2744 89
imp 2738 2745
imp 2746 89
imp 2747 1037
imp 2748 89
imp 2749 89
imp 2732 2750
imp 2751 89
imp 2752 89
imp 2717 2753
imp 2754 89
imp 2755 89
imp 2700 2756
imp 2757 89
imp 2758 89
imp 868 2759
imp 2760 89
imp 2761 89
imp 850 2762
imp 2763 89
imp 2764 89
imp 834 2765
imp 2766 89
imp 2767 89
all 2768
imp 2769 89
imp 2770 89
all 2771
imp 2772 89
imp 2773 89
all 2774
imp 2775 89
imp 2776 89
all 2777
imp 2778 89
imp 2779 89
all 2780
imp 2781 89
imp 2782 89
all 2783
imp 2784 89
imp 2785 89
all 2786
imp 2787 89
imp 2788 89
all 2789
imp 2790 89
imp 2791 89
all 2792
imp 2793 89
v n21
s 2795
= 870 2796
imp 2797 89
all 2798
imp 2799 89
imp 2800 981
all 2801
all 2802
all 2803
all 2804
all 2805
all 2806
all 2807
s 903
s 2809
* 2810 690
s 2811
= 665 2812
imp 2813 89
all 2814
imp 2815 89
* 1 2812
+ 2817 112
= 723 2818
imp 2819 89
all 2820
imp 2821 89
imp 2822 89
imp 2816 2823
imp 2824 89
* 2810 512
s 2826
= 169 2827
imp 2828 89
all 2829
imp 2830 89
* 1 2827
+ 2832 17
= 519 2833
imp 2834 89
all 2835
imp 2836 89
imp 2837 89
imp 2831 2838
imp 2839 89
* 2810 127
s 2841
= 7 2842
imp 2843 89
all 2844
imp 2845 89
* 1 2842
+ 2847 5
= 364 2848
imp 2849 89
all 2850
imp 2851 89
imp 2852 89
imp 2846 2853
imp 2854 89
imp 2855 1037
imp 2856 89
imp 2857 89
imp 2840 2858
imp 2859 89
imp 2860 89
imp 2825 2861
imp 2862 89
imp 2863 89
imp 2808 2864
imp 2865 89
imp 2866 89
imp 868 2867
imp 2868 89
imp 2869 89
imp 850 2870
imp 2871 89
imp 2872 89
imp 834 2873
imp 2874 89
imp 2875 89
all 2876
imp 2877 89
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
all 2882
imp 2883 89
imp 2884 89
all 2885
imp 2886 89
imp 2887 89
all 2888
imp 2889 89
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
all 2894
imp 2895 89
imp 2896 89
all 2897
imp 2898 89
imp 2899 89
all 2900
imp 2901 89
v n22
s 2903
= 870 2904
imp 2905 89
all 2906
imp 2907 89
imp 2908 981
all 2909
all 2910
all 2911
all 2912
all 2913
all 2914
all 2915
s 878
s 2917
* 2918 690
s 2919
= 665 2920
imp 2921 89
all 2922
imp 2923 89
* 1 2920
+ 2925 112
= 723 2926
imp 2927 89
all 2928
imp 2929 89
imp 2930 89
imp 2924 2931
imp 2932 89
* 2918 512
s 2934
= 169 2935
imp 2936 89
all 2937
imp 2938 89
* 1 2935
+ 2940 17
= 519 2941
imp 2942 89
all 2943
imp 2944 89
imp 2945 89
imp 2939 2946
imp 2947 89
* 2918 127
s 2949
= 7 2950
imp 2951 89
all 2952
imp 2953 89
* 1 2950
+ 2955 5
= 364 2956
imp 2957 89
all 2958
imp 2959 89
imp 2960 89
imp 2954 2961
imp 2962 89
imp 2963 1037
imp 2964 89
imp 2965 89
imp 2948 2966
imp 2967 89
imp 2968 89
imp 2933 2969
imp 2970 89
imp 2971 89
imp 2916 2972
imp 2973 89
imp 2974 89
imp 868 2975
imp 2976 89
imp 2977 89
imp 850 2978
imp 2979 89
imp 2980 89
imp 834 2981
imp 2982 89
imp 2983 89
all 2984
imp 2985 89
imp 2986 89
all 2987
imp 2988 89
imp 2989 89
all 2990
imp 2991 89
imp 2992 89
all 2993
imp 2994 89
imp 2995 89
all 2996
imp 2997 89
imp 2998 89
all 2999
imp 3000 89
imp 3001 89
all 3002
imp 3003 89
imp 3004 89
all 3005
imp 3006 89
imp 3007 89
all 3008
imp 3009 89
v n23
s 3011
= 870 3012
imp 3013 89
all 3014
imp 3015 89
imp 3016 981
all 3017
all 3018
all 3019
all 3020
all 3021
all 3022
all 3023
s 885
s 3025
* 3026 690
s 3027
= 665 3028
imp 3029 89
all 3030
imp 3031 89
* 1 3028
+ 3033 112
= 723 3034
imp 3035 89
all 3036
imp 3037 89
imp 3038 89
imp 3032 3039
imp 3040 89
* 3026 512
s 3042
= 169 3043
imp 3044 89
all 3045
imp 3046 89
* 1 3043
+ 3048 17
= 519 3049
imp 3050 89
all 3051
imp 3052 89
imp 3053 89
imp 3047 3054
imp 3055 89
* 3026 127
s 3057
= 7 3058
imp 3059 89
all 3060
imp 3061 89
* 1 3058
+ 3063 5
= 364 3064
imp 3065 89
all 3066
imp 3067 89
imp 3068 89
imp 3062 3069
imp 3070 89
imp 3071 1037
imp 3072 89
imp 3073 89
imp 3056 3074
imp 3075 89
imp 3076 89
imp 3041 3077
imp 3078 89
imp 3079 89
imp 3024 3080
imp 3081 89
imp 3082 89
imp 868 3083
imp 3084 89
imp 3085 89
imp 850 3086
imp 3087 89
imp 3088 89
imp 834 3089
imp 3090 89
imp 3091 89
all 3092
imp 3093 89
imp 3094 89
all 3095
imp 3096 89
imp 3097 89
all 3098
imp 3099 89
imp 3100 89
all 3101
imp 3102 89
imp 3103 89
all 3104
imp 3105 89
imp 3106 89
all 3107
imp 3108 89
imp 3109 89
all 3110
imp 3111 89
imp 3112 89
all 3113
imp 3114 89
imp 3115 89
all 3116
imp 3117 89
v n24
s 3119
= 870 3120
imp 3121 89
all 3122
imp 3123 89
imp 3124 981
all 3125
all 3126
all 3127
all 3128
all 3129
all 3130
all 3131
s 1085
* 3133 690
s 3134
= 665 3135
imp 3136 89
all 3137
imp 3138 89
* 1 3135
+ 3140 112
= 723 3141
imp 3142 89
all 3143
imp 3144 89
imp 3145 89
imp 3139 3146
imp 3147 89
* 3133 512
s 3149
= 169 3150
imp 3151 89
all 3152
imp 3153 89
* 1 3150
+ 3155 17
= 519 3156
imp 3157 89
all 3158
imp 3159 89
imp 3160 89
imp 3154 3161
imp 3162 89
* 3133 127
s 3164
= 7 3165
imp 3166 89
all 3167
imp 3168 89
* 1 3165
+ 3170 5
= 364 3171
imp 3172 89
all 3173
imp 3174 89
imp 3175 89
imp 3169 3176
imp 3177 89
imp 3178 1037
imp 3179 89
imp 3180 89
imp 3163 3181
imp 3182 89
imp 3183 89
imp 3148 3184
imp 3185 89
imp 3186 89
imp 3132 3187
imp 3188 89
imp 3189 89
imp 868 3190
imp 3191 89
imp 3192 89
imp 850 3193
imp 3194 89
imp 3195 89
imp 834 3196
imp 3197 89
imp 3198 89
all 3199
imp 3200 89
imp 3201 89
all 3202
imp 3203 89
imp 3204 89
all 3205
imp 3206 89
imp 3207 89
all 3208
imp 3209 89
imp 3210 89
all 3211
imp 3212 89
imp 3213 89
all 3214
imp 3215 89
imp 3216 89
all 3217
imp 3218 89
imp 3219 89
all 3220
imp 3221 89
imp 3222 89
all 3223
imp 3224 89
v n25
s 3226
= 870 3227
imp 3228 89
all 3229
imp 3230 89
imp 3231 981
all 3232
all 3233
all 3234
all 3235
all 3236
all 3237
all 3238
s 2472
* 3240 690
s 3241
= 665 3242
imp 3243 89
all 3244
imp 3245 89
* 1 3242
+ 3247 112
= 723 3248
imp 3249 89
all 3250
imp 3251 89
imp 3252 89
imp 3246 3253
imp 3254 89
* 3240 512
s 3256
= 169 3257
imp 3258 89
all 3259
imp 3260 89
* 1 3257
+ 3262 17
= 519 3263
imp 3264 89
all 3265
imp 3266 89
imp 3267 89
imp 3261 3268
imp 3269 89
* 3240 127
s 3271
= 7 3272
imp 3273 89
all 3274
imp 3275 89
* 1 3272
+ 3277 5
= 364 3278
imp 3279 89
all 3280
imp 3281 89
imp 3282 89
imp 3276 3283
imp 3284 89
imp 3285 1037
imp 3286 89
imp 3287 89
imp 3270 3288
imp 3289 89
imp 3290 89
imp 3255 3291
imp 3292 89
imp 3293 89
imp 3239 3294
imp 3295 89
imp 3296 89
imp 868 3297
imp 3298 89
imp 3299 89
imp 850 3300
imp 3301 89
imp 3302 89
imp 834 3303
imp 3304 89
imp 3305 89
all 3306
imp 3307 89
imp 3308 89
all 3309
imp 3310 89
imp 3311 89
all 3312
imp 3313 89
imp 3314 89
all 3315
imp 3316 89
imp 3317 89
all 3318
imp 3319 89
imp 3320 89
all 3321
imp 3322 89
imp 3323 89
all 3324
imp 3325 89
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
all 3330
imp 3331 89
v n26
s 3333
= 870 3334
imp 3335 89
all 3336
imp 3337 89
imp 3338 981
all 3339
all 3340
all 3341
all 3342
all 3343
all 3344
all 3345
s 2580
* 3347 690
s 3348
= 665 3349
imp 3350 89
all 3351
imp 3352 89
* 1 3349
+ 3354 112
= 723 3355
imp 3356 89
all 3357
imp 3358 89
imp 3359 89
imp 3353 3360
imp 3361 89
* 3347 512
s 3363
= 169 3364
imp 3365 89
all 3366
imp 3367 89
* 1 3364
+ 3369 17
= 519 3370
imp 3371 89
all 3372
imp 3373 89
imp 3374 89
imp 3368 3375
imp 3376 89
* 3347 127
s 3378
= 7 3379
imp 3380 89
all 3381
imp 3382 89
* 1 3379
+ 3384 5
= 364 3385
imp 3386 89
all 3387
imp 3388 89
imp 3389 89
imp 3383 3390
imp 3391 89
imp 3392 1037
imp 3393 89
imp 3394 89
imp 3377 3395
imp 3396 89
imp 3397 89
imp 3362 3398
imp 3399 89
imp 3400 89
imp 3346 3401
imp 3402 89
imp 3403 89
imp 868 3404
imp 3405 89
imp 3406 89
imp 850 3407
imp 3408 89
imp 3409 89
imp 834 3410
imp 3411 89
imp 3412 89
all 3413
imp 3414 89
imp 3415 89
all 3416
imp 3417 89
imp 3418 89
all 3419
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
imp 3424 89
all 3425
imp 3426 89
imp 3427 89
all 3428
imp 3429 89
imp 3430 89
all 3431
imp 3432 89
imp 3433 89
all 3434
imp 3435 89
imp 3436 89
all 3437
imp 3438 89
s 797
+ 3440 1
* 2594 5
s 3442
= 3441 3443
imp 3444 89
all 3445
imp 3446 89
* 1 3443
+ 3448 797
= 17 3449
imp 3450 89
all 3451
imp 3452 89
imp 3453 89
imp 3447 3454
imp 3455 89
= 169 2809
imp 3457 89
all 3458
imp 3459 89
* 168 920
s 3461
= 7 3462
imp 3463 89
all 3464
imp 3465 89
* 1 3462
+ 3467 5
= 896 3468
imp 3469 89
all 3470
imp 3471 89
imp 3472 89
imp 3466 3473
imp 3474 89
imp 3475 325
imp 3460 3476
all 3477
all 3478
imp 3479 89
imp 3456 3480
imp 3481 89
imp 3482 89
all 3483
imp 3484 89
imp 3485 89
all 3486
* 2702 5
s 3488
= 665 3489
imp 3490 89
all 3491
imp 3492 89
* 1 3489
+ 3494 112
= 17 3495
imp 3496 89
all 3497
imp 3498 89
imp 3499 89
imp 3493 3500
imp 3501 89
= 169 2917
imp 3503 89
all 3504
imp 3505 89
* 168 896
s 3507
= 7 3508
imp 3509 89
all 3510
imp 3511 89
* 1 3508
+ 3513 5
= 903 3514
imp 3515 89
all 3516
imp 3517 89
imp 3518 89
imp 3512 3519
imp 3520 89
imp 3521 325
imp 3506 3522
all 3523
all 3524
imp 3525 89
imp 3502 3526
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
imp 3531 89
all 3532
imp 3533 89
* 168 903
s 3535
= 7 3536
imp 3537 89
all 3538
imp 3539 89
* 1 3536
+ 3541 5
= 878 3542
imp 3543 89
all 3544
imp 3545 89
imp 3546 89
imp 3540 3547
imp 3548 89
imp 3549 325
imp 683 3550
all 3551
all 3552
imp 3553 89
imp 679 3554
imp 3555 89
imp 3556 89
all 3557
imp 3558 89
imp 3559 89
all 3560
imp 3561 89
all 3562
= 885 692
imp 3564 89
all 3565
imp 3566 89
imp 3567 89
imp 689 3568
imp 3569 89
imp 3570 325
imp 683 3571
all 3572
all 3573
imp 3574 89
imp 679 3575
imp 3576 89
imp 3577 89
all 3578
imp 3579 89
imp 3580 89
all 3581
imp 3582 89
all 3583
all 3584
spec 715 690 1367
spec 3585 519 3586
spec 3563 2310 3587
spec 3534 769 3588
v n27
s 3590
= 870 3591
imp 3592 89
all 3593
imp 3594 89
imp 3595 981
all 3596
all 3597
all 3598
all 3599
all 3600
all 3601
all 3602
s 2688
* 3604 690
s 3605
= 665 3606
imp 3607 89
all 3608
imp 3609 89
* 1 3606
+ 3611 112
= 723 3612
imp 3613 89
all 3614
imp 3615 89
imp 3616 89
imp 3610 3617
imp 3618 89
* 3604 512
s 3620
= 169 3621
imp 3622 89
all 3623
imp 3624 89
* 1 3621
+ 3626 17
= 519 3627
imp 3628 89
all 3629
imp 3630 89
imp 3631 89
imp 3625 3632
imp 3633 89
* 3604 127
s 3635
= 7 3636
imp 3637 89
all 3638
imp 3639 89
* 1 3636
+ 3641 5
= 364 3642
imp 3643 89
all 3644
imp 3645 89
imp 3646 89
imp 3640 3647
imp 3648 89
imp 3649 1037
imp 3650 89
imp 3651 89
imp 3634 3652
imp 3653 89
imp 3654 89
imp 3619 3655
imp 3656 89
imp 3657 89
imp 3603 3658
imp 3659 89
imp 3660 89
imp 868 3661
imp 3662 89
imp 3663 89
imp 850 3664
imp 3665 89
imp 3666 89
imp 834 3667
imp 3668 89
imp 3669 89
all 3670
imp 3671 89
imp 3672 89
all 3673
imp 3674 89
imp 3675 89
all 3676
imp 3677 89
imp 3678 89
all 3679
imp 3680 89
imp 3681 89
all 3682
imp 3683 89
imp 3684 89
all 3685
imp 3686 89
imp 3687 89
all 3688
imp 3689 89
imp 3690 89
all 3691
imp 3692 89
imp 3693 89
all 3694
imp 3695 89
v n28
s 3697
= 870 3698
imp 3699 89
all 3700
imp 3701 89
imp 3702 981
all 3703
all 3704
all 3705
all 3706
all 3707
all 3708
all 3709
s 2796
* 3711 690
s 3712
= 665 3713
imp 3714 89
all 3715
imp 3716 89
* 1 3713
+ 3718 112
= 723 3719
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
imp 3717 3724
imp 3725 89
* 3711 512
s 3727
= 169 3728
imp 3729 89
all 3730
imp 3731 89
* 1 3728
+ 3733 17
= 519 3734
imp 3735 89
all 3736
imp 3737 89
imp 3738 89
imp 3732 3739
imp 3740 89
* 3711 127
s 3742
= 7 3743
imp 3744 89
all 3745
imp 3746 89
* 1 3743
+ 3748 5
= 364 3749
imp 3750 89
all 3751
imp 3752 89
imp 3753 89
imp 3747 3754
imp 3755 89
imp 3756 1037
imp 3757 89
imp 3758 89
imp 3741 3759
imp 3760 89
imp 3761 89
imp 3726 3762
imp 3763 89
imp 3764 89
imp 3710 3765
imp 3766 89
imp 3767 89
imp 868 3768
imp 3769 89
imp 3770 89
imp 850 3771
imp 3772 89
imp 3773 89
imp 834 3774
imp 3775 89
imp 3776 89
all 3777
imp 3778 89
imp 3779 89
all 3780
imp 3781 89
imp 3782 89
all 3783
imp 3784 89
imp 3785 89
all 3786
imp 3787 89
imp 3788 89
all 3789
imp 3790 89
imp 3791 89
all 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
imp 3800 89
all 3801
imp 3802 89
* 519 512
* 759 3804
s 3805
+ 3806 1
* 2810 5
s 3808
= 3807 3809
imp 3810 89
all 3811
imp 3812 89
* 1 3809
+ 3814 3805
= 17 3815
imp 3816 89
all 3817
imp 3818 89
imp 3819 89
imp 3813 3820
imp 3821 89
= 169 3025
imp 3823 89
all 3824
imp 3825 89
imp 3826 3476
all 3827
all 3828
imp 3829 89
imp 3822 3830
imp 3831 89
imp 3832 89
all 3833
imp 3834 89
imp 3835 89
all 3836
* 2918 5
s 3838
= 665 3839
imp 3840 89
all 3841
imp 3842 89
* 1 3839
+ 3844 112
= 17 3845
imp 3846 89
all 3847
imp 3848 89
imp 3849 89
imp 3843 3850
imp 3851 89
= 169 1085
imp 3853 89
all 3854
imp 3855 89
imp 3856 3522
all 3857
all 3858
imp 3859 89
imp 3852 3860
imp 3861 89
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
all 3866
imp 3867 89
* 127 112
* 759 3869
spec 3563 2485 3587
spec 3868 3870 3871
v n29
s 3873
= 870 3874
imp 3875 89
all 3876
imp 3877 89
imp 3878 981
all 3879
all 3880
all 3881
all 3882
all 3883
all 3884
all 3885
s 2904
* 3887 690
s 3888
= 665 3889
imp 3890 89
all 3891
imp 3892 89
* 1 3889
+ 3894 112
= 723 3895
imp 3896 89
all 3897
imp 3898 89
imp 3899 89
imp 3893 3900
imp 3901 89
* 3887 512
s 3903
= 169 3904
imp 3905 89
all 3906
imp 3907 89
* 1 3904
+ 3909 17
= 519 3910
imp 3911 89
all 3912
imp 3913 89
imp 3914 89
imp 3908 3915
imp 3916 89
* 3887 127
s 3918
= 7 3919
imp 3920 89
all 3921
imp 3922 89
* 1 3919
+ 3924 5
= 364 3925
imp 3926 89
all 3927
imp 3928 89
imp 3929 89
imp 3923 3930
imp 3931 89
imp 3932 1037
imp 3933 89
imp 3934 89
imp 3917 3935
imp 3936 89
imp 3937 89
imp 3902 3938
imp 3939 89
imp 3940 89
imp 3886 3941
imp 3942 89
imp 3943 89
imp 868 3944
imp 3945 89
imp 3946 89
imp 850 3947
imp 3948 89
imp 3949 89
imp 834 3950
imp 3951 89
imp 3952 89
all 3953
imp 3954 89
imp 3955 89
all 3956
imp 3957 89
imp 3958 89
all 3959
imp 3960 89
imp 3961 89
all 3962
imp 3963 89
imp 3964 89
all 3965
imp 3966 89
imp 3967 89
all 3968
imp 3969 89
imp 3970 89
all 3971
imp 3972 89
imp 3973 89
all 3974
imp 3975 89
imp 3976 89
all 3977
imp 3978 89
v n30
s 3980
= 870 3981
imp 3982 89
all 3983
imp 3984 89
imp 3985 981
all 3986
all 3987
all 3988
all 3989
all 3990
all 3991
all 3992
s 3012
* 3994 690
s 3995
= 665 3996
imp 3997 89
all 3998
imp 3999 89
* 1 3996
+ 4001 112
= 723 4002
imp 4003 89
all 4004
imp 4005 89
imp 4006 89
imp 4000 4007
imp 4008 89
* 3994 512
s 4010
= 169 4011
imp 4012 89
all 4013
imp 4014 89
* 1 4011
+ 4016 17
= 519 4017
imp 4018 89
all 4019
imp 4020 89
imp 4021 89
imp 4015 4022
imp 4023 89
* 3994 127
s 4025
= 7 4026
imp 4027 89
all 4028
imp 4029 89
* 1 4026
+ 4031 5
= 364 4032
imp 4033 89
all 4034
imp 4035 89
imp 4036 89
imp 4030 4037
imp 4038 89
imp 4039 1037
imp 4040 89
imp 4041 89
imp 4024 4042
imp 4043 89
imp 4044 89
imp 4009 4045
imp 4046 89
imp 4047 89
imp 3993 4048
imp 4049 89
imp 4050 89
imp 868 4051
imp 4052 89
imp 4053 89
imp 850 4054
imp 4055 89
imp 4056 89
imp 834 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
imp 4062 89
all 4063
imp 4064 89
imp 4065 89
all 4066
imp 4067 89
imp 4068 89
all 4069
imp 4070 89
imp 4071 89
all 4072
imp 4073 89
imp 4074 89
all 4075
imp 4076 89
imp 4077 89
all 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
* 723 723
* 690 690
* 760 4088
+ 4087 4089
* 759 4090
s 4091
+ 4092 1
* 3026 5
s 4094
= 4093 4095
imp 4096 89
all 4097
imp 4098 89
* 1 4095
+ 4100 4091
= 17 4101
imp 4102 89
all 4103
imp 4104 89
imp 4105 89
imp 4099 4106
imp 4107 89
= 169 2472
imp 4109 89
all 4110
imp 4111 89
imp 4112 3476
all 4113
all 4114
imp 4115 89
imp 4108 4116
imp 4117 89
imp 4118 89
all 4119
imp 4120 89
imp 4121 89
all 4122
* 3133 5
s 4124
= 665 4125
imp 4126 89
all 4127
imp 4128 89
* 1 4125
+ 4130 112
= 17 4131
imp 4132 89
all 4133
imp 4134 89
imp 4135 89
imp 4129 4136
imp 4137 89
= 169 2580
imp 4139 89
all 4140
imp 4141 89
imp 4142 3522
all 4143
all 4144
imp 4145 89
imp 4138 4146
imp 4147 89
imp 4148 89
all 4149
imp 4150 89
imp 4151 89
all 4152
imp 4153 89
* 512 512
* 760 787
+ 4155 4156
* 759 4157
spec 3563 2701 3587
spec 4154 4158 4159
v n31
s 4161
= 870 4162
imp 4163 89
all 4164
imp 4165 89
imp 4166 981
all 4167
all 4168
all 4169
all 4170
all 4171
all 4172
all 4173
s 3120
* 4175 690
s 4176
= 665 4177
imp 4178 89
all 4179
imp 4180 89
* 1 4177
+ 4182 112
= 723 4183
imp 4184 89
all 4185
imp 4186 89
imp 4187 89
imp 4181 4188
imp 4189 89
* 4175 512
s 4191
= 169 4192
imp 4193 89
all 4194
imp 4195 89
* 1 4192
+ 4197 17
= 519 4198
imp 4199 89
all 4200
imp 4201 89
imp 4202 89
imp 4196 4203
imp 4204 89
* 4175 127
s 4206
= 7 4207
imp 4208 89
all 4209
imp 4210 89
* 1 4207
+ 4212 5
= 364 4213
imp 4214 89
all 4215
imp 4216 89
imp 4217 89
imp 4211 4218
imp 4219 89
imp 4220 1037
imp 4221 89
imp 4222 89
imp 4205 4223
imp 4224 89
imp 4225 89
imp 4190 4226
imp 4227 89
imp 4228 89
imp 4174 4229
imp 4230 89
imp 4231 89
imp 868 4232
imp 4233 89
imp 4234 89
imp 850 4235
imp 4236 89
imp 4237 89
imp 834 4238
imp 4239 89
imp 4240 89
all 4241
imp 4242 89
imp 4243 89
all 4244
imp 4245 89
imp 4246 89
all 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
imp 4255 89
all 4256
imp 4257 89
imp 4258 89
all 4259
imp 4260 89
imp 4261 89
all 4262
imp 4263 89
imp 4264 89
all 4265
imp 4266 89
v n32
s 4268
= 870 4269
imp 4270 89
all 4271
imp 4272 89
imp 4273 981
all 4274
all 4275
all 4276
all 4277
all 4278
all 4279
all 4280
s 3227
* 4282 690
s 4283
= 665 4284
imp 4285 89
all 4286
imp 4287 89
* 1 4284
+ 4289 112
= 723 4290
imp 4291 89
all 4292
imp 4293 89
imp 4294 89
imp 4288 4295
imp 4296 89
* 4282 512
s 4298
= 169 4299
imp 4300 89
all 4301
imp 4302 89
* 1 4299
+ 4304 17
= 519 4305
imp 4306 89
all 4307
imp 4308 89
imp 4309 89
imp 4303 4310
imp 4311 89
* 4282 127
s 4313
= 7 4314
imp 4315 89
all 4316
imp 4317 89
* 1 4314
+ 4319 5
= 364 4320
imp 4321 89
all 4322
imp 4323 89
imp 4324 89
imp 4318 4325
imp 4326 89
imp 4327 1037
imp 4328 89
imp 4329 89
imp 4312 4330
imp 4331 89
imp 4332 89
imp 4297 4333
imp 4334 89
imp 4335 89
imp 4281 4336
imp 4337 89
imp 4338 89
imp 868 4339
imp 4340 89
imp 4341 89
imp 850 4342
imp 4343 89
imp 4344 89
imp 834 4345
imp 4346 89
imp 4347 89
all 4348
imp 4349 89
imp 4350 89
all 4351
imp 4352 89
imp 4353 89
all 4354
imp 4355 89
imp 4356 89
all 4357
imp 4358 89
imp 4359 89
all 4360
imp 4361 89
imp 4362 89
all 4363
imp 4364 89
imp 4365 89
all 4366
imp 4367 89
imp 4368 89
all 4369
imp 4370 89
imp 4371 89
all 4372
imp 4373 89
= 903 827
imp 4375 89
all 4376
imp 4377 89
imp 4378 89
imp 825 4379
imp 4380 89
= 2795 887
imp 4382 89
all 4383
imp 4384 89
imp 4385 89
imp 884 4386
imp 4387 89
= 2795 938
imp 4389 89
all 4390
imp 4391 89
imp 4392 89
imp 936 4393
imp 4394 89
imp 4395 977
imp 929 4396
imp 912 4397
imp 4388 4398
imp 4166 4399
all 4400
all 4401
all 4402
all 4403
all 4404
all 4405
all 4406
= 903 4183
imp 4408 89
all 4409
imp 4410 89
imp 4411 89
imp 4181 4412
imp 4413 89
imp 4414 4226
imp 4415 89
imp 4416 89
imp 4407 4417
imp 4418 89
imp 4419 89
imp 868 4420
imp 4421 89
imp 4422 89
imp 850 4423
imp 4424 89
imp 4425 89
imp 4381 4426
imp 4427 89
imp 4428 89
all 4429
imp 4430 89
imp 4431 89
all 4432
imp 4433 89
imp 4434 89
all 4435
imp 4436 89
imp 4437 89
all 4438
imp 4439 89
imp 4440 89
all 4441
imp 4442 89
imp 4443 89
all 4444
imp 4445 89
imp 4446 89
all 4447
imp 4448 89
imp 4449 89
all 4450
imp 4451 89
spec 4372 364 1367
* 51 920
s 4454
= 819 4455
imp 4456 89
all 4457
imp 4458 89
* 1 4455
+ 4460 759
= 896 4461
imp 4462 89
all 4463
imp 4464 89
imp 4465 89
imp 4459 4466
imp 4467 89
* 869 2579
s 4469
= 877 4470
imp 4471 89
all 4472
imp 4473 89
* 1 4470
+ 4475 512
= 2687 4476
imp 4477 89
all 4478
imp 4479 89
imp 4480 89
imp 4474 4481
imp 4482 89
* 930 2579
s 4484
= 665 4485
imp 4486 89
all 4487
imp 4488 89
* 1 4485
+ 4490 112
= 2687 4491
imp 4492 89
all 4493
imp 4494 89
imp 4495 89
imp 4489 4496
imp 4497 89
imp 4498 977
imp 929 4499
imp 912 4500
imp 4483 4501
imp 3985 4502
all 4503
all 4504
all 4505
all 4506
all 4507
all 4508
all 4509
* 3994 920
s 4511
= 665 4512
imp 4513 89
all 4514
imp 4515 89
* 1 4512
+ 4517 112
= 896 4518
imp 4519 89
all 4520
imp 4521 89
imp 4522 89
imp 4516 4523
imp 4524 89
imp 4525 4045
imp 4526 89
imp 4527 89
imp 4510 4528
imp 4529 89
imp 4530 89
imp 868 4531
imp 4532 89
imp 4533 89
imp 850 4534
imp 4535 89
imp 4536 89
imp 4468 4537
imp 4538 89
imp 4539 89
all 4540
imp 4541 89
imp 4542 89
all 4543
imp 4544 89
imp 4545 89
all 4546
imp 4547 89
imp 4548 89
all 4549
imp 4550 89
imp 4551 89
all 4552
imp 4553 89
imp 4554 89
all 4555
imp 4556 89
imp 4557 89
all 4558
imp 4559 89
spec 4450 127 1367
* 51 913
s 4562
= 819 4563
imp 4564 89
all 4565
imp 4566 89
* 1 4563
+ 4568 759
= 920 4569
imp 4570 89
all 4571
imp 4572 89
imp 4573 89
imp 4567 4574
imp 4575 89
= 990 843
imp 4577 89
all 4578
imp 4579 89
imp 4580 89
imp 841 4581
imp 4582 89
* 869 2471
s 4584
= 877 4585
imp 4586 89
all 4587
imp 4588 89
* 1 4585
+ 4590 512
= 2579 4591
imp 4592 89
all 4593
imp 4594 89
imp 4595 89
imp 4589 4596
imp 4597 89
= 871 905
imp 4599 89
all 4600
imp 4601 89
imp 4602 89
imp 902 4603
imp 4604 89
* 930 2471
s 4606
= 665 4607
imp 4608 89
all 4609
imp 4610 89
* 1 4607
+ 4612 112
= 2579 4613
imp 4614 89
all 4615
imp 4616 89
imp 4617 89
imp 4611 4618
imp 4619 89
= 871 953
imp 4621 89
all 4622
imp 4623 89
imp 4624 89
imp 951 4625
imp 4626 89
imp 4627 976
imp 4620 4628
imp 929 4629
imp 4605 4630
imp 4598 4631
imp 3878 4632
all 4633
all 4634
all 4635
all 4636
all 4637
all 4638
all 4639
* 3887 913
s 4641
= 665 4642
imp 4643 89
all 4644
imp 4645 89
* 1 4642
+ 4647 112
= 920 4648
imp 4649 89
all 4650
imp 4651 89
imp 4652 89
imp 4646 4653
imp 4654 89
= 990 3910
imp 4656 89
all 4657
imp 4658 89
imp 4659 89
imp 3908 4660
imp 4661 89
imp 4662 3935
imp 4663 89
imp 4664 89
imp 4655 4665
imp 4666 89
imp 4667 89
imp 4640 4668
imp 4669 89
imp 4670 89
imp 868 4671
imp 4672 89
imp 4673 89
imp 4583 4674
imp 4675 89
imp 4676 89
imp 4576 4677
imp 4678 89
imp 4679 89
all 4680
imp 4681 89
imp 4682 89
all 4683
imp 4684 89
imp 4685 89
all 4686
imp 4687 89
imp 4688 89
all 4689
imp 4690 89
imp 4691 89
all 4692
imp 4693 89
imp 4694 89
all 4695
imp 4696 89
spec 4558 112 1367
* 51 990
s 4699
= 819 4700
imp 4701 89
all 4702
imp 4703 89
* 1 4700
+ 4705 759
= 913 4706
imp 4707 89
all 4708
imp 4709 89
imp 4710 89
imp 4704 4711
imp 4712 89
= 835 821
imp 4714 89
all 4715
imp 4716 89
+ 826 51
= 723 4718
imp 4719 89
all 4720
imp 4721 89
imp 4722 89
imp 4717 4723
imp 4724 89
* 869 871
s 4726
= 877 4727
imp 4728 89
all 4729
imp 4730 89
* 1 4727
+ 4732 512
= 2471 4733
imp 4734 89
all 4735
imp 4736 89
imp 4737 89
imp 4731 4738
imp 4739 89
= 895 880
imp 4741 89
all 4742
imp 4743 89
+ 886 364
= 885 4745
imp 4746 89
all 4747
imp 4748 89
imp 4749 89
imp 4744 4750
imp 4751 89
* 930 871
s 4753
= 665 4754
imp 4755 89
all 4756
imp 4757 89
* 1 4754
+ 4759 112
= 2471 4760
imp 4761 89
all 4762
imp 4763 89
imp 4764 89
imp 4758 4765
imp 4766 89
= 169 932
imp 4768 89
all 4769
imp 4770 89
+ 937 17
= 885 4772
imp 4773 89
all 4774
imp 4775 89
imp 4776 89
imp 4771 4777
imp 4778 89
imp 4779 976
imp 4767 4780
imp 929 4781
imp 4752 4782
imp 4740 4783
imp 3702 4784
all 4785
all 4786
all 4787
all 4788
all 4789
all 4790
all 4791
* 3711 990
s 4793
= 665 4794
imp 4795 89
all 4796
imp 4797 89
* 1 4794
+ 4799 112
= 913 4800
imp 4801 89
all 4802
imp 4803 89
imp 4804 89
imp 4798 4805
imp 4806 89
= 169 3713
imp 4808 89
all 4809
imp 4810 89
+ 3718 17
= 723 4812
imp 4813 89
all 4814
imp 4815 89
imp 4816 89
imp 4811 4817
imp 4818 89
imp 4819 3759
imp 4820 89
imp 4821 89
imp 4807 4822
imp 4823 89
imp 4824 89
imp 4792 4825
imp 4826 89
imp 4827 89
imp 868 4828
imp 4829 89
imp 4830 89
imp 4725 4831
imp 4832 89
imp 4833 89
imp 4713 4834
imp 4835 89
imp 4836 89
all 4837
imp 4838 89
imp 4839 89
all 4840
imp 4841 89
imp 4842 89
all 4843
imp 4844 89
imp 4845 89
all 4846
imp 4847 89
imp 4848 89
all 4849
imp 4850 89
spec 4695 17 1367
* 51 723
s 4853
= 819 4854
imp 4855 89
all 4856
imp 4857 89
* 1 4854
+ 4859 759
= 990 4860
imp 4861 89
all 4862
imp 4863 89
imp 4864 89
imp 4858 4865
imp 4866 89
* 51 519
s 4868
= 835 4869
imp 4870 89
all 4871
imp 4872 89
* 1 4869
+ 4874 51
= 690 4875
imp 4876 89
all 4877
imp 4878 89
imp 4879 89
imp 4873 4880
imp 4881 89
= 512 861
imp 4883 89
all 4884
imp 4885 89
imp 4886 89
imp 859 4887
imp 4888 89
* 869 885
s 4890
= 877 4891
imp 4892 89
all 4893
imp 4894 89
* 1 4891
+ 4896 512
= 871 4897
imp 4898 89
all 4899
imp 4900 89
imp 4901 89
imp 4895 4902
imp 4903 89
* 869 903
s 4905
= 895 4906
imp 4907 89
all 4908
imp 4909 89
* 1 4906
+ 4911 364
= 878 4912
imp 4913 89
all 4914
imp 4915 89
imp 4916 89
imp 4910 4917
imp 4918 89
= 896 922
imp 4920 89
all 4921
imp 4922 89
imp 4923 89
imp 919 4924
imp 4925 89
* 930 885
s 4927
= 665 4928
imp 4929 89
all 4930
imp 4931 89
* 1 4928
+ 4933 112
= 871 4934
imp 4935 89
all 4936
imp 4937 89
imp 4938 89
imp 4932 4939
imp 4940 89
* 930 903
s 4942
= 169 4943
imp 4944 89
all 4945
imp 4946 89
* 1 4943
+ 4948 17
= 878 4949
imp 4950 89
all 4951
imp 4952 89
imp 4953 89
imp 4947 4954
imp 4955 89
= 896 968
imp 4957 89
all 4958
imp 4959 89
imp 4960 89
imp 966 4961
imp 4962 89
imp 4963 810
imp 4956 4964
imp 4941 4965
imp 4926 4966
imp 4919 4967
imp 4904 4968
imp 3595 4969
all 4970
all 4971
all 4972
all 4973
all 4974
all 4975
all 4976
* 3604 723
s 4978
= 665 4979
imp 4980 89
all 4981
imp 4982 89
* 1 4979
+ 4984 112
= 990 4985
imp 4986 89
all 4987
imp 4988 89
imp 4989 89
imp 4983 4990
imp 4991 89
* 3604 519
s 4993
= 169 4994
imp 4995 89
all 4996
imp 4997 89
* 1 4994
+ 4999 17
= 690 5000
imp 5001 89
all 5002
imp 5003 89
imp 5004 89
imp 4998 5005
imp 5006 89
= 512 3642
imp 5008 89
all 5009
imp 5010 89
imp 5011 89
imp 3640 5012
imp 5013 89
imp 5014 1037
imp 5015 89
imp 5016 89
imp 5007 5017
imp 5018 89
imp 5019 89
imp 4992 5020
imp 5021 89
imp 5022 89
imp 4977 5023
imp 5024 89
imp 5025 89
imp 4889 5026
imp 5027 89
imp 5028 89
imp 4882 5029
imp 5030 89
imp 5031 89
imp 4867 5032
imp 5033 89
imp 5034 89
all 5035
imp 5036 89
imp 5037 89
all 5038
imp 5039 89
imp 5040 89
all 5041
imp 5042 89
imp 5043 89
all 5044
imp 5045 89
spec 4849 5 1367
spec 5044 1 1367
= 819 4869
imp 5049 89
all 5050
imp 5051 89
+ 4874 759
= 690 5053
imp 5054 89
all 5055
imp 5056 89
imp 5057 89
imp 5052 5058
imp 5059 89
* 51 364
s 5061
= 835 5062
imp 5063 89
all 5064
imp 5065 89
* 1 5062
+ 5067 51
= 512 5068
imp 5069 89
all 5070
imp 5071 89
imp 5072 89
imp 5066 5073
imp 5074 89
* 51 112
s 5076
= 853 5077
imp 5078 89
all 5079
imp 5080 89
* 1 5077
+ 5082 851
= 127 5083
imp 5084 89
all 5085
imp 5086 89
imp 5087 89
imp 5081 5088
imp 5089 89
= 877 4906
imp 5091 89
all 5092
imp 5093 89
+ 4911 512
= 878 5095
imp 5096 89
all 5097
imp 5098 89
imp 5099 89
imp 5094 5100
imp 5101 89
* 869 920
s 5103
= 895 5104
imp 5105 89
all 5106
imp 5107 89
* 1 5104
+ 5109 364
= 896 5110
imp 5111 89
all 5112
imp 5113 89
imp 5114 89
imp 5108 5115
imp 5116 89
* 869 990
s 5118
= 562 5119
imp 5120 89
all 5121
imp 5122 89
* 1 5119
+ 5124 127
= 913 5125
imp 5126 89
all 5127
imp 5128 89
imp 5129 89
imp 5123 5130
imp 5131 89
= 665 4943
imp 5133 89
all 5134
imp 5135 89
+ 4948 112
= 878 5137
imp 5138 89
all 5139
imp 5140 89
imp 5141 89
imp 5136 5142
imp 5143 89
* 930 920
s 5145
= 169 5146
imp 5147 89
all 5148
imp 5149 89
* 1 5146
+ 5151 17
= 896 5152
imp 5153 89
all 5154
imp 5155 89
imp 5156 89
imp 5150 5157
imp 5158 89
* 930 990
s 5160
= 7 5161
imp 5162 89
all 5163
imp 5164 89
* 1 5161
+ 5166 5
= 913 5167
imp 5168 89
all 5169
imp 5170 89
imp 5171 89
imp 5165 5172
imp 5173 89
imp 5174 810
imp 5159 5175
imp 5144 5176
imp 5132 5177
imp 5117 5178
imp 5102 5179
imp 3231 5180
all 5181
all 5182
all 5183
all 5184
all 5185
all 5186
all 5187
* 913 913
* 990 990
* 760 5190
+ 5189 5191
s 5192
+ 5193 1
* 3240 519
s 5195
= 5194 5196
imp 5197 89
all 5198
imp 5199 89
* 1 5196
+ 5201 5192
= 690 5202
imp 5203 89
all 5204
imp 5205 89
imp 5206 89
imp 5200 5207
imp 5208 89
* 3240 364
s 5210
= 169 5211
imp 5212 89
all 5213
imp 5214 89
* 1 5211
+ 5216 17
= 512 5217
imp 5218 89
all 5219
imp 5220 89
imp 5221 89
imp 5215 5222
imp 5223 89
* 3240 112
s 5225
= 7 5226
imp 5227 89
all 5228
imp 5229 89
* 1 5226
+ 5231 5
= 127 5232
imp 5233 89
all 5234
imp 5235 89
imp 5236 89
imp 5230 5237
imp 5238 89
* 760 4087
+ 5190 5240
* 5241 5241
= 5242 762
* 759 5241
= 1 5244
imp 5245 89
imp 5243 5246
imp 5247 89
imp 5248 89
imp 5239 5249
imp 5250 89
imp 5251 89
imp 5224 5252
imp 5253 89
imp 5254 89
imp 5209 5255
imp 5256 89
imp 5257 89
imp 5188 5258
imp 5259 89
imp 5260 89
imp 5090 5261
imp 5262 89
imp 5263 89
imp 5075 5264
imp 5265 89
imp 5266 89
imp 5060 5267
imp 5268 89
imp 5269 89
all 5270
imp 5271 89
imp 5272 89
all 5273
imp 5274 89
* 519 519
* 760 5276
+ 4088 5277
spec 3419 5278 1367
= 819 837
imp 5280 89
all 5281
imp 5282 89
+ 842 759
= 519 5284
imp 5285 89
all 5286
imp 5287 89
imp 5288 89
imp 5283 5289
imp 5290 89
= 835 855
imp 5292 89
all 5293
imp 5294 89
+ 860 51
= 364 5296
imp 5297 89
all 5298
imp 5299 89
imp 5300 89
imp 5295 5301
imp 5302 89
* 51 17
s 5304
= 853 5305
imp 5306 89
all 5307
imp 5308 89
* 1 5305
+ 5310 851
= 112 5311
imp 5312 89
all 5313
imp 5314 89
imp 5315 89
imp 5309 5316
imp 5317 89
= 877 898
imp 5319 89
all 5320
imp 5321 89
+ 904 512
= 903 5323
imp 5324 89
all 5325
imp 5326 89
imp 5327 89
imp 5322 5328
imp 5329 89
= 895 915
imp 5331 89
all 5332
imp 5333 89
+ 921 364
= 920 5335
imp 5336 89
all 5337
imp 5338 89
imp 5339 89
imp 5334 5340
imp 5341 89
* 869 723
s 5343
= 562 5344
imp 5345 89
all 5346
imp 5347 89
* 1 5344
+ 5349 127
= 990 5350
imp 5351 89
all 5352
imp 5353 89
imp 5354 89
imp 5348 5355
imp 5356 89
= 665 947
imp 5358 89
all 5359
imp 5360 89
+ 952 112
= 903 5362
imp 5363 89
all 5364
imp 5365 89
imp 5366 89
imp 5361 5367
imp 5368 89
= 169 962
imp 5370 89
all 5371
imp 5372 89
+ 967 17
= 920 5374
imp 5375 89
all 5376
imp 5377 89
imp 5378 89
imp 5373 5379
imp 5380 89
* 930 723
s 5382
= 7 5383
imp 5384 89
all 5385
imp 5386 89
* 1 5383
+ 5388 5
= 990 5389
imp 5390 89
all 5391
imp 5392 89
imp 5393 89
imp 5387 5394
imp 5395 89
imp 5396 810
imp 5381 5397
imp 5369 5398
imp 5357 5399
imp 5342 5400
imp 5330 5401
imp 3124 5402
all 5403
all 5404
all 5405
all 5406
all 5407
all 5408
all 5409
s 5241
+ 5411 1
= 5412 3150
imp 5413 89
all 5414
imp 5415 89
+ 3155 5241
= 519 5417
imp 5418 89
all 5419
imp 5420 89
imp 5421 89
imp 5416 5422
imp 5423 89
* 990 723
* 759 5425
s 5426
+ 5427 1
= 5428 3165
imp 5429 89
all 5430
imp 5431 89
+ 3170 5426
= 364 5433
imp 5434 89
all 5435
imp 5436 89
imp 5437 89
imp 5432 5438
imp 5439 89
* 3133 17
s 5441
= 7 5442
imp 5443 89
all 5444
imp 5445 89
* 1 5442
+ 5447 5
= 112 5448
imp 5449 89
all 5450
imp 5451 89
imp 5452 89
imp 5446 5453
imp 5454 89
* 4090 4090
* 723 690
* 759 5457
* 5458 5458
* 760 5459
+ 51 5460
= 5456 5461
= 1 4091
imp 5463 89
imp 5462 5464
imp 5465 89
imp 5466 89
imp 5455 5467
imp 5468 89
imp 5469 89
imp 5440 5470
imp 5471 89
imp 5472 89
imp 5424 5473
imp 5474 89
imp 5475 89
imp 5410 5476
imp 5477 89
imp 5478 89
imp 5318 5479
imp 5480 89
imp 5481 89
imp 5303 5482
imp 5483 89
imp 5484 89
imp 5291 5485
imp 5486 89
imp 5487 89
all 5488
imp 5489 89
* 690 519
* 759 5491
spec 5273 5492 1367
= 819 5062
imp 5494 89
all 5495
imp 5496 89
+ 5067 759
= 512 5498
imp 5499 89
all 5500
imp 5501 89
imp 5502 89
imp 5497 5503
imp 5504 89
= 835 5077
imp 5506 89
all 5507
imp 5508 89
+ 5082 51
= 127 5510
imp 5511 89
all 5512
imp 5513 89
imp 5514 89
imp 5509 5515
imp 5516 89
s 1979
= 853 5518
imp 5519 89
all 5520
imp 5521 89
* 1 5518
+ 5523 851
= 17 5524
imp 5525 89
all 5526
imp 5527 89
imp 5528 89
imp 5522 5529
imp 5530 89
= 877 5104
imp 5532 89
all 5533
imp 5534 89
+ 5109 512
= 896 5536
imp 5537 89
all 5538
imp 5539 89
imp 5540 89
imp 5535 5541
imp 5542 89
= 895 5119
imp 5544 89
all 5545
imp 5546 89
+ 5124 364
= 913 5548
imp 5549 89
all 5550
imp 5551 89
imp 5552 89
imp 5547 5553
imp 5554 89
* 869 690
s 5556
= 562 5557
imp 5558 89
all 5559
imp 5560 89
* 1 5557
+ 5562 127
= 723 5563
imp 5564 89
all 5565
imp 5566 89
imp 5567 89
imp 5561 5568
imp 5569 89
= 665 5146
imp 5571 89
all 5572
imp 5573 89
+ 5151 112
= 896 5575
imp 5576 89
all 5577
imp 5578 89
imp 5579 89
imp 5574 5580
imp 5581 89
= 169 5161
imp 5583 89
all 5584
imp 5585 89
+ 5166 17
= 913 5587
imp 5588 89
all 5589
imp 5590 89
imp 5591 89
imp 5586 5592
imp 5593 89
* 930 690
s 5595
= 7 5596
imp 5597 89
all 5598
imp 5599 89
* 1 5596
+ 5601 5
= 723 5602
imp 5603 89
all 5604
imp 5605 89
imp 5606 89
imp 5600 5607
imp 5608 89
imp 5609 810
imp 5594 5610
imp 5582 5611
imp 5570 5612
imp 5555 5613
imp 5543 5614
imp 3016 5615
all 5616
all 5617
all 5618
all 5619
all 5620
all 5621
all 5622
s 4090
+ 5624 1
* 3026 364
s 5626
= 5625 5627
imp 5628 89
all 5629
imp 5630 89
* 1 5627
+ 5632 4090
= 512 5633
imp 5634 89
all 5635
imp 5636 89
imp 5637 89
imp 5631 5638
imp 5639 89
s 5458
+ 5641 1
* 3026 112
s 5643
= 5642 5644
imp 5645 89
all 5646
imp 5647 89
* 1 5644
+ 5649 5458
= 127 5650
imp 5651 89
all 5652
imp 5653 89
imp 5654 89
imp 5648 5655
imp 5656 89
* 5278 5278
* 5492 5492
* 760 5659
+ 51 5660
= 5658 5661
* 759 5278
= 5663 5663
imp 5664 89
imp 5662 5665
imp 5666 89
imp 5667 89
imp 4108 5668
imp 5669 89
imp 5670 89
imp 5657 5671
imp 5672 89
imp 5673 89
imp 5640 5674
imp 5675 89
imp 5676 89
imp 5623 5677
imp 5678 89
imp 5679 89
imp 5531 5680
imp 5681 89
imp 5682 89
imp 5517 5683
imp 5684 89
imp 5685 89
imp 5505 5686
imp 5687 89
spec 5488 5663 1367
* 51 903
s 5690
= 819 5691
imp 5692 89
all 5693
imp 5694 89
* 1 5691
+ 5696 759
= 878 5697
imp 5698 89
all 5699
imp 5700 89
imp 5701 89
imp 5695 5702
imp 5703 89
= 216 3025
imp 5705 89
all 5706
imp 5707 89
= 216 1085
imp 5709 89
all 5710
imp 5711 89
* 51 878
s 5713
= 7 5714
imp 5715 89
all 5716
imp 5717 89
* 1 5714
+ 5719 5
= 885 5720
imp 5721 89
all 5722
imp 5723 89
imp 5724 89
imp 5718 5725
imp 5726 89
= 7 837
imp 5728 89
all 5729
imp 5730 89
+ 842 5
= 519 5732
imp 5733 89
all 5734
imp 5735 89
imp 5736 89
imp 5731 5737
imp 5738 89
imp 5727 5739
imp 5712 5740
* 168 885
s 5742
= 7 5743
imp 5744 89
all 5745
imp 5746 89
* 1 5743
+ 5748 5
= 871 5749
imp 5750 89
all 5751
imp 5752 89
imp 5753 89
imp 5747 5754
imp 5755 89
imp 5756 699
imp 4112 5757
all 5758
spec 5759 0 1367
spec 5741 759 5760
spec 220 878 1367
mp 5708 5761 5762
mp 5704 5763 1367
mp 5505 1367 5764
= 835 4455
imp 5766 89
all 5767
imp 5768 89
+ 4460 51
= 896 5770
imp 5771 89
all 5772
imp 5773 89
imp 5774 89
imp 5769 5775
imp 5776 89
* 51 896
s 5778
= 7 5779
imp 5780 89
all 5781
imp 5782 89
* 1 5779
+ 5784 5
= 903 5785
imp 5786 89
all 5787
imp 5788 89
imp 5789 89
imp 5783 5790
imp 5791 89
imp 5792 1240
imp 5712 5793
= 7 381
imp 5795 89
all 5796
imp 5797 89
* 1 381
+ 5799 5
= 512 5800
imp 5801 89
all 5802
imp 5803 89
imp 5804 89
imp 5798 5805
imp 5806 89
imp 3549 5807
imp 4112 5808
all 5809
spec 5810 0 1367
spec 5794 51 5811
mp 5708 5812 5762
mp 5777 5813 1367
mp 5517 1367 5814
= 853 4700
imp 5816 89
all 5817
imp 5818 89
+ 4705 851
= 913 5820
imp 5821 89
all 5822
imp 5823 89
imp 5824 89
imp 5819 5825
imp 5826 89
= 7 4563
imp 5828 89
all 5829
imp 5830 89
+ 4568 5
= 920 5832
imp 5833 89
all 5834
imp 5835 89
imp 5836 89
imp 5831 5837
imp 5838 89
= 7 5305
imp 5840 89
all 5841
imp 5842 89
+ 5310 5
= 112 5844
imp 5845 89
all 5846
imp 5847 89
imp 5848 89
imp 5843 5849
imp 5850 89
imp 5839 5851
imp 5712 5852
spec 4114 0 1367
spec 5853 851 5854
mp 5708 5855 5762
mp 5827 5856 1367
mp 5531 1367 5857
= 512 2903
imp 5859 89
= 870 3011
imp 5861 89
all 5862
imp 5863 89
= 7 4754
imp 5865 89
all 5866
imp 5867 89
+ 4759 5
= 2471 5869
imp 5870 89
all 5871
imp 5872 89
imp 5873 89
imp 5868 5874
imp 5875 89
= 169 4485
imp 5877 89
all 5878
imp 5879 89
+ 4490 17
= 2687 5881
imp 5882 89
all 5883
imp 5884 89
imp 5885 89
imp 5880 5886
imp 5887 89
* 930 2795
s 5889
= 665 5890
imp 5891 89
all 5892
imp 5893 89
* 1 5890
+ 5895 112
= 2903 5896
imp 5897 89
all 5898
imp 5899 89
imp 5900 89
imp 5894 5901
imp 5902 89
= 562 4727
imp 5904 89
all 5905
imp 5906 89
+ 4732 127
= 2471 5908
imp 5909 89
all 5910
imp 5911 89
imp 5912 89
imp 5907 5913
imp 5914 89
= 895 4470
imp 5916 89
all 5917
imp 5918 89
+ 4475 364
= 2687 5920
imp 5921 89
all 5922
imp 5923 89
imp 5924 89
imp 5919 5925
imp 5926 89
* 869 2795
s 5928
= 877 5929
imp 5930 89
all 5931
imp 5932 89
* 1 5929
+ 5934 512
= 2903 5935
imp 5936 89
all 5937
imp 5938 89
imp 5939 89
imp 5933 5940
imp 5941 89
= 2299 3119
imp 5943 89
all 5944
imp 5945 89
* 2298 2903
s 5947
= 870 5948
imp 5949 89
all 5950
imp 5951 89
* 1 5948
+ 5953 519
= 3011 5954
imp 5955 89
all 5956
imp 5957 89
imp 5958 89
imp 5952 5959
imp 5960 89
* 2298 2687
s 5962
= 877 5963
imp 5964 89
all 5965
imp 5966 89
* 1 5963
+ 5968 512
= 2795 5969
imp 5970 89
all 5971
imp 5972 89
imp 5973 89
imp 5967 5974
imp 5975 89
* 2298 2471
s 5977
= 895 5978
imp 5979 89
all 5980
imp 5981 89
* 1 5978
+ 5983 364
= 2579 5984
imp 5985 89
all 5986
imp 5987 89
imp 5988 89
imp 5982 5989
imp 5990 89
s 2298
* 5992 2903
s 5993
= 562 5994
imp 5995 89
all 5996
imp 5997 89
* 1 5994
+ 5999 127
= 3011 6000
imp 6001 89
all 6002
imp 6003 89
imp 6004 89
imp 5998 6005
imp 6006 89
* 5992 2687
s 6008
= 665 6009
imp 6010 89
all 6011
imp 6012 89
* 1 6009
+ 6014 112
= 2795 6015
imp 6016 89
all 6017
imp 6018 89
imp 6019 89
imp 6013 6020
imp 6021 89
* 5992 2471
s 6023
= 7 6024
imp 6025 89
all 6026
imp 6027 89
* 1 6024
+ 6029 5
= 2579 6030
imp 6031 89
all 6032
imp 6033 89
imp 6034 89
imp 6028 6035
imp 6036 89
= 112 4157
* 512 364
* 759 6039
= 17 6040
= 802 788
imp 6042 89
imp 6041 6043
imp 6044 89
imp 6045 89
imp 6038 6046
imp 6047 89
imp 6037 6048
imp 6022 6049
imp 6007 6050
imp 5991 6051
imp 5976 6052
imp 5961 6053
imp 5946 6054
= 2311 3226
imp 6056 89
all 6057
imp 6058 89
* 2310 3011
s 6060
= 2299 6061
imp 6062 89
all 6063
imp 6064 89
* 1 6061
+ 6066 690
= 3119 6067
imp 6068 89
all 6069
imp 6070 89
imp 6071 89
imp 6065 6072
imp 6073 89
* 2310 2795
s 6075
= 870 6076
imp 6077 89
all 6078
imp 6079 89
* 1 6076
+ 6081 519
= 2903 6082
imp 6083 89
all 6084
imp 6085 89
imp 6086 89
imp 6080 6087
imp 6088 89
* 2310 2579
s 6090
= 877 6091
imp 6092 89
all 6093
imp 6094 89
* 1 6091
+ 6096 512
= 2687 6097
imp 6098 89
all 6099
imp 6100 89
imp 6101 89
imp 6095 6102
imp 6103 89
s 2310
* 6105 3011
s 6106
= 895 6107
imp 6108 89
all 6109
imp 6110 89
* 1 6107
+ 6112 364
= 3119 6113
imp 6114 89
all 6115
imp 6116 89
imp 6117 89
imp 6111 6118
imp 6119 89
* 6105 2795
s 6121
= 169 6122
imp 6123 89
all 6124
imp 6125 89
* 1 6122
+ 6127 17
= 2903 6128
imp 6129 89
all 6130
imp 6131 89
imp 6132 89
imp 6126 6133
imp 6134 89
* 6105 2579
s 6136
= 7 6137
imp 6138 89
all 6139
imp 6140 89
* 1 6137
+ 6142 5
= 2687 6143
imp 6144 89
all 6145
imp 6146 89
imp 6147 89
imp 6141 6148
imp 6149 89
* 760 4155
+ 5276 6151
= 127 6152
= 5 3805
= 802 787
imp 6155 89
imp 6154 6156
imp 6157 89
imp 6158 89
imp 6153 6159
imp 6160 89
imp 6150 6161
imp 6135 6162
imp 6120 6163
imp 6104 6164
imp 6089 6165
imp 6074 6166
imp 6059 6167
all 6168
+ 991 1
= 6170 3333
imp 6171 89
all 6172
imp 6173 89
* 991 3119
s 6175
= 2311 6176
imp 6177 89
all 6178
imp 6179 89
* 1 6176
+ 6181 723
= 3226 6182
imp 6183 89
all 6184
imp 6185 89
imp 6186 89
imp 6180 6187
imp 6188 89
* 991 2903
s 6190
= 2299 6191
imp 6192 89
all 6193
imp 6194 89
* 1 6191
+ 6196 690
= 3011 6197
imp 6198 89
all 6199
imp 6200 89
imp 6201 89
imp 6195 6202
imp 6203 89
* 991 2687
s 6205
= 870 6206
imp 6207 89
all 6208
imp 6209 89
* 1 6206
+ 6211 519
= 2795 6212
imp 6213 89
all 6214
imp 6215 89
imp 6216 89
imp 6210 6217
imp 6218 89
* 1098 3119
s 6220
= 665 6221
imp 6222 89
all 6223
imp 6224 89
* 1 6221
+ 6226 112
= 3226 6227
imp 6228 89
all 6229
imp 6230 89
imp 6231 89
imp 6225 6232
imp 6233 89
* 1098 2903
s 6235
= 169 6236
imp 6237 89
all 6238
imp 6239 89
* 1 6236
+ 6241 17
= 3011 6242
imp 6243 89
all 6244
imp 6245 89
imp 6246 89
imp 6240 6247
imp 6248 89
* 1098 2687
s 6250
= 7 6251
imp 6252 89
all 6253
imp 6254 89
* 1 6251
+ 6256 5
= 2795 6257
imp 6258 89
all 6259
imp 6260 89
imp 6261 89
imp 6255 6262
imp 6263 89
= 17 5278
= 5 5492
= 802 4155
imp 6267 89
imp 6266 6268
imp 6269 89
imp 6270 89
imp 6265 6271
imp 6272 89
imp 6264 6273
imp 6249 6274
imp 6234 6275
imp 6219 6276
imp 6204 6277
imp 6189 6278
imp 6174 6279
all 6280
all 6281
+ 2485 1
= 6283 3590
imp 6284 89
all 6285
imp 6286 89
* 2485 3226
s 6288
= 6170 6289
imp 6290 89
all 6291
imp 6292 89
* 1 6289
+ 6294 990
= 3333 6295
imp 6296 89
all 6297
imp 6298 89
imp 6299 89
imp 6293 6300
imp 6301 89
* 2485 3011
s 6303
= 2311 6304
imp 6305 89
all 6306
imp 6307 89
* 1 6304
+ 6309 723
= 3119 6310
imp 6311 89
all 6312
imp 6313 89
imp 6314 89
imp 6308 6315
imp 6316 89
* 2485 2795
s 6318
= 562 6319
imp 6320 89
all 6321
imp 6322 89
* 1 6319
+ 6324 127
= 2903 6325
imp 6326 89
all 6327
imp 6328 89
imp 6329 89
imp 6323 6330
imp 6331 89
* 2486 3226
s 6333
= 665 6334
imp 6335 89
all 6336
imp 6337 89
* 1 6334
+ 6339 112
= 3333 6340
imp 6341 89
all 6342
imp 6343 89
imp 6344 89
imp 6338 6345
imp 6346 89
* 2486 3011
s 6348
= 169 6349
imp 6350 89
all 6351
imp 6352 89
* 1 6349
+ 6354 17
= 3119 6355
imp 6356 89
all 6357
imp 6358 89
imp 6359 89
imp 6353 6360
imp 6361 89
* 2486 2795
s 6363
= 7 6364
imp 6365 89
all 6366
imp 6367 89
* 1 6364
+ 6369 5
= 2903 6370
imp 6371 89
all 6372
imp 6373 89
imp 6374 89
imp 6368 6375
imp 6376 89
= 17 4090
= 5 5458
imp 6379 805
imp 6380 89
imp 6381 89
imp 6378 6382
imp 6383 89
imp 6377 6384
imp 6362 6385
imp 6347 6386
imp 6332 6387
imp 6317 6388
imp 6302 6389
imp 6287 6390
all 6391
all 6392
all 6393
+ 2593 1
= 6395 3697
imp 6396 89
all 6397
imp 6398 89
* 2593 3333
s 6400
= 6283 6401
imp 6402 89
all 6403
imp 6404 89
* 1 6401
+ 6406 913
= 3590 6407
imp 6408 89
all 6409
imp 6410 89
imp 6411 89
imp 6405 6412
imp 6413 89
* 2593 3119
s 6415
= 895 6416
imp 6417 89
all 6418
imp 6419 89
* 1 6416
+ 6421 364
= 3226 6422
imp 6423 89
all 6424
imp 6425 89
imp 6426 89
imp 6420 6427
imp 6428 89
* 2593 2903
s 6430
= 562 6431
imp 6432 89
all 6433
imp 6434 89
* 1 6431
+ 6436 127
= 3011 6437
imp 6438 89
all 6439
imp 6440 89
imp 6441 89
imp 6435 6442
imp 6443 89
* 2594 3333
s 6445
= 665 6446
imp 6447 89
all 6448
imp 6449 89
* 1 6446
+ 6451 112
= 3590 6452
imp 6453 89
all 6454
imp 6455 89
imp 6456 89
imp 6450 6457
imp 6458 89
* 2594 3119
s 6460
= 169 6461
imp 6462 89
all 6463
imp 6464 89
* 1 6461
+ 6466 17
= 3226 6467
imp 6468 89
all 6469
imp 6470 89
imp 6471 89
imp 6465 6472
imp 6473 89
* 2594 2903
s 6475
= 7 6476
imp 6477 89
all 6478
imp 6479 89
* 1 6476
+ 6481 5
= 3011 6482
imp 6483 89
all 6484
imp 6485 89
imp 6486 89
imp 6480 6487
imp 6488 89
+ 5190 789
= 17 6490
* 990 127
* 759 6492
= 5 6493
imp 6494 805
imp 6495 89
imp 6496 89
imp 6491 6497
imp 6498 89
imp 6489 6499
imp 6474 6500
imp 6459 6501
imp 6444 6502
imp 6429 6503
imp 6414 6504
imp 6399 6505
all 6506
all 6507
all 6508
all 6509
+ 2701 1
= 6511 3873
imp 6512 89
all 6513
imp 6514 89
* 2701 3590
s 6516
= 877 6517
imp 6518 89
all 6519
imp 6520 89
* 1 6517
+ 6522 512
= 3697 6523
imp 6524 89
all 6525
imp 6526 89
imp 6527 89
imp 6521 6528
imp 6529 89
* 2701 3226
s 6531
= 895 6532
imp 6533 89
all 6534
imp 6535 89
* 1 6532
+ 6537 364
= 3333 6538
imp 6539 89
all 6540
imp 6541 89
imp 6542 89
imp 6536 6543
imp 6544 89
* 2701 3011
s 6546
= 562 6547
imp 6548 89
all 6549
imp 6550 89
* 1 6547
+ 6552 127
= 3119 6553
imp 6554 89
all 6555
imp 6556 89
imp 6557 89
imp 6551 6558
imp 6559 89
* 2702 3590
s 6561
= 665 6562
imp 6563 89
all 6564
imp 6565 89
* 1 6562
+ 6567 112
= 3697 6568
imp 6569 89
all 6570
imp 6571 89
imp 6572 89
imp 6566 6573
imp 6574 89
* 2702 3226
s 6576
= 169 6577
imp 6578 89
all 6579
imp 6580 89
* 1 6577
+ 6582 17
= 3333 6583
imp 6584 89
all 6585
imp 6586 89
imp 6587 89
imp 6581 6588
imp 6589 89
* 2702 3011
s 6591
= 7 6592
imp 6593 89
all 6594
imp 6595 89
* 1 6592
+ 6597 5
= 3119 6598
imp 6599 89
all 6600
imp 6601 89
imp 6602 89
imp 6596 6603
imp 6604 89
imp 6605 810
imp 6590 6606
imp 6575 6607
imp 6560 6608
imp 6545 6609
imp 6530 6610
imp 6515 6611
all 6612
all 6613
all 6614
all 6615
all 6616
= 870 3980
imp 6618 89
all 6619
imp 6620 89
* 869 3697
s 6622
= 877 6623
imp 6624 89
all 6625
imp 6626 89
* 1 6623
+ 6628 512
= 3873 6629
imp 6630 89
all 6631
imp 6632 89
imp 6633 89
imp 6627 6634
imp 6635 89
* 869 3333
s 6637
= 895 6638
imp 6639 89
all 6640
imp 6641 89
* 1 6638
+ 6643 364
= 3590 6644
imp 6645 89
all 6646
imp 6647 89
imp 6648 89
imp 6642 6649
imp 6650 89
* 869 3119
s 6652
= 562 6653
imp 6654 89
all 6655
imp 6656 89
* 1 6653
+ 6658 127
= 3226 6659
imp 6660 89
all 6661
imp 6662 89
imp 6663 89
imp 6657 6664
imp 6665 89
* 930 3697
s 6667
= 665 6668
imp 6669 89
all 6670
imp 6671 89
* 1 6668
+ 6673 112
= 3873 6674
imp 6675 89
all 6676
imp 6677 89
imp 6678 89
imp 6672 6679
imp 6680 89
* 930 3333
s 6682
= 169 6683
imp 6684 89
all 6685
imp 6686 89
* 1 6683
+ 6688 17
= 3590 6689
imp 6690 89
all 6691
imp 6692 89
imp 6693 89
imp 6687 6694
imp 6695 89
* 930 3119
s 6697
= 7 6698
imp 6699 89
all 6700
imp 6701 89
* 1 6698
+ 6703 5
= 3226 6704
imp 6705 89
all 6706
imp 6707 89
imp 6708 89
imp 6702 6709
imp 6710 89
imp 6711 810
imp 6696 6712
imp 6681 6713
imp 6666 6714
imp 6651 6715
imp 6636 6716
imp 6621 6717
all 6718
all 6719
all 6720
all 6721
all 6722
all 6723
spec 6724 512 1367
spec 6617 364 6725
spec 6510 127 6726
spec 6394 112 6727
spec 6282 17 6728
spec 6169 5 6729
spec 6055 1 6730
mp 5864 6731 1367
= 169 3227
imp 6733 89
all 6734
imp 6735 89
* 168 3011
s 6737
= 7 6738
imp 6739 89
all 6740
imp 6741 89
* 1 6738
+ 6743 5
= 3119 6744
imp 6745 89
all 6746
imp 6747 89
imp 6748 89
imp 6742 6749
imp 6750 89
imp 6751 3549
imp 6736 6752
all 6753
all 6754
= 169 3334
imp 6756 89
all 6757
imp 6758 89
* 168 3119
s 6760
= 7 6761
imp 6762 89
all 6763
imp 6764 89
* 1 6761
+ 6766 5
= 3226 6767
imp 6768 89
all 6769
imp 6770 89
imp 6771 89
imp 6765 6772
imp 6773 89
* 168 878
s 6775
= 7 6776
imp 6777 89
all 6778
imp 6779 89
* 1 6776
+ 6781 5
= 885 6782
imp 6783 89
all 6784
imp 6785 89
imp 6786 89
imp 6780 6787
imp 6788 89
imp 6774 6789
imp 6759 6790
all 6791
all 6792
= 2299 3120
imp 6794 89
all 6795
imp 6796 89
* 2298 896
s 6798
= 7 6799
imp 6800 89
all 6801
imp 6802 89
* 1 6799
+ 6804 5
= 903 6805
imp 6806 89
all 6807
imp 6808 89
imp 6809 89
imp 6803 6810
imp 6811 89
= 7 5948
imp 6813 89
all 6814
imp 6815 89
+ 5953 5
= 3011 6817
imp 6818 89
all 6819
imp 6820 89
imp 6821 89
imp 6816 6822
imp 6823 89
imp 6812 6824
imp 6797 6825
imp 6793 6826
= 169 3591
imp 6828 89
all 6829
imp 6830 89
* 168 3226
s 6832
= 7 6833
imp 6834 89
all 6835
imp 6836 89
* 1 6833
+ 6838 5
= 3333 6839
imp 6840 89
all 6841
imp 6842 89
imp 6843 89
imp 6837 6844
imp 6845 89
imp 6846 5756
imp 6831 6847
all 6848
all 6849
imp 3549 6751
imp 6736 6851
imp 6850 6852
all 6853
* 168 3333
s 6855
= 7 6856
imp 6857 89
all 6858
imp 6859 89
* 1 6856
+ 6861 5
= 3590 6862
imp 6863 89
all 6864
imp 6865 89
imp 6866 89
imp 6860 6867
imp 6868 89
* 168 871
s 6870
= 7 6871
imp 6872 89
all 6873
imp 6874 89
* 1 6871
+ 6876 5
= 2471 6877
imp 6878 89
all 6879
imp 6880 89
imp 6881 89
imp 6875 6882
imp 6883 89
imp 6869 6884
imp 511 6885
all 6886
all 6887
imp 6789 6774
imp 740 6889
imp 6888 6890
all 6891
all 6892
* 168 3590
s 6894
= 7 6895
imp 6896 89
all 6897
imp 6898 89
* 1 6895
+ 6900 5
= 3697 6901
imp 6902 89
all 6903
imp 6904 89
imp 6905 89
imp 6899 6906
imp 6907 89
= 2579 521
imp 6909 89
all 6910
imp 6911 89
imp 6912 89
imp 518 6913
imp 6914 89
imp 6908 6915
imp 511 6916
all 6917
all 6918
= 871 643
imp 6920 89
all 6921
imp 6922 89
imp 6923 89
imp 641 6924
imp 6925 89
imp 6926 6846
imp 740 6927
imp 6919 6928
all 6929
all 6930
all 6931
* 168 3697
s 6933
= 7 6934
imp 6935 89
all 6936
imp 6937 89
* 1 6934
+ 6939 5
= 3873 6940
imp 6941 89
all 6942
imp 6943 89
imp 6944 89
imp 6938 6945
imp 6946 89
imp 6947 528
imp 511 6948
all 6949
all 6950
imp 747 6869
imp 740 6952
imp 6951 6953
all 6954
all 6955
all 6956
all 6957
= 3980 725
imp 6959 89
all 6960
imp 6961 89
imp 6962 89
imp 722 6963
imp 6964 89
imp 6965 528
imp 511 6966
all 6967
all 6968
= 3697 521
imp 6970 89
all 6971
imp 6972 89
imp 6973 89
imp 518 6974
imp 6975 89
imp 747 6976
imp 740 6977
imp 6969 6978
all 6979
all 6980
all 6981
all 6982
all 6983
spec 756 2795 1367
spec 6984 2687 6985
spec 6958 920 6986
spec 6932 913 6987
spec 6893 2904 6988
spec 6854 512 6989
spec 6827 364 6990
mp 6755 6991 1367
+ 3011 1
= 6993 3012
imp 6994 89
all 6995
imp 6996 89
+ 3119 1
= 6998 5
imp 6999 89
all 7000
imp 7001 89
imp 7002 2307
imp 5946 7003
spec 2322 2903 2323
spec 7004 2904 7005
mp 5864 7006 1367
spec 102 2903 1367
mp 6997 7007 7008
mp 3016 6992 7009
mp 5543 7010 1367
mp 5942 6732 7011
* 168 2795
s 7013
= 7 7014
imp 7015 89
all 7016
imp 7017 89
* 1 7014
+ 7019 5
= 2903 7020
imp 7021 89
all 7022
imp 7023 89
imp 7024 89
imp 7018 7025
imp 7026 89
imp 7027 3475
imp 6736 7028
all 7029
all 7030
* 168 2903
s 7032
= 7 7033
imp 7034 89
all 7035
imp 7036 89
* 1 7033
+ 7038 5
= 3011 7039
imp 7040 89
all 7041
imp 7042 89
imp 7043 89
imp 7037 7044
imp 7045 89
imp 7046 3521
imp 6759 7047
all 7048
all 7049
* 2298 913
s 7051
= 7 7052
imp 7053 89
all 7054
imp 7055 89
* 1 7052
+ 7057 5
= 920 7058
imp 7059 89
all 7060
imp 7061 89
imp 7062 89
imp 7056 7063
imp 7064 89
= 7 5963
imp 7066 89
all 7067
imp 7068 89
+ 5968 5
= 2795 7070
imp 7071 89
all 7072
imp 7073 89
imp 7074 89
imp 7069 7075
imp 7076 89
imp 7065 7077
imp 6797 7078
imp 7050 7079
imp 6831 6752
all 7081
all 7082
imp 3475 7027
imp 6736 7084
imp 7083 7085
all 7086
imp 511 6790
all 7088
all 7089
imp 3521 7046
imp 740 7091
imp 7090 7092
all 7093
all 7094
= 871 521
imp 7096 89
all 7097
imp 7098 89
imp 7099 89
imp 518 7100
imp 7101 89
imp 6846 7102
imp 511 7103
all 7104
all 7105
= 878 643
imp 7107 89
all 7108
imp 7109 89
imp 7110 89
imp 641 7111
imp 7112 89
imp 7113 6751
imp 740 7114
imp 7106 7115
all 7116
all 7117
all 7118
imp 6869 528
imp 511 7120
all 7121
all 7122
imp 747 6774
imp 740 7124
imp 7123 7125
all 7126
all 7127
all 7128
all 7129
= 3697 725
imp 7131 89
all 7132
imp 7133 89
imp 7134 89
imp 722 7135
imp 7136 89
imp 7137 528
imp 511 7138
all 7139
all 7140
= 3333 521
imp 7142 89
all 7143
imp 7144 89
imp 7145 89
imp 518 7146
imp 7147 89
imp 747 7148
imp 740 7149
imp 7141 7150
all 7151
all 7152
all 7153
all 7154
all 7155
spec 756 2579 1367
spec 7156 2471 7157
spec 7130 990 7158
spec 7119 723 7159
spec 7095 2904 7160
spec 7087 512 7161
spec 7080 127 7162
mp 7031 7163 1367
mp 3016 7164 7009
mp 5555 7165 1367
mp 5927 7012 7166
* 168 2579
s 7168
= 7 7169
imp 7170 89
all 7171
imp 7172 89
* 1 7169
+ 7174 5
= 2687 7175
imp 7176 89
all 7177
imp 7178 89
imp 7179 89
imp 7173 7180
imp 7181 89
* 168 990
s 7183
= 7 7184
imp 7185 89
all 7186
imp 7187 89
* 1 7184
+ 7189 5
= 913 7190
imp 7191 89
all 7192
imp 7193 89
imp 7194 89
imp 7188 7195
imp 7196 89
imp 7182 7197
imp 6736 7198
all 7199
all 7200
* 168 2687
s 7202
= 7 7203
imp 7204 89
all 7205
imp 7206 89
* 1 7203
+ 7208 5
= 2795 7209
imp 7210 89
all 7211
imp 7212 89
imp 7213 89
imp 7207 7214
imp 7215 89
* 168 913
s 7217
= 7 7218
imp 7219 89
all 7220
imp 7221 89
* 1 7218
+ 7223 5
= 920 7224
imp 7225 89
all 7226
imp 7227 89
imp 7228 89
imp 7222 7229
imp 7230 89
imp 7216 7231
imp 6759 7232
all 7233
all 7234
* 2298 723
s 7236
= 7 7237
imp 7238 89
all 7239
imp 7240 89
* 1 7237
+ 7242 5
= 990 7243
imp 7244 89
all 7245
imp 7246 89
imp 7247 89
imp 7241 7248
imp 7249 89
= 7 5978
imp 7251 89
all 7252
imp 7253 89
+ 5983 5
= 2579 7255
imp 7256 89
all 7257
imp 7258 89
imp 7259 89
imp 7254 7260
imp 7261 89
imp 7250 7262
imp 6797 7263
imp 7235 7264
imp 6831 7028
all 7266
all 7267
imp 7197 7182
imp 6736 7269
imp 7268 7270
all 7271
imp 511 7047
all 7273
all 7274
imp 7231 7216
imp 740 7276
imp 7275 7277
all 7278
all 7279
= 878 521
imp 7281 89
all 7282
imp 7283 89
imp 7284 89
imp 518 7285
imp 7286 89
imp 6751 7287
imp 511 7288
all 7289
all 7290
= 896 643
imp 7292 89
all 7293
imp 7294 89
imp 7295 89
imp 641 7296
imp 7297 89
imp 7298 7027
imp 740 7299
imp 7291 7300
all 7301
all 7302
all 7303
imp 6774 528
imp 511 7305
all 7306
all 7307
imp 747 7046
imp 740 7309
imp 7308 7310
all 7311
all 7312
all 7313
all 7314
= 3333 725
imp 7316 89
all 7317
imp 7318 89
imp 7319 89
imp 722 7320
imp 7321 89
imp 7322 528
imp 511 7323
all 7324
all 7325
= 3119 521
imp 7327 89
all 7328
imp 7329 89
imp 7330 89
imp 518 7331
imp 7332 89
imp 747 7333
imp 740 7334
imp 7326 7335
all 7336
all 7337
all 7338
all 7339
all 7340
spec 756 871 1367
spec 7341 885 7342
spec 7315 690 7343
spec 7304 519 7344
spec 7280 2904 7345
spec 7272 512 7346
spec 7265 112 7347
mp 7201 7348 1367
mp 3016 7349 7009
mp 5570 7350 1367
mp 5915 7167 7351
+ 930 1
= 7353 3012
imp 7354 89
all 7355
imp 7356 89
+ 5992 1
= 7358 3120
imp 7359 89
all 7360
imp 7361 89
* 5992 896
s 7363
= 7 7364
imp 7365 89
all 7366
imp 7367 89
* 1 7364
+ 7369 5
= 903 7370
imp 7371 89
all 7372
imp 7373 89
imp 7374 89
imp 7368 7375
imp 7376 89
= 7 5994
imp 7378 89
all 7379
imp 7380 89
+ 5999 5
= 3011 7382
imp 7383 89
all 7384
imp 7385 89
imp 7386 89
imp 7381 7387
imp 7388 89
imp 7377 7389
imp 7362 7390
imp 6793 7391
spec 6854 876 6989
spec 7392 17 7393
mp 6755 7394 1367
= 7358 6
imp 7396 89
all 7397
imp 7398 89
imp 2307 7399
spec 175 876 1367
spec 7400 2903 7401
mp 5864 7402 1367
mp 7357 7395 7403
mp 5582 7404 1367
mp 5903 7352 7405
* 5992 913
s 7407
= 7 7408
imp 7409 89
all 7410
imp 7411 89
* 1 7408
+ 7413 5
= 920 7414
imp 7415 89
all 7416
imp 7417 89
imp 7418 89
imp 7412 7419
imp 7420 89
= 7 6009
imp 7422 89
all 7423
imp 7424 89
+ 6014 5
= 2795 7426
imp 7427 89
all 7428
imp 7429 89
imp 7430 89
imp 7425 7431
imp 7432 89
imp 7421 7433
imp 7362 7434
imp 7050 7435
spec 7087 876 7161
spec 7436 5 7437
mp 7031 7438 1367
mp 7357 7439 7403
mp 5594 7440 1367
mp 5888 7406 7441
* 5992 723
s 7443
= 7 7444
imp 7445 89
all 7446
imp 7447 89
* 1 7444
+ 7449 5
= 990 7450
imp 7451 89
all 7452
imp 7453 89
imp 7454 89
imp 7448 7455
imp 7456 89
imp 7457 6037
imp 7362 7458
imp 7235 7459
spec 7272 876 7346
spec 7460 1 7461
mp 7201 7462 1367
mp 7357 7463 7403
mp 5609 7464 1367
mp 5876 7442 7465
intro 7466
+ 519 1
= 7468 3011
imp 7469 89
all 7470
imp 7471 89
+ 690 1
= 7473 5
imp 7474 89
all 7475
imp 7476 89
= 519 1
imp 7478 89
imp 7479 2307
imp 7477 7480
spec 210 512 1367
spec 7481 2903 7482
= 2299 6
imp 7484 89
all 7485
imp 7486 89
imp 7487 7477
spec 252 512 1367
spec 7488 2903 7489
mp 3016 7490 1367
mp 7472 7483 7491
mp 5860 7492 1367
mp 5864 7467 7493
mp 810 1367 7494
intro 7495
* 878 878
* 903 903
* 760 7498
+ 7497 7499
* 759 7500
= 1 5
* 885 885
* 760 7497
+ 7503 7504
* 759 7505
s 7506
+ 7507 1
= 7508 5596
imp 7509 89
all 7510
imp 7511 89
+ 5601 7506
= 723 7513
imp 7514 89
all 7515
imp 7516 89
imp 7517 89
imp 7512 7518
imp 7519 89
= 169 7444
imp 7521 89
all 7522
imp 7523 89
+ 7449 17
= 990 7525
imp 7526 89
all 7527
imp 7528 89
imp 7529 89
imp 7524 7530
imp 7531 89
imp 7457 104
imp 7532 7533
* 6105 990
s 7535
= 169 7536
imp 7537 89
all 7538
imp 7539 89
* 1 7536
+ 7541 17
= 913 7542
imp 7543 89
all 7544
imp 7545 89
imp 7546 89
imp 7540 7547
imp 7548 89
= 7 7536
imp 7550 89
all 7551
imp 7552 89
+ 7541 5
= 913 7554
imp 7555 89
all 7556
imp 7557 89
imp 7558 89
imp 7553 7559
imp 7560 89
imp 7561 104
imp 7549 7562
all 7563
* 283 913
s 7565
= 169 7566
imp 7567 89
all 7568
imp 7569 89
* 1 7566
+ 7571 17
= 920 7572
imp 7573 89
all 7574
imp 7575 89
imp 7576 89
imp 7570 7577
imp 7578 89
= 7 7566
imp 7580 89
all 7581
imp 7582 89
+ 7571 5
= 920 7584
imp 7585 89
all 7586
imp 7587 89
imp 7588 89
imp 7583 7589
imp 7590 89
imp 7591 104
imp 7579 7592
all 7593
all 7594
= 896 462
imp 7596 89
all 7597
imp 7598 89
imp 7599 89
imp 460 7600
imp 7601 89
= 896 617
imp 7603 89
all 7604
imp 7605 89
imp 7606 89
imp 616 7607
imp 7608 89
imp 7609 104
imp 7602 7610
all 7611
all 7612
all 7613
spec 630 690 1367
spec 7614 519 7615
spec 7595 876 7616
spec 7564 1 7617
spec 7534 7501 7618
mp 5609 7619 1367
* 871 871
* 760 7503
+ 7621 7622
* 759 7623
s 7624
+ 7625 1
s 6
* 7627 723
s 7628
= 7626 7629
imp 7630 89
all 7631
imp 7632 89
* 1 7629
+ 7634 7624
= 990 7635
imp 7636 89
all 7637
imp 7638 89
imp 7639 89
imp 7633 7640
imp 7641 89
= 1 519
refl 512
law 7644
subst 7643 512 2903 1367 7645
subst 7642 2903 512 7646 1367
mp 7520 7620 7647
refl 1
law 7649
subst 7502 1 7501 7648 7650
= 1 6040
+ 7506 759
= 7653 788
imp 7654 89
imp 7652 7655
imp 7656 89
imp 7657 89
imp 6038 7658
imp 7659 89
* 878 903
* 759 7661
= 1 17
* 885 878
* 759 7664
s 7665
+ 7666 1
= 7667 5161
imp 7668 89
all 7669
imp 7670 89
+ 5166 7665
= 913 7672
imp 7673 89
all 7674
imp 7675 89
imp 7676 89
imp 7671 7677
imp 7678 89
= 665 7408
imp 7680 89
all 7681
imp 7682 89
+ 7413 112
= 920 7684
imp 7685 89
all 7686
imp 7687 89
imp 7688 89
imp 7683 7689
imp 7690 89
= 17 1
imp 7421 7692
imp 7691 7693
* 6105 920
s 7695
= 169 7696
imp 7697 89
all 7698
imp 7699 89
* 1 7696
+ 7701 17
= 896 7702
imp 7703 89
all 7704
imp 7705 89
imp 7706 89
imp 7700 7707
imp 7708 89
= 7 7696
imp 7710 89
all 7711
imp 7712 89
+ 7701 5
= 896 7714
imp 7715 89
all 7716
imp 7717 89
imp 7718 89
imp 7713 7719
imp 7720 89
imp 7721 104
imp 7709 7722
all 7723
* 283 896
s 7725
= 169 7726
imp 7727 89
all 7728
imp 7729 89
* 1 7726
+ 7731 17
= 903 7732
imp 7733 89
all 7734
imp 7735 89
imp 7736 89
imp 7730 7737
imp 7738 89
= 7 7726
imp 7740 89
all 7741
imp 7742 89
+ 7731 5
= 903 7744
imp 7745 89
all 7746
imp 7747 89
imp 7748 89
imp 7743 7749
imp 7750 89
imp 7751 104
imp 7739 7752
all 7753
all 7754
= 878 462
imp 7756 89
all 7757
imp 7758 89
imp 7759 89
imp 460 7760
imp 7761 89
= 878 617
imp 7763 89
all 7764
imp 7765 89
imp 7766 89
imp 616 7767
imp 7768 89
imp 7769 104
imp 7762 7770
all 7771
all 7772
all 7773
spec 630 990 1367
spec 7774 723 7775
spec 7755 876 7776
spec 7724 5 7777
spec 7694 7662 7778
mp 5594 7779 1367
* 871 885
* 759 7781
s 7782
+ 7783 1
* 7627 913
s 7785
= 7784 7786
imp 7787 89
all 7788
imp 7789 89
* 1 7786
+ 7791 7782
= 920 7792
imp 7793 89
all 7794
imp 7795 89
imp 7796 89
imp 7790 7797
imp 7798 89
subst 7799 2903 512 7646 1367
mp 7679 7780 7800
refl 5
law 7802
subst 7663 5 7662 7801 7803
= 1 4157
= 7665 6040
imp 7806 7655
imp 7807 89
imp 7808 89
imp 7805 7809
imp 7810 89
= 1 112
s 7505
+ 7813 1
= 7814 5146
imp 7815 89
all 7816
imp 7817 89
+ 5151 7505
= 896 7819
imp 7820 89
all 7821
imp 7822 89
imp 7823 89
imp 7818 7824
imp 7825 89
= 562 7364
imp 7827 89
all 7828
imp 7829 89
+ 7369 127
= 903 7831
imp 7832 89
all 7833
imp 7834 89
imp 7835 89
imp 7830 7836
imp 7837 89
= 112 1
imp 7377 7839
imp 7838 7840
* 6105 903
s 7842
= 169 7843
imp 7844 89
all 7845
imp 7846 89
* 1 7843
+ 7848 17
= 878 7849
imp 7850 89
all 7851
imp 7852 89
imp 7853 89
imp 7847 7854
imp 7855 89
= 7 7843
imp 7857 89
all 7858
imp 7859 89
+ 7848 5
= 878 7861
imp 7862 89
all 7863
imp 7864 89
imp 7865 89
imp 7860 7866
imp 7867 89
imp 7868 104
imp 7856 7869
all 7870
* 283 878
s 7872
= 169 7873
imp 7874 89
all 7875
imp 7876 89
* 1 7873
+ 7878 17
= 885 7879
imp 7880 89
all 7881
imp 7882 89
imp 7883 89
imp 7877 7884
imp 7885 89
= 7 7873
imp 7887 89
all 7888
imp 7889 89
+ 7878 5
= 885 7891
imp 7892 89
all 7893
imp 7894 89
imp 7895 89
imp 7890 7896
imp 7897 89
imp 7898 104
imp 7886 7899
all 7900
all 7901
= 871 462
imp 7903 89
all 7904
imp 7905 89
imp 7906 89
imp 460 7907
imp 7908 89
= 871 617
imp 7910 89
all 7911
imp 7912 89
imp 7913 89
imp 616 7914
imp 7915 89
imp 7916 104
imp 7909 7917
all 7918
all 7919
all 7920
spec 630 920 1367
spec 7921 913 7922
spec 7902 876 7923
spec 7871 17 7924
spec 7841 7500 7925
mp 5582 7926 1367
s 7623
+ 7928 1
* 7627 896
s 7930
= 7929 7931
imp 7932 89
all 7933
imp 7934 89
* 1 7931
+ 7936 7623
= 903 7937
imp 7938 89
all 7939
imp 7940 89
imp 7941 89
imp 7935 7942
imp 7943 89
subst 7944 2903 512 7646 1367
mp 7826 7927 7945
refl 17
law 7947
subst 7812 17 7500 7946 7948
= 7505 4157
= 7653 775
imp 7951 89
imp 7806 7952
imp 7953 89
imp 7954 89
imp 7950 7955
imp 7956 89
= 1 127
+ 2809 1
= 7959 5557
imp 7960 89
all 7961
imp 7962 89
+ 5562 903
= 723 7964
imp 7965 89
all 7966
imp 7967 89
imp 7968 89
imp 7963 7969
imp 7970 89
= 895 7237
imp 7972 89
all 7973
imp 7974 89
+ 7242 364
= 990 7976
imp 7977 89
all 7978
imp 7979 89
imp 7980 89
imp 7975 7981
imp 7982 89
= 127 1
imp 7250 7984
imp 7983 7985
* 2310 990
s 7987
= 169 7988
imp 7989 89
all 7990
imp 7991 89
* 1 7988
+ 7993 17
= 913 7994
imp 7995 89
all 7996
imp 7997 89
imp 7998 89
imp 7992 7999
imp 8000 89
= 7 7988
imp 8002 89
all 8003
imp 8004 89
+ 7993 5
= 913 8006
imp 8007 89
all 8008
imp 8009 89
imp 8010 89
imp 8005 8011
imp 8012 89
imp 8013 104
imp 8001 8014
all 8015
spec 7595 512 7616
spec 8016 112 8017
spec 7986 896 8018
mp 5570 8019 1367
+ 2917 1
* 6 723
s 8022
= 8021 8023
imp 8024 89
all 8025
imp 8026 89
* 1 8023
+ 8028 878
= 990 8029
imp 8030 89
all 8031
imp 8032 89
imp 8033 89
imp 8027 8034
imp 8035 89
* 3012 871
s 8037
= 7959 8038
imp 8039 89
all 8040
imp 8041 89
* 1 8038
+ 8043 903
= 2471 8044
imp 8045 89
all 8046
imp 8047 89
imp 8048 89
imp 8042 8049
imp 8050 89
+ 3012 1
= 8052 3012
imp 8053 89
all 8054
imp 8055 89
+ 3120 1
= 8057 3120
imp 8058 89
all 8059
imp 8060 89
* 3120 2471
s 8062
= 7 8063
imp 8064 89
all 8065
imp 8066 89
* 1 8063
+ 8068 5
= 2579 8069
imp 8070 89
all 8071
imp 8072 89
imp 8073 89
imp 8067 8074
imp 8075 89
* 3120 723
s 8077
= 7 8078
imp 8079 89
all 8080
imp 8081 89
* 1 8078
+ 8083 5
= 990 8084
imp 8085 89
all 8086
imp 8087 89
imp 8088 89
imp 8082 8089
imp 8090 89
imp 8076 8091
imp 8061 8092
spec 7200 2903 1367
spec 8093 896 8094
spec 92 2904 1367
mp 8056 8095 8096
mp 8051 8097 1367
subst 8036 2903 512 7646 8098
mp 7971 8020 8099
refl 112
law 8101
subst 7958 112 896 8100 8102
* 760 775
+ 4155 8104
= 7505 8105
* 512 1
* 759 8107
= 7665 8108
= 7653 7498
imp 8110 89
imp 8109 8111
imp 8112 89
imp 8113 89
imp 8106 8114
imp 8115 89
= 1 364
= 8021 5119
imp 8118 89
all 8119
imp 8120 89
+ 5124 878
= 913 8122
imp 8123 89
all 8124
imp 8125 89
imp 8126 89
imp 8121 8127
imp 8128 89
= 877 7052
imp 8130 89
all 8131
imp 8132 89
+ 7057 512
= 920 8134
imp 8135 89
all 8136
imp 8137 89
imp 8138 89
imp 8133 8139
imp 8140 89
= 364 1
imp 7065 8142
imp 8141 8143
* 2310 920
s 8145
= 169 8146
imp 8147 89
all 8148
imp 8149 89
* 1 8146
+ 8151 17
= 896 8152
imp 8153 89
all 8154
imp 8155 89
imp 8156 89
imp 8150 8157
imp 8158 89
= 7 8146
imp 8160 89
all 8161
imp 8162 89
+ 8151 5
= 896 8164
imp 8165 89
all 8166
imp 8167 89
imp 8168 89
imp 8163 8169
imp 8170 89
imp 8171 104
imp 8159 8172
all 8173
spec 7755 512 7776
spec 8174 127 8175
spec 8144 903 8176
mp 5555 8177 1367
+ 3025 1
* 6 913
s 8180
= 8179 8181
imp 8182 89
all 8183
imp 8184 89
* 1 8181
+ 8186 885
= 920 8187
imp 8188 89
all 8189
imp 8190 89
imp 8191 89
imp 8185 8192
imp 8193 89
* 3012 2579
s 8195
= 8021 8196
imp 8197 89
all 8198
imp 8199 89
* 1 8196
+ 8201 878
= 2687 8202
imp 8203 89
all 8204
imp 8205 89
imp 8206 89
imp 8200 8207
imp 8208 89
* 3120 2687
s 8210
= 7 8211
imp 8212 89
all 8213
imp 8214 89
* 1 8211
+ 8216 5
= 2795 8217
imp 8218 89
all 8219
imp 8220 89
imp 8221 89
imp 8215 8222
imp 8223 89
* 3120 913
s 8225
= 7 8226
imp 8227 89
all 8228
imp 8229 89
* 1 8226
+ 8231 5
= 920 8232
imp 8233 89
all 8234
imp 8235 89
imp 8236 89
imp 8230 8237
imp 8238 89
imp 8224 8239
imp 8061 8240
spec 7030 2903 1367
spec 8241 903 8242
mp 8056 8243 8096
mp 8209 8244 1367
subst 8194 2903 512 7646 8245
mp 8129 8178 8246
refl 127
law 8248
subst 8117 127 903 8247 8249
+ 775 7504
= 7505 8251
* 1 878
* 759 8253
= 7665 8254
imp 8255 8111
imp 8256 89
imp 8257 89
imp 8252 8258
imp 8259 89
= 1 512
= 8179 5104
imp 8262 89
all 8263
imp 8264 89
+ 5109 885
= 896 8266
imp 8267 89
all 8268
imp 8269 89
imp 8270 89
imp 8265 8271
imp 8272 89
= 870 6799
imp 8274 89
all 8275
imp 8276 89
+ 6804 519
= 903 8278
imp 8279 89
all 8280
imp 8281 89
imp 8282 89
imp 8277 8283
imp 8284 89
= 512 1
imp 6812 8286
imp 8285 8287
* 2310 903
s 8289
= 169 8290
imp 8291 89
all 8292
imp 8293 89
* 1 8290
+ 8295 17
= 878 8296
imp 8297 89
all 8298
imp 8299 89
imp 8300 89
imp 8294 8301
imp 8302 89
= 7 8290
imp 8304 89
all 8305
imp 8306 89
+ 8295 5
= 878 8308
imp 8309 89
all 8310
imp 8311 89
imp 8312 89
imp 8307 8313
imp 8314 89
imp 8315 104
imp 8303 8316
all 8317
spec 7902 512 7923
spec 8318 364 8319
spec 8288 878 8320
mp 5543 8321 1367
+ 1085 1
* 6 896
s 8324
= 8323 8325
imp 8326 89
all 8327
imp 8328 89
* 1 8325
+ 8330 871
= 903 8331
imp 8332 89
all 8333
imp 8334 89
imp 8335 89
imp 8329 8336
imp 8337 89
* 3012 2795
s 8339
= 8179 8340
imp 8341 89
all 8342
imp 8343 89
* 1 8340
+ 8345 885
= 2903 8346
imp 8347 89
all 8348
imp 8349 89
imp 8350 89
imp 8344 8351
imp 8352 89
* 3120 2903
s 8354
= 7 8355
imp 8356 89
all 8357
imp 8358 89
* 1 8355
+ 8360 5
= 3011 8361
imp 8362 89
all 8363
imp 8364 89
imp 8365 89
imp 8359 8366
imp 8367 89
* 3120 896
s 8369
= 7 8370
imp 8371 89
all 8372
imp 8373 89
* 1 8370
+ 8375 5
= 903 8376
imp 8377 89
all 8378
imp 8379 89
imp 8380 89
imp 8374 8381
imp 8382 89
imp 8368 8383
imp 8061 8384
spec 6754 2903 1367
spec 8385 878 8386
mp 8056 8387 8096
mp 8353 8388 1367
subst 8338 2903 512 7646 8389
mp 8273 8322 8390
refl 364
law 8392
subst 8261 364 878 8391 8393
+ 51 7499
= 7497 8395
* 759 878
= 896 8397
imp 8398 89
imp 8396 8399
imp 8400 89
+ 51 7504
= 7503 8402
* 759 885
= 1 8404
imp 8405 89
imp 8403 8406
imp 8407 89
= 7505 7505
= 7665 7665
imp 8410 7952
imp 8411 89
imp 8412 89
imp 8409 8413
imp 8414 89
imp 8408 8415
= 7621 762
* 759 871
= 1 8418
imp 8419 89
imp 8417 8420
imp 8421 89
+ 7621 761
= 8423 8423
* 871 5
* 759 8425
= 8426 8426
* 759 8423
+ 8428 759
= 8429 775
imp 8430 89
imp 8427 8431
imp 8432 89
imp 8433 89
imp 8424 8434
imp 8435 89
imp 8422 8436
all 8437
spec 785 878 1367
spec 8438 903 8439
spec 8416 896 8440
mp 8401 8441 1367
subst 8260 878 364 8394 8442
subst 8116 903 127 8250 8443
subst 7957 896 112 8103 8444
subst 7811 7500 17 7949 8445
subst 7660 7662 5 7804 8446
subst 6048 7501 1 7651 8447
mp 810 1367 8448
intro 8449
mp 5860 7496 8450
intro 8451
dne 8452
intro 8453
intro 8454
intro 8455
intro 8456
intro 8457
intro 8458
intro 8459
gen 8460
gen 8461
gen 8462
gen 8463
gen 8464
gen 8465
gen 8466
mp 5623 1367 8467
mp 5640 1367 1367
mp 5657 1367 1367
mp 4108 1367 1367
= 5278 5278
= 5492 5492
+ 5663 759
= 8474 4155
imp 8475 89
imp 8473 8476
imp 8477 89
imp 8478 89
imp 8472 8479
imp 8480 89
+ 51 5277
= 4088 8482
* 759 690
= 512 8484
imp 8485 89
imp 8483 8486
imp 8487 89
+ 51 4089
= 4087 8489
* 759 723
= 519 8491
imp 8492 89
imp 8490 8493
imp 8494 89
= 4090 4090
= 5458 5458
= 802 5276
imp 8498 89
imp 8497 8499
imp 8500 89
imp 8501 89
imp 8496 8502
imp 8503 89
imp 8504 5466
imp 8495 8505
+ 51 5240
= 5190 8507
* 759 990
= 690 8509
imp 8510 89
imp 8508 8511
imp 8512 89
= 5241 5241
= 5 5426
= 802 4088
imp 8516 89
imp 8515 8517
imp 8518 89
imp 8519 89
imp 8514 8520
imp 8521 89
imp 8522 5248
imp 8513 8523
all 8524
+ 51 5191
= 5189 8526
* 759 913
= 723 8528
imp 8529 89
imp 8527 8530
imp 8531 89
= 17 5192
* 913 990
* 759 8534
= 5 8535
= 802 4087
imp 8537 89
imp 8536 8538
imp 8539 89
imp 8540 89
imp 8533 8541
imp 8542 89
imp 8543 768
imp 8532 8544
all 8545
all 8546
* 920 920
* 760 5189
+ 51 8549
= 8548 8550
* 759 920
= 112 8552
imp 8553 89
imp 8551 8554
imp 8555 89
+ 8548 8549
= 17 8557
* 920 913
* 759 8559
= 5 8560
imp 8561 805
imp 8562 89
imp 8563 89
imp 8558 8564
imp 8565 89
imp 8566 768
imp 8556 8567
all 8568
all 8569
all 8570
* 896 896
= 8572 790
* 759 896
= 112 8574
imp 8575 89
imp 8573 8576
imp 8577 89
+ 8572 789
= 17 8579
* 896 127
* 759 8581
= 5 8582
imp 8583 805
imp 8584 89
imp 8585 89
imp 8580 8586
imp 8587 89
imp 8588 768
imp 8578 8589
all 8590
all 8591
all 8592
all 8593
spec 817 690 1367
spec 8594 519 8595
spec 8571 512 8596
spec 8547 5278 8597
spec 8525 5492 8598
spec 8506 5663 8599
mp 8488 8600 1367
= 1 8491
imp 8602 89
imp 8490 8603
imp 8604 89
+ 4091 759
= 8606 775
imp 8607 89
imp 8497 8608
imp 8609 89
imp 8610 89
imp 8496 8611
imp 8612 89
imp 8605 8613
= 5190 762
= 1 8509
imp 8616 89
imp 8615 8617
imp 8618 89
+ 5190 761
= 8620 8620
* 990 5
* 759 8622
= 8623 8623
* 759 8620
+ 8625 759
= 8626 775
imp 8627 89
imp 8624 8628
imp 8629 89
imp 8630 89
imp 8621 8631
imp 8632 89
imp 8619 8633
all 8634
spec 785 690 1367
spec 8635 519 8636
spec 8614 512 8637
mp 8488 8638 1367
mp 8481 8601 8639
mp 5667 8471 8640
intro 8641
mp 5670 8470 8642
intro 8643
mp 5673 8469 8644
intro 8645
mp 5676 8468 8646
intro 8647
mp 5679 5858 8648
intro 8649
mp 5682 5815 8650
intro 8651
mp 5685 5765 8652
intro 8653
mp 5688 5689 8654
intro 8655
mp 5490 5493 8656
intro 8657
mp 5275 5279 8658
intro 8659
mp 3421 5048 8660
intro 8661
mp 5046 5047 8662
intro 8663
mp 4851 4852 8664
intro 8665
mp 4697 4698 8666
intro 8667
mp 4560 4561 8668
intro 8669
mp 4452 4453 8670
intro 8671
intro 8672
mp 4115 1367 1367
intro 8674
intro 8675
mp 4117 1367 8676
intro 8677
dne 8678
mp 4115 8673 8679
intro 8680
intro 8471
intro 8682
mp 4117 1367 8683
intro 8684
dne 8685
mp 4108 8681 8686
intro 8687
mp 4118 8688 1367
mp 4374 1367 8689
intro 8690
gen 8691
mp 4120 1367 8692
intro 8693
dne 8694
mp 4267 1367 8695
intro 8696
gen 8697
mp 4123 4160 8698
intro 8699
dne 8700
intro 8701
mp 3829 1367 1367
intro 8703
intro 8704
mp 3831 1367 8705
intro 8706
dne 8707
mp 3829 8702 8708
intro 8709
mp 3822 1367 1367
intro 8711
intro 8712
mp 3831 1367 8713
intro 8714
dne 8715
mp 3822 8710 8716
intro 8717
mp 3832 8718 1367
mp 4086 1367 8719
intro 8720
gen 8721
mp 3834 1367 8722
intro 8723
dne 8724
mp 3979 1367 8725
intro 8726
gen 8727
mp 3837 3872 8728
intro 8729
dne 8730
intro 8731
mp 3479 1367 1367
intro 8733
intro 8734
mp 3481 1367 8735
intro 8736
dne 8737
mp 3479 8732 8738
intro 8739
mp 3456 1367 1367
intro 8741
intro 8742
mp 3481 1367 8743
intro 8744
dne 8745
mp 3456 8740 8746
intro 8747
mp 3482 8748 1367
mp 3803 1367 8749
intro 8750
gen 8751
mp 3484 1367 8752
intro 8753
dne 8754
mp 3696 1367 8755
intro 8756
gen 8757
mp 3487 3589 8758
intro 8759
dne 8760
intro 8761
mp 768 1367 1367
intro 8763
intro 8764
mp 1038 1367 8765
intro 8766
dne 8767
mp 768 8762 8768
intro 8769
mp 1036 1367 1367
intro 8771
intro 8772
mp 1038 1367 8773
intro 8774
dne 8775
mp 1036 8770 8776
intro 8777
mp 1039 1367 1367
intro 8779
intro 8780
mp 1041 1367 8781
intro 8782
dne 8783
mp 1039 8778 8784
intro 8785
mp 1021 1367 1367
intro 8787
intro 8788
mp 1041 1367 8789
intro 8790
dne 8791
mp 1021 8786 8792
intro 8793
mp 1042 1367 1367
intro 8795
intro 8796
mp 1044 1367 8797
intro 8798
dne 8799
mp 1042 8794 8800
intro 8801
mp 1006 1367 1367
intro 8803
intro 8804
mp 1044 1367 8805
intro 8806
dne 8807
mp 1006 8802 8808
intro 8809
mp 1045 1367 1367
intro 8811
intro 8812
mp 1047 1367 8813
intro 8814
dne 8815
mp 1045 8810 8816
intro 8817
mp 989 1367 1367
intro 8819
intro 8820
mp 1047 1367 8821
intro 8822
dne 8823
mp 989 8818 8824
intro 8825
mp 1048 1367 1367
intro 8827
intro 8828
mp 1050 1367 8829
intro 8830
dne 8831
mp 1048 8826 8832
intro 8833
mp 868 1367 1367
intro 8835
intro 8836
mp 1050 1367 8837
intro 8838
dne 8839
mp 868 8834 8840
intro 8841
mp 1051 1367 1367
intro 8843
intro 8844
mp 1053 1367 8845
intro 8846
dne 8847
mp 1051 8842 8848
intro 8849
mp 850 1367 1367
intro 8851
intro 8852
mp 1053 1367 8853
intro 8854
dne 8855
mp 850 8850 8856
intro 8857
mp 1054 1367 1367
intro 8859
intro 8860
mp 1056 1367 8861
intro 8862
dne 8863
mp 1054 8858 8864
intro 8865
mp 834 1367 1367
intro 8867
intro 8868
mp 1056 1367 8869
intro 8870
dne 8871
mp 834 8866 8872
intro 8873
mp 1057 8874 1367
mp 3439 1367 8875
intro 8876
gen 8877
mp 1059 1367 8878
intro 8879
dne 8880
mp 3332 1367 8881
intro 8882
gen 8883
mp 1062 1367 8884
intro 8885
dne 8886
mp 3225 1367 8887
intro 8888
gen 8889
mp 1065 1367 8890
intro 8891
dne 8892
mp 3118 1367 8893
intro 8894
gen 8895
mp 1068 1367 8896
intro 8897
dne 8898
mp 3010 1367 8899
intro 8900
gen 8901
mp 1071 1367 8902
intro 8903
dne 8904
mp 2902 1367 8905
intro 8906
gen 8907
mp 1074 1367 8908
intro 8909
dne 8910
mp 2794 1367 8911
intro 8912
gen 8913
mp 1077 1367 8914
intro 8915
dne 8916
mp 2686 1367 8917
intro 8918
gen 8919
mp 1080 1367 8920
intro 8921
dne 8922
mp 2578 1367 8923
intro 8924
gen 8925
mp 1083 1367 8926
intro 8927
dne 8928
intro 8929
gen 8930
mp 1192 2470 8931
intro 8932
= 803 1
* 797 797
* 4157 4157
= 8936 1
+ 790 789
* 8938 8938
+ 51 4156
+ 8940 4156
* 8941 8941
= 8942 1
* 790 789
* 851 8944
+ 51 8945
* 8940 4156
* 851 8947
+ 51 8948
= 8949 1
* 787 789
* 851 8951
+ 51 8952
* 4155 4156
* 851 8954
+ 51 8955
= 8956 1
* 800 800
* 760 8958
+ 51 8959
* 6040 6040
* 760 8961
+ 51 8962
+ 51 8104
= 8963 8964
subst 7663 5 800 1367 7803
refl 8960
law 8967
subst 8965 800 5 8966 8968
* 127 787
* 127 8970
+ 8971 8971
+ 8971 8972
+ 8971 8973
+ 8971 8974
+ 8971 8975
+ 8971 8976
+ 8971 8977
+ 8971 8978
+ 8971 8979
+ 8971 8980
+ 8971 8981
+ 51 8982
= 1 8963
= 8963 216
= 8962 1
* 1925 8974
* 364 4155
* 364 8988
+ 8989 8989
+ 8989 8990
+ 8989 8991
* 1925 8992
= 8993 1
+ 8974 8978
+ 8989 8992
+ 8989 8996
+ 8989 8997
+ 8989 8998
+ 8992 8999
= 9000 1
+ 8973 8978
+ 8971 9002
+ 8991 8999
+ 8989 9004
+ 8989 1
= 9005 9006
= 9004 1
+ 8972 8978
+ 8971 9009
+ 8990 8999
+ 8989 9011
= 9012 9006
+ 8990 1
+ 8989 9006
= 9014 9015
* 512 5276
* 512 9017
+ 9018 5
+ 9019 1
+ 9018 8
= 9020 9021
all 9022
spec 23 8971 1367
spec 9023 8971 9024
spec 9016 8978 9025
refl 9010
law 9027
subst 9013 9009 8980 9026 9028
+ 8991 1
+ 8989 9014
= 9030 9031
spec 9023 8972 9024
spec 9032 8978 9033
subst 9008 9010 8981 9029 9034
refl 9003
law 9036
subst 9007 9002 8981 9035 9037
+ 8992 1
+ 8989 9030
= 9039 9040
spec 9023 8973 9024
spec 9041 8978 9042
subst 9001 9003 8982 9038 9043
* 51 8974
* 1924 8974
+ 9045 9046
* 51 8992
* 1924 8992
+ 9048 9049
= 9050 1
+ 8974 9046
+ 8992 9049
= 9053 9039
= 9049 1
+ 8974 8974
+ 8992 8992
= 9057 1
+ 8973 8974
+ 8971 9059
+ 8991 8992
+ 8989 9061
= 9062 9006
= 9061 1
+ 8972 8974
+ 8971 9065
+ 8990 8992
+ 8989 9067
= 9068 9006
spec 9016 8974 9025
refl 9066
law 9071
subst 9069 9065 8976 9070 9072
spec 9032 8974 9033
subst 9064 9066 8977 9073 9074
refl 9060
law 9076
subst 9063 9059 8977 9075 9077
spec 9041 8974 9042
subst 9058 9060 8978 9078 9079
+ 9045 9045
+ 9048 9048
= 9082 1
+ 8974 9045
+ 8992 9048
= 9085 9039
= 9048 1
* 51 8971
* 51 8973
+ 9088 9089
* 51 8989
* 51 8991
+ 9091 9092
= 9093 1
+ 8971 9089
+ 8989 9092
= 9096 9006
= 9092 1
* 51 8972
+ 9088 9099
* 51 8990
+ 9091 9101
= 9102 1
+ 8971 9099
+ 8989 9101
= 9105 9006
= 9101 1
+ 9088 9088
+ 9091 9091
= 9109 1
+ 8971 9088
+ 8989 9091
= 9112 9006
spec 56 8971 1367
refl 9111
law 9115
subst 9113 9088 8971 9114 9116
+ 1 9091
= 9109 9118
refl 9108
law 9120
subst 9119 9088 8971 9114 9121
subst 9110 9111 8972 9117 9122
* 51 9006
+ 9091 55
= 9124 9125
spec 1982 8971 1983
spec 9126 8971 9127
subst 9107 9108 8972 9123 9128
refl 9104
law 9130
subst 9106 9099 8972 9129 9131
+ 1 9101
= 9102 9133
refl 9100
law 9135
subst 9134 9088 8971 9114 9136
subst 9103 9104 8973 9132 9137
spec 9126 8972 9127
subst 9098 9100 8973 9138 9139
refl 9095
law 9141
subst 9097 9089 8973 9140 9142
+ 1 9092
= 9093 9144
refl 9090
law 9146
subst 9145 9088 8971 9114 9147
subst 9094 9095 8974 9143 9148
spec 9126 8973 9127
subst 9087 9090 8974 9149 9150
refl 9084
law 9152
subst 9086 9045 8974 9151 9153
+ 1 9048
= 9082 9155
refl 9081
law 9157
subst 9156 9045 8974 9151 9158
subst 9083 9084 9056 9154 9159
spec 2361 8974 2367
subst 9055 9081 9056 9160 9161
subst 9055 9056 8978 9080 9162
refl 9052
law 9164
subst 9054 9046 8978 9163 9165
+ 1 9049
= 9050 9167
refl 9047
law 9169
subst 9168 9045 8974 9151 9170
subst 9051 9052 8995 9166 9171
spec 2381 8974 2382
subst 8994 9047 8995 9172 9173
subst 8994 8995 8982 9044 9174
* 1925 8958
* 1925 8961
= 9177 2379
= 8961 1
* 127 364
+ 9180 9180
* 9181 9181
* 364 512
+ 9183 9183
* 9184 9184
= 9185 1
+ 8972 8972
spec 9016 8972 9025
* 9180 9181
+ 9189 9189
* 9183 9184
+ 9191 9191
= 9192 1
+ 8972 9189
+ 8990 9191
= 9195 9014
= 9191 1
* 9180 9180
+ 9198 9198
* 9183 9183
+ 9200 9200
= 9201 1
+ 8971 9198
+ 8989 9200
= 9204 9006
= 9200 1
* 364 9180
* 127 9207
* 512 9183
* 364 9209
* 364 1
= 9210 9211
= 9209 1
* 9180 364
* 9183 1
* 364 8107
= 9215 9216
* 512 5
* 9218 1
* 512 59
= 9219 9220
all 9221
spec 86 127 1367
spec 9222 364 9223
spec 9217 364 9224
* 799 364
* 6039 512
* 1 512
= 9227 9228
= 8107 9228
spec 66 364 1367
spec 9230 127 9231
refl 9226
law 9233
subst 9229 799 9180 9232 9234
= 1 9227
* 6039 1
* 512 9211
= 9237 9238
* 519 5
* 9240 1
* 519 59
= 9241 9242
all 9243
spec 86 364 1367
spec 9244 127 9245
spec 9239 364 9246
subst 9236 9226 9207 9247 9234
subst 9213 9226 9214 9235 9248
subst 9213 9214 8970 9225 9249
refl 9208
law 9251
subst 9212 9207 8970 9250 9252
spec 9217 9180 9224
subst 9206 9208 8971 9253 9254
refl 9203
law 9256
subst 9205 9198 8971 9255 9257
+ 1 9200
= 9201 9259
refl 9199
law 9261
subst 9260 9198 8971 9255 9262
subst 9202 9203 8972 9258 9263
+ 9183 1
* 9183 9265
+ 9200 9215
= 9266 9267
* 512 519
* 9269 8
* 9269 5
* 9269 1
+ 9271 9272
= 9270 9273
all 9274
spec 74 9180 1367
spec 9275 9180 9276
spec 9268 9180 9277
subst 9197 9199 8972 9264 9278
refl 9194
law 9280
subst 9196 9189 8972 9279 9281
+ 1 9191
= 9192 9283
refl 9190
law 9285
subst 9284 9189 8972 9279 9286
subst 9193 9194 9187 9282 9287
* 9184 1
+ 9215 9215
= 9289 9290
+ 9269 5
* 9292 1
+ 9272 59
= 9293 9294
all 9295
spec 80 9180 1367
spec 9296 9180 9297
spec 9291 9181 9298
subst 9186 9190 9187 9288 9299
subst 9186 9187 8974 9188 9300
* 9181 800
* 9184 6040
= 9303 9289
= 6040 1
* 1924 9180
* 1924 9183
= 9307 1
* 51 9180
+ 9309 9309
* 51 9183
+ 9311 9311
= 9312 1
+ 9180 9309
+ 9183 9311
= 9315 9265
spec 56 9180 1367
refl 9314
law 9318
subst 9316 9309 9180 9317 9319
+ 1 9311
= 9312 9321
refl 9310
law 9323
subst 9322 9309 9180 9317 9324
subst 9313 9314 9181 9320 9325
spec 2361 9180 2367
subst 9308 9310 9181 9326 9327
* 1924 799
* 1924 6039
= 9330 2359
refl 9329
law 9332
subst 9331 799 9180 9232 9333
* 1 6039
= 6040 9335
refl 800
law 9337
subst 9336 759 1924 2003 9338
subst 9305 9329 9306 9334 9339
subst 9305 9306 9181 9328 9340
refl 9302
law 9342
subst 9304 800 9181 9341 9343
* 1 6040
= 8961 9345
refl 8958
law 9347
subst 9346 800 9181 9341 9348
subst 9179 9302 9182 9344 9349
subst 9179 9182 8974 9301 9350
refl 9176
law 9352
subst 9178 8958 8974 9351 9353
* 1 8961
= 8962 9355
refl 8959
law 9357
subst 9356 760 1925 2025 9358
subst 8986 9176 8987 9354 9359
subst 8986 8987 8982 9175 9360
subst 8985 8959 8982 9361 8968
subst 8984 8960 8983 9362 8968
= 8956 216
= 8955 1
* 2122 8973
* 2122 8991
= 9367 1
+ 8973 8979
+ 8989 8999
+ 8991 9370
= 9371 1
+ 8972 8979
+ 8971 9373
+ 8990 9370
+ 8989 9375
= 9376 9006
spec 9016 8979 9025
refl 9374
law 9379
subst 9377 9373 8981 9378 9380
spec 9032 8979 9033
subst 9372 9374 8982 9381 9382
* 1925 8973
+ 9089 9384
* 1925 8991
+ 9092 9386
= 9387 1
+ 8973 9384
+ 8991 9386
= 9390 9030
= 9386 1
+ 8973 8976
+ 8991 8997
= 9394 1
+ 8972 8976
+ 8971 9396
+ 8990 8997
+ 8989 9398
= 9399 9006
spec 9016 8976 9025
refl 9397
law 9402
subst 9400 9396 8978 9401 9403
spec 9032 8976 9033
subst 9395 9397 8979 9404 9405
* 1924 8973
+ 9089 9407
* 1924 8991
+ 9092 9409
= 9410 1
+ 8973 9407
+ 8991 9409
= 9413 9030
= 9409 1
+ 8973 8973
+ 8991 8991
= 9417 1
+ 8972 8973
+ 8971 9419
+ 8990 8991
+ 8989 9421
= 9422 9006
spec 9016 8973 9025
refl 9420
law 9425
subst 9423 9419 8975 9424 9426
spec 9032 8973 9033
subst 9418 9420 8976 9427 9428
+ 9089 9089
+ 9092 9092
= 9431 1
+ 8973 9089
+ 8991 9092
= 9434 9030
refl 9433
law 9436
subst 9435 9089 8973 9140 9437
= 9431 9144
refl 9430
law 9440
subst 9439 9089 8973 9140 9441
subst 9432 9433 9416 9438 9442
spec 2361 8973 2367
subst 9415 9430 9416 9443 9444
subst 9415 9416 8976 9429 9445
refl 9412
law 9447
subst 9414 9407 8976 9446 9448
+ 1 9409
= 9410 9450
refl 9408
law 9452
subst 9451 9089 8973 9140 9453
subst 9411 9412 9393 9449 9454
spec 2381 8973 2382
subst 9392 9408 9393 9455 9456
subst 9392 9393 8979 9406 9457
refl 9389
law 9459
subst 9391 9384 8979 9458 9460
+ 1 9386
= 9387 9462
refl 9385
law 9464
subst 9463 9089 8973 9140 9465
subst 9388 9389 9369 9461 9466
* 2122 1
+ 55 2379
= 9468 9469
spec 2365 1925 2366
spec 9470 8973 9471
subst 9368 9385 9369 9467 9472
subst 9368 9369 8982 9383 9473
* 2122 8951
* 2122 8954
= 9476 9468
= 8954 1
+ 788 788
+ 788 9479
* 787 9480
+ 787 787
+ 787 9482
* 4155 9483
= 9484 1
* 787 788
* 787 9479
+ 9486 9487
* 4155 787
* 4155 9482
+ 9489 9490
= 9491 1
+ 8971 9487
+ 8989 9490
= 9494 9006
= 9490 1
+ 9486 9486
+ 9489 9489
= 9498 1
+ 8971 9486
+ 8989 9489
= 9501 9006
= 9489 1
* 127 9180
* 364 9504
* 364 9183
* 512 9506
= 9507 1
* 799 9180
* 6039 9183
* 1 9183
= 9510 9511
refl 9509
law 9513
subst 9512 799 9180 9232 9514
= 1 9510
spec 9239 9180 9246
subst 9516 9509 9505 9517 9514
subst 9508 9509 9198 9515 9518
subst 9508 9198 9208 9254 9519
subst 9508 9208 8971 9253 9520
* 364 788
* 364 9522
* 512 787
* 512 9524
= 9525 8107
= 9524 1
* 127 799
* 364 6039
= 9529 9211
refl 9528
law 9531
subst 9530 799 9180 9232 9532
* 9180 127
spec 9217 127 9224
* 799 127
* 6039 364
* 1 364
= 9537 9538
refl 9536
law 9540
subst 9539 799 9180 9232 9541
= 1 9537
spec 9239 127 9246
subst 9543 9536 9522 9544 9541
subst 9527 9536 9534 9542 9545
subst 9527 9534 9528 9535 9546
subst 9527 9528 9504 9533 9547
refl 9523
law 9549
subst 9526 9522 9504 9548 9550
* 4155 1
* 512 8107
= 9552 9553
spec 9244 364 9245
spec 9554 788 9555
subst 9503 9523 9505 9551 9556
subst 9503 9505 8971 9521 9557
refl 9500
law 9559
subst 9502 9486 8971 9558 9560
+ 1 9489
= 9498 9562
refl 9497
law 9564
subst 9563 9486 8971 9558 9565
subst 9499 9500 8972 9561 9566
+ 787 1
* 4155 9568
+ 9489 9552
= 9569 9570
* 5276 8
* 5276 5
* 5276 1
+ 9573 9574
= 9572 9575
all 9576
spec 74 787 1367
spec 9577 788 9578
spec 9571 788 9579
subst 9496 9497 8972 9567 9580
refl 9493
law 9582
subst 9495 9487 8972 9581 9583
+ 1 9490
= 9491 9585
refl 9488
law 9587
subst 9586 9486 8971 9558 9588
subst 9492 9493 8973 9584 9589
spec 9571 9479 9579
subst 9485 9488 8973 9590 9591
= 8954 9552
= 4156 1
* 1925 788
* 1925 787
= 9596 1
* 51 788
* 1924 788
+ 9598 9599
* 51 787
* 1924 787
+ 9601 9602
= 9603 1
+ 788 9599
+ 787 9602
= 9606 9568
= 9602 1
+ 9598 9598
+ 9601 9601
= 9610 1
+ 788 9598
+ 787 9601
= 9613 9568
spec 56 788 1367
refl 9612
law 9616
subst 9614 9598 788 9615 9617
+ 1 9601
= 9610 9619
refl 9609
law 9621
subst 9620 9598 788 9615 9622
subst 9611 9612 9479 9618 9623
spec 2361 788 2367
subst 9608 9609 9479 9624 9625
refl 9605
law 9627
subst 9607 9599 9479 9626 9628
+ 1 9602
= 9603 9630
refl 9600
law 9632
subst 9631 9598 788 9615 9633
subst 9604 9605 9480 9629 9634
spec 2381 788 2382
subst 9597 9600 9480 9635 9636
* 1 787
= 4156 9638
refl 789
law 9640
subst 9639 760 1925 2025 9641
subst 9594 9595 9480 9637 9642
refl 8951
law 9644
subst 9593 789 9480 9643 9645
subst 9478 9481 8973 9592 9646
refl 9475
law 9648
subst 9477 8951 8973 9647 9649
* 1 8954
= 8955 9651
refl 8952
law 9653
subst 9652 851 2122 2224 9654
subst 9365 9475 9366 9650 9655
subst 9365 9366 8982 9474 9656
refl 8953
law 9658
subst 9364 8952 8982 9657 9659
subst 8957 8983 8960 9363 9660
subst 8957 8960 762 8969 9661
* 1 4156
* 851 9663
+ 51 9664
= 8949 9665
= 1 4155
refl 787
law 9668
subst 9667 787 790 1367 9669
refl 8946
law 9671
subst 9666 790 787 9670 9672
subst 8950 8953 762 9662 9673
* 127 788
* 127 9675
+ 9676 9676
+ 9676 9677
+ 9676 9678
+ 9676 9679
+ 9676 9680
+ 9676 9681
+ 9676 9682
+ 9676 9683
+ 9676 9684
+ 9676 9685
+ 9676 9686
+ 9676 9687
+ 9676 9688
+ 9676 9689
+ 9676 9690
+ 9676 9691
+ 9676 9692
+ 9676 9693
+ 9676 9694
+ 9676 9695
+ 9676 9696
+ 9676 9697
+ 9676 9698
+ 9676 9699
+ 9676 9700
+ 9676 9701
+ 9676 9702
+ 9676 9703
+ 9676 9704
+ 9676 9705
+ 9676 9706
+ 9676 9707
+ 9676 9708
+ 9676 9709
+ 9676 9710
+ 788 9711
+ 788 9712
+ 788 9713
+ 788 9714
+ 788 9715
+ 788 9716
+ 788 9717
+ 788 9718
+ 788 9719
+ 788 9720
+ 788 9721
+ 788 9722
+ 51 9723
= 1 8949
= 8949 216
= 8948 1
+ 788 9684
+ 788 9728
+ 788 9729
* 2122 9730
* 364 787
* 364 9732
+ 9733 9733
+ 9733 9734
+ 9733 9735
+ 9733 9736
+ 9733 9737
+ 9733 9738
+ 9733 9739
+ 9733 9740
+ 787 9741
+ 787 9742
+ 787 9743
* 2122 9744
= 9745 1
+ 788 9702
+ 788 9747
+ 788 9748
+ 788 9749
+ 788 9750
+ 788 9751
+ 788 9752
+ 788 9753
+ 788 9754
+ 9730 9755
+ 9733 9741
+ 9733 9757
+ 9733 9758
+ 9733 9759
+ 9733 9760
+ 9733 9761
+ 9733 9762
+ 9733 9763
+ 9733 9764
+ 9733 9765
+ 9733 9766
+ 9733 9767
+ 9733 9768
+ 9733 9769
+ 9733 9770
+ 9733 9771
+ 9733 9772
+ 9733 9773
+ 787 9774
+ 787 9775
+ 787 9776
+ 787 9777
+ 787 9778
+ 787 9779
+ 787 9780
+ 787 9781
+ 787 9782
+ 9744 9783
= 9784 1
+ 9729 9755
+ 788 9786
+ 9743 9783
+ 787 9788
= 9789 9568
= 9788 1
+ 9728 9755
+ 788 9792
+ 9742 9783
+ 787 9794
= 9795 9568
= 9794 1
+ 9684 9755
+ 788 9798
+ 9741 9783
+ 787 9800
= 9801 9568
= 9800 1
+ 788 9710
+ 788 9804
+ 788 9805
+ 788 9806
+ 788 9807
+ 788 9808
+ 788 9809
+ 788 9810
+ 788 9811
+ 9676 9812
+ 9733 9774
+ 9733 9814
+ 9733 9815
+ 9733 9816
+ 9733 9817
+ 9733 9818
+ 9733 9819
+ 9733 9820
+ 787 9821
+ 787 9822
+ 787 9823
+ 787 9824
+ 787 9825
+ 787 9826
+ 787 9827
+ 787 9828
+ 787 9829
+ 9733 9830
= 9831 1
+ 9676 9811
+ 788 9833
+ 9733 9829
+ 787 9835
= 9836 9568
= 9835 1
+ 9676 9810
+ 788 9839
+ 9733 9828
+ 787 9841
= 9842 9568
= 9841 1
+ 9676 9809
+ 788 9845
+ 9733 9827
+ 787 9847
= 9848 9568
= 9847 1
+ 9676 9808
+ 788 9851
+ 9733 9826
+ 787 9853
= 9854 9568
= 9853 1
+ 9676 9807
+ 788 9857
+ 9733 9825
+ 787 9859
= 9860 9568
= 9859 1
+ 9676 9806
+ 788 9863
+ 9733 9824
+ 787 9865
= 9866 9568
= 9865 1
+ 9676 9805
+ 788 9869
+ 9733 9823
+ 787 9871
= 9872 9568
= 9871 1
+ 9676 9804
+ 788 9875
+ 9733 9822
+ 787 9877
= 9878 9568
+ 9733 9568
+ 9733 1
+ 787 9881
= 9880 9882
* 512 4155
* 512 9884
+ 9885 8
+ 9885 1
+ 5 9887
= 9886 9888
all 9889
spec 34 9676 1367
spec 9890 788 9891
spec 9883 9710 9892
refl 9876
law 9894
subst 9879 9875 9712 9893 9895
spec 9883 9804 9892
subst 9874 9876 9713 9896 9897
refl 9870
law 9899
subst 9873 9869 9713 9898 9900
spec 9883 9805 9892
subst 9868 9870 9714 9901 9902
refl 9864
law 9904
subst 9867 9863 9714 9903 9905
spec 9883 9806 9892
subst 9862 9864 9715 9906 9907
refl 9858
law 9909
subst 9861 9857 9715 9908 9910
spec 9883 9807 9892
subst 9856 9858 9716 9911 9912
refl 9852
law 9914
subst 9855 9851 9716 9913 9915
spec 9883 9808 9892
subst 9850 9852 9717 9916 9917
refl 9846
law 9919
subst 9849 9845 9717 9918 9920
spec 9883 9809 9892
subst 9844 9846 9718 9921 9922
refl 9840
law 9924
subst 9843 9839 9718 9923 9925
spec 9883 9810 9892
subst 9838 9840 9719 9926 9927
refl 9834
law 9929
subst 9837 9833 9719 9928 9930
spec 9883 9811 9892
subst 9832 9834 9720 9931 9932
+ 9683 9755
+ 9676 9934
+ 9740 9783
+ 9733 9936
= 9937 9881
= 9936 1
+ 788 9709
+ 788 9940
+ 788 9941
+ 788 9942
+ 788 9943
+ 788 9944
+ 788 9945
+ 788 9946
+ 788 9947
+ 9676 9948
+ 787 9820
+ 787 9950
+ 787 9951
+ 787 9952
+ 787 9953
+ 787 9954
+ 787 9955
+ 787 9956
+ 787 9957
+ 9733 9958
= 9959 1
+ 9676 9947
+ 788 9961
+ 9733 9957
+ 787 9963
= 9964 9568
= 9963 1
+ 9676 9946
+ 788 9967
+ 9733 9956
+ 787 9969
= 9970 9568
= 9969 1
+ 9676 9945
+ 788 9973
+ 9733 9955
+ 787 9975
= 9976 9568
= 9975 1
+ 9676 9944
+ 788 9979
+ 9733 9954
+ 787 9981
= 9982 9568
= 9981 1
+ 9676 9943
+ 788 9985
+ 9733 9953
+ 787 9987
= 9988 9568
= 9987 1
+ 9676 9942
+ 788 9991
+ 9733 9952
+ 787 9993
= 9994 9568
= 9993 1
+ 9676 9941
+ 788 9997
+ 9733 9951
+ 787 9999
= 10000 9568
= 9999 1
+ 9676 9940
+ 788 10003
+ 9733 9950
+ 787 10005
= 10006 9568
spec 9883 9709 9892
refl 10004
law 10009
subst 10007 10003 9804 10008 10010
spec 9883 9940 9892
subst 10002 10004 9805 10011 10012
refl 9998
law 10014
subst 10001 9997 9805 10013 10015
spec 9883 9941 9892
subst 9996 9998 9806 10016 10017
refl 9992
law 10019
subst 9995 9991 9806 10018 10020
spec 9883 9942 9892
subst 9990 9992 9807 10021 10022
refl 9986
law 10024
subst 9989 9985 9807 10023 10025
spec 9883 9943 9892
subst 9984 9986 9808 10026 10027
refl 9980
law 10029
subst 9983 9979 9808 10028 10030
spec 9883 9944 9892
subst 9978 9980 9809 10031 10032
refl 9974
law 10034
subst 9977 9973 9809 10033 10035
spec 9883 9945 9892
subst 9972 9974 9810 10036 10037
refl 9968
law 10039
subst 9971 9967 9810 10038 10040
spec 9883 9946 9892
subst 9966 9968 9811 10041 10042
refl 9962
law 10044
subst 9965 9961 9811 10043 10045
spec 9883 9947 9892
subst 9960 9962 9812 10046 10047
+ 9682 9755
+ 9676 10049
+ 9739 9783
+ 9733 10051
= 10052 9881
= 10051 1
+ 788 9708
+ 788 10055
+ 788 10056
+ 788 10057
+ 788 10058
+ 788 10059
+ 788 10060
+ 788 10061
+ 788 10062
+ 9676 10063
+ 787 9819
+ 787 10065
+ 787 10066
+ 787 10067
+ 787 10068
+ 787 10069
+ 787 10070
+ 787 10071
+ 787 10072
+ 9733 10073
= 10074 1
+ 9676 10062
+ 788 10076
+ 9733 10072
+ 787 10078
= 10079 9568
= 10078 1
+ 9676 10061
+ 788 10082
+ 9733 10071
+ 787 10084
= 10085 9568
= 10084 1
+ 9676 10060
+ 788 10088
+ 9733 10070
+ 787 10090
= 10091 9568
= 10090 1
+ 9676 10059
+ 788 10094
+ 9733 10069
+ 787 10096
= 10097 9568
= 10096 1
+ 9676 10058
+ 788 10100
+ 9733 10068
+ 787 10102
= 10103 9568
= 10102 1
+ 9676 10057
+ 788 10106
+ 9733 10067
+ 787 10108
= 10109 9568
= 10108 1
+ 9676 10056
+ 788 10112
+ 9733 10066
+ 787 10114
= 10115 9568
= 10114 1
+ 9676 10055
+ 788 10118
+ 9733 10065
+ 787 10120
= 10121 9568
spec 9883 9708 9892
refl 10119
law 10124
subst 10122 10118 9940 10123 10125
spec 9883 10055 9892
subst 10117 10119 9941 10126 10127
refl 10113
law 10129
subst 10116 10112 9941 10128 10130
spec 9883 10056 9892
subst 10111 10113 9942 10131 10132
refl 10107
law 10134
subst 10110 10106 9942 10133 10135
spec 9883 10057 9892
subst 10105 10107 9943 10136 10137
refl 10101
law 10139
subst 10104 10100 9943 10138 10140
spec 9883 10058 9892
subst 10099 10101 9944 10141 10142
refl 10095
law 10144
subst 10098 10094 9944 10143 10145
spec 9883 10059 9892
subst 10093 10095 9945 10146 10147
refl 10089
law 10149
subst 10092 10088 9945 10148 10150
spec 9883 10060 9892
subst 10087 10089 9946 10151 10152
refl 10083
law 10154
subst 10086 10082 9946 10153 10155
spec 9883 10061 9892
subst 10081 10083 9947 10156 10157
refl 10077
law 10159
subst 10080 10076 9947 10158 10160
spec 9883 10062 9892
subst 10075 10077 9948 10161 10162
+ 9681 9755
+ 9676 10164
+ 9738 9783
+ 9733 10166
= 10167 9881
= 10166 1
+ 788 9707
+ 788 10170
+ 788 10171
+ 788 10172
+ 788 10173
+ 788 10174
+ 788 10175
+ 788 10176
+ 788 10177
+ 9676 10178
+ 787 9818
+ 787 10180
+ 787 10181
+ 787 10182
+ 787 10183
+ 787 10184
+ 787 10185
+ 787 10186
+ 787 10187
+ 9733 10188
= 10189 1
+ 9676 10177
+ 788 10191
+ 9733 10187
+ 787 10193
= 10194 9568
= 10193 1
+ 9676 10176
+ 788 10197
+ 9733 10186
+ 787 10199
= 10200 9568
= 10199 1
+ 9676 10175
+ 788 10203
+ 9733 10185
+ 787 10205
= 10206 9568
= 10205 1
+ 9676 10174
+ 788 10209
+ 9733 10184
+ 787 10211
= 10212 9568
= 10211 1
+ 9676 10173
+ 788 10215
+ 9733 10183
+ 787 10217
= 10218 9568
= 10217 1
+ 9676 10172
+ 788 10221
+ 9733 10182
+ 787 10223
= 10224 9568
= 10223 1
+ 9676 10171
+ 788 10227
+ 9733 10181
+ 787 10229
= 10230 9568
= 10229 1
+ 9676 10170
+ 788 10233
+ 9733 10180
+ 787 10235
= 10236 9568
spec 9883 9707 9892
refl 10234
law 10239
subst 10237 10233 10055 10238 10240
spec 9883 10170 9892
subst 10232 10234 10056 10241 10242
refl 10228
law 10244
subst 10231 10227 10056 10243 10245
spec 9883 10171 9892
subst 10226 10228 10057 10246 10247
refl 10222
law 10249
subst 10225 10221 10057 10248 10250
spec 9883 10172 9892
subst 10220 10222 10058 10251 10252
refl 10216
law 10254
subst 10219 10215 10058 10253 10255
spec 9883 10173 9892
subst 10214 10216 10059 10256 10257
refl 10210
law 10259
subst 10213 10209 10059 10258 10260
spec 9883 10174 9892
subst 10208 10210 10060 10261 10262
refl 10204
law 10264
subst 10207 10203 10060 10263 10265
spec 9883 10175 9892
subst 10202 10204 10061 10266 10267
refl 10198
law 10269
subst 10201 10197 10061 10268 10270
spec 9883 10176 9892
subst 10196 10198 10062 10271 10272
refl 10192
law 10274
subst 10195 10191 10062 10273 10275
spec 9883 10177 9892
subst 10190 10192 10063 10276 10277
+ 9680 9755
+ 9676 10279
+ 9737 9783
+ 9733 10281
= 10282 9881
= 10281 1
+ 788 9706
+ 788 10285
+ 788 10286
+ 788 10287
+ 788 10288
+ 788 10289
+ 788 10290
+ 788 10291
+ 788 10292
+ 9676 10293
+ 787 9817
+ 787 10295
+ 787 10296
+ 787 10297
+ 787 10298
+ 787 10299
+ 787 10300
+ 787 10301
+ 787 10302
+ 9733 10303
= 10304 1
+ 9676 10292
+ 788 10306
+ 9733 10302
+ 787 10308
= 10309 9568
= 10308 1
+ 9676 10291
+ 788 10312
+ 9733 10301
+ 787 10314
= 10315 9568
= 10314 1
+ 9676 10290
+ 788 10318
+ 9733 10300
+ 787 10320
= 10321 9568
= 10320 1
+ 9676 10289
+ 788 10324
+ 9733 10299
+ 787 10326
= 10327 9568
= 10326 1
+ 9676 10288
+ 788 10330
+ 9733 10298
+ 787 10332
= 10333 9568
= 10332 1
+ 9676 10287
+ 788 10336
+ 9733 10297
+ 787 10338
= 10339 9568
= 10338 1
+ 9676 10286
+ 788 10342
+ 9733 10296
+ 787 10344
= 10345 9568
= 10344 1
+ 9676 10285
+ 788 10348
+ 9733 10295
+ 787 10350
= 10351 9568
spec 9883 9706 9892
refl 10349
law 10354
subst 10352 10348 10170 10353 10355
spec 9883 10285 9892
subst 10347 10349 10171 10356 10357
refl 10343
law 10359
subst 10346 10342 10171 10358 10360
spec 9883 10286 9892
subst 10341 10343 10172 10361 10362
refl 10337
law 10364
subst 10340 10336 10172 10363 10365
spec 9883 10287 9892
subst 10335 10337 10173 10366 10367
refl 10331
law 10369
subst 10334 10330 10173 10368 10370
spec 9883 10288 9892
subst 10329 10331 10174 10371 10372
refl 10325
law 10374
subst 10328 10324 10174 10373 10375
spec 9883 10289 9892
subst 10323 10325 10175 10376 10377
refl 10319
law 10379
subst 10322 10318 10175 10378 10380
spec 9883 10290 9892
subst 10317 10319 10176 10381 10382
refl 10313
law 10384
subst 10316 10312 10176 10383 10385
spec 9883 10291 9892
subst 10311 10313 10177 10386 10387
refl 10307
law 10389
subst 10310 10306 10177 10388 10390
spec 9883 10292 9892
subst 10305 10307 10178 10391 10392
+ 9679 9755
+ 9676 10394
+ 9736 9783
+ 9733 10396
= 10397 9881
= 10396 1
+ 788 9705
+ 788 10400
+ 788 10401
+ 788 10402
+ 788 10403
+ 788 10404
+ 788 10405
+ 788 10406
+ 788 10407
+ 9676 10408
+ 787 9816
+ 787 10410
+ 787 10411
+ 787 10412
+ 787 10413
+ 787 10414
+ 787 10415
+ 787 10416
+ 787 10417
+ 9733 10418
= 10419 1
+ 9676 10407
+ 788 10421
+ 9733 10417
+ 787 10423
= 10424 9568
= 10423 1
+ 9676 10406
+ 788 10427
+ 9733 10416
+ 787 10429
= 10430 9568
= 10429 1
+ 9676 10405
+ 788 10433
+ 9733 10415
+ 787 10435
= 10436 9568
= 10435 1
+ 9676 10404
+ 788 10439
+ 9733 10414
+ 787 10441
= 10442 9568
= 10441 1
+ 9676 10403
+ 788 10445
+ 9733 10413
+ 787 10447
= 10448 9568
= 10447 1
+ 9676 10402
+ 788 10451
+ 9733 10412
+ 787 10453
= 10454 9568
= 10453 1
+ 9676 10401
+ 788 10457
+ 9733 10411
+ 787 10459
= 10460 9568
= 10459 1
+ 9676 10400
+ 788 10463
+ 9733 10410
+ 787 10465
= 10466 9568
spec 9883 9705 9892
refl 10464
law 10469
subst 10467 10463 10285 10468 10470
spec 9883 10400 9892
subst 10462 10464 10286 10471 10472
refl 10458
law 10474
subst 10461 10457 10286 10473 10475
spec 9883 10401 9892
subst 10456 10458 10287 10476 10477
refl 10452
law 10479
subst 10455 10451 10287 10478 10480
spec 9883 10402 9892
subst 10450 10452 10288 10481 10482
refl 10446
law 10484
subst 10449 10445 10288 10483 10485
spec 9883 10403 9892
subst 10444 10446 10289 10486 10487
refl 10440
law 10489
subst 10443 10439 10289 10488 10490
spec 9883 10404 9892
subst 10438 10440 10290 10491 10492
refl 10434
law 10494
subst 10437 10433 10290 10493 10495
spec 9883 10405 9892
subst 10432 10434 10291 10496 10497
refl 10428
law 10499
subst 10431 10427 10291 10498 10500
spec 9883 10406 9892
subst 10426 10428 10292 10501 10502
refl 10422
law 10504
subst 10425 10421 10292 10503 10505
spec 9883 10407 9892
subst 10420 10422 10293 10506 10507
+ 9678 9755
+ 9676 10509
+ 9735 9783
+ 9733 10511
= 10512 9881
= 10511 1
+ 788 9704
+ 788 10515
+ 788 10516
+ 788 10517
+ 788 10518
+ 788 10519
+ 788 10520
+ 788 10521
+ 788 10522
+ 9676 10523
+ 787 9815
+ 787 10525
+ 787 10526
+ 787 10527
+ 787 10528
+ 787 10529
+ 787 10530
+ 787 10531
+ 787 10532
+ 9733 10533
= 10534 1
+ 9676 10522
+ 788 10536
+ 9733 10532
+ 787 10538
= 10539 9568
= 10538 1
+ 9676 10521
+ 788 10542
+ 9733 10531
+ 787 10544
= 10545 9568
= 10544 1
+ 9676 10520
+ 788 10548
+ 9733 10530
+ 787 10550
= 10551 9568
= 10550 1
+ 9676 10519
+ 788 10554
+ 9733 10529
+ 787 10556
= 10557 9568
= 10556 1
+ 9676 10518
+ 788 10560
+ 9733 10528
+ 787 10562
= 10563 9568
= 10562 1
+ 9676 10517
+ 788 10566
+ 9733 10527
+ 787 10568
= 10569 9568
= 10568 1
+ 9676 10516
+ 788 10572
+ 9733 10526
+ 787 10574
= 10575 9568
= 10574 1
+ 9676 10515
+ 788 10578
+ 9733 10525
+ 787 10580
= 10581 9568
spec 9883 9704 9892
refl 10579
law 10584
subst 10582 10578 10400 10583 10585
spec 9883 10515 9892
subst 10577 10579 10401 10586 10587
refl 10573
law 10589
subst 10576 10572 10401 10588 10590
spec 9883 10516 9892
subst 10571 10573 10402 10591 10592
refl 10567
law 10594
subst 10570 10566 10402 10593 10595
spec 9883 10517 9892
subst 10565 10567 10403 10596 10597
refl 10561
law 10599
subst 10564 10560 10403 10598 10600
spec 9883 10518 9892
subst 10559 10561 10404 10601 10602
refl 10555
law 10604
subst 10558 10554 10404 10603 10605
spec 9883 10519 9892
subst 10553 10555 10405 10606 10607
refl 10549
law 10609
subst 10552 10548 10405 10608 10610
spec 9883 10520 9892
subst 10547 10549 10406 10611 10612
refl 10543
law 10614
subst 10546 10542 10406 10613 10615
spec 9883 10521 9892
subst 10541 10543 10407 10616 10617
refl 10537
law 10619
subst 10540 10536 10407 10618 10620
spec 9883 10522 9892
subst 10535 10537 10408 10621 10622
+ 9677 9755
+ 9676 10624
+ 9734 9783
+ 9733 10626
= 10627 9881
= 10626 1
+ 788 9703
+ 788 10630
+ 788 10631
+ 788 10632
+ 788 10633
+ 788 10634
+ 788 10635
+ 788 10636
+ 788 10637
+ 9676 10638
+ 787 9814
+ 787 10640
+ 787 10641
+ 787 10642
+ 787 10643
+ 787 10644
+ 787 10645
+ 787 10646
+ 787 10647
+ 9733 10648
= 10649 1
+ 9676 10637
+ 788 10651
+ 9733 10647
+ 787 10653
= 10654 9568
= 10653 1
+ 9676 10636
+ 788 10657
+ 9733 10646
+ 787 10659
= 10660 9568
= 10659 1
+ 9676 10635
+ 788 10663
+ 9733 10645
+ 787 10665
= 10666 9568
= 10665 1
+ 9676 10634
+ 788 10669
+ 9733 10644
+ 787 10671
= 10672 9568
= 10671 1
+ 9676 10633
+ 788 10675
+ 9733 10643
+ 787 10677
= 10678 9568
= 10677 1
+ 9676 10632
+ 788 10681
+ 9733 10642
+ 787 10683
= 10684 9568
= 10683 1
+ 9676 10631
+ 788 10687
+ 9733 10641
+ 787 10689
= 10690 9568
= 10689 1
+ 9676 10630
+ 788 10693
+ 9733 10640
+ 787 10695
= 10696 9568
spec 9883 9703 9892
refl 10694
law 10699
subst 10697 10693 10515 10698 10700
spec 9883 10630 9892
subst 10692 10694 10516 10701 10702
refl 10688
law 10704
subst 10691 10687 10516 10703 10705
spec 9883 10631 9892
subst 10686 10688 10517 10706 10707
refl 10682
law 10709
subst 10685 10681 10517 10708 10710
spec 9883 10632 9892
subst 10680 10682 10518 10711 10712
refl 10676
law 10714
subst 10679 10675 10518 10713 10715
spec 9883 10633 9892
subst 10674 10676 10519 10716 10717
refl 10670
law 10719
subst 10673 10669 10519 10718 10720
spec 9883 10634 9892
subst 10668 10670 10520 10721 10722
refl 10664
law 10724
subst 10667 10663 10520 10723 10725
spec 9883 10635 9892
subst 10662 10664 10521 10726 10727
refl 10658
law 10729
subst 10661 10657 10521 10728 10730
spec 9883 10636 9892
subst 10656 10658 10522 10731 10732
refl 10652
law 10734
subst 10655 10651 10522 10733 10735
spec 9883 10637 9892
subst 10650 10652 10523 10736 10737
+ 9676 9755
+ 9676 10739
+ 9733 9783
+ 9733 10741
= 10742 9881
= 10741 1
+ 9676 9754
+ 788 10745
+ 9733 9782
+ 787 10747
= 10748 9568
= 10747 1
+ 9676 9753
+ 788 10751
+ 9733 9781
+ 787 10753
= 10754 9568
= 10753 1
+ 9676 9752
+ 788 10757
+ 9733 9780
+ 787 10759
= 10760 9568
= 10759 1
+ 9676 9751
+ 788 10763
+ 9733 9779
+ 787 10765
= 10766 9568
= 10765 1
+ 9676 9750
+ 788 10769
+ 9733 9778
+ 787 10771
= 10772 9568
= 10771 1
+ 9676 9749
+ 788 10775
+ 9733 9777
+ 787 10777
= 10778 9568
= 10777 1
+ 9676 9748
+ 788 10781
+ 9733 9776
+ 787 10783
= 10784 9568
= 10783 1
+ 9676 9747
+ 788 10787
+ 9733 9775
+ 787 10789
= 10790 9568
spec 9883 9702 9892
refl 10788
law 10793
subst 10791 10787 10630 10792 10794
spec 9883 9747 9892
subst 10786 10788 10631 10795 10796
refl 10782
law 10798
subst 10785 10781 10631 10797 10799
spec 9883 9748 9892
subst 10780 10782 10632 10800 10801
refl 10776
law 10803
subst 10779 10775 10632 10802 10804
spec 9883 9749 9892
subst 10774 10776 10633 10805 10806
refl 10770
law 10808
subst 10773 10769 10633 10807 10809
spec 9883 9750 9892
subst 10768 10770 10634 10810 10811
refl 10764
law 10813
subst 10767 10763 10634 10812 10814
spec 9883 9751 9892
subst 10762 10764 10635 10815 10816
refl 10758
law 10818
subst 10761 10757 10635 10817 10819
spec 9883 9752 9892
subst 10756 10758 10636 10820 10821
refl 10752
law 10823
subst 10755 10751 10636 10822 10824
spec 9883 9753 9892
subst 10750 10752 10637 10825 10826
refl 10746
law 10828
subst 10749 10745 10637 10827 10829
spec 9883 9754 9892
subst 10744 10746 10638 10830 10831
refl 10740
law 10833
subst 10743 10739 10638 10832 10834
+ 9734 1
+ 9733 9881
= 10836 10837
+ 9885 5
+ 10839 1
= 10840 9886
all 10841
spec 23 9676 1367
spec 10842 9676 10843
spec 10838 9755 10844
subst 10629 10740 10639 10835 10845
subst 10629 10639 10523 10738 10846
refl 10625
law 10848
subst 10628 10624 10523 10847 10849
+ 9735 1
+ 9733 10836
= 10851 10852
spec 10842 9677 10843
spec 10853 9755 10854
subst 10514 10625 10524 10850 10855
subst 10514 10524 10408 10623 10856
refl 10510
law 10858
subst 10513 10509 10408 10857 10859
+ 9736 1
+ 9733 10851
= 10861 10862
spec 10842 9678 10843
spec 10863 9755 10864
subst 10399 10510 10409 10860 10865
subst 10399 10409 10293 10508 10866
refl 10395
law 10868
subst 10398 10394 10293 10867 10869
+ 9737 1
+ 9733 10861
= 10871 10872
spec 10842 9679 10843
spec 10873 9755 10874
subst 10284 10395 10294 10870 10875
subst 10284 10294 10178 10393 10876
refl 10280
law 10878
subst 10283 10279 10178 10877 10879
+ 9738 1
+ 9733 10871
= 10881 10882
spec 10842 9680 10843
spec 10883 9755 10884
subst 10169 10280 10179 10880 10885
subst 10169 10179 10063 10278 10886
refl 10165
law 10888
subst 10168 10164 10063 10887 10889
+ 9739 1
+ 9733 10881
= 10891 10892
spec 10842 9681 10843
spec 10893 9755 10894
subst 10054 10165 10064 10890 10895
subst 10054 10064 9948 10163 10896
refl 10050
law 10898
subst 10053 10049 9948 10897 10899
+ 9740 1
+ 9733 10891
= 10901 10902
spec 10842 9682 10843
spec 10903 9755 10904
subst 9939 10050 9949 10900 10905
subst 9939 9949 9812 10048 10906
refl 9935
law 10908
subst 9938 9934 9812 10907 10909
+ 9741 1
+ 9733 10901
= 10911 10912
spec 10842 9683 10843
spec 10913 9755 10914
subst 9803 9935 9813 10910 10915
subst 9803 9813 9720 9933 10916
refl 9799
law 10918
subst 9802 9798 9720 10917 10919
+ 9742 1
+ 787 10911
= 10921 10922
+ 4155 5
+ 10924 1
+ 4155 8
= 10925 10926
all 10927
spec 23 788 1367
spec 10928 9684 10929
spec 10923 9755 10930
subst 9797 9799 9721 10920 10931
refl 9793
law 10933
subst 9796 9792 9721 10932 10934
+ 9743 1
+ 787 10921
= 10936 10937
spec 10928 9728 10929
spec 10938 9755 10939
subst 9791 9793 9722 10935 10940
refl 9787
law 10942
subst 9790 9786 9722 10941 10943
+ 9744 1
+ 787 10936
= 10945 10946
spec 10928 9729 10929
spec 10947 9755 10948
subst 9785 9787 9723 10944 10949
* 51 9730
* 1925 9730
+ 10951 10952
* 51 9744
* 1925 9744
+ 10954 10955
= 10956 1
+ 9730 10952
+ 9744 10955
= 10959 10945
= 10955 1
+ 788 9693
+ 788 10962
+ 788 10963
+ 788 10964
+ 788 10965
+ 788 10966
+ 9730 10967
+ 787 9765
+ 787 10969
+ 787 10970
+ 787 10971
+ 787 10972
+ 787 10973
+ 9744 10974
= 10975 1
+ 9729 10967
+ 788 10977
+ 9743 10974
+ 787 10979
= 10980 9568
= 10979 1
+ 9728 10967
+ 788 10983
+ 9742 10974
+ 787 10985
= 10986 9568
= 10985 1
+ 9684 10967
+ 788 10989
+ 9741 10974
+ 787 10991
= 10992 9568
= 10991 1
+ 788 9701
+ 788 10995
+ 788 10996
+ 788 10997
+ 788 10998
+ 788 10999
+ 9676 11000
+ 787 9773
+ 787 11002
+ 787 11003
+ 787 11004
+ 787 11005
+ 787 11006
+ 9733 11007
= 11008 1
+ 9676 10999
+ 788 11010
+ 9733 11006
+ 787 11012
= 11013 9568
= 11012 1
+ 9676 10998
+ 788 11016
+ 9733 11005
+ 787 11018
= 11019 9568
= 11018 1
+ 9676 10997
+ 788 11022
+ 9733 11004
+ 787 11024
= 11025 9568
= 11024 1
+ 9676 10996
+ 788 11028
+ 9733 11003
+ 787 11030
= 11031 9568
= 11030 1
+ 9676 10995
+ 788 11034
+ 9733 11002
+ 787 11036
= 11037 9568
spec 9883 9701 9892
refl 11035
law 11040
subst 11038 11034 9747 11039 11041
spec 9883 10995 9892
subst 11033 11035 9748 11042 11043
refl 11029
law 11045
subst 11032 11028 9748 11044 11046
spec 9883 10996 9892
subst 11027 11029 9749 11047 11048
refl 11023
law 11050
subst 11026 11022 9749 11049 11051
spec 9883 10997 9892
subst 11021 11023 9750 11052 11053
refl 11017
law 11055
subst 11020 11016 9750 11054 11056
spec 9883 10998 9892
subst 11015 11017 9751 11057 11058
refl 11011
law 11060
subst 11014 11010 9751 11059 11061
spec 9883 10999 9892
subst 11009 11011 9752 11062 11063
+ 9683 10967
+ 9676 11065
+ 9740 10974
+ 9733 11067
= 11068 9881
= 11067 1
+ 788 9700
+ 788 11071
+ 788 11072
+ 788 11073
+ 788 11074
+ 788 11075
+ 9676 11076
+ 787 9772
+ 787 11078
+ 787 11079
+ 787 11080
+ 787 11081
+ 787 11082
+ 9733 11083
= 11084 1
+ 9676 11075
+ 788 11086
+ 9733 11082
+ 787 11088
= 11089 9568
= 11088 1
+ 9676 11074
+ 788 11092
+ 9733 11081
+ 787 11094
= 11095 9568
= 11094 1
+ 9676 11073
+ 788 11098
+ 9733 11080
+ 787 11100
= 11101 9568
= 11100 1
+ 9676 11072
+ 788 11104
+ 9733 11079
+ 787 11106
= 11107 9568
= 11106 1
+ 9676 11071
+ 788 11110
+ 9733 11078
+ 787 11112
= 11113 9568
spec 9883 9700 9892
refl 11111
law 11116
subst 11114 11110 10995 11115 11117
spec 9883 11071 9892
subst 11109 11111 10996 11118 11119
refl 11105
law 11121
subst 11108 11104 10996 11120 11122
spec 9883 11072 9892
subst 11103 11105 10997 11123 11124
refl 11099
law 11126
subst 11102 11098 10997 11125 11127
spec 9883 11073 9892
subst 11097 11099 10998 11128 11129
refl 11093
law 11131
subst 11096 11092 10998 11130 11132
spec 9883 11074 9892
subst 11091 11093 10999 11133 11134
refl 11087
law 11136
subst 11090 11086 10999 11135 11137
spec 9883 11075 9892
subst 11085 11087 11000 11138 11139
+ 9682 10967
+ 9676 11141
+ 9739 10974
+ 9733 11143
= 11144 9881
= 11143 1
+ 788 9699
+ 788 11147
+ 788 11148
+ 788 11149
+ 788 11150
+ 788 11151
+ 9676 11152
+ 787 9771
+ 787 11154
+ 787 11155
+ 787 11156
+ 787 11157
+ 787 11158
+ 9733 11159
= 11160 1
+ 9676 11151
+ 788 11162
+ 9733 11158
+ 787 11164
= 11165 9568
= 11164 1
+ 9676 11150
+ 788 11168
+ 9733 11157
+ 787 11170
= 11171 9568
= 11170 1
+ 9676 11149
+ 788 11174
+ 9733 11156
+ 787 11176
= 11177 9568
= 11176 1
+ 9676 11148
+ 788 11180
+ 9733 11155
+ 787 11182
= 11183 9568
= 11182 1
+ 9676 11147
+ 788 11186
+ 9733 11154
+ 787 11188
= 11189 9568
spec 9883 9699 9892
refl 11187
law 11192
subst 11190 11186 11071 11191 11193
spec 9883 11147 9892
subst 11185 11187 11072 11194 11195
refl 11181
law 11197
subst 11184 11180 11072 11196 11198
spec 9883 11148 9892
subst 11179 11181 11073 11199 11200
refl 11175
law 11202
subst 11178 11174 11073 11201 11203
spec 9883 11149 9892
subst 11173 11175 11074 11204 11205
refl 11169
law 11207
subst 11172 11168 11074 11206 11208
spec 9883 11150 9892
subst 11167 11169 11075 11209 11210
refl 11163
law 11212
subst 11166 11162 11075 11211 11213
spec 9883 11151 9892
subst 11161 11163 11076 11214 11215
+ 9681 10967
+ 9676 11217
+ 9738 10974
+ 9733 11219
= 11220 9881
= 11219 1
+ 788 9698
+ 788 11223
+ 788 11224
+ 788 11225
+ 788 11226
+ 788 11227
+ 9676 11228
+ 787 9770
+ 787 11230
+ 787 11231
+ 787 11232
+ 787 11233
+ 787 11234
+ 9733 11235
= 11236 1
+ 9676 11227
+ 788 11238
+ 9733 11234
+ 787 11240
= 11241 9568
= 11240 1
+ 9676 11226
+ 788 11244
+ 9733 11233
+ 787 11246
= 11247 9568
= 11246 1
+ 9676 11225
+ 788 11250
+ 9733 11232
+ 787 11252
= 11253 9568
= 11252 1
+ 9676 11224
+ 788 11256
+ 9733 11231
+ 787 11258
= 11259 9568
= 11258 1
+ 9676 11223
+ 788 11262
+ 9733 11230
+ 787 11264
= 11265 9568
spec 9883 9698 9892
refl 11263
law 11268
subst 11266 11262 11147 11267 11269
spec 9883 11223 9892
subst 11261 11263 11148 11270 11271
refl 11257
law 11273
subst 11260 11256 11148 11272 11274
spec 9883 11224 9892
subst 11255 11257 11149 11275 11276
refl 11251
law 11278
subst 11254 11250 11149 11277 11279
spec 9883 11225 9892
subst 11249 11251 11150 11280 11281
refl 11245
law 11283
subst 11248 11244 11150 11282 11284
spec 9883 11226 9892
subst 11243 11245 11151 11285 11286
refl 11239
law 11288
subst 11242 11238 11151 11287 11289
spec 9883 11227 9892
subst 11237 11239 11152 11290 11291
+ 9680 10967
+ 9676 11293
+ 9737 10974
+ 9733 11295
= 11296 9881
= 11295 1
+ 788 9697
+ 788 11299
+ 788 11300
+ 788 11301
+ 788 11302
+ 788 11303
+ 9676 11304
+ 787 9769
+ 787 11306
+ 787 11307
+ 787 11308
+ 787 11309
+ 787 11310
+ 9733 11311
= 11312 1
+ 9676 11303
+ 788 11314
+ 9733 11310
+ 787 11316
= 11317 9568
= 11316 1
+ 9676 11302
+ 788 11320
+ 9733 11309
+ 787 11322
= 11323 9568
= 11322 1
+ 9676 11301
+ 788 11326
+ 9733 11308
+ 787 11328
= 11329 9568
= 11328 1
+ 9676 11300
+ 788 11332
+ 9733 11307
+ 787 11334
= 11335 9568
= 11334 1
+ 9676 11299
+ 788 11338
+ 9733 11306
+ 787 11340
= 11341 9568
spec 9883 9697 9892
refl 11339
law 11344
subst 11342 11338 11223 11343 11345
spec 9883 11299 9892
subst 11337 11339 11224 11346 11347
refl 11333
law 11349
subst 11336 11332 11224 11348 11350
spec 9883 11300 9892
subst 11331 11333 11225 11351 11352
refl 11327
law 11354
subst 11330 11326 11225 11353 11355
spec 9883 11301 9892
subst 11325 11327 11226 11356 11357
refl 11321
law 11359
subst 11324 11320 11226 11358 11360
spec 9883 11302 9892
subst 11319 11321 11227 11361 11362
refl 11315
law 11364
subst 11318 11314 11227 11363 11365
spec 9883 11303 9892
subst 11313 11315 11228 11366 11367
+ 9679 10967
+ 9676 11369
+ 9736 10974
+ 9733 11371
= 11372 9881
= 11371 1
+ 788 9696
+ 788 11375
+ 788 11376
+ 788 11377
+ 788 11378
+ 788 11379
+ 9676 11380
+ 787 9768
+ 787 11382
+ 787 11383
+ 787 11384
+ 787 11385
+ 787 11386
+ 9733 11387
= 11388 1
+ 9676 11379
+ 788 11390
+ 9733 11386
+ 787 11392
= 11393 9568
= 11392 1
+ 9676 11378
+ 788 11396
+ 9733 11385
+ 787 11398
= 11399 9568
= 11398 1
+ 9676 11377
+ 788 11402
+ 9733 11384
+ 787 11404
= 11405 9568
= 11404 1
+ 9676 11376
+ 788 11408
+ 9733 11383
+ 787 11410
= 11411 9568
= 11410 1
+ 9676 11375
+ 788 11414
+ 9733 11382
+ 787 11416
= 11417 9568
spec 9883 9696 9892
refl 11415
law 11420
subst 11418 11414 11299 11419 11421
spec 9883 11375 9892
subst 11413 11415 11300 11422 11423
refl 11409
law 11425
subst 11412 11408 11300 11424 11426
spec 9883 11376 9892
subst 11407 11409 11301 11427 11428
refl 11403
law 11430
subst 11406 11402 11301 11429 11431
spec 9883 11377 9892
subst 11401 11403 11302 11432 11433
refl 11397
law 11435
subst 11400 11396 11302 11434 11436
spec 9883 11378 9892
subst 11395 11397 11303 11437 11438
refl 11391
law 11440
subst 11394 11390 11303 11439 11441
spec 9883 11379 9892
subst 11389 11391 11304 11442 11443
+ 9678 10967
+ 9676 11445
+ 9735 10974
+ 9733 11447
= 11448 9881
= 11447 1
+ 788 9695
+ 788 11451
+ 788 11452
+ 788 11453
+ 788 11454
+ 788 11455
+ 9676 11456
+ 787 9767
+ 787 11458
+ 787 11459
+ 787 11460
+ 787 11461
+ 787 11462
+ 9733 11463
= 11464 1
+ 9676 11455
+ 788 11466
+ 9733 11462
+ 787 11468
= 11469 9568
= 11468 1
+ 9676 11454
+ 788 11472
+ 9733 11461
+ 787 11474
= 11475 9568
= 11474 1
+ 9676 11453
+ 788 11478
+ 9733 11460
+ 787 11480
= 11481 9568
= 11480 1
+ 9676 11452
+ 788 11484
+ 9733 11459
+ 787 11486
= 11487 9568
= 11486 1
+ 9676 11451
+ 788 11490
+ 9733 11458
+ 787 11492
= 11493 9568
spec 9883 9695 9892
refl 11491
law 11496
subst 11494 11490 11375 11495 11497
spec 9883 11451 9892
subst 11489 11491 11376 11498 11499
refl 11485
law 11501
subst 11488 11484 11376 11500 11502
spec 9883 11452 9892
subst 11483 11485 11377 11503 11504
refl 11479
law 11506
subst 11482 11478 11377 11505 11507
spec 9883 11453 9892
subst 11477 11479 11378 11508 11509
refl 11473
law 11511
subst 11476 11472 11378 11510 11512
spec 9883 11454 9892
subst 11471 11473 11379 11513 11514
refl 11467
law 11516
subst 11470 11466 11379 11515 11517
spec 9883 11455 9892
subst 11465 11467 11380 11518 11519
+ 9677 10967
+ 9676 11521
+ 9734 10974
+ 9733 11523
= 11524 9881
= 11523 1
+ 788 9694
+ 788 11527
+ 788 11528
+ 788 11529
+ 788 11530
+ 788 11531
+ 9676 11532
+ 787 9766
+ 787 11534
+ 787 11535
+ 787 11536
+ 787 11537
+ 787 11538
+ 9733 11539
= 11540 1
+ 9676 11531
+ 788 11542
+ 9733 11538
+ 787 11544
= 11545 9568
= 11544 1
+ 9676 11530
+ 788 11548
+ 9733 11537
+ 787 11550
= 11551 9568
= 11550 1
+ 9676 11529
+ 788 11554
+ 9733 11536
+ 787 11556
= 11557 9568
= 11556 1
+ 9676 11528
+ 788 11560
+ 9733 11535
+ 787 11562
= 11563 9568
= 11562 1
+ 9676 11527
+ 788 11566
+ 9733 11534
+ 787 11568
= 11569 9568
spec 9883 9694 9892
refl 11567
law 11572
subst 11570 11566 11451 11571 11573
spec 9883 11527 9892
subst 11565 11567 11452 11574 11575
refl 11561
law 11577
subst 11564 11560 11452 11576 11578
spec 9883 11528 9892
subst 11559 11561 11453 11579 11580
refl 11555
law 11582
subst 11558 11554 11453 11581 11583
spec 9883 11529 9892
subst 11553 11555 11454 11584 11585
refl 11549
law 11587
subst 11552 11548 11454 11586 11588
spec 9883 11530 9892
subst 11547 11549 11455 11589 11590
refl 11543
law 11592
subst 11546 11542 11455 11591 11593
spec 9883 11531 9892
subst 11541 11543 11456 11594 11595
+ 9676 10967
+ 9676 11597
+ 9733 10974
+ 9733 11599
= 11600 9881
= 11599 1
+ 9676 10966
+ 788 11603
+ 9733 10973
+ 787 11605
= 11606 9568
= 11605 1
+ 9676 10965
+ 788 11609
+ 9733 10972
+ 787 11611
= 11612 9568
= 11611 1
+ 9676 10964
+ 788 11615
+ 9733 10971
+ 787 11617
= 11618 9568
= 11617 1
+ 9676 10963
+ 788 11621
+ 9733 10970
+ 787 11623
= 11624 9568
= 11623 1
+ 9676 10962
+ 788 11627
+ 9733 10969
+ 787 11629
= 11630 9568
spec 9883 9693 9892
refl 11628
law 11633
subst 11631 11627 11527 11632 11634
spec 9883 10962 9892
subst 11626 11628 11528 11635 11636
refl 11622
law 11638
subst 11625 11621 11528 11637 11639
spec 9883 10963 9892
subst 11620 11622 11529 11640 11641
refl 11616
law 11643
subst 11619 11615 11529 11642 11644
spec 9883 10964 9892
subst 11614 11616 11530 11645 11646
refl 11610
law 11648
subst 11613 11609 11530 11647 11649
spec 9883 10965 9892
subst 11608 11610 11531 11650 11651
refl 11604
law 11653
subst 11607 11603 11531 11652 11654
spec 9883 10966 9892
subst 11602 11604 11532 11655 11656
refl 11598
law 11658
subst 11601 11597 11532 11657 11659
spec 10838 10967 10844
subst 11526 11598 11533 11660 11661
subst 11526 11533 11456 11596 11662
refl 11522
law 11664
subst 11525 11521 11456 11663 11665
spec 10853 10967 10854
subst 11450 11522 11457 11666 11667
subst 11450 11457 11380 11520 11668
refl 11446
law 11670
subst 11449 11445 11380 11669 11671
spec 10863 10967 10864
subst 11374 11446 11381 11672 11673
subst 11374 11381 11304 11444 11674
refl 11370
law 11676
subst 11373 11369 11304 11675 11677
spec 10873 10967 10874
subst 11298 11370 11305 11678 11679
subst 11298 11305 11228 11368 11680
refl 11294
law 11682
subst 11297 11293 11228 11681 11683
spec 10883 10967 10884
subst 11222 11294 11229 11684 11685
subst 11222 11229 11152 11292 11686
refl 11218
law 11688
subst 11221 11217 11152 11687 11689
spec 10893 10967 10894
subst 11146 11218 11153 11690 11691
subst 11146 11153 11076 11216 11692
refl 11142
law 11694
subst 11145 11141 11076 11693 11695
spec 10903 10967 10904
subst 11070 11142 11077 11696 11697
subst 11070 11077 11000 11140 11698
refl 11066
law 11700
subst 11069 11065 11000 11699 11701
spec 10913 10967 10914
subst 10994 11066 11001 11702 11703
subst 10994 11001 9752 11064 11704
refl 10990
law 11706
subst 10993 10989 9752 11705 11707
spec 10923 10967 10930
subst 10988 10990 9753 11708 11709
refl 10984
law 11711
subst 10987 10983 9753 11710 11712
spec 10938 10967 10939
subst 10982 10984 9754 11713 11714
refl 10978
law 11716
subst 10981 10977 9754 11715 11717
spec 10947 10967 10948
subst 10976 10978 9755 11718 11719
* 1924 9730
+ 10951 11721
* 1924 9744
+ 10954 11723
= 11724 1
+ 9730 11721
+ 9744 11723
= 11727 10945
= 11723 1
+ 9730 9730
+ 9744 9744
= 11731 1
+ 9729 9730
+ 788 11733
+ 9743 9744
+ 787 11735
= 11736 9568
= 11735 1
+ 9728 9730
+ 788 11739
+ 9742 9744
+ 787 11741
= 11742 9568
= 11741 1
+ 9684 9730
+ 788 11745
+ 9741 9744
+ 787 11747
= 11748 9568
= 11747 1
+ 788 9692
+ 788 11751
+ 788 11752
+ 9676 11753
+ 787 9764
+ 787 11755
+ 787 11756
+ 9733 11757
= 11758 1
+ 9676 11752
+ 788 11760
+ 9733 11756
+ 787 11762
= 11763 9568
= 11762 1
+ 9676 11751
+ 788 11766
+ 9733 11755
+ 787 11768
= 11769 9568
spec 9883 9692 9892
refl 11767
law 11772
subst 11770 11766 10962 11771 11773
spec 9883 11751 9892
subst 11765 11767 10963 11774 11775
refl 11761
law 11777
subst 11764 11760 10963 11776 11778
spec 9883 11752 9892
subst 11759 11761 10964 11779 11780
+ 9683 9730
+ 9676 11782
+ 9740 9744
+ 9733 11784
= 11785 9881
= 11784 1
+ 788 9691
+ 788 11788
+ 788 11789
+ 9676 11790
+ 787 9763
+ 787 11792
+ 787 11793
+ 9733 11794
= 11795 1
+ 9676 11789
+ 788 11797
+ 9733 11793
+ 787 11799
= 11800 9568
= 11799 1
+ 9676 11788
+ 788 11803
+ 9733 11792
+ 787 11805
= 11806 9568
spec 9883 9691 9892
refl 11804
law 11809
subst 11807 11803 11751 11808 11810
spec 9883 11788 9892
subst 11802 11804 11752 11811 11812
refl 11798
law 11814
subst 11801 11797 11752 11813 11815
spec 9883 11789 9892
subst 11796 11798 11753 11816 11817
+ 9682 9730
+ 9676 11819
+ 9739 9744
+ 9733 11821
= 11822 9881
= 11821 1
+ 788 9690
+ 788 11825
+ 788 11826
+ 9676 11827
+ 787 9762
+ 787 11829
+ 787 11830
+ 9733 11831
= 11832 1
+ 9676 11826
+ 788 11834
+ 9733 11830
+ 787 11836
= 11837 9568
= 11836 1
+ 9676 11825
+ 788 11840
+ 9733 11829
+ 787 11842
= 11843 9568
spec 9883 9690 9892
refl 11841
law 11846
subst 11844 11840 11788 11845 11847
spec 9883 11825 9892
subst 11839 11841 11789 11848 11849
refl 11835
law 11851
subst 11838 11834 11789 11850 11852
spec 9883 11826 9892
subst 11833 11835 11790 11853 11854
+ 9681 9730
+ 9676 11856
+ 9738 9744
+ 9733 11858
= 11859 9881
= 11858 1
+ 788 9689
+ 788 11862
+ 788 11863
+ 9676 11864
+ 787 9761
+ 787 11866
+ 787 11867
+ 9733 11868
= 11869 1
+ 9676 11863
+ 788 11871
+ 9733 11867
+ 787 11873
= 11874 9568
= 11873 1
+ 9676 11862
+ 788 11877
+ 9733 11866
+ 787 11879
= 11880 9568
spec 9883 9689 9892
refl 11878
law 11883
subst 11881 11877 11825 11882 11884
spec 9883 11862 9892
subst 11876 11878 11826 11885 11886
refl 11872
law 11888
subst 11875 11871 11826 11887 11889
spec 9883 11863 9892
subst 11870 11872 11827 11890 11891
+ 9680 9730
+ 9676 11893
+ 9737 9744
+ 9733 11895
= 11896 9881
= 11895 1
+ 788 9688
+ 788 11899
+ 788 11900
+ 9676 11901
+ 787 9760
+ 787 11903
+ 787 11904
+ 9733 11905
= 11906 1
+ 9676 11900
+ 788 11908
+ 9733 11904
+ 787 11910
= 11911 9568
= 11910 1
+ 9676 11899
+ 788 11914
+ 9733 11903
+ 787 11916
= 11917 9568
spec 9883 9688 9892
refl 11915
law 11920
subst 11918 11914 11862 11919 11921
spec 9883 11899 9892
subst 11913 11915 11863 11922 11923
refl 11909
law 11925
subst 11912 11908 11863 11924 11926
spec 9883 11900 9892
subst 11907 11909 11864 11927 11928
+ 9679 9730
+ 9676 11930
+ 9736 9744
+ 9733 11932
= 11933 9881
= 11932 1
+ 788 9687
+ 788 11936
+ 788 11937
+ 9676 11938
+ 787 9759
+ 787 11940
+ 787 11941
+ 9733 11942
= 11943 1
+ 9676 11937
+ 788 11945
+ 9733 11941
+ 787 11947
= 11948 9568
= 11947 1
+ 9676 11936
+ 788 11951
+ 9733 11940
+ 787 11953
= 11954 9568
spec 9883 9687 9892
refl 11952
law 11957
subst 11955 11951 11899 11956 11958
spec 9883 11936 9892
subst 11950 11952 11900 11959 11960
refl 11946
law 11962
subst 11949 11945 11900 11961 11963
spec 9883 11937 9892
subst 11944 11946 11901 11964 11965
+ 9678 9730
+ 9676 11967
+ 9735 9744
+ 9733 11969
= 11970 9881
= 11969 1
+ 788 9686
+ 788 11973
+ 788 11974
+ 9676 11975
+ 787 9758
+ 787 11977
+ 787 11978
+ 9733 11979
= 11980 1
+ 9676 11974
+ 788 11982
+ 9733 11978
+ 787 11984
= 11985 9568
= 11984 1
+ 9676 11973
+ 788 11988
+ 9733 11977
+ 787 11990
= 11991 9568
spec 9883 9686 9892
refl 11989
law 11994
subst 11992 11988 11936 11993 11995
spec 9883 11973 9892
subst 11987 11989 11937 11996 11997
refl 11983
law 11999
subst 11986 11982 11937 11998 12000
spec 9883 11974 9892
subst 11981 11983 11938 12001 12002
+ 9677 9730
+ 9676 12004
+ 9734 9744
+ 9733 12006
= 12007 9881
= 12006 1
+ 788 9685
+ 788 12010
+ 788 12011
+ 9676 12012
+ 787 9757
+ 787 12014
+ 787 12015
+ 9733 12016
= 12017 1
+ 9676 12011
+ 788 12019
+ 9733 12015
+ 787 12021
= 12022 9568
= 12021 1
+ 9676 12010
+ 788 12025
+ 9733 12014
+ 787 12027
= 12028 9568
spec 9883 9685 9892
refl 12026
law 12031
subst 12029 12025 11973 12030 12032
spec 9883 12010 9892
subst 12024 12026 11974 12033 12034
refl 12020
law 12036
subst 12023 12019 11974 12035 12037
spec 9883 12011 9892
subst 12018 12020 11975 12038 12039
+ 9676 9730
+ 9676 12041
+ 9733 9744
+ 9733 12043
= 12044 9881
= 12043 1
+ 9676 9729
+ 788 12047
+ 9733 9743
+ 787 12049
= 12050 9568
= 12049 1
+ 9676 9728
+ 788 12053
+ 9733 9742
+ 787 12055
= 12056 9568
spec 9883 9684 9892
refl 12054
law 12059
subst 12057 12053 12010 12058 12060
spec 9883 9728 9892
subst 12052 12054 12011 12061 12062
refl 12048
law 12064
subst 12051 12047 12011 12063 12065
spec 9883 9729 9892
subst 12046 12048 12012 12066 12067
refl 12042
law 12069
subst 12045 12041 12012 12068 12070
spec 10838 9730 10844
subst 12009 12042 12013 12071 12072
subst 12009 12013 11975 12040 12073
refl 12005
law 12075
subst 12008 12004 11975 12074 12076
spec 10853 9730 10854
subst 11972 12005 11976 12077 12078
subst 11972 11976 11938 12003 12079
refl 11968
law 12081
subst 11971 11967 11938 12080 12082
spec 10863 9730 10864
subst 11935 11968 11939 12083 12084
subst 11935 11939 11901 11966 12085
refl 11931
law 12087
subst 11934 11930 11901 12086 12088
spec 10873 9730 10874
subst 11898 11931 11902 12089 12090
subst 11898 11902 11864 11929 12091
refl 11894
law 12093
subst 11897 11893 11864 12092 12094
spec 10883 9730 10884
subst 11861 11894 11865 12095 12096
subst 11861 11865 11827 11892 12097
refl 11857
law 12099
subst 11860 11856 11827 12098 12100
spec 10893 9730 10894
subst 11824 11857 11828 12101 12102
subst 11824 11828 11790 11855 12103
refl 11820
law 12105
subst 11823 11819 11790 12104 12106
spec 10903 9730 10904
subst 11787 11820 11791 12107 12108
subst 11787 11791 11753 11818 12109
refl 11783
law 12111
subst 11786 11782 11753 12110 12112
spec 10913 9730 10914
subst 11750 11783 11754 12113 12114
subst 11750 11754 10964 11781 12115
refl 11746
law 12117
subst 11749 11745 10964 12116 12118
spec 10923 9730 10930
subst 11744 11746 10965 12119 12120
refl 11740
law 12122
subst 11743 11739 10965 12121 12123
spec 10938 9730 10939
subst 11738 11740 10966 12124 12125
refl 11734
law 12127
subst 11737 11733 10966 12126 12128
spec 10947 9730 10948
subst 11732 11734 10967 12129 12130
+ 10951 10951
+ 10954 10954
= 12133 1
+ 9730 10951
+ 9744 10954
= 12136 10945
= 10954 1
* 51 9729
+ 9598 12139
* 51 9743
+ 9601 12141
= 12142 1
+ 788 12139
+ 787 12141
= 12145 9568
= 12141 1
* 51 9728
+ 9598 12148
* 51 9742
+ 9601 12150
= 12151 1
+ 788 12148
+ 787 12150
= 12154 9568
= 12150 1
* 51 9684
+ 9598 12157
* 51 9741
+ 9601 12159
= 12160 1
+ 788 12157
+ 787 12159
= 12163 9568
= 12159 1
* 51 9676
* 51 9683
+ 12166 12167
* 51 9733
* 51 9740
+ 12169 12170
= 12171 1
+ 9676 12167
+ 9733 12170
= 12174 9881
= 12170 1
* 51 9682
+ 12166 12177
* 51 9739
+ 12169 12179
= 12180 1
+ 9676 12177
+ 9733 12179
= 12183 9881
= 12179 1
* 51 9681
+ 12166 12186
* 51 9738
+ 12169 12188
= 12189 1
+ 9676 12186
+ 9733 12188
= 12192 9881
= 12188 1
* 51 9680
+ 12166 12195
* 51 9737
+ 12169 12197
= 12198 1
+ 9676 12195
+ 9733 12197
= 12201 9881
= 12197 1
* 51 9679
+ 12166 12204
* 51 9736
+ 12169 12206
= 12207 1
+ 9676 12204
+ 9733 12206
= 12210 9881
= 12206 1
* 51 9678
+ 12166 12213
* 51 9735
+ 12169 12215
= 12216 1
+ 9676 12213
+ 9733 12215
= 12219 9881
= 12215 1
* 51 9677
+ 12166 12222
* 51 9734
+ 12169 12224
= 12225 1
+ 9676 12222
+ 9733 12224
= 12228 9881
= 12224 1
+ 12166 12166
+ 12169 12169
= 12232 1
+ 9676 12166
+ 9733 12169
= 12235 9881
spec 56 9676 1367
refl 12234
law 12238
subst 12236 12166 9676 12237 12239
+ 1 12169
= 12232 12241
refl 12231
law 12243
subst 12242 12166 9676 12237 12244
subst 12233 12234 9677 12240 12245
* 51 9881
+ 12169 55
= 12247 12248
spec 1982 9676 1983
spec 12249 9676 12250
subst 12230 12231 9677 12246 12251
refl 12227
law 12253
subst 12229 12222 9677 12252 12254
+ 1 12224
= 12225 12256
refl 12223
law 12258
subst 12257 12166 9676 12237 12259
subst 12226 12227 9678 12255 12260
spec 12249 9677 12250
subst 12221 12223 9678 12261 12262
refl 12218
law 12264
subst 12220 12213 9678 12263 12265
+ 1 12215
= 12216 12267
refl 12214
law 12269
subst 12268 12166 9676 12237 12270
subst 12217 12218 9679 12266 12271
spec 12249 9678 12250
subst 12212 12214 9679 12272 12273
refl 12209
law 12275
subst 12211 12204 9679 12274 12276
+ 1 12206
= 12207 12278
refl 12205
law 12280
subst 12279 12166 9676 12237 12281
subst 12208 12209 9680 12277 12282
spec 12249 9679 12250
subst 12203 12205 9680 12283 12284
refl 12200
law 12286
subst 12202 12195 9680 12285 12287
+ 1 12197
= 12198 12289
refl 12196
law 12291
subst 12290 12166 9676 12237 12292
subst 12199 12200 9681 12288 12293
spec 12249 9680 12250
subst 12194 12196 9681 12294 12295
refl 12191
law 12297
subst 12193 12186 9681 12296 12298
+ 1 12188
= 12189 12300
refl 12187
law 12302
subst 12301 12166 9676 12237 12303
subst 12190 12191 9682 12299 12304
spec 12249 9681 12250
subst 12185 12187 9682 12305 12306
refl 12182
law 12308
subst 12184 12177 9682 12307 12309
+ 1 12179
= 12180 12311
refl 12178
law 12313
subst 12312 12166 9676 12237 12314
subst 12181 12182 9683 12310 12315
spec 12249 9682 12250
subst 12176 12178 9683 12316 12317
refl 12173
law 12319
subst 12175 12167 9683 12318 12320
+ 1 12170
= 12171 12322
refl 12168
law 12324
subst 12323 12166 9676 12237 12325
subst 12172 12173 9684 12321 12326
spec 12249 9683 12250
subst 12165 12168 9684 12327 12328
refl 12162
law 12330
subst 12164 12157 9684 12329 12331
+ 1 12159
= 12160 12333
refl 12158
law 12335
subst 12334 9598 788 9615 12336
subst 12161 12162 9728 12332 12337
* 51 9568
+ 9601 55
= 12339 12340
spec 1982 788 1983
spec 12341 9684 12342
subst 12156 12158 9728 12338 12343
refl 12153
law 12345
subst 12155 12148 9728 12344 12346
+ 1 12150
= 12151 12348
refl 12149
law 12350
subst 12349 9598 788 9615 12351
subst 12152 12153 9729 12347 12352
spec 12341 9728 12342
subst 12147 12149 9729 12353 12354
refl 12144
law 12356
subst 12146 12139 9729 12355 12357
+ 1 12141
= 12142 12359
refl 12140
law 12361
subst 12360 9598 788 9615 12362
subst 12143 12144 9730 12358 12363
spec 12341 9729 12342
subst 12138 12140 9730 12364 12365
refl 12135
law 12367
subst 12137 10951 9730 12366 12368
+ 1 10954
= 12133 12370
refl 12132
law 12372
subst 12371 10951 9730 12366 12373
subst 12134 12135 11730 12369 12374
spec 2361 9730 2367
subst 11729 12132 11730 12375 12376
subst 11729 11730 10967 12131 12377
refl 11726
law 12379
subst 11728 11721 10967 12378 12380
+ 1 11723
= 11724 12382
refl 11722
law 12384
subst 12383 10951 9730 12366 12385
subst 11725 11726 10968 12381 12386
spec 2381 9730 2382
subst 10961 11722 10968 12387 12388
subst 10961 10968 9755 11720 12389
refl 10958
law 12391
subst 10960 10952 9755 12390 12392
+ 1 10955
= 10956 12394
refl 10953
law 12396
subst 12395 10951 9730 12366 12397
subst 10957 10958 9756 12393 12398
spec 9470 9730 9471
subst 9746 10953 9756 12399 12400
subst 9746 9756 9723 10950 12401
* 2122 8944
* 2122 8947
= 12404 9468
= 8947 1
+ 51 9480
* 12407 9480
+ 51 9483
* 12409 9483
= 12410 1
+ 9480 9684
+ 9483 9741
= 12413 1
+ 9479 9684
+ 788 12415
+ 9482 9741
+ 787 12417
= 12418 9568
+ 9482 1
+ 787 9568
= 12420 12421
spec 10928 788 10929
spec 12422 9684 12423
refl 12416
law 12425
subst 12419 12415 9729 12424 12426
+ 9483 1
+ 787 12420
= 12428 12429
spec 10928 9479 10929
spec 12430 9684 12431
subst 12414 12416 9730 12427 12432
* 51 9480
* 9480 9480
+ 12434 12435
* 51 9483
* 9483 9483
+ 12437 12438
= 12439 1
+ 9480 12435
+ 9483 12438
= 12442 12428
= 12438 1
+ 9678 9681
+ 9735 9738
= 12446 1
+ 9677 9681
+ 9676 12448
+ 9734 9738
+ 9733 12450
= 12451 9881
spec 10838 9681 10844
refl 12449
law 12454
subst 12452 12448 9683 12453 12455
spec 10853 9681 10854
subst 12447 12449 9684 12456 12457
* 788 9480
* 9479 9480
+ 12459 12460
* 787 9483
* 9482 9483
+ 12462 12463
= 12464 1
+ 9678 12460
+ 9735 12463
= 12467 10851
= 12463 1
+ 9678 9678
+ 9735 9735
= 12471 1
+ 9677 9678
+ 9676 12473
+ 9734 9735
+ 9733 12475
= 12476 9881
spec 10838 9678 10844
refl 12474
law 12479
subst 12477 12473 9680 12478 12480
spec 10853 9678 10854
subst 12472 12474 9681 12481 12482
+ 12459 12459
+ 12462 12462
= 12485 1
+ 9678 12459
+ 9735 12462
= 12488 10851
= 12462 1
* 788 788
* 788 9479
+ 12491 12492
* 787 787
* 787 9482
+ 12494 12495
= 12496 1
+ 9676 12492
+ 9733 12495
= 12499 9881
= 12495 1
+ 12491 12491
+ 12494 12494
= 12503 1
+ 9676 12491
+ 9733 12494
= 12506 9881
* 787 1
* 364 9211
= 12508 12509
spec 9222 127 9223
spec 12510 788 12511
refl 12505
law 12513
subst 12507 12491 9676 12512 12514
+ 1 12494
= 12503 12516
refl 12502
law 12518
subst 12517 12491 9676 12512 12519
subst 12504 12505 9677 12515 12520
* 787 9568
+ 12494 12508
= 12522 12523
* 4155 8
* 4155 5
+ 12526 9552
= 12525 12527
all 12528
spec 74 788 1367
spec 12529 788 12530
spec 12524 788 12531
subst 12501 12502 9677 12521 12532
refl 12498
law 12534
subst 12500 12492 9677 12533 12535
+ 1 12495
= 12496 12537
refl 12493
law 12539
subst 12538 12491 9676 12512 12540
subst 12497 12498 9678 12536 12541
spec 12524 9479 12531
subst 12490 12493 9678 12542 12543
refl 12487
law 12545
subst 12489 12459 9678 12544 12546
+ 1 12462
= 12485 12548
refl 12484
law 12550
subst 12549 12459 9678 12544 12551
subst 12486 12487 12470 12547 12552
* 9482 1
+ 12508 12508
= 12554 12555
* 10924 1
+ 9552 59
= 12557 12558
all 12559
spec 80 788 1367
spec 12560 788 12561
spec 12556 9480 12562
subst 12469 12484 12470 12553 12563
subst 12469 12470 9681 12483 12564
refl 12466
law 12566
subst 12468 12460 9681 12565 12567
+ 1 12463
= 12464 12569
refl 12461
law 12571
subst 12570 12459 9678 12544 12572
subst 12465 12466 12445 12568 12573
* 9483 1
+ 12508 12554
= 12575 12576
spec 12560 9479 12561
spec 12577 9480 12578
subst 12444 12461 12445 12574 12579
subst 12444 12445 9684 12458 12580
refl 12441
law 12582
subst 12443 12435 9684 12581 12583
+ 1 12438
= 12439 12585
= 12437 1
* 51 9479
+ 9598 12588
* 51 9482
+ 9601 12590
= 12591 1
+ 788 12588
+ 787 12590
= 12594 9568
= 12590 1
spec 12341 788 12342
subst 12596 9609 9479 9624 12597
refl 12593
law 12599
subst 12595 12588 9479 12598 12600
+ 1 12590
= 12591 12602
refl 12589
law 12604
subst 12603 9598 788 9615 12605
subst 12592 12593 9480 12601 12606
spec 12341 9479 12342
subst 12587 12589 9480 12607 12608
refl 12436
law 12610
subst 12586 12434 9480 12609 12611
subst 12440 12441 12412 12584 12612
* 12409 1
+ 55 12575
= 12614 12615
spec 2365 9480 2366
spec 12616 9480 12617
subst 12411 12436 12412 12613 12618
subst 12411 12412 9730 12433 12619
* 12407 789
* 12409 4156
= 12622 12614
refl 12621
law 12624
subst 12623 789 9480 9643 12625
= 8947 9663
= 8940 216
refl 790
law 12629
subst 12628 789 9480 9643 12630
refl 8944
law 12632
subst 12627 790 12407 12631 12633
subst 12406 12621 12408 12626 12634
subst 12406 12408 9730 12620 12635
refl 12403
law 12637
subst 12405 8944 9730 12636 12638
* 1 8947
= 8948 12640
refl 8945
law 12642
subst 12641 851 2122 2224 12643
subst 9727 12403 9731 12639 12644
subst 9727 9731 9723 12402 12645
subst 9726 8945 9723 12646 9672
subst 9725 8946 9724 12647 9672
+ 788 9480
+ 788 12649
+ 788 12650
+ 51 12651
* 12652 12652
+ 787 9483
+ 787 12654
+ 787 12655
+ 51 12656
* 12657 12657
= 12658 1
+ 12652 9717
+ 9733 9821
+ 787 12661
+ 787 12662
+ 787 12663
+ 787 12664
+ 787 12665
+ 787 12666
+ 12657 12667
= 12668 1
+ 12651 9717
+ 51 12670
+ 12656 12667
+ 51 12672
= 12673 216
= 12672 1
+ 12650 9717
+ 788 12676
+ 12655 12667
+ 787 12678
= 12679 9568
= 12678 1
+ 12649 9717
+ 788 12682
+ 12654 12667
+ 787 12684
= 12685 9568
= 12684 1
+ 9480 9717
+ 788 12688
+ 9483 12667
+ 787 12690
= 12691 9568
= 12690 1
+ 9479 9717
+ 788 12694
+ 9482 12667
+ 787 12696
= 12697 9568
spec 12422 9717 12423
refl 12695
law 12700
subst 12698 12694 9719 12699 12701
spec 12430 9717 12431
subst 12693 12695 9720 12702 12703
refl 12689
law 12705
subst 12692 12688 9720 12704 12706
+ 12654 1
+ 787 12428
= 12708 12709
spec 10928 9480 10929
spec 12710 9717 12711
subst 12687 12689 9721 12707 12712
refl 12683
law 12714
subst 12686 12682 9721 12713 12715
+ 12655 1
+ 787 12708
= 12717 12718
spec 10928 12649 10929
spec 12719 9717 12720
subst 12681 12683 9722 12716 12721
refl 12677
law 12723
subst 12680 12676 9722 12722 12724
+ 12656 1
+ 787 12717
= 12726 12727
spec 10928 12650 10929
spec 12728 9717 12729
subst 12675 12677 9723 12725 12730
refl 12671
law 12732
subst 12674 12670 9723 12731 12733
+ 12657 1
+ 51 12726
= 12735 12736
spec 1936 12651 1937
spec 12737 9717 12738
subst 12669 12671 9724 12734 12739
* 51 12652
* 12651 12652
+ 12741 12742
* 51 12657
* 12656 12657
+ 12744 12745
= 12746 1
+ 12652 12742
+ 12657 12745
= 12749 12735
= 12745 1
+ 788 9681
+ 12752 10404
+ 787 9738
+ 12754 10414
= 12755 1
+ 9681 10404
+ 788 12757
+ 9738 10414
+ 787 12759
= 12760 9568
= 12759 1
+ 9680 10404
+ 9676 12763
+ 9737 10414
+ 9733 12765
= 12766 9881
= 12765 1
+ 9679 10404
+ 9676 12769
+ 9736 10414
+ 9733 12771
= 12772 9881
= 12771 1
+ 9678 10404
+ 9676 12775
+ 9735 10414
+ 9733 12777
= 12778 9881
= 12777 1
+ 9677 10404
+ 9676 12781
+ 9734 10414
+ 9733 12783
= 12784 9881
= 12783 1
+ 9676 10439
+ 9733 10441
= 12788 9881
refl 12787
law 12790
subst 12789 10439 10289 10488 12791
spec 10838 10404 10844
subst 12786 12787 10324 12792 12793
subst 12786 10324 10174 10373 12794
refl 12782
law 12796
subst 12785 12781 10174 12795 12797
spec 10853 10404 10854
subst 12780 12782 10209 12798 12799
subst 12780 10209 10059 10258 12800
refl 12776
law 12802
subst 12779 12775 10059 12801 12803
spec 10863 10404 10864
subst 12774 12776 10094 12804 12805
subst 12774 10094 9944 10143 12806
refl 12770
law 12808
subst 12773 12769 9944 12807 12809
spec 10873 10404 10874
subst 12768 12770 9979 12810 12811
subst 12768 9979 9808 10028 12812
refl 12764
law 12814
subst 12767 12763 9808 12813 12815
spec 10883 10404 10884
subst 12762 12764 9851 12816 12817
subst 12762 9851 9716 9913 12818
refl 12758
law 12820
subst 12761 12757 9716 12819 12821
+ 12754 1
+ 787 10881
= 12823 12824
spec 10928 9681 10929
spec 12825 10404 12826
subst 12756 12758 9717 12822 12827
* 788 12652
* 12650 12652
+ 12829 12830
* 787 12657
* 12655 12657
+ 12832 12833
= 12834 1
+ 12752 12830
+ 12754 12833
= 12837 12823
= 12833 1
+ 12752 11150
+ 12754 11157
= 12841 1
+ 9681 11150
+ 788 12843
+ 9738 11157
+ 787 12845
= 12846 9568
= 12845 1
+ 9680 11150
+ 9676 12849
+ 9737 11157
+ 9733 12851
= 12852 9881
= 12851 1
+ 9679 11150
+ 9676 12855
+ 9736 11157
+ 9733 12857
= 12858 9881
= 12857 1
+ 9678 11150
+ 9676 12861
+ 9735 11157
+ 9733 12863
= 12864 9881
= 12863 1
+ 9677 11150
+ 9676 12867
+ 9734 11157
+ 9733 12869
= 12870 9881
= 12869 1
+ 9676 11168
+ 9733 11170
= 12874 9881
refl 12873
law 12876
subst 12875 11168 11074 11206 12877
spec 10838 11150 10844
subst 12872 12873 11092 12878 12879
subst 12872 11092 10998 11130 12880
refl 12868
law 12882
subst 12871 12867 10998 12881 12883
spec 10853 11150 10854
subst 12866 12868 11016 12884 12885
subst 12866 11016 9750 11054 12886
refl 12862
law 12888
subst 12865 12861 9750 12887 12889
spec 10863 11150 10864
subst 12860 12862 10769 12890 12891
subst 12860 10769 10633 10807 12892
refl 12856
law 12894
subst 12859 12855 10633 12893 12895
spec 10873 11150 10874
subst 12854 12856 10675 12896 12897
subst 12854 10675 10518 10713 12898
refl 12850
law 12900
subst 12853 12849 10518 12899 12901
spec 10883 11150 10884
subst 12848 12850 10560 12902 12903
subst 12848 10560 10403 10598 12904
refl 12844
law 12906
subst 12847 12843 10403 12905 12907
spec 12825 11150 12826
subst 12842 12844 10404 12908 12909
* 12649 12652
+ 12829 12911
* 12654 12657
+ 12832 12913
= 12914 1
+ 12752 12911
+ 12754 12913
= 12917 12823
= 12913 1
+ 12752 10964
+ 12754 10971
= 12921 1
+ 9681 10964
+ 788 12923
+ 9738 10971
+ 787 12925
= 12926 9568
= 12925 1
+ 9680 10964
+ 9676 12929
+ 9737 10971
+ 9733 12931
= 12932 9881
= 12931 1
+ 9679 10964
+ 9676 12935
+ 9736 10971
+ 9733 12937
= 12938 9881
= 12937 1
+ 9678 10964
+ 9676 12941
+ 9735 10971
+ 9733 12943
= 12944 9881
= 12943 1
+ 9677 10964
+ 9676 12947
+ 9734 10971
+ 9733 12949
= 12950 9881
= 12949 1
+ 9676 11615
+ 9733 11617
= 12954 9881
refl 12953
law 12956
subst 12955 11615 11529 11642 12957
spec 10838 10964 10844
subst 12952 12953 11554 12958 12959
subst 12952 11554 11453 11581 12960
refl 12948
law 12962
subst 12951 12947 11453 12961 12963
spec 10853 10964 10854
subst 12946 12948 11478 12964 12965
subst 12946 11478 11377 11505 12966
refl 12942
law 12968
subst 12945 12941 11377 12967 12969
spec 10863 10964 10864
subst 12940 12942 11402 12970 12971
subst 12940 11402 11301 11429 12972
refl 12936
law 12974
subst 12939 12935 11301 12973 12975
spec 10873 10964 10874
subst 12934 12936 11326 12976 12977
subst 12934 11326 11225 11353 12978
refl 12930
law 12980
subst 12933 12929 11225 12979 12981
spec 10883 10964 10884
subst 12928 12930 11250 12982 12983
subst 12928 11250 11149 11277 12984
refl 12924
law 12986
subst 12927 12923 11149 12985 12987
spec 12825 10964 12826
subst 12922 12924 11150 12988 12989
* 9480 12652
+ 12829 12991
* 9483 12657
+ 12832 12993
= 12994 1
+ 12752 12991
+ 12754 12993
= 12997 12823
= 12993 1
+ 12752 11937
+ 12754 11941
= 13001 1
+ 9681 11937
+ 788 13003
+ 9738 11941
+ 787 13005
= 13006 9568
= 13005 1
+ 9680 11937
+ 9676 13009
+ 9737 11941
+ 9733 13011
= 13012 9881
= 13011 1
+ 9679 11937
+ 9676 13015
+ 9736 11941
+ 9733 13017
= 13018 9881
= 13017 1
+ 9678 11937
+ 9676 13021
+ 9735 11941
+ 9733 13023
= 13024 9881
= 13023 1
+ 9677 11937
+ 9676 13027
+ 9734 11941
+ 9733 13029
= 13030 9881
= 13029 1
+ 9676 11945
+ 9733 11947
= 13034 9881
refl 13033
law 13036
subst 13035 11945 11900 11961 13037
spec 10838 11937 10844
subst 13032 13033 11908 13038 13039
subst 13032 11908 11863 11924 13040
refl 13028
law 13042
subst 13031 13027 11863 13041 13043
spec 10853 11937 10854
subst 13026 13028 11871 13044 13045
subst 13026 11871 11826 11887 13046
refl 13022
law 13048
subst 13025 13021 11826 13047 13049
spec 10863 11937 10864
subst 13020 13022 11834 13050 13051
subst 13020 11834 11789 11850 13052
refl 13016
law 13054
subst 13019 13015 11789 13053 13055
spec 10873 11937 10874
subst 13014 13016 11797 13056 13057
subst 13014 11797 11752 11813 13058
refl 13010
law 13060
subst 13013 13009 11752 13059 13061
spec 10883 11937 10884
subst 13008 13010 11760 13062 13063
subst 13008 11760 10963 11776 13064
refl 13004
law 13066
subst 13007 13003 10963 13065 13067
spec 12825 11937 12826
subst 13002 13004 10964 13068 13069
* 9479 12652
+ 12829 13071
* 9482 12657
+ 12832 13073
= 13074 1
+ 12752 13071
+ 12754 13073
= 13077 12823
= 13073 1
+ 12752 12752
+ 12754 12754
= 13081 1
+ 9681 12752
+ 788 13083
+ 9738 12754
+ 787 13085
= 13086 9568
= 13085 1
+ 9680 12752
+ 9676 13089
+ 9737 12754
+ 9733 13091
= 13092 9881
= 13091 1
+ 9679 12752
+ 9676 13095
+ 9736 12754
+ 9733 13097
= 13098 9881
= 13097 1
+ 9678 12752
+ 9676 13101
+ 9735 12754
+ 9733 13103
= 13104 9881
= 13103 1
+ 788 9683
+ 9676 13107
spec 9883 9683 9892
+ 9677 12752
+ 9676 13110
+ 9734 12754
+ 9733 13112
= 13113 9881
= 13112 1
+ 788 9682
+ 9676 13116
spec 9883 9682 9892
+ 9676 12752
+ 9676 13119
+ 9733 12754
+ 9733 13121
= 13122 9881
spec 9883 9681 9892
refl 13120
law 13125
subst 13123 13119 13116 13124 13126
spec 10838 12752 10844
subst 13115 13120 13117 13127 13128
subst 13115 13117 13107 13118 13129
refl 13111
law 13131
subst 13114 13110 13107 13130 13132
spec 10853 12752 10854
subst 13106 13111 13108 13133 13134
subst 13106 13108 9728 13109 13135
refl 13102
law 13137
subst 13105 13101 9728 13136 13138
spec 10863 12752 10864
subst 13100 13102 12053 13139 13140
subst 13100 12053 12010 12058 13141
refl 13096
law 13143
subst 13099 13095 12010 13142 13144
spec 10873 12752 10874
subst 13094 13096 12025 13145 13146
subst 13094 12025 11973 12030 13147
refl 13090
law 13149
subst 13093 13089 11973 13148 13150
spec 10883 12752 10884
subst 13088 13090 11988 13151 13152
subst 13088 11988 11936 11993 13153
refl 13084
law 13155
subst 13087 13083 11936 13154 13156
spec 12825 12752 12826
subst 13082 13084 11937 13157 13158
+ 12829 12829
+ 12832 12832
= 13161 1
+ 12752 12829
+ 12754 12832
= 13164 12823
= 12832 1
* 788 51
* 788 12651
+ 13167 13168
* 787 51
* 787 12656
+ 13170 13171
= 13172 1
+ 788 13168
+ 787 13171
= 13175 9568
= 13171 1
* 788 12650
+ 12491 13178
* 787 12655
+ 12494 13180
= 13181 1
+ 9676 13178
+ 9733 13180
= 13184 9881
= 13180 1
* 788 12649
+ 12491 13187
* 787 12654
+ 12494 13189
= 13190 1
+ 9676 13187
+ 9733 13189
= 13193 9881
= 13189 1
+ 12491 12459
+ 12494 12462
= 13197 1
+ 9676 12459
+ 9733 12462
= 13200 9881
refl 13199
law 13202
subst 13201 12459 9678 12544 13203
= 13197 12548
refl 13196
law 13206
subst 13205 12491 9676 12512 13207
subst 13198 13199 9679 13204 13208
spec 12524 9480 12531
subst 13195 13196 9679 13209 13210
refl 13192
law 13212
subst 13194 13187 9679 13211 13213
+ 1 13189
= 13190 13215
refl 13188
law 13217
subst 13216 12491 9676 12512 13218
subst 13191 13192 9680 13214 13219
spec 12524 12649 12531
subst 13186 13188 9680 13220 13221
refl 13183
law 13223
subst 13185 13178 9680 13222 13224
+ 1 13180
= 13181 13226
refl 13179
law 13228
subst 13227 12491 9676 12512 13229
subst 13182 13183 9681 13225 13230
spec 12524 12650 12531
subst 13177 13179 9681 13231 13232
refl 13174
law 13234
subst 13176 13168 9681 13233 13235
+ 1 13171
= 13172 13237
spec 53 788 1367
refl 13169
law 13240
subst 13238 13167 788 13239 13241
subst 13173 13174 12752 13236 13242
* 787 216
+ 13170 12508
= 13244 13245
spec 12529 51 12530
spec 13246 12651 13247
subst 13166 13169 12752 13243 13248
refl 13163
law 13250
subst 13165 12829 12752 13249 13251
+ 1 12832
= 13161 13253
refl 13160
law 13255
subst 13254 12829 12752 13249 13256
subst 13162 13163 13080 13252 13257
spec 12556 12652 12562
subst 13079 13160 13080 13258 13259
subst 13079 13080 11937 13159 13260
refl 13076
law 13262
subst 13078 13071 11937 13261 13263
+ 1 13073
= 13074 13265
refl 13072
law 13267
subst 13266 12829 12752 13249 13268
subst 13075 13076 13000 13264 13269
spec 12577 12652 12578
subst 12999 13072 13000 13270 13271
subst 12999 13000 10964 13070 13272
refl 12996
law 13274
subst 12998 12991 10964 13273 13275
+ 1 12993
= 12994 13277
refl 12992
law 13279
subst 13278 12829 12752 13249 13280
subst 12995 12996 12920 13276 13281
* 12654 1
+ 12508 12575
= 13283 13284
spec 12560 9480 12561
spec 13285 12652 13286
subst 12919 12992 12920 13282 13287
subst 12919 12920 11150 12990 13288
refl 12916
law 13290
subst 12918 12911 11150 13289 13291
+ 1 12913
= 12914 13293
refl 12912
law 13295
subst 13294 12829 12752 13249 13296
subst 12915 12916 12840 13292 13297
* 12655 1
+ 12508 13283
= 13299 13300
spec 12560 12649 12561
spec 13301 12652 13302
subst 12839 12912 12840 13298 13303
subst 12839 12840 10404 12910 13304
refl 12836
law 13306
subst 12838 12830 10404 13305 13307
+ 1 12833
= 12834 13309
refl 12831
law 13311
subst 13310 12829 12752 13249 13312
subst 12835 12836 12753 13308 13313
* 12656 1
+ 12508 13299
= 13315 13316
spec 12560 12650 12561
spec 13317 12652 13318
subst 12751 12831 12753 13314 13319
subst 12751 12753 9717 12828 13320
refl 12748
law 13322
subst 12750 12742 9717 13321 13323
+ 1 12745
= 12746 13325
= 12744 1
* 51 12651
+ 1551 13328
* 51 12656
+ 1551 13330
= 13331 1
+ 51 13328
+ 51 13330
= 13334 216
= 13330 1
* 51 12650
+ 9598 13337
* 51 12655
+ 9601 13339
= 13340 1
+ 788 13337
+ 787 13339
= 13343 9568
= 13339 1
* 51 12649
+ 9598 13346
* 51 12654
+ 9601 13348
= 13349 1
+ 788 13346
+ 787 13348
= 13352 9568
= 13348 1
+ 9598 12434
+ 9601 12437
= 13356 1
+ 788 12434
+ 787 12437
= 13359 9568
refl 13358
law 13361
subst 13360 12434 9480 12609 13362
+ 1 12437
= 13356 13364
refl 13355
law 13366
subst 13365 9598 788 9615 13367
subst 13357 13358 12649 13363 13368
spec 12341 9480 12342
subst 13354 13355 12649 13369 13370
refl 13351
law 13372
subst 13353 13346 12649 13371 13373
+ 1 13348
= 13349 13375
refl 13347
law 13377
subst 13376 9598 788 9615 13378
subst 13350 13351 12650 13374 13379
spec 12341 12649 12342
subst 13345 13347 12650 13380 13381
refl 13342
law 13383
subst 13344 13337 12650 13382 13384
+ 1 13339
= 13340 13386
refl 13338
law 13388
subst 13387 9598 788 9615 13389
subst 13341 13342 12651 13385 13390
spec 12341 12650 12342
subst 13336 13338 12651 13391 13392
refl 13333
law 13394
subst 13335 13328 12651 13393 13395
+ 1 13330
= 13331 13397
refl 13329
law 13399
subst 13398 1551 51 1965 13400
subst 13332 13333 12652 13396 13401
spec 1977 12651 1984
subst 13327 13329 12652 13402 13403
refl 12743
law 13405
subst 13326 12741 12652 13404 13406
subst 12747 12748 12660 13324 13407
* 12657 1
+ 55 13315
= 13409 13410
spec 2365 12651 2366
spec 13411 12652 13412
subst 12659 12743 12660 13408 13413
subst 12659 12660 9724 12740 13414
* 12652 8938
* 12657 8941
= 13417 13409
= 8941 1
+ 12407 9480
+ 12409 9483
= 13421 1
+ 9480 9480
+ 51 13423
+ 9483 9483
+ 51 13425
= 13426 216
= 13425 1
+ 9479 9480
+ 788 13429
+ 9482 9483
+ 787 13431
= 13432 9568
spec 12422 9480 12423
refl 13430
law 13435
subst 13433 13429 12650 13434 13436
spec 12430 9480 12431
subst 13428 13430 12651 13437 13438
refl 13424
law 13440
subst 13427 13423 12651 13439 13441
+ 12409 1
+ 51 12428
= 13443 13444
spec 1936 9480 1937
spec 13445 9480 13446
subst 13422 13424 12652 13442 13447
+ 12407 789
+ 12409 4156
= 13450 13443
refl 13449
law 13452
subst 13451 789 9480 9643 13453
+ 1 4156
= 8941 13455
refl 8938
law 13457
subst 13456 790 12407 12631 13458
subst 13419 13449 13420 13454 13459
subst 13419 13420 12652 13448 13460
refl 13416
law 13462
subst 13418 8938 12652 13461 13463
* 1 8941
= 8942 13465
refl 8939
law 13467
subst 13466 8938 12652 13461 13468
subst 8943 13416 12653 13464 13469
subst 8943 12653 9724 13415 13470
subst 8943 9724 8946 12648 13471
subst 8943 8946 762 9674 13472
* 13455 13455
= 8936 13474
refl 8935
law 13476
subst 13475 787 790 1367 13477
subst 8937 8939 762 13473 13478
= 803 775
refl 758
law 13481
subst 13480 17 797 1367 13482
subst 8934 8935 762 13479 13483
mp 763 1367 13484
+ 764 759
= 802 13486
* 759 112
+ 13488 1
= 8 13489
= 5 13488
imp 13490 13491
spec 40 1 1367
spec 39 764 13493
spec 13492 759 13494
+ 5 759
= 13496 1
= 788 1
* 792 792
* 759 512
* 13500 13500
= 13501 1
* 759 787
+ 13503 13503
+ 13504 0
* 759 4155
+ 13506 13506
+ 13507 0
= 13508 1
* 759 790
+ 13503 13510
+ 13511 0
* 759 8940
+ 13506 13513
+ 13514 0
= 13515 1
* 759 797
+ 13517 759
+ 4158 759
* 759 1
+ 13520 759
= 13519 13521
subst 7812 17 797 1367 7948
refl 13518
law 13524
subst 13522 797 17 13523 13525
+ 788 9482
+ 788 13527
+ 788 13528
+ 788 13529
+ 788 13530
+ 788 13531
+ 51 13532
+ 51 13533
= 1 13519
= 13519 1
+ 13532 1924
+ 4155 4155
+ 787 13538
+ 787 13539
+ 787 13540
+ 787 13541
+ 787 13542
+ 787 13543
+ 13544 1924
= 13545 1
+ 51 13531
+ 51 13547
+ 788 13548
+ 51 13543
+ 51 13550
+ 787 13551
= 13552 1
+ 788 13547
+ 51 13554
+ 787 13550
+ 51 13556
= 13557 216
+ 787 216
+ 51 9568
= 13559 13560
+ 4155 1
+ 5 13562
= 10926 13563
all 13564
spec 34 788 1367
spec 13565 51 13566
spec 13561 13531 13567
refl 13555
law 13569
subst 13558 13554 13533 13568 13570
spec 13561 13547 13567
subst 13553 13555 13534 13571 13572
+ 13531 1924
+ 788 13574
+ 13543 1924
+ 787 13576
= 13577 9568
= 13576 1
+ 51 13530
+ 51 13580
+ 788 13581
+ 51 13542
+ 51 13583
+ 787 13584
= 13585 1
+ 788 13580
+ 51 13587
+ 787 13583
+ 51 13589
= 13590 216
spec 13561 13530 13567
refl 13588
law 13593
subst 13591 13587 13547 13592 13594
spec 13561 13580 13567
subst 13586 13588 13548 13595 13596
+ 13530 1924
+ 788 13598
+ 13542 1924
+ 787 13600
= 13601 9568
= 13600 1
+ 51 13529
+ 51 13604
+ 788 13605
+ 51 13541
+ 51 13607
+ 787 13608
= 13609 1
+ 788 13604
+ 51 13611
+ 787 13607
+ 51 13613
= 13614 216
spec 13561 13529 13567
refl 13612
law 13617
subst 13615 13611 13580 13616 13618
spec 13561 13604 13567
subst 13610 13612 13581 13619 13620
+ 13529 1924
+ 788 13622
+ 13541 1924
+ 787 13624
= 13625 9568
= 13624 1
+ 51 13528
+ 51 13628
+ 788 13629
+ 51 13540
+ 51 13631
+ 787 13632
= 13633 1
+ 788 13628
+ 51 13635
+ 787 13631
+ 51 13637
= 13638 216
spec 13561 13528 13567
refl 13636
law 13641
subst 13639 13635 13604 13640 13642
spec 13561 13628 13567
subst 13634 13636 13605 13643 13644
+ 13528 1924
+ 788 13646
+ 13540 1924
+ 787 13648
= 13649 9568
= 13648 1
+ 51 13527
+ 51 13652
+ 788 13653
+ 51 13539
+ 51 13655
+ 787 13656
= 13657 1
+ 788 13652
+ 51 13659
+ 787 13655
+ 51 13661
= 13662 216
spec 13561 13527 13567
refl 13660
law 13665
subst 13663 13659 13628 13664 13666
spec 13561 13652 13567
subst 13658 13660 13629 13667 13668
+ 13527 1924
+ 788 13670
+ 13539 1924
+ 787 13672
= 13673 9568
= 13672 1
+ 51 9482
+ 51 13676
+ 788 13677
+ 51 13538
+ 51 13679
+ 787 13680
= 13681 1
+ 788 13676
+ 51 13683
+ 787 13679
+ 51 13685
= 13686 216
spec 13561 9482 13567
refl 13684
law 13689
subst 13687 13683 13652 13688 13690
spec 13561 13676 13567
subst 13682 13684 13653 13691 13692
+ 9482 1924
+ 788 13694
+ 13538 1924
+ 787 13696
= 13697 9568
= 13696 1
+ 51 787
+ 51 13700
+ 787 13701
+ 51 4155
+ 51 13703
+ 4155 13704
= 13705 1
+ 787 13700
+ 51 13707
+ 4155 13703
+ 51 13709
= 13710 216
+ 4155 216
+ 51 13562
= 13712 13713
+ 5276 8
+ 5276 1
+ 5 13716
= 13715 13717
all 13718
spec 34 787 1367
spec 13719 51 13720
spec 13714 787 13721
refl 13708
law 13723
subst 13711 13707 13676 13722 13724
spec 13714 13700 13721
subst 13706 13708 13677 13725 13726
+ 787 1924
+ 787 13728
+ 4155 1924
+ 4155 13730
= 13731 13562
= 13730 1
+ 787 51
+ 51 13734
+ 4155 51
+ 51 13736
= 13737 216
+ 1 4155
= 13562 13739
spec 15 787 1367
spec 13740 51 13741
refl 13735
law 13743
subst 13738 13734 13700 13742 13744
spec 13714 51 13721
subst 13733 13735 13701 13745 13746
refl 13729
law 13748
subst 13732 13728 13701 13747 13749
+ 13538 1
+ 4155 13562
= 13751 13752
+ 5276 5
+ 13754 1
= 13755 13715
all 13756
spec 23 787 1367
spec 13757 787 13758
spec 13753 1924 13759
subst 13699 13729 13702 13750 13760
subst 13699 13702 13677 13727 13761
refl 13695
law 13763
subst 13698 13694 13677 13762 13764
+ 13539 1
+ 787 13751
= 13766 13767
spec 10928 9482 10929
spec 13768 1924 13769
subst 13675 13695 13678 13765 13770
subst 13675 13678 13653 13693 13771
refl 13671
law 13773
subst 13674 13670 13653 13772 13774
+ 13540 1
+ 787 13766
= 13776 13777
spec 10928 13527 10929
spec 13778 1924 13779
subst 13651 13671 13654 13775 13780
subst 13651 13654 13629 13669 13781
refl 13647
law 13783
subst 13650 13646 13629 13782 13784
+ 13541 1
+ 787 13776
= 13786 13787
spec 10928 13528 10929
spec 13788 1924 13789
subst 13627 13647 13630 13785 13790
subst 13627 13630 13605 13645 13791
refl 13623
law 13793
subst 13626 13622 13605 13792 13794
+ 13542 1
+ 787 13786
= 13796 13797
spec 10928 13529 10929
spec 13798 1924 13799
subst 13603 13623 13606 13795 13800
subst 13603 13606 13581 13621 13801
refl 13599
law 13803
subst 13602 13598 13581 13802 13804
+ 13543 1
+ 787 13796
= 13806 13807
spec 10928 13530 10929
spec 13808 1924 13809
subst 13579 13599 13582 13805 13810
subst 13579 13582 13548 13597 13811
refl 13575
law 13813
subst 13578 13574 13548 13812 13814
+ 13544 1
+ 787 13806
= 13816 13817
spec 10928 13531 10929
spec 13818 1924 13819
subst 13546 13575 13549 13815 13820
subst 13546 13549 13534 13573 13821
+ 13532 759
+ 13544 759
= 13824 13816
refl 13823
law 13826
subst 13825 759 1924 2003 13827
= 13519 802
= 4158 1
+ 788 787
+ 788 13831
+ 788 13832
* 1924 13833
+ 787 4155
+ 787 13835
+ 787 13836
* 1924 13837
= 13838 1
+ 13833 13833
+ 13837 13837
= 13841 1
+ 13832 13833
+ 788 13843
+ 13836 13837
+ 787 13845
= 13846 9568
= 13845 1
+ 13831 13833
+ 788 13849
+ 13835 13837
+ 787 13851
= 13852 9568
= 13851 1
+ 787 13833
+ 788 13855
+ 4155 13837
+ 787 13857
= 13858 9568
= 13857 1
+ 787 13832
+ 788 13861
+ 4155 13836
+ 787 13863
= 13864 9568
= 13863 1
+ 787 13831
+ 788 13867
+ 4155 13835
+ 787 13869
= 13870 9568
+ 4155 9568
+ 787 13562
= 13872 13873
spec 13719 788 13720
spec 13874 787 13875
refl 13868
law 13877
subst 13871 13867 13527 13876 13878
spec 13874 13831 13875
subst 13866 13868 13528 13879 13880
refl 13862
law 13882
subst 13865 13861 13528 13881 13883
spec 13874 13832 13875
subst 13860 13862 13529 13884 13885
refl 13856
law 13887
subst 13859 13855 13529 13886 13888
+ 13835 1
= 13890 13873
spec 10928 787 10929
spec 13891 13833 13892
subst 13854 13856 13530 13889 13893
refl 13850
law 13895
subst 13853 13849 13530 13894 13896
+ 13836 1
+ 787 13890
= 13898 13899
spec 10928 13831 10929
spec 13900 13833 13901
subst 13848 13850 13531 13897 13902
refl 13844
law 13904
subst 13847 13843 13531 13903 13905
+ 13837 1
+ 787 13898
= 13907 13908
spec 10928 13832 10929
spec 13909 13833 13910
subst 13842 13844 13532 13906 13911
* 51 13833
+ 13913 13913
* 51 13837
+ 13915 13915
= 13916 1
+ 13833 13913
+ 13837 13915
= 13919 13907
= 13915 1
* 51 13832
+ 9598 13922
* 51 13836
+ 9601 13924
= 13925 1
+ 788 13922
+ 787 13924
= 13928 9568
= 13924 1
* 51 13831
+ 9598 13931
* 51 13835
+ 9601 13933
= 13934 1
+ 788 13931
+ 787 13933
= 13937 9568
= 13933 1
+ 9598 9601
* 51 4155
+ 9601 13941
= 13942 1
+ 788 9601
+ 787 13941
= 13945 9568
spec 56 787 1367
refl 13944
law 13948
subst 13946 9601 787 13947 13949
+ 1 13941
= 13942 13951
refl 13940
law 13953
subst 13952 9598 788 9615 13954
subst 13943 13944 13831 13950 13955
spec 12341 787 12342
subst 13939 13940 13831 13956 13957
refl 13936
law 13959
subst 13938 13931 13831 13958 13960
+ 1 13933
= 13934 13962
refl 13932
law 13964
subst 13963 9598 788 9615 13965
subst 13935 13936 13832 13961 13966
spec 12341 13831 12342
subst 13930 13932 13832 13967 13968
refl 13927
law 13970
subst 13929 13922 13832 13969 13971
+ 1 13924
= 13925 13973
refl 13923
law 13975
subst 13974 9598 788 9615 13976
subst 13926 13927 13833 13972 13977
spec 12341 13832 12342
subst 13921 13923 13833 13978 13979
refl 13918
law 13981
subst 13920 13913 13833 13980 13982
+ 1 13915
= 13916 13984
refl 13914
law 13986
subst 13985 13913 13833 13980 13987
subst 13917 13918 13840 13983 13988
spec 2361 13833 2367
subst 13839 13914 13840 13989 13990
subst 13839 13840 13532 13912 13991
* 1924 797
* 1924 4157
= 13994 2359
= 4157 1
+ 787 9480
+ 4155 9483
= 13998 1
+ 787 9479
+ 788 14000
+ 4155 9482
+ 787 14002
= 14003 9568
= 14002 1
+ 787 788
+ 788 14006
+ 4155 787
+ 787 14008
= 14009 9568
spec 13740 788 13741
refl 14007
law 14012
subst 14010 14006 13831 14011 14013
spec 13874 788 13875
subst 14005 14007 13832 14014 14015
refl 14001
law 14017
subst 14004 14000 13832 14016 14018
spec 13874 9479 13875
subst 13999 14001 13833 14019 14020
= 4157 13562
refl 797
law 14023
subst 14022 789 9480 9643 14024
subst 13996 13997 13833 14021 14025
refl 13993
law 14027
subst 13995 797 13833 14026 14028
* 1 4157
= 4158 14030
refl 13517
law 14032
subst 14031 759 1924 2003 14033
subst 13830 13993 13834 14029 14034
subst 13830 13834 13532 13992 14035
subst 13829 13517 13532 14036 13525
subst 13536 13823 13537 13828 14037
subst 13536 13537 13534 13822 14038
subst 13535 13518 13534 14039 13525
+ 13534 0
add0 13534
law 14042
= 13515 2017
= 13514 1
+ 51 12652
+ 9482 14046
+ 51 12657
+ 13538 14048
= 14049 1
+ 788 13833
+ 788 14051
+ 788 14052
+ 51 14053
+ 51 14054
+ 787 14055
+ 787 13837
+ 787 14057
+ 787 14058
+ 51 14059
+ 51 14060
+ 4155 14061
= 14062 1
+ 787 14054
+ 51 14064
+ 4155 14060
+ 51 14066
= 14067 216
= 14066 1
+ 787 14053
+ 51 14070
+ 4155 14059
+ 51 14072
= 14073 216
= 14072 1
+ 787 14052
+ 788 14076
+ 4155 14058
+ 787 14078
= 14079 9568
= 14078 1
+ 787 14051
+ 788 14082
+ 4155 14057
+ 787 14084
= 14085 9568
= 14084 1
spec 13874 13833 13875
subst 14087 13856 13530 13889 14088
refl 14083
law 14090
subst 14086 14082 13530 14089 14091
spec 13874 14051 13875
subst 14081 14083 13531 14092 14093
refl 14077
law 14095
subst 14080 14076 13531 14094 14096
spec 13874 14052 13875
subst 14075 14077 13532 14097 14098
refl 14071
law 14100
subst 14074 14070 13532 14099 14101
spec 13714 14053 13721
subst 14069 14071 13533 14102 14103
refl 14065
law 14105
subst 14068 14064 13533 14104 14106
spec 13714 14054 13721
subst 14063 14065 13534 14107 14108
+ 787 14046
+ 787 14110
+ 4155 14048
+ 4155 14112
= 14113 13562
= 14112 1
+ 787 12652
+ 51 14116
+ 4155 12657
+ 51 14118
= 14119 216
= 14118 1
+ 787 12651
+ 51 14122
+ 4155 12656
+ 51 14124
= 14125 216
= 14124 1
+ 787 12650
+ 788 14128
+ 4155 12655
+ 787 14130
= 14131 9568
= 14130 1
+ 787 12649
+ 788 14134
+ 4155 12654
+ 787 14136
= 14137 9568
= 14136 1
+ 788 13997
+ 787 13998
= 14141 9568
refl 14140
law 14143
subst 14142 13997 13833 14021 14144
spec 13874 9480 13875
subst 14139 14140 14051 14145 14146
refl 14135
law 14148
subst 14138 14134 14051 14147 14149
spec 13874 12649 13875
subst 14133 14135 14052 14150 14151
refl 14129
law 14153
subst 14132 14128 14052 14152 14154
spec 13874 12650 13875
subst 14127 14129 14053 14155 14156
refl 14123
law 14158
subst 14126 14122 14053 14157 14159
spec 13714 12651 13721
subst 14121 14123 14054 14160 14161
refl 14117
law 14163
subst 14120 14116 14054 14162 14164
spec 13714 12652 13721
subst 14115 14117 14055 14165 14166
refl 14111
law 14168
subst 14114 14110 14055 14167 14169
spec 13753 14046 13759
subst 14050 14111 14056 14170 14171
subst 14050 14056 13534 14109 14172
+ 9482 13510
+ 13538 13513
= 14175 13751
= 13513 1
* 1924 12407
* 1924 12409
= 14179 1
+ 12407 12407
+ 12409 12409
= 14182 1
+ 9480 12407
+ 51 14184
+ 9483 12409
+ 51 14186
= 14187 216
= 14186 1
+ 51 12650
+ 788 14190
spec 13561 12650 13567
+ 9479 12407
+ 788 14193
+ 9482 12409
+ 787 14195
= 14196 9568
= 14195 1
+ 51 12649
+ 788 14199
spec 13561 12649 13567
+ 788 12407
+ 788 14202
+ 787 12409
+ 787 14204
= 14205 9568
spec 13561 9480 13567
refl 14203
law 14208
subst 14206 14202 14199 14207 14209
spec 12422 12407 12423
subst 14198 14203 14200 14210 14211
subst 14198 14200 14190 14201 14212
refl 14194
law 14214
subst 14197 14193 14190 14213 14215
spec 12430 12407 12431
subst 14189 14194 14191 14216 14217
subst 14189 14191 12652 14192 14218
refl 14185
law 14220
subst 14188 14184 12652 14219 14221
spec 13445 12407 13446
subst 14183 14185 14046 14222 14223
* 51 12407
+ 14225 14225
* 51 12409
+ 14227 14227
= 14228 1
+ 12407 14225
+ 12409 14227
= 14231 13443
= 14227 1
+ 1551 12434
+ 1551 12437
= 14235 1
+ 51 12434
+ 51 12437
= 14238 216
refl 14237
law 14240
subst 14239 12434 9480 12609 14241
= 14235 13364
refl 14234
law 14244
subst 14243 1551 51 1965 14245
subst 14236 14237 12407 14242 14246
spec 1977 9480 1984
subst 14233 14234 12407 14247 14248
refl 14230
law 14250
subst 14232 14225 12407 14249 14251
+ 1 14227
= 14228 14253
refl 14226
law 14255
subst 14254 14225 12407 14249 14256
subst 14229 14230 14181 14252 14257
spec 2361 12407 2367
subst 14180 14226 14181 14258 14259
subst 14180 14181 14046 14224 14260
* 1924 790
* 1924 8940
= 14263 2359
refl 14262
law 14265
subst 14264 790 12407 12631 14266
* 1 8940
= 13513 14268
refl 13510
law 14270
subst 14269 759 1924 2003 14271
subst 14177 14262 14178 14267 14272
subst 14177 14178 14046 14261 14273
refl 14174
law 14275
subst 14176 13510 14046 14274 14276
+ 1 13513
= 13514 14278
= 13506 1
* 1924 4155
= 14281 1
+ 13941 13941
= 14283 1
+ 4155 13941
= 14285 13562
refl 9613
law 14287
subst 14286 9601 787 13947 14288
= 14283 13951
refl 9610
law 14291
subst 14290 9601 787 13947 14292
subst 14284 9613 9482 14289 14293
spec 2361 787 2367
subst 14282 9610 9482 14294 14295
* 1 4155
= 13506 14297
refl 13503
law 14299
subst 14298 759 1924 2003 14300
subst 14280 9602 9482 14296 14301
refl 13511
law 14303
subst 14279 13503 9482 14302 14304
subst 14045 14174 14047 14277 14305
subst 14045 14047 13534 14173 14306
refl 13512
law 14308
subst 14044 13511 13534 14307 14309
subst 13516 14041 13534 14043 14310
subst 13516 13534 13518 14040 14311
subst 13516 13518 13486 13526 14312
+ 13506 13520
+ 14314 0
= 13508 14315
refl 13505
law 14317
subst 14316 787 790 1367 14318
subst 13509 13512 13486 14313 14319
= 1 13508
+ 12654 0
add0 12654
law 14323
= 13508 2017
= 13507 1
+ 9482 9482
spec 13753 9482 13759
+ 9482 13503
+ 13538 13506
= 14330 13751
refl 14329
law 14332
subst 14331 13503 9482 14302 14333
+ 1 13506
= 13507 14335
refl 13504
law 14337
subst 14336 13503 9482 14302 14338
subst 14326 14329 14327 14334 14339
subst 14326 14327 12654 14328 14340
subst 14325 13504 12654 14341 14318
subst 13509 14322 12654 14324 14342
subst 14321 13505 12654 14343 14318
+ 364 364
* 14345 14345
+ 512 512
* 14347 14347
= 14348 1
* 364 14345
+ 14350 14350
* 512 14347
+ 14352 14352
= 14353 1
+ 9482 14350
+ 13538 14352
= 14356 13751
+ 512 1
* 512 14358
+ 4155 8107
= 14359 14360
* 519 8
* 519 1
+ 9240 14363
= 14362 14364
all 14365
spec 74 364 1367
spec 14366 364 14367
spec 14361 364 14368
refl 14355
law 14370
subst 14357 14350 9482 14369 14371
+ 1 14352
= 14353 14373
refl 14351
law 14375
subst 14374 14350 9482 14369 14376
subst 14354 14355 14327 14372 14377
* 14347 1
+ 8107 8107
= 14379 14380
+ 519 5
* 14382 1
+ 14363 59
= 14383 14384
all 14385
spec 80 364 1367
spec 14386 364 14387
spec 14381 14345 14388
subst 14349 14351 14327 14378 14389
subst 14349 14327 12654 14328 14390
* 14345 792
* 14347 13500
= 14393 14379
= 13500 1
* 1924 364
* 1924 512
= 14397 1
+ 5061 5061
+ 836 836
= 14400 1
+ 364 5061
+ 512 836
= 14403 14358
spec 56 364 1367
refl 14402
law 14406
subst 14404 5061 364 14405 14407
+ 1 836
= 14400 14409
refl 14399
law 14411
subst 14410 5061 364 14405 14412
subst 14401 14402 14345 14408 14413
spec 2361 364 2367
subst 14398 14399 14345 14414 14415
= 13500 9228
refl 792
law 14418
subst 14417 759 1924 2003 14419
subst 14395 14396 14345 14416 14420
refl 14392
law 14422
subst 14394 792 14345 14421 14423
* 1 13500
= 13501 14425
refl 13499
law 14427
subst 14426 792 14345 14421 14428
subst 13502 14392 14346 14424 14429
subst 13502 14346 12654 14391 14430
subst 13502 12654 13505 14344 14431
subst 13502 13505 13486 14320 14432
= 788 775
refl 803
law 14435
subst 14434 112 792 1367 14436
subst 13498 13499 13486 14433 14437
subst 13497 803 13486 14438 1367
mp 13487 13495 14439
mp 765 13485 14440
intro 14441
intro 14442
mp 804 1367 1367
intro 14444
intro 14445
mp 806 1367 14446
intro 14447
dne 14448
mp 804 14443 14449
intro 14450
mp 801 1367 1367
intro 14452
intro 14453
mp 806 1367 14454
intro 14455
dne 14456
mp 801 14451 14457
intro 14458
mp 807 1367 1367
intro 14460
intro 14461
mp 809 1367 14462
intro 14463
dne 14464
mp 807 14459 14465
intro 14466
mp 798 1367 1367
intro 14468
intro 14469
mp 809 1367 14470
intro 14471
dne 14472
mp 798 14467 14473
intro 14474
mp 810 14475 1367
intro 14476
mp 793 1367 1367
intro 14478
intro 14479
mp 795 1367 14480
intro 14481
dne 14482
mp 793 14477 14483
intro 14484
mp 791 1367 1367
intro 14486
intro 14487
mp 795 1367 14488
intro 14489
dne 14490
mp 791 14485 14491
intro 14492
mp 796 14493 1367
intro 14494
intro 14495
gen 14496
gen 14497
gen 14498
gen 14499
gen 14500
gen 14501
mp 818 8933 14502
intro 14503
refl 769
law 14505
mp 770 1367 14506
refl 771
law 14508
mp 772 1367 14509
* 760 758
+ 803 14511
* 759 14512
+ 14513 759
= 14514 1
* 759 758
* 759 762
+ 14516 14517
+ 14518 0
* 759 803
+ 51 14511
* 759 14521
+ 14520 14522
+ 14523 0
= 14524 1
+ 14516 14516
+ 14526 0
+ 14520 14520
+ 14528 0
= 14529 1
* 764 764
* 13488 13488
= 14532 775
subst 7502 1 764 1367 7650
refl 14531
law 14535
subst 14533 764 1 14534 14536
+ 758 758
+ 758 14538
+ 758 14539
= 1 14532
= 14532 1
+ 17 17
* 14543 14543
+ 112 112
* 14545 14545
= 14546 1
+ 14538 14538
+ 803 803
+ 14549 1
+ 803 1
+ 803 14551
= 14550 14552
+ 788 5
+ 14554 1
+ 788 8
= 14555 14556
all 14557
spec 23 758 1367
spec 14558 758 14559
spec 14553 14538 14560
* 17 14543
+ 14562 14562
* 112 14545
+ 14564 14564
= 14565 1
+ 14538 14562
+ 14549 14564
= 14568 14550
* 112 113
+ 803 238
= 14570 14571
* 127 8
* 127 5
* 127 1
+ 14574 14575
= 14573 14576
all 14577
spec 74 17 1367
spec 14578 17 14579
spec 14572 17 14580
refl 14567
law 14582
subst 14569 14562 14538 14581 14583
+ 1 14564
= 14565 14585
refl 14563
law 14587
subst 14586 14562 14538 14581 14588
subst 14566 14567 14548 14584 14589
* 14545 1
+ 238 238
= 14591 14592
+ 127 5
* 14594 1
+ 14575 59
= 14595 14596
all 14597
spec 80 17 1367
spec 14598 17 14599
spec 14593 14543 14600
subst 14547 14563 14548 14590 14601
subst 14547 14548 14540 14561 14602
* 14543 764
* 14545 13488
= 14605 14591
= 13488 1
* 1924 17
* 1924 112
= 14609 1
+ 5304 5304
+ 5076 5076
= 14612 1
+ 17 5304
+ 112 5076
= 14615 113
spec 56 17 1367
refl 14614
law 14618
subst 14616 5304 17 14617 14619
+ 1 5076
= 14612 14621
refl 14611
law 14623
subst 14622 5304 17 14617 14624
subst 14613 14614 14543 14620 14625
spec 2361 17 2367
subst 14610 14611 14543 14626 14627
* 1 112
= 13488 14629
refl 764
law 14631
subst 14630 759 1924 2003 14632
subst 14607 14608 14543 14628 14633
refl 14604
law 14635
subst 14606 764 14543 14634 14636
* 1 13488
= 14532 14638
subst 14639 764 14543 14634 14536
subst 14542 14604 14544 14637 14640
subst 14542 14544 14540 14603 14641
subst 14541 14531 14540 14642 14536
+ 14540 0
add0 14540
law 14645
= 14529 2017
= 14528 1
+ 14538 14516
+ 14549 14520
= 14650 14550
= 14520 1
* 1924 758
* 1924 803
= 14654 1
* 51 758
+ 14656 14656
* 51 803
+ 14658 14658
= 14659 1
+ 758 14656
+ 803 14658
= 14662 14551
spec 56 758 1367
refl 14661
law 14665
subst 14663 14656 758 14664 14666
+ 1 14658
= 14659 14668
refl 14657
law 14670
subst 14669 14656 758 14664 14671
subst 14660 14661 14538 14667 14672
spec 2361 758 2367
subst 14655 14657 14538 14673 14674
* 1 803
= 14520 14676
refl 14516
law 14678
subst 14677 759 1924 2003 14679
subst 14652 14653 14538 14675 14680
refl 14649
law 14682
subst 14651 14516 14538 14681 14683
+ 1 14520
= 14528 14685
refl 14526
law 14687
subst 14686 14516 14538 14681 14688
subst 14648 14649 14548 14684 14689
subst 14648 14548 14540 14561 14690
refl 14527
law 14692
subst 14647 14526 14540 14691 14693
subst 14530 14644 14540 14646 14694
subst 14530 14540 14531 14643 14695
subst 14530 14531 775 14537 14696
+ 14520 13520
+ 14698 0
= 14524 14699
= 1 803
subst 14701 758 762 1367 13482
refl 14519
law 14703
subst 14700 762 758 14702 14704
subst 14525 14527 775 14697 14705
subst 14525 14519 775 14706 14704
+ 339 14538
+ 339 14708
+ 339 14709
+ 339 14710
+ 339 14711
+ 339 14712
+ 51 14713
+ 51 14714
= 1 14524
+ 14715 0
add0 14715
law 14718
= 14524 2017
= 14523 1
+ 339 339
+ 339 14722
+ 339 14723
+ 339 14724
+ 339 14725
+ 51 14726
+ 51 14727
+ 14538 14728
+ 758 14540
+ 758 14730
+ 51 14731
+ 51 14732
+ 14549 14733
= 14734 1
+ 339 758
+ 339 14736
+ 339 14737
+ 339 14738
+ 339 14739
+ 339 14740
+ 51 14741
+ 51 14742
+ 758 14743
+ 758 803
+ 758 14745
+ 758 14746
+ 758 14747
+ 758 14748
+ 758 14749
+ 51 14750
+ 51 14751
+ 803 14752
= 14753 1
+ 758 14742
+ 51 14755
+ 803 14751
+ 51 14757
= 14758 216
= 14757 1
+ 758 14741
+ 51 14761
+ 803 14750
+ 51 14763
= 14764 216
= 14763 1
+ 758 14740
+ 339 14767
+ 803 14749
+ 758 14769
+ 758 1
= 14770 14771
= 14769 1
+ 758 14739
+ 339 14774
+ 803 14748
+ 758 14776
= 14777 14771
= 14776 1
+ 758 14738
+ 339 14780
+ 803 14747
+ 758 14782
= 14783 14771
= 14782 1
+ 758 14737
+ 339 14786
+ 803 14746
+ 758 14788
= 14789 14771
= 14788 1
+ 758 14736
+ 339 14792
+ 803 14745
+ 758 14794
= 14795 14771
+ 803 14771
+ 758 14551
= 14797 14798
+ 788 1
+ 5 14800
= 14556 14801
all 14802
spec 34 758 1367
spec 14803 339 14804
spec 14799 758 14805
refl 14793
law 14807
subst 14796 14792 14708 14806 14808
spec 14799 14736 14805
subst 14791 14793 14709 14809 14810
refl 14787
law 14812
subst 14790 14786 14709 14811 14813
spec 14799 14737 14805
subst 14785 14787 14710 14814 14815
refl 14781
law 14817
subst 14784 14780 14710 14816 14818
spec 14799 14738 14805
subst 14779 14781 14711 14819 14820
refl 14775
law 14822
subst 14778 14774 14711 14821 14823
spec 14799 14739 14805
subst 14773 14775 14712 14824 14825
refl 14768
law 14827
subst 14772 14767 14712 14826 14828
spec 14799 14740 14805
subst 14766 14768 14713 14829 14830
refl 14762
law 14832
subst 14765 14761 14713 14831 14833
+ 803 216
+ 51 14551
= 14835 14836
spec 14803 51 14804
spec 14837 14741 14838
subst 14760 14762 14714 14834 14839
refl 14756
law 14841
subst 14759 14755 14714 14840 14842
spec 14837 14742 14838
subst 14754 14756 14715 14843 14844
+ 758 14728
+ 758 14846
+ 803 14733
+ 803 14848
= 14849 14551
= 14848 1
+ 758 14727
+ 51 14852
+ 803 14732
+ 51 14854
= 14855 216
= 14854 1
+ 758 14726
+ 51 14858
+ 803 14731
+ 51 14860
= 14861 216
= 14860 1
+ 758 14725
+ 339 14864
+ 803 14730
+ 758 14866
= 14867 14771
= 14866 1
+ 758 14724
+ 339 14870
+ 803 14540
+ 758 14872
= 14873 14771
= 14872 1
+ 758 14723
+ 339 14876
+ 803 14539
+ 758 14878
= 14879 14771
= 14878 1
+ 758 14722
+ 339 14882
+ 803 14538
+ 758 14884
= 14885 14771
= 14884 1
+ 758 339
+ 339 14888
+ 803 758
+ 758 14890
= 14891 14771
+ 1 803
= 14551 14893
spec 15 758 1367
spec 14894 339 14895
refl 14889
law 14897
subst 14892 14888 14736 14896 14898
spec 14799 339 14805
subst 14887 14889 14737 14899 14900
refl 14883
law 14902
subst 14886 14882 14737 14901 14903
spec 14799 14722 14805
subst 14881 14883 14738 14904 14905
refl 14877
law 14907
subst 14880 14876 14738 14906 14908
spec 14799 14723 14805
subst 14875 14877 14739 14909 14910
refl 14871
law 14912
subst 14874 14870 14739 14911 14913
spec 14799 14724 14805
subst 14869 14871 14740 14914 14915
refl 14865
law 14917
subst 14868 14864 14740 14916 14918
spec 14799 14725 14805
subst 14863 14865 14741 14919 14920
refl 14859
law 14922
subst 14862 14858 14741 14921 14923
spec 14837 14726 14838
subst 14857 14859 14742 14924 14925
refl 14853
law 14927
subst 14856 14852 14742 14926 14928
spec 14837 14727 14838
subst 14851 14853 14743 14929 14930
refl 14847
law 14932
subst 14850 14846 14743 14931 14933
spec 14553 14728 14560
subst 14735 14847 14744 14934 14935
subst 14735 14744 14715 14845 14936
+ 14538 14517
+ 14549 14522
= 14939 14550
= 14522 1
+ 51 14723
* 1924 14942
+ 51 14539
* 1924 14944
= 14945 1
+ 14942 14942
+ 14944 14944
= 14948 1
+ 14723 14942
+ 51 14950
+ 14539 14944
+ 51 14952
= 14953 216
= 14952 1
+ 51 14725
+ 339 14956
+ 758 216
+ 51 14771
= 14958 14959
+ 803 8
+ 5 14551
= 14961 14962
all 14963
spec 34 339 1367
spec 14964 51 14965
spec 14960 14725 14966
+ 14722 14942
+ 339 14968
+ 14538 14944
+ 758 14970
= 14971 14771
= 14970 1
+ 51 14724
+ 339 14974
spec 14960 14724 14966
+ 339 14942
+ 339 14977
+ 758 14944
+ 758 14979
= 14980 14771
spec 14960 14723 14966
refl 14978
law 14983
subst 14981 14977 14974 14982 14984
+ 14538 1
+ 758 14771
= 14986 14987
+ 803 5
+ 14989 1
= 14990 14961
all 14991
spec 23 339 1367
spec 14992 339 14993
spec 14988 14942 14994
subst 14973 14978 14975 14985 14995
subst 14973 14975 14956 14976 14996
refl 14969
law 14998
subst 14972 14968 14956 14997 14999
+ 14539 1
+ 758 14986
= 15001 15002
spec 14992 14722 14993
spec 15003 14942 15004
subst 14955 14969 14957 15000 15005
subst 14955 14957 14727 14967 15006
refl 14951
law 15008
subst 14954 14950 14727 15007 15009
+ 14944 1
+ 51 15001
= 15011 15012
spec 1936 14723 1937
spec 15013 14942 15014
subst 14949 14951 14728 15010 15015
* 51 14942
+ 15017 15017
* 51 14944
+ 15019 15019
= 15020 1
+ 14942 15017
+ 14944 15019
= 15023 15011
= 15019 1
* 51 14723
+ 1551 15026
* 51 14539
+ 1551 15028
= 15029 1
+ 51 15026
+ 51 15028
= 15032 216
= 15028 1
* 51 339
* 51 14722
+ 15035 15036
* 51 14538
+ 14656 15038
= 15039 1
+ 339 15036
+ 758 15038
= 15042 14771
= 15038 1
+ 15035 15035
= 14657 1
+ 339 15035
= 14661 14771
spec 56 339 1367
refl 15047
law 15050
subst 15048 15035 339 15049 15051
+ 1 14656
= 14657 15053
refl 15045
law 15055
subst 15054 15035 339 15049 15056
subst 15046 15047 14722 15052 15057
* 51 14771
+ 14656 55
= 15059 15060
spec 1982 339 1983
spec 15061 339 15062
subst 15044 15045 14722 15058 15063
refl 15041
law 15065
subst 15043 15036 14722 15064 15066
+ 1 15038
= 15039 15068
refl 15037
law 15070
subst 15069 15035 339 15049 15071
subst 15040 15041 14723 15067 15072
spec 15061 14722 15062
subst 15034 15037 14723 15073 15074
refl 15031
law 15076
subst 15033 15026 14723 15075 15077
+ 1 15028
= 15029 15079
refl 15027
law 15081
subst 15080 1551 51 1965 15082
subst 15030 15031 14942 15078 15083
spec 1977 14723 1984
subst 15025 15027 14942 15084 15085
refl 15022
law 15087
subst 15024 15017 14942 15086 15088
+ 1 15019
= 15020 15090
refl 15018
law 15092
subst 15091 15017 14942 15086 15093
subst 15021 15022 14947 15089 15094
spec 2361 14942 2367
subst 14946 15018 14947 15095 15096
subst 14946 14947 14728 15016 15097
* 1924 762
* 1924 14521
= 15100 2359
= 14521 216
= 14511 1
* 1925 339
* 1925 758
= 15105 1
* 1924 339
+ 15035 15107
+ 14656 14653
= 15109 1
+ 339 15107
+ 758 14653
= 15112 14771
= 14653 1
spec 2361 339 2367
subst 15114 15045 14722 15058 15115
refl 15111
law 15117
subst 15113 15107 14722 15116 15118
+ 1 14653
= 15109 15120
refl 15108
law 15122
subst 15121 15035 339 15049 15123
subst 15110 15111 14723 15119 15124
spec 2381 339 2382
subst 15106 15108 14723 15125 15126
* 1 758
= 14511 15128
refl 761
law 15130
subst 15129 760 1925 2025 15131
subst 15103 15104 14723 15127 15132
refl 762
law 15134
subst 15102 761 14723 15133 15135
refl 15099
law 15137
subst 15101 762 14942 15136 15138
* 1 14521
= 14522 15140
refl 14517
law 15142
subst 15141 759 1924 2003 15143
subst 14941 15099 14943 15139 15144
subst 14941 14943 14728 15098 15145
refl 14938
law 15147
subst 14940 14517 14728 15146 15148
+ 1 14522
= 14523 15150
refl 14518
law 15152
subst 15151 14516 14538 14681 15153
subst 14721 14938 14729 15149 15154
subst 14721 14729 14715 14937 15155
subst 14720 14518 14715 15156 14704
subst 14525 14717 14715 14719 15157
subst 14716 14519 14715 15158 14704
+ 14713 1924
+ 758 14549
+ 758 15161
+ 758 15162
+ 758 15163
+ 758 15164
+ 758 15165
+ 15166 1924
= 15167 1
+ 51 14712
+ 51 15169
+ 339 15170
+ 51 15165
+ 51 15172
+ 758 15173
= 15174 1
+ 339 15169
+ 51 15176
+ 758 15172
+ 51 15178
= 15179 216
spec 14960 14712 14966
refl 15177
law 15182
subst 15180 15176 14714 15181 15183
spec 14960 15169 14966
subst 15175 15177 14715 15184 15185
+ 14712 1924
+ 339 15187
+ 15165 1924
+ 758 15189
= 15190 14771
= 15189 1
+ 51 14711
+ 51 15193
+ 339 15194
+ 51 15164
+ 51 15196
+ 758 15197
= 15198 1
+ 339 15193
+ 51 15200
+ 758 15196
+ 51 15202
= 15203 216
spec 14960 14711 14966
refl 15201
law 15206
subst 15204 15200 15169 15205 15207
spec 14960 15193 14966
subst 15199 15201 15170 15208 15209
+ 14711 1924
+ 339 15211
+ 15164 1924
+ 758 15213
= 15214 14771
= 15213 1
+ 51 14710
+ 51 15217
+ 339 15218
+ 51 15163
+ 51 15220
+ 758 15221
= 15222 1
+ 339 15217
+ 51 15224
+ 758 15220
+ 51 15226
= 15227 216
spec 14960 14710 14966
refl 15225
law 15230
subst 15228 15224 15193 15229 15231
spec 14960 15217 14966
subst 15223 15225 15194 15232 15233
+ 14710 1924
+ 339 15235
+ 15163 1924
+ 758 15237
= 15238 14771
= 15237 1
+ 51 14709
+ 51 15241
+ 339 15242
+ 51 15162
+ 51 15244
+ 758 15245
= 15246 1
+ 339 15241
+ 51 15248
+ 758 15244
+ 51 15250
= 15251 216
spec 14960 14709 14966
refl 15249
law 15254
subst 15252 15248 15217 15253 15255
spec 14960 15241 14966
subst 15247 15249 15218 15256 15257
+ 14709 1924
+ 339 15259
+ 15162 1924
+ 758 15261
= 15262 14771
= 15261 1
+ 51 14708
+ 51 15265
+ 339 15266
+ 51 15161
+ 51 15268
+ 758 15269
= 15270 1
+ 339 15265
+ 51 15272
+ 758 15268
+ 51 15274
= 15275 216
spec 14960 14708 14966
refl 15273
law 15278
subst 15276 15272 15241 15277 15279
spec 14960 15265 14966
subst 15271 15273 15242 15280 15281
+ 14708 1924
+ 339 15283
+ 15161 1924
+ 758 15285
= 15286 14771
= 15285 1
+ 51 14538
+ 51 15289
+ 339 15290
+ 51 14549
+ 51 15292
+ 758 15293
= 15294 1
+ 339 15289
+ 51 15296
+ 758 15292
+ 51 15298
= 15299 216
spec 14960 14538 14966
refl 15297
law 15302
subst 15300 15296 15265 15301 15303
spec 14960 15289 14966
subst 15295 15297 15266 15304 15305
+ 14538 1924
+ 339 15307
+ 14549 1924
+ 758 15309
= 15310 14771
= 15309 1
+ 51 758
+ 51 15313
+ 758 15314
+ 51 803
+ 51 15316
+ 803 15317
= 15318 1
+ 758 15313
+ 51 15320
+ 803 15316
+ 51 15322
= 15323 216
spec 14837 758 14838
refl 15321
law 15326
subst 15324 15320 15289 15325 15327
spec 14837 15313 14838
subst 15319 15321 15290 15328 15329
+ 758 1924
+ 758 15331
+ 803 1924
+ 803 15333
= 15334 14551
= 15333 1
+ 758 51
+ 51 15337
+ 803 51
+ 51 15339
= 15340 216
spec 14894 51 14895
refl 15338
law 15343
subst 15341 15337 15313 15342 15344
spec 14837 51 14838
subst 15336 15338 15314 15345 15346
refl 15332
law 15348
subst 15335 15331 15314 15347 15349
spec 14553 1924 14560
subst 15312 15332 15315 15350 15351
subst 15312 15315 15290 15330 15352
refl 15308
law 15354
subst 15311 15307 15290 15353 15355
+ 15161 1
+ 758 14550
= 15357 15358
spec 14992 14538 14993
spec 15359 1924 15360
subst 15288 15308 15291 15356 15361
subst 15288 15291 15266 15306 15362
refl 15284
law 15364
subst 15287 15283 15266 15363 15365
+ 15162 1
+ 758 15357
= 15367 15368
spec 14992 14708 14993
spec 15369 1924 15370
subst 15264 15284 15267 15366 15371
subst 15264 15267 15242 15282 15372
refl 15260
law 15374
subst 15263 15259 15242 15373 15375
+ 15163 1
+ 758 15367
= 15377 15378
spec 14992 14709 14993
spec 15379 1924 15380
subst 15240 15260 15243 15376 15381
subst 15240 15243 15218 15258 15382
refl 15236
law 15384
subst 15239 15235 15218 15383 15385
+ 15164 1
+ 758 15377
= 15387 15388
spec 14992 14710 14993
spec 15389 1924 15390
subst 15216 15236 15219 15386 15391
subst 15216 15219 15194 15234 15392
refl 15212
law 15394
subst 15215 15211 15194 15393 15395
+ 15165 1
+ 758 15387
= 15397 15398
spec 14992 14711 14993
spec 15399 1924 15400
subst 15192 15212 15195 15396 15401
subst 15192 15195 15170 15210 15402
refl 15188
law 15404
subst 15191 15187 15170 15403 15405
+ 15166 1
+ 758 15397
= 15407 15408
spec 14992 14712 14993
spec 15409 1924 15410
subst 15168 15188 15171 15406 15411
subst 15168 15171 14715 15186 15412
+ 14713 759
+ 15166 759
= 15415 15407
refl 15414
law 15417
subst 15416 759 1924 2003 15418
= 14514 802
= 14513 1
* 1924 14738
* 1924 14747
= 15423 1
+ 14738 14738
+ 14747 14747
= 15426 1
+ 14737 14738
+ 339 15428
+ 14746 14747
+ 758 15430
= 15431 14771
= 15430 1
+ 14736 14738
+ 339 15434
+ 14745 14747
+ 758 15436
= 15437 14771
= 15436 1
+ 14745 1
= 15440 14798
spec 14992 758 14993
spec 15441 14738 15442
subst 15439 14781 14711 14819 15443
refl 15435
law 15445
subst 15438 15434 14711 15444 15446
+ 14746 1
+ 758 15440
= 15448 15449
spec 14992 14736 14993
spec 15450 14738 15451
subst 15433 15435 14712 15447 15452
refl 15429
law 15454
subst 15432 15428 14712 15453 15455
+ 14747 1
+ 758 15448
= 15457 15458
spec 14992 14737 14993
spec 15459 14738 15460
subst 15427 15429 14713 15456 15461
* 51 14738
+ 15463 15463
* 51 14747
+ 15465 15465
= 15466 1
+ 14738 15463
+ 14747 15465
= 15469 15457
= 15465 1
* 51 14737
+ 15035 15472
* 51 14746
+ 14656 15474
= 15475 1
+ 339 15472
+ 758 15474
= 15478 14771
= 15474 1
* 51 14736
+ 15035 15481
* 51 14745
+ 14656 15483
= 15484 1
+ 339 15481
+ 758 15483
= 15487 14771
= 15483 1
+ 15035 14656
+ 14656 14658
= 15491 1
+ 339 14656
+ 758 14658
= 15494 14771
refl 15493
law 15496
subst 15495 14656 758 14664 15497
= 15491 14668
refl 15490
law 15500
subst 15499 15035 339 15049 15501
subst 15492 15493 14736 15498 15502
spec 15061 758 15062
subst 15489 15490 14736 15503 15504
refl 15486
law 15506
subst 15488 15481 14736 15505 15507
+ 1 15483
= 15484 15509
refl 15482
law 15511
subst 15510 15035 339 15049 15512
subst 15485 15486 14737 15508 15513
spec 15061 14736 15062
subst 15480 15482 14737 15514 15515
refl 15477
law 15517
subst 15479 15472 14737 15516 15518
+ 1 15474
= 15475 15520
refl 15473
law 15522
subst 15521 15035 339 15049 15523
subst 15476 15477 14738 15519 15524
spec 15061 14737 15062
subst 15471 15473 14738 15525 15526
refl 15468
law 15528
subst 15470 15463 14738 15527 15529
+ 1 15465
= 15466 15531
refl 15464
law 15533
subst 15532 15463 14738 15527 15534
subst 15467 15468 15425 15530 15535
spec 2361 14738 2367
subst 15424 15464 15425 15536 15537
subst 15424 15425 14713 15462 15538
* 1924 769
* 1924 14512
= 15541 2359
= 14512 1
= 14512 14551
subst 15544 761 14723 15133 14506
subst 15543 14876 14738 14906 15545
refl 15540
law 15547
subst 15542 769 14738 15546 15548
* 1 14512
= 14513 15550
refl 773
law 15552
subst 15551 759 1924 2003 15553
subst 15421 15540 15422 15549 15554
subst 15421 15422 14713 15539 15555
refl 774
law 15557
subst 15420 773 14713 15556 15558
subst 14515 15414 15160 15419 15559
subst 14515 15160 14715 15413 15560
subst 14515 14715 14519 15159 15561
subst 14515 14519 775 14707 15562
mp 776 14510 15563
intro 15564
mp 779 14507 15565
intro 15566
intro 15567
mp 765 1367 1367
intro 15569
intro 15570
mp 767 1367 15571
intro 15572
dne 15573
mp 765 15568 15574
intro 15575
mp 763 1367 1367
intro 15577
intro 15578
mp 767 1367 15579
intro 15580
dne 15581
mp 763 15576 15582
intro 15583
mp 768 15584 1367
intro 15585
gen 15586
gen 15587
gen 15588
mp 786 14504 15589
intro 15590
* 283 519
s 15592
= 7 15593
imp 15594 89
all 15595
imp 15596 89
* 1 15593
+ 15598 5
= 690 15599
imp 15600 89
all 15601
imp 15602 89
imp 15603 89
imp 15597 15604
imp 15605 89
imp 15606 89
all 15607
imp 732 89
all 15609
imp 15610 89
= 990 318
imp 15612 89
all 15613
imp 15614 89
imp 15615 89
imp 307 15616
imp 15617 89
imp 15618 89
all 15619
imp 15620 89
all 15621
spec 335 512 1367
spec 15622 364 15623
spec 15611 5 15624
= 169 15593
imp 15626 89
all 15627
imp 15628 89
+ 15598 17
= 690 15630
imp 15631 89
all 15632
imp 15633 89
imp 15634 89
imp 15629 15635
imp 15636 89
* 561 690
s 15638
= 7 15639
imp 15640 89
all 15641
imp 15642 89
* 1 15639
+ 15644 5
= 723 15645
imp 15646 89
all 15647
imp 15648 89
imp 15649 89
imp 15643 15650
imp 15651 89
= 169 384
imp 15653 89
all 15654
imp 15655 89
* 1 384
+ 15657 17
= 512 15658
imp 15659 89
all 15660
imp 15661 89
imp 15662 89
imp 15656 15663
imp 15664 89
= 7 384
imp 15666 89
all 15667
imp 15668 89
+ 15657 5
= 512 15670
imp 15671 89
all 15672
imp 15673 89
imp 15674 89
imp 15669 15675
imp 15676 89
* 561 512
s 15678
= 169 15679
imp 15680 89
all 15681
imp 15682 89
* 1 15679
+ 15684 17
= 519 15685
imp 15686 89
all 15687
imp 15688 89
imp 15689 89
imp 15683 15690
imp 15691 89
= 7 15679
imp 15693 89
all 15694
imp 15695 89
+ 15684 5
= 519 15697
imp 15698 89
all 15699
imp 15700 89
imp 15701 89
imp 15696 15702
imp 15703 89
imp 15704 104
imp 15692 15705
* 563 519
s 15707
= 169 15708
imp 15709 89
all 15710
imp 15711 89
* 1 15708
+ 15713 17
= 690 15714
imp 15715 89
all 15716
imp 15717 89
imp 15718 89
imp 15712 15719
imp 15720 89
= 7 15708
imp 15722 89
all 15723
imp 15724 89
+ 15713 5
= 690 15726
imp 15727 89
all 15728
imp 15729 89
imp 15730 89
imp 15725 15731
imp 15732 89
imp 15733 104
imp 15721 15734
all 15735
* 283 690
s 15737
= 169 15738
imp 15739 89
all 15740
imp 15741 89
* 1 15738
+ 15743 17
= 723 15744
imp 15745 89
all 15746
imp 15747 89
imp 15748 89
imp 15742 15749
imp 15750 89
= 7 15738
imp 15752 89
all 15753
imp 15754 89
+ 15743 5
= 723 15756
imp 15757 89
all 15758
imp 15759 89
imp 15760 89
imp 15755 15761
imp 15762 89
imp 15763 104
imp 15751 15764
all 15765
all 15766
= 990 462
imp 15768 89
all 15769
imp 15770 89
imp 15771 89
imp 460 15772
imp 15773 89
= 990 617
imp 15775 89
all 15776
imp 15777 89
imp 15778 89
imp 616 15779
imp 15780 89
imp 15781 104
imp 15774 15782
all 15783
all 15784
all 15785
spec 630 364 1367
spec 15786 127 15787
spec 15767 17 15788
spec 15736 1 15789
spec 15706 5 15790
= 665 127
imp 15792 89
all 15793
imp 15794 89
= 562 364
imp 15796 89
all 15797
imp 15798 89
imp 15652 15704
imp 15799 15800
* 168 723
s 15802
= 7 15803
imp 15804 89
all 15805
imp 15806 89
* 1 15803
+ 15808 5
= 990 15809
imp 15810 89
all 15811
imp 15812 89
imp 15813 89
imp 15807 15814
imp 15815 89
imp 15816 699
imp 683 15817
all 15818
spec 15819 17 1367
spec 15801 1 15820
mp 15795 15821 1367
mp 15606 15822 1367
mp 15677 15791 15823
mp 15665 15824 1367
subst 15652 1 5 15825 1367
mp 15637 1367 15826
intro 15827
gen 15828
mp 15608 15625 15829
intro 15830
dne 15831
intro 15832
intro 15833
intro 15834
gen 15835
gen 15836
gen 15837
gen 15838
gen 15839
gen 15840
gen 15841
mp 757 15591 15842
intro 15843
imp 363 268
imp 229 15845
all 15846
+ 364 17
+ 15848 1
= 15849 5
imp 15850 89
all 15851
imp 15852 89
imp 15853 89
imp 15847 15854
imp 15855 89
imp 15856 89
imp 229 15857
imp 15858 89
imp 15859 89
all 15860
+ 512 112
+ 15862 1
= 15863 5
imp 15864 89
all 15865
imp 15866 89
imp 15867 89
imp 271 15868
imp 15869 89
imp 15870 89
imp 229 15871
imp 15872 89
imp 15873 89
all 15874
imp 15875 89
spec 281 113 1367
spec 15876 5 15877
* 563 5
s 15879
= 562 15880
imp 15881 89
all 15882
imp 15883 89
* 1 15880
+ 15885 127
= 17 15886
imp 15887 89
all 15888
imp 15889 89
imp 15890 89
imp 15884 15891
imp 15892 89
= 169 519
imp 15894 89
all 15895
imp 15896 89
imp 732 325
imp 15897 15898
all 15899
all 15900
imp 15901 89
imp 15893 15902
imp 15903 89
imp 15904 89
all 15905
imp 15906 89
imp 15907 89
all 15908
imp 15909 89
imp 699 650
imp 683 15911
all 15912
all 15913
imp 15914 89
all 15915
+ 364 1
= 15917 5
imp 15918 89
all 15919
imp 15920 89
= 8 364
imp 15922 89
all 15923
imp 15924 89
imp 15925 268
imp 229 15926
all 15927
= 14358 5
imp 15929 89
all 15930
imp 15931 89
imp 732 650
imp 15897 15933
all 15934
all 15935
imp 15936 89
all 15937
imp 15938 89
imp 15932 15939
imp 15928 15940
imp 229 15941
= 7468 5
imp 15943 89
all 15944
imp 15945 89
imp 15816 650
imp 511 15947
all 15948
all 15949
imp 15950 89
all 15951
imp 15952 89
imp 15946 15953
imp 271 15954
imp 229 15955
all 15956
= 913 521
imp 15958 89
all 15959
imp 15960 89
imp 15961 89
imp 518 15962
imp 15963 89
imp 15964 650
imp 511 15965
all 15966
all 15967
imp 15968 89
all 15969
imp 15970 89
imp 7477 15971
imp 271 15972
imp 229 15973
all 15974
all 15975
spec 663 127 1367
spec 15976 112 15977
spec 15957 17 15978
spec 15942 1 15979
mp 229 15980 1367
mp 15847 15981 1367
= 15917 15848
imp 15983 89
all 15984
imp 15985 89
= 14358 15862
imp 15987 89
all 15988
imp 15989 89
imp 15867 15932
imp 15990 15991
= 7468 17
imp 15993 89
all 15994
imp 15995 89
imp 108 15946
imp 15996 15997
all 15998
spec 125 127 1367
spec 15999 14594 16000
spec 15992 1 16001
= 14594 14594
spec 15984 5 1367
refl 14594
law 16005
mp 16003 16004 16006
intro 16007
mp 15986 16002 16008
mp 15853 16009 1367
mp 15921 15982 16010
* 876 5
s 16012
= 895 16013
imp 16014 89
all 16015
imp 16016 89
* 1 16013
+ 16018 364
= 17 16019
imp 16020 89
all 16021
imp 16022 89
imp 16023 89
imp 16017 16024
imp 16025 89
= 169 690
imp 16027 89
all 16028
imp 16029 89
imp 15816 325
imp 16030 16031
all 16032
all 16033
imp 16034 89
imp 16026 16035
imp 16036 89
imp 16037 89
all 16038
imp 16039 89
imp 16040 89
all 16041
imp 16042 89
* 563 112
s 16044
= 562 16045
imp 16046 89
all 16047
imp 16048 89
* 1 16045
+ 16050 127
= 5 16051
imp 16052 89
all 16053
imp 16054 89
imp 16055 89
imp 16049 16056
imp 16057 89
= 127 5800
imp 16059 89
all 16060
imp 16061 89
imp 16062 89
imp 5798 16063
imp 16064 89
= 112 5800
imp 16066 89
all 16067
imp 16068 89
imp 16069 89
imp 5798 16070
imp 16071 89
imp 16065 16072
imp 15897 16073
all 16074
all 16075
imp 16076 89
imp 16058 16077
imp 16078 89
imp 16079 89
all 16080
imp 15925 416
imp 229 16082
all 16083
= 8 512
imp 16085 89
all 16086
imp 16087 89
imp 16088 497
imp 229 16089
all 16090
* 876 127
s 16092
= 169 16093
imp 16094 89
all 16095
imp 16096 89
* 1 16093
+ 16098 17
= 5 16099
imp 16100 89
all 16101
imp 16102 89
imp 16103 89
imp 16097 16104
imp 16105 89
= 364 521
imp 16107 89
all 16108
imp 16109 89
imp 16110 89
imp 518 16111
imp 16112 89
imp 16113 535
imp 16030 16114
all 16115
all 16116
imp 16117 89
imp 16106 16118
imp 16119 89
imp 16120 89
all 16121
imp 16122 89
imp 264 16123
imp 16091 16124
imp 493 16125
imp 264 368
imp 229 16127
all 16128
= 5 15658
imp 16130 89
all 16131
imp 16132 89
imp 16133 89
imp 15656 16134
imp 16135 89
= 512 692
imp 16137 89
all 16138
imp 16139 89
imp 16140 89
imp 689 16141
imp 16142 89
= 112 692
imp 16144 89
all 16145
imp 16146 89
imp 16147 89
imp 689 16148
imp 16149 89
imp 16143 16150
imp 511 16151
all 16152
all 16153
imp 16154 89
imp 16136 16155
imp 16156 89
imp 16157 89
all 16158
imp 16159 89
imp 363 16160
imp 16129 16161
imp 359 16162
all 16163
spec 551 1 1367
spec 550 5 16165
spec 16164 112 16166
spec 16126 17 16167
mp 225 16168 1367
mp 16084 16169 1367
= 15863 17
imp 16171 89
all 16172
imp 16173 89
= 113 15862
imp 16175 89
all 16176
imp 16177 89
+ 519 127
= 128 16179
imp 16180 89
all 16181
imp 16182 89
+ 16179 1
= 16184 5
imp 16185 89
all 16186
imp 16187 89
imp 16188 635
imp 16183 16189
= 15917 17
imp 16191 89
all 16192
imp 16193 89
imp 108 15921
imp 16194 16195
all 16196
spec 125 17 1367
spec 16197 15848 16198
spec 16190 5 16199
+ 17 364
= 16201 15848
spec 16176 364 1367
+ 1 112
= 113 16204
spec 15 17 1367
spec 16205 364 16206
mp 16202 16203 16207
intro 16208
mp 16178 16200 16209
mp 16174 16210 1367
mp 117 16170 16211
* 869 5
s 16213
= 877 16214
imp 16215 89
all 16216
imp 16217 89
* 1 16214
+ 16219 512
= 17 16220
imp 16221 89
all 16222
imp 16223 89
imp 16224 89
imp 16218 16225
imp 16226 89
= 169 723
imp 16228 89
all 16229
imp 16230 89
imp 7197 325
imp 16231 16232
all 16233
all 16234
imp 16235 89
imp 16227 16236
imp 16237 89
imp 16238 89
all 16239
imp 16240 89
imp 16241 89
all 16242
imp 16243 89
spec 16242 1 1367
imp 732 16072
imp 15897 16246
all 16247
all 16248
imp 16249 89
imp 16058 16250
imp 16251 89
spec 16038 17 1367
mp 16058 1367 1367
= 665 690
imp 16255 89
all 16256
imp 16257 89
* 283 512
s 16259
= 7 16260
imp 16261 89
all 16262
imp 16263 89
* 1 16260
+ 16265 5
= 364 16266
imp 16267 89
all 16268
imp 16269 89
imp 16270 89
imp 16264 16271
imp 16272 89
= 127 16266
imp 16274 89
all 16275
imp 16276 89
imp 16277 89
imp 16264 16278
imp 16279 89
imp 16273 16280
imp 16258 16281
= 364 692
imp 16283 89
all 16284
imp 16285 89
imp 16286 89
imp 689 16287
imp 16288 89
imp 16143 16289
imp 16231 16290
all 16291
spec 16292 5 1367
spec 16282 1 16293
mp 15897 16294 1367
* 283 723
s 16296
= 7 16297
imp 16298 89
all 16299
imp 16300 89
* 1 16297
+ 16302 5
= 990 16303
imp 16304 89
all 16305
imp 16306 89
imp 16307 89
imp 16301 16308
imp 16309 89
imp 16310 16273
imp 16258 16311
imp 7197 16143
imp 16231 16313
all 16314
spec 16315 5 1367
spec 16312 1 16316
mp 15897 16317 1367
mp 732 16318 1367
mp 16065 16295 16319
intro 16320
intro 16321
gen 16322
gen 16323
mp 16249 16254 16324
intro 16325
mp 16252 16253 16326
intro 16327
mp 16040 16245 16328
intro 16329
intro 16330
mp 16076 1367 1367
intro 16332
intro 16333
mp 16078 1367 16334
intro 16335
dne 16336
mp 16076 16331 16337
intro 16338
intro 16254
intro 16340
mp 16078 1367 16341
intro 16342
dne 16343
mp 16058 16339 16344
intro 16345
mp 16079 16346 1367
mp 16244 1367 16347
intro 16348
gen 16349
mp 16081 16212 16350
intro 16351
dne 16352
mp 16043 1367 16353
intro 16354
gen 16355
mp 15916 16011 16356
intro 16357
dne 16358
intro 16359
mp 15853 1367 1367
intro 16361
intro 16362
mp 15855 1367 16363
intro 16364
dne 16365
mp 15853 16360 16366
intro 16367
mp 15847 1367 1367
intro 16369
intro 16370
mp 15855 1367 16371
intro 16372
dne 16373
mp 15847 16368 16374
intro 16375
mp 15856 1367 1367
intro 16377
intro 16378
mp 15858 1367 16379
intro 16380
dne 16381
mp 15856 16376 16382
intro 16383
mp 229 1367 1367
intro 16385
intro 16386
mp 15858 1367 16387
intro 16388
dne 16389
mp 229 16384 16390
intro 16391
mp 15859 16392 1367
mp 15910 1367 16393
intro 16394
gen 16395
mp 15861 15878 16396
intro 16397
dne 16398
gen 16399
gen 16400
gen 16401
gen 16402
mp 716 15844 16403
intro 16404
= 169 127
imp 16406 89
all 16407
imp 16408 89
imp 699 16072
imp 16409 16410
all 16411
all 16412
imp 16413 89
all 16414
imp 16415 89
imp 264 16416
all 16417
= 25 17
imp 16419 89
all 16420
imp 16421 89
spec 16417 5 1367
spec 92 5 1367
mp 16422 16423 16424
intro 16425
= 169 561
imp 16427 89
all 16428
imp 16429 89
imp 16430 16410
all 16431
all 16432
imp 16433 89
all 16434
imp 16435 89
imp 423 16436
imp 16417 16437
all 16438
= 2 17
imp 16440 89
all 16441
imp 16442 89
= 169 0
imp 16444 89
all 16445
imp 16446 89
imp 16447 651
all 16448
all 16449
imp 16450 89
all 16451
imp 16452 89
imp 16443 16453
ind 16417
= 0 318
imp 16456 89
all 16457
imp 16458 89
imp 16459 89
imp 307 16460
imp 16461 89
imp 5807 16462
imp 16447 16463
all 16464
all 16465
spec 16451 0 1367
= 169 17
imp 16468 89
all 16469
imp 16470 89
spec 181 5 1367
= 665 0
imp 16473 89
all 16474
imp 16475 89
= 665 5
imp 16477 89
all 16478
imp 16479 89
imp 97 16480
imp 16476 16481
= 562 17
imp 16483 89
all 16484
imp 16485 89
= 562 5
imp 16487 89
all 16488
imp 16489 89
imp 108 16490
imp 16486 16491
all 16492
spec 125 6 1367
spec 16493 0 16494
spec 16482 5 16495
mp 16447 16496 1367
spec 97 5 1367
mp 16443 16497 16498
mp 16471 16472 16499
intro 16500
dne 16501
intro 16502
intro 16503
gen 16504
gen 16505
mp 16466 16467 16506
intro 16507
intro 16508
mp 16454 16455 16509
mp 264 1367 1367
= 169 563
imp 16512 89
all 16513
imp 16514 89
imp 732 535
imp 16515 16516
all 16517
all 16518
imp 16519 89
all 16520
imp 16521 89
= 519 16266
imp 16523 89
all 16524
imp 16525 89
imp 16526 89
imp 16264 16527
imp 16528 89
imp 16529 89
all 16530
imp 699 89
all 16532
imp 16533 89
= 723 318
imp 16535 89
all 16536
imp 16537 89
imp 16538 89
imp 307 16539
imp 16540 89
imp 16541 89
all 16542
imp 16543 89
all 16544
spec 335 364 1367
spec 16545 127 16546
spec 16534 5 16547
= 169 876
imp 16549 89
all 16550
imp 16551 89
imp 15816 16150
imp 16552 16553
all 16554
all 16555
imp 16556 89
all 16557
imp 16558 89
* 561 364
s 16560
= 169 16561
imp 16562 89
all 16563
imp 16564 89
* 1 16561
+ 16566 17
= 5 16567
imp 16568 89
all 16569
imp 16570 89
imp 16571 89
imp 16565 16572
imp 16573 89
imp 16289 16150
imp 683 16575
all 16576
all 16577
imp 16578 89
imp 16574 16579
imp 16580 89
imp 16581 89
all 16582
= 216 364
imp 16584 89
all 16585
imp 16586 89
= 59 512
imp 16588 89
all 16589
imp 16590 89
imp 15925 16591
imp 229 16592
all 16593
* 563 512
s 16595
= 169 16596
imp 16597 89
all 16598
imp 16599 89
* 1 16596
+ 16601 17
= 5 16602
imp 16603 89
all 16604
imp 16605 89
imp 16606 89
imp 16600 16607
imp 16608 89
= 512 725
imp 16610 89
all 16611
imp 16612 89
imp 16613 89
imp 722 16614
imp 16615 89
= 112 725
imp 16617 89
all 16618
imp 16619 89
imp 16620 89
imp 722 16621
imp 16622 89
imp 16616 16623
imp 15897 16624
all 16625
all 16626
imp 16627 89
imp 16609 16628
imp 16629 89
imp 16630 89
all 16631
imp 16632 89
imp 15925 16633
imp 16594 16634
imp 16587 16635
= 216 512
imp 16637 89
all 16638
imp 16639 89
= 59 519
imp 16641 89
all 16642
imp 16643 89
imp 264 16644
imp 229 16645
all 16646
= 5 15630
imp 16648 89
all 16649
imp 16650 89
imp 16651 89
imp 15629 16652
imp 16653 89
= 519 15809
imp 16655 89
all 16656
imp 16657 89
imp 16658 89
imp 15807 16659
imp 16660 89
= 112 15809
imp 16662 89
all 16663
imp 16664 89
imp 16665 89
imp 15807 16666
imp 16667 89
imp 16661 16668
imp 511 16669
all 16670
all 16671
imp 16672 89
imp 16654 16673
imp 16674 89
imp 16675 89
all 16676
imp 16677 89
imp 16088 16678
imp 16647 16679
imp 16640 16680
all 16681
= 690 521
imp 16683 89
all 16684
imp 16685 89
imp 16686 89
imp 518 16687
imp 16688 89
imp 16689 535
imp 511 16690
all 16691
all 16692
imp 16693 89
imp 507 16694
imp 16695 89
imp 16696 89
all 16697
imp 16698 89
imp 264 16699
imp 500 16700
imp 493 16701
all 16702
all 16703
spec 551 5 1367
spec 16704 112 16705
spec 16682 17 16706
spec 16636 1 16707
mp 359 16708 1367
= 8 519
imp 16710 89
all 16711
imp 16712 89
imp 16713 16591
imp 229 16714
spec 16715 1 1367
mp 229 16716 1367
= 128 512
imp 16718 89
all 16719
imp 16720 89
= 25 364
imp 16722 89
all 16723
imp 16724 89
imp 15921 108
imp 16725 16726
spec 125 1 1367
spec 124 112 16728
spec 16727 364 16729
mp 363 16730 1367
mp 16721 16731 1367
mp 16088 16717 16732
intro 16733
intro 16734
gen 16735
mp 371 16709 16736
= 7468 127
imp 16738 89
all 16739
imp 16740 89
= 25 690
imp 16742 89
all 16743
imp 16744 89
imp 7477 108
imp 16745 16746
spec 124 512 16728
spec 16747 112 16748
* 561 519
s 16750
= 7 16751
imp 16752 89
all 16753
imp 16754 89
* 1 16751
+ 16756 5
= 690 16757
imp 16758 89
all 16759
imp 16760 89
imp 16761 89
imp 16755 16762
imp 16763 89
= 8 690
imp 16765 89
all 16766
imp 16767 89
imp 16764 16768
= 8 723
imp 16770 89
all 16771
imp 16772 89
imp 732 16773
all 16774
= 8 990
imp 16776 89
all 16777
imp 16778 89
imp 15618 16779
all 16780
all 16781
spec 556 512 1367
spec 16782 364 16783
spec 16775 17 16784
spec 16769 1 16785
mp 16529 16786 1367
mp 16713 16749 16787
mp 16741 16788 1367
mp 363 16737 16789
= 169 869
imp 16791 89
all 16792
imp 16793 89
imp 7197 16623
imp 16794 16795
all 16796
all 16797
imp 16798 89
all 16799
imp 16800 89
spec 16799 1 1367
= 5 364
imp 16803 89
= 665 519
imp 16805 89
all 16806
imp 16807 89
= 512 15756
imp 16809 89
all 16810
imp 16811 89
imp 16812 89
imp 15755 16813
imp 16814 89
= 127 15756
imp 16816 89
all 16817
imp 16818 89
imp 16819 89
imp 15755 16820
imp 16821 89
imp 16815 16822
imp 16808 16823
= 364 15809
imp 16825 89
all 16826
imp 16827 89
imp 16828 89
imp 15807 16829
imp 16830 89
imp 16661 16831
imp 16030 16832
all 16833
spec 16834 5 1367
spec 16824 1 16835
mp 683 16836 1367
* 283 990
s 16838
= 7 16839
imp 16840 89
all 16841
imp 16842 89
* 1 16839
+ 16844 5
= 913 16845
imp 16846 89
all 16847
imp 16848 89
imp 16849 89
imp 16843 16850
imp 16851 89
imp 16852 16815
imp 16808 16853
imp 7231 16661
imp 16030 16855
all 16856
spec 16857 5 1367
spec 16854 1 16858
mp 683 16859 1367
mp 15816 16860 1367
mp 16289 16837 16861
intro 16862
= 25 512
imp 16864 89
all 16865
imp 16866 89
imp 7692 89
imp 16868 16480
imp 121 16869
spec 210 5 1367
spec 16870 364 16871
= 665 6
imp 16873 89
all 16874
imp 16875 89
imp 16876 121
spec 252 5 1367
spec 16877 364 16878
mp 16552 16879 1367
mp 16867 16872 16880
mp 16804 16881 1367
mp 683 16863 16882
mp 16150 1367 16883
intro 16884
* 6 690
s 16886
= 169 16887
imp 16888 89
all 16889
imp 16890 89
* 1 16887
+ 16892 17
= 127 16893
imp 16894 89
all 16895
imp 16896 89
imp 16897 89
imp 16891 16898
imp 16899 89
subst 7663 5 364 1367 7803
* 876 723
s 16902
= 7 16903
imp 16904 89
all 16905
imp 16906 89
* 1 16903
+ 16908 5
= 990 16909
imp 16910 89
all 16911
imp 16912 89
imp 16913 89
imp 16907 16914
imp 16915 89
= 7 5557
imp 16917 89
all 16918
imp 16919 89
+ 5562 5
= 127 16921
imp 16922 89
all 16923
imp 16924 89
imp 16925 89
imp 16920 16926
imp 16927 89
= 562 16903
imp 16929 89
all 16930
imp 16931 89
+ 16908 127
= 990 16933
imp 16934 89
all 16935
imp 16936 89
imp 16937 89
imp 16932 16938
imp 16939 89
= 7 5119
imp 16941 89
all 16942
imp 16943 89
+ 5124 5
= 913 16945
imp 16946 89
all 16947
imp 16948 89
imp 16949 89
imp 16944 16950
imp 16951 89
imp 16952 7984
imp 5555 16953
= 169 7052
imp 16955 89
all 16956
imp 16957 89
+ 7057 17
= 920 16959
imp 16960 89
all 16961
imp 16962 89
imp 16963 89
imp 16958 16964
imp 16965 89
imp 7065 104
imp 16966 16967
all 16968
* 283 920
s 16970
= 169 16971
imp 16972 89
all 16973
imp 16974 89
* 1 16971
+ 16976 17
= 896 16977
imp 16978 89
all 16979
imp 16980 89
imp 16981 89
imp 16975 16982
imp 16983 89
= 7 16971
imp 16985 89
all 16986
imp 16987 89
+ 16976 5
= 896 16989
imp 16990 89
all 16991
imp 16992 89
imp 16993 89
imp 16988 16994
imp 16995 89
imp 16996 104
imp 16984 16997
all 16998
all 16999
= 903 462
imp 17001 89
all 17002
imp 17003 89
imp 17004 89
imp 460 17005
imp 17006 89
= 903 617
imp 17008 89
all 17009
imp 17010 89
imp 17011 89
imp 616 17012
imp 17013 89
imp 17014 104
imp 17007 17015
all 17016
all 17017
all 17018
spec 630 723 1367
spec 17019 690 17020
spec 17000 364 17021
spec 16969 112 17022
spec 16954 1 17023
mp 16940 17024 1367
mp 16916 17025 1367
subst 16928 112 1 17026 1367
intro 17027
* 6 990
s 17029
= 169 17030
imp 17031 89
all 17032
imp 17033 89
* 1 17030
+ 17035 17
= 913 17036
imp 17037 89
all 17038
imp 17039 89
imp 17040 89
imp 17034 17041
imp 17042 89
subst 8261 364 5 16901 8393
subst 17043 5 364 17044 1367
mp 16916 17028 17045
subst 16900 364 5 16901 17046
mp 16150 1367 17047
intro 17048
mp 16804 16885 17049
intro 17050
dne 17051
intro 17052
intro 17053
gen 17054
gen 17055
mp 16556 16802 17056
intro 17057
intro 17058
mp 16578 1367 1367
intro 17060
intro 17061
mp 16580 1367 17062
intro 17063
dne 17064
mp 16578 17059 17065
intro 17066
mp 16574 1367 1367
intro 17068
intro 17069
mp 16580 1367 17070
intro 17071
dne 17072
mp 16574 17067 17073
intro 17074
mp 16581 17075 1367
mp 16801 1367 17076
intro 17077
gen 17078
mp 16583 16790 17079
intro 17080
dne 17081
mp 16559 1367 17082
intro 17083
gen 17084
mp 16531 16548 17085
intro 17086
dne 17087
mp 16522 1367 17088
intro 17089
gen 17090
mp 16415 16511 17091
intro 17092
dne 17093
intro 17094
= 25 168
imp 17096 89
all 17097
imp 17098 89
imp 186 108
imp 17099 17100
spec 124 193 16728
spec 17101 17 17102
spec 102 1 1367
mp 102 17103 17104
mp 423 17105 1367
mp 264 17095 17106
intro 17107
intro 17108
gen 17109
mp 16439 16510 17110
mp 16418 16426 17111
intro 17112
intro 17113
intro 17114
gen 17115
gen 17116
gen 17117
gen 17118
mp 664 16405 17119
intro 17120
+ 470 5
= 17122 364
imp 17123 89
all 17124
imp 17125 89
imp 17126 89
imp 616 17127
imp 17128 89
+ 470 17
= 17130 364
imp 17131 89
all 17132
imp 17133 89
imp 17134 89
imp 460 17135
imp 17136 89
= 665 16561
imp 17138 89
all 17139
imp 17140 89
* 16561 1
+ 17142 112
= 17143 512
imp 17144 89
all 17145
imp 17146 89
imp 17147 89
imp 17141 17148
imp 17149 89
= 7 16561
imp 17151 89
all 17152
imp 17153 89
+ 17142 5
= 17155 512
imp 17156 89
all 17157
imp 17158 89
imp 17159 89
imp 17154 17160
imp 17161 89
imp 17162 7692
imp 17150 17163
* 16596 1
+ 17165 17
= 17166 519
imp 17167 89
all 17168
imp 17169 89
imp 17170 89
imp 16600 17171
imp 17172 89
= 7 16596
imp 17174 89
all 17175
imp 17176 89
+ 17165 5
= 17178 519
imp 17179 89
all 17180
imp 17181 89
imp 17182 89
imp 17177 17183
imp 17184 89
imp 17185 104
imp 17173 17186
all 17187
= 587 690
imp 17189 89
all 17190
imp 17191 89
imp 17192 89
imp 586 17193
imp 17194 89
= 289 690
imp 17196 89
all 17197
imp 17198 89
imp 17199 89
imp 287 17200
imp 17201 89
imp 17202 104
imp 17195 17203
all 17204
all 17205
spec 606 127 1367
spec 17206 302 17207
spec 17188 5 17208
spec 17164 1 17209
+ 16566 5
= 512 17211
imp 17212 89
all 17213
imp 17214 89
imp 17215 89
imp 17154 17216
imp 17217 89
imp 17218 17162
* 514 1
+ 17220 5
= 17221 519
imp 17222 89
all 17223
imp 17224 89
imp 17225 89
imp 518 17226
imp 17227 89
imp 528 17228
all 17229
= 690 318
imp 17231 89
all 17232
imp 17233 89
imp 17234 89
imp 307 17235
imp 17236 89
= 309 690
imp 17238 89
all 17239
imp 17240 89
imp 17241 89
imp 307 17242
imp 17243 89
imp 17237 17244
all 17245
all 17246
spec 611 127 1367
spec 17247 112 17248
spec 17230 17 17249
spec 17219 5 17250
mp 469 17251 1367
mp 17137 17210 17252
spec 17219 1 17250
mp 624 17254 1367
mp 17129 17253 17255
intro 17256
intro 17257
gen 17258
gen 17259
gen 17260
gen 17261
gen 17262
mp 631 17121 17263
intro 17264
mp 307 1367 1367
intro 17266
intro 17267
mp 324 1367 17268
intro 17269
dne 17270
mp 307 1367 17271
mp 322 1367 1367
intro 17273
intro 17274
mp 324 1367 17275
intro 17276
dne 17277
spec 17132 1 1367
* 428 5
+ 17280 17
= 17281 1
subst 8117 127 318 1367 8249
= 17281 42
= 470 461
spec 66 303 1367
spec 17285 1 17286
refl 309
law 17288
subst 17284 308 317 17287 17289
subst 17282 318 127 17283 17290
mp 310 17279 17291
intro 17292
mp 17134 1367 17293
intro 17294
gen 17295
mp 321 17278 17296
intro 17297
dne 17298
mp 313 17272 17299
intro 17300
intro 17301
gen 17302
gen 17303
gen 17304
gen 17305
mp 612 17265 17306
intro 17307
imp 573 89
all 17309
= 112 17
+ 568 17
= 569 17312
+ 1 127
= 17314 16204
= 127 112
imp 17315 17316
+ 1 364
= 17318 13
= 364 5
imp 17319 17320
all 17321
spec 46 112 1367
spec 17322 17 17323
spec 17317 568 17324
* 563 17
+ 17326 127
= 17327 1
* 563 1
+ 17329 112
+ 17326 112
= 17330 17331
imp 264 7692
imp 121 17333
spec 214 5 1367
spec 17334 1 17335
= 665 563
imp 17337 89
all 17338
imp 17339 89
= 562 876
imp 17341 89
all 17342
imp 17343 89
+ 15879 112
= 17345 512
+ 17329 127
= 17347 512
imp 17348 204
imp 17346 17349
imp 17344 17350
= 895 869
imp 17352 89
all 17353
imp 17354 89
+ 16012 127
= 17356 519
* 876 1
+ 17358 364
= 17359 519
imp 17360 204
imp 17357 17361
imp 17355 17362
all 17363
= 877 2298
imp 17365 89
all 17366
imp 17367 89
+ 16213 364
= 17369 690
* 869 1
+ 17371 17
= 17372 690
imp 17373 204
imp 17370 17374
imp 17368 17375
all 17376
all 17377
= 562 2310
imp 17379 89
all 17380
imp 17381 89
* 2298 5
+ 17383 112
= 17384 723
* 2298 1
+ 17386 17
= 17387 723
imp 17388 204
imp 17385 17389
imp 17382 17390
all 17391
all 17392
all 17393
= 569 990
= 572 990
imp 17396 204
imp 17395 17397
imp 567 17398
all 17399
all 17400
all 17401
all 17402
spec 581 364 1367
spec 17403 127 17404
spec 17394 17 17405
spec 17378 112 17406
spec 17364 1 17407
spec 17351 5 17408
mp 17340 17409 1367
mp 573 17410 1367
mp 570 17411 1367
mp 108 17336 17412
= 895 876
imp 17414 89
all 17415
imp 17416 89
= 17327 512
= 17330 512
imp 17419 264
imp 17418 17420
imp 17417 17421
= 877 869
imp 17423 89
all 17424
imp 17425 89
+ 16012 364
= 17427 519
+ 17358 127
= 17429 519
imp 17430 204
imp 17428 17431
imp 17426 17432
all 17433
= 870 2298
imp 17435 89
all 17436
imp 17437 89
+ 16213 512
= 17439 690
imp 17440 17374
imp 17438 17441
all 17442
all 17443
spec 17394 112 17405
spec 17444 17 17445
spec 17434 5 17446
spec 17422 1 17447
mp 567 17448 1367
mp 570 17449 1367
mp 573 17450 1367
mp 204 17413 17451
subst 7663 5 1 17452 7803
subst 7502 1 5 17453 7650
refl 17312
law 17455
subst 17332 5 1 17454 17456
= 1 17345
refl 572
law 17459
subst 17458 572 364 1367 17460
subst 8286 572 17312 17457 17461
subst 17328 364 17312 17462 1367
mp 17313 17325 17463
mp 17311 1367 17464
intro 17465
gen 17466
mp 17310 1367 17467
intro 17468
dne 17469
mp 37 1367 17470
intro 17471
gen 17472
mp 590 1367 17473
intro 17474
dne 17475
intro 17476
mp 598 1367 1367
intro 17478
intro 17479
mp 600 1367 17480
intro 17481
dne 17482
mp 598 17477 17483
intro 17484
mp 287 1367 1367
intro 17486
intro 17487
mp 600 1367 17488
intro 17489
dne 17490
mp 287 17485 17491
intro 17492
mp 601 17493 1367
intro 17494
mp 591 1367 1367
intro 17496
intro 17497
mp 593 1367 17498
intro 17499
dne 17500
mp 591 17495 17501
intro 17502
mp 586 1367 1367
intro 17504
intro 17505
mp 593 1367 17506
intro 17507
dne 17508
mp 586 17503 17509
intro 17510
mp 594 17511 1367
intro 17512
intro 17513
gen 17514
gen 17515
gen 17516
gen 17517
mp 607 17308 17518
intro 17519
s 17327
+ 17521 1
= 17522 17327
imp 17523 89
all 17524
imp 17525 89
spec 181 569 1367
+ 17345 1
= 17528 17327
imp 17529 89
all 17530
imp 17531 89
= 17522 17345
imp 17533 89
all 17534
imp 17535 89
* 876 112
+ 17537 364
s 17538
+ 17539 1
* 876 17
+ 17541 127
= 17540 17542
imp 17543 89
all 17544
imp 17545 89
+ 17542 1
= 17547 5
imp 17548 89
all 17549
imp 17550 89
= 17540 5
imp 17552 89
all 17553
imp 17554 89
imp 17551 17555
imp 17546 17556
* 869 127
+ 17558 512
s 17559
+ 17560 1
= 17561 17
imp 17562 89
all 17563
imp 17564 89
= 17561 5
imp 17566 89
all 17567
imp 17568 89
imp 108 17569
imp 17565 17570
all 17571
s 569
spec 125 17573 1367
spec 17572 572 17574
spec 17557 569 17575
+ 17326 563
+ 17577 1
= 17578 17345
imp 17579 89
all 17580
imp 17581 89
= 17522 17577
imp 17583 89
all 17584
imp 17585 89
+ 17537 876
= 17540 17587
imp 17588 89
all 17589
imp 17590 89
+ 17587 1
= 17592 5
imp 17593 89
all 17594
imp 17595 89
imp 17596 17555
imp 17591 17597
+ 568 561
spec 17572 17599 17574
spec 17598 572 17600
+ 17326 561
+ 17602 1
= 17603 17577
imp 17604 89
all 17605
imp 17606 89
= 17522 17602
imp 17608 89
all 17609
imp 17610 89
+ 17537 563
= 17540 17612
imp 17613 89
all 17614
imp 17615 89
+ 17612 1
= 17617 5
imp 17618 89
all 17619
imp 17620 89
imp 17621 17555
imp 17616 17622
+ 568 283
spec 17572 17624 17574
spec 17623 17599 17625
= 17573 17624
= 17521 1
imp 17628 17555
spec 110 17573 1367
spec 17629 17624 17630
= 1 17602
addS 568 112
law 17633
refl 17624
law 17635
subst 17632 17624 17573 17634 17636
mp 17627 17631 17637
mp 17611 17626 17638
+ 17326 1
= 17640 17326
imp 17641 89
all 17642
imp 17643 89
+ 17537 1
= 17645 17537
imp 17646 89
all 17647
imp 17648 89
= 895 5
imp 17650 89
all 17651
imp 17652 89
+ 17537 5
= 17617 17654
imp 17655 89
all 17656
imp 17657 89
imp 17653 17658
imp 17649 17659
+ 17558 1
= 17661 17558
imp 17662 89
all 17663
imp 17664 89
+ 17558 17
+ 17666 1
+ 17558 5
= 17667 17668
imp 17669 89
all 17670
imp 17671 89
imp 108 17672
imp 17665 17673
all 17674
* 2298 364
+ 17676 1
= 17677 112
imp 17678 89
all 17679
imp 17680 89
+ 17676 17
+ 17682 1
= 17683 135
imp 17684 89
all 17685
imp 17686 89
imp 108 17687
imp 17681 17688
all 17689
all 17690
spec 144 568 1367
spec 17691 568 17692
spec 17675 283 17693
spec 17660 561 17694
spec 92 568 1367
mp 17644 17695 17696
mp 567 17697 1367
mp 17607 17639 17698
mp 17586 17601 17699
+ 15879 1
= 17701 17345
imp 17702 89
all 17703
imp 17704 89
= 17578 15879
imp 17706 89
all 17707
imp 17708 89
= 17592 17541
imp 17710 89
all 17711
imp 17712 89
+ 17541 1
= 17714 5
imp 17715 89
all 17716
imp 17717 89
imp 17718 17596
imp 17713 17719
+ 17558 869
+ 17721 1
= 17722 17
imp 17723 89
all 17724
imp 17725 89
= 17722 5
imp 17727 89
all 17728
imp 17729 89
imp 108 17730
imp 17726 17731
all 17732
spec 125 17599 1367
spec 17733 571 17734
spec 17720 572 17735
* 563 168
+ 17737 1
= 17738 15879
imp 17739 89
all 17740
imp 17741 89
= 17578 17737
imp 17743 89
all 17744
imp 17745 89
* 876 283
= 17592 17747
imp 17748 89
all 17749
imp 17750 89
+ 17747 1
= 17752 5
imp 17753 89
all 17754
imp 17755 89
imp 17756 17596
imp 17751 17757
* 561 6
spec 17733 17759 17734
spec 17758 571 17760
= 17599 17759
= 17577 1
imp 17763 17596
spec 110 17599 1367
spec 17764 17759 17765
= 1 17737
mulS 561 5
law 17768
refl 17759
law 17770
subst 17767 17759 17599 17769 17771
mp 17762 17766 17772
mp 17746 17761 17773
= 895 563
imp 17775 89
all 17776
imp 17777 89
= 877 876
imp 17779 89
all 17780
imp 17781 89
= 17752 16012
imp 17783 89
all 17784
imp 17785 89
imp 16480 17786
imp 17782 17787
= 870 869
imp 17789 89
all 17790
imp 17791 89
* 869 17
+ 17793 1
= 17794 16213
imp 17795 89
all 17796
imp 17797 89
imp 108 17798
imp 17792 17799
all 17800
= 2299 112
imp 17802 89
all 17803
imp 17804 89
* 2298 17
+ 17806 1
= 17807 148
imp 17808 89
all 17809
imp 17810 89
imp 108 17811
imp 17805 17812
all 17813
all 17814
spec 157 561 1367
spec 17815 561 17816
spec 17801 6 17817
spec 17788 1 17818
spec 92 561 1367
mp 17778 17819 17820
mp 186 17821 1367
mp 17742 17774 17822
mp 17709 17736 17823
= 572 572
spec 17703 17 1367
mp 17825 17826 17460
intro 17827
mp 17705 17824 17828
mp 17582 17700 17829
mp 17536 17576 17830
= 572 569
= 17345 1
imp 17833 17551
spec 110 572 1367
spec 17834 569 17835
= 1 17327
refl 569
law 17838
subst 17837 569 364 1367 17839
subst 17833 364 569 17840 1367
mp 17832 17836 17841
mp 17532 17831 17842
mp 17526 17527 17843
intro 17844
imp 204 89
spec 559 1 1367
spec 558 5 17847
mp 17846 17848 1367
mp 186 17845 17849
intro 17850
dne 17851
intro 17852
intro 17853
intro 17854
gen 17855
gen 17856
gen 17857
gen 17858
gen 17859
gen 17860
mp 582 17520 17861
intro 17862
imp 7502 89
spec 210 1 1367
spec 209 5 17865
imp 272 264
spec 206 5 1367
spec 17867 1 17868
mp 200 17869 1367
mp 204 17866 17870
imp 7692 121
spec 110 5 1367
spec 17872 1 17873
subst 7502 1 5 1367 7650
mp 104 17874 17875
mp 108 1367 17876
intro 17877
mp 17864 17871 17878
intro 17879
gen 17880
gen 17881
mp 560 17863 17882
intro 17883
+ 5 317
= 17885 127
spec 16723 317 1367
* 5 428
+ 17 17888
= 17889 1
= 25 42
spec 15 5 1367
spec 17891 317 17892
subst 17890 318 127 17283 17893
mp 17886 17887 17894
intro 17895
mp 16725 1367 17896
intro 17897
gen 17898
mp 321 17278 17899
intro 17900
dne 17901
intro 17902
gen 17903
gen 17904
gen 17905
gen 17906
mp 557 17884 17907
intro 17908
= 7 127
imp 17910 89
all 17911
imp 17912 89
* 6 364
s 17914
* 17915 1
* 16561 17
s 17917
= 17916 17918
imp 17919 89
all 17920
imp 17921 89
imp 17913 17922
all 17923
imp 17924 89
all 17925
imp 204 368
imp 229 17927
all 17928
* 6 512
s 17930
* 17931 1
* 16260 17
s 17933
= 17932 17934
imp 17935 89
all 17936
imp 17937 89
imp 423 17938
all 17939
imp 17940 89
all 17941
imp 17942 89
imp 17929 17943
imp 359 17944
spec 442 17 1367
spec 17945 5 17946
mp 493 17947 1367
mp 500 17948 1367
+ 16566 112
= 5 17950
imp 17951 89
all 17952
imp 17953 89
imp 17954 89
imp 17141 17955
imp 17956 89
imp 699 16150
imp 683 17958
all 17959
all 17960
imp 17961 89
imp 17957 17962
imp 17963 89
imp 17964 89
all 17965
imp 17966 89
s 17280
* 427 364
+ 17969 17
* 17968 17970
+ 364 17971
= 17972 462
imp 17973 89
all 17974
imp 17975 89
imp 17976 89
imp 460 17977
imp 17978 89
* 16596 112
s 17980
* 16595 519
+ 17982 127
* 17981 17983
+ 519 17984
= 17985 521
imp 17986 89
all 17987
imp 17988 89
imp 17989 89
imp 518 17990
imp 17991 89
imp 528 17992
imp 511 17993
all 17994
all 17995
imp 17996 89
imp 17979 17997
imp 17998 89
s 308
* 302 127
+ 18001 5
* 18000 18002
+ 127 18003
spec 17965 18004 1367
= 25 427
imp 18006 89
all 18007
imp 18008 89
imp 121 16876
spec 175 5 1367
spec 18010 302 18011
= 128 427
imp 18013 89
all 18014
imp 18015 89
= 25 127
imp 18017 89
all 18018
imp 18019 89
= 113 364
imp 18021 89
all 18022
imp 18023 89
imp 15921 121
imp 18024 18025
= 128 17
imp 18027 89
all 18028
imp 18029 89
imp 108 635
imp 18030 18031
all 18032
spec 125 5 1367
spec 18033 112 18034
spec 18026 302 18035
mp 18020 18036 1367
+ 854 1
= 18038 427
imp 18039 89
all 18040
imp 18041 89
= 128 854
imp 18043 89
all 18044
imp 18045 89
= 15917 5061
imp 18047 89
all 18048
imp 18049 89
+ 5061 1
= 18051 5
imp 18052 89
all 18053
imp 18054 89
imp 18055 15921
imp 18050 18056
= 14358 17
imp 18058 89
all 18059
imp 18060 89
imp 108 15932
imp 18061 18062
all 18063
spec 125 112 1367
spec 18064 5076 18065
spec 18057 302 18066
= 112 5076
imp 7984 15921
spec 110 112 1367
spec 18069 5076 18070
= 1 854
spec 56 112 1367
refl 5076
law 18074
subst 18072 5076 112 18073 18075
mp 18068 18071 18076
mp 18046 18067 18077
= 128 127
imp 18079 89
all 18080
imp 18081 89
= 216 283
imp 18083 89
all 18084
imp 18085 89
= 216 561
imp 18087 89
all 18088
imp 18089 89
= 18051 568
imp 18091 89
all 18092
imp 18093 89
imp 15921 18094
imp 18090 18095
= 216 563
imp 18097 89
all 18098
imp 18099 89
+ 5304 1
= 18101 15879
imp 18102 89
all 18103
imp 18104 89
imp 108 18105
imp 18100 18106
all 18107
= 18101 148
imp 18109 89
all 18110
imp 18111 89
imp 108 18112
imp 493 18113
all 18114
all 18115
spec 157 51 1367
spec 18116 168 18117
spec 18108 112 18118
spec 18096 112 18119
spec 220 17 1367
mp 18086 18120 18121
spec 92 112 1367
mp 18082 18122 18123
mp 18042 18078 18124
mp 18016 18037 18125
mp 18009 18012 18126
mp 460 1367 18127
* 1 18002
+ 18129 127
* 18130 303
+ 18131 5
= 18004 18132
spec 17974 18130 1367
s 470
* 18135 17970
+ 364 18136
* 1 17970
+ 18138 364
* 18139 428
+ 18140 17
= 18137 18141
s 17142
* 16560 512
+ 18144 5
* 18143 18145
+ 512 18146
* 1 18145
+ 18148 512
* 18149 16561
+ 18150 5
= 18147 18151
all 18152
s 17165
* 16595 17
+ 18155 5
* 18154 18156
+ 17 18157
* 1 18156
+ 18159 17
* 18160 16596
+ 18161 5
= 18158 18162
all 18163
all 18164
spec 455 302 1367
spec 18165 127 18166
spec 18153 5 18167
spec 18142 1 18168
mp 18133 18134 18169
intro 18170
mp 17976 18128 18171
intro 18172
mp 17979 1367 18173
= 17220 17984
imp 18175 89
all 18176
imp 18177 89
* 15593 1
= 18179 5
imp 18180 89
all 18181
imp 18182 89
+ 690 5
= 18184 15630
imp 18185 89
all 18186
imp 18187 89
imp 18188 89
imp 15629 18189
imp 18190 89
imp 18183 18191
imp 15637 18192
+ 18144 112
* 17918 18194
= 169 15639
imp 18196 89
all 18197
imp 18198 89
+ 15644 17
= 723 18200
imp 18201 89
all 18202
imp 18203 89
imp 18204 89
imp 18199 18205
imp 18206 89
* 15639 1
= 18208 5
imp 18209 89
all 18210
imp 18211 89
+ 723 5
= 18213 18200
imp 18214 89
all 18215
imp 18216 89
imp 18217 89
imp 18199 18218
imp 18219 89
imp 18212 18220
imp 18207 18221
all 18222
= 169 16297
imp 18224 89
all 18225
imp 18226 89
+ 16302 17
= 990 18228
imp 18229 89
all 18230
imp 18231 89
imp 18232 89
imp 18227 18233
imp 18234 89
* 16297 1
= 18236 5
imp 18237 89
all 18238
imp 18239 89
+ 990 5
= 18241 18228
imp 18242 89
all 18243
imp 18244 89
imp 18245 89
imp 18227 18246
imp 18247 89
imp 18240 18248
imp 18235 18249
all 18250
all 18251
= 913 462
imp 18253 89
all 18254
imp 18255 89
imp 18256 89
imp 460 18257
imp 18258 89
+ 913 5
= 18260 462
imp 18261 89
all 18262
imp 18263 89
imp 18264 89
imp 460 18265
imp 18266 89
imp 474 18267
imp 18259 18268
all 18269
all 18270
all 18271
spec 488 512 1367
spec 18272 364 18273
spec 18252 5 18274
spec 18223 1 18275
spec 18193 18195 18276
mp 528 18277 1367
= 17220 17981
imp 18279 89
all 18280
imp 18281 89
* 876 519
s 18283
* 18284 127
s 18285
= 18179 18286
imp 18287 89
all 18288
imp 18289 89
* 18286 5
= 18179 18291
imp 18292 89
all 18293
imp 18294 89
imp 18290 18295
= 18208 17
imp 18297 89
all 18298
imp 18299 89
= 18208 69
imp 18301 89
all 18302
imp 18303 89
imp 18300 18304
all 18305
spec 249 17915 1367
spec 18306 17918 18307
spec 18296 18194 18308
= 7 512
imp 18310 89
all 18311
imp 18312 89
* 6 519
s 18314
* 18315 1
= 18316 18286
imp 18317 89
all 18318
imp 18319 89
imp 18313 18320
spec 18321 5 1367
mp 511 18322 1367
mp 18282 18309 18323
mp 18178 18278 18324
intro 18325
intro 18326
gen 18327
gen 18328
mp 17996 18174 18329
intro 18330
mp 17999 18005 18331
intro 18332
mp 17967 1367 18333
intro 18334
gen 18335
mp 17926 17949 18336
intro 18337
dne 18338
intro 18339
intro 18340
intro 18341
gen 18342
gen 18343
gen 18344
gen 18345
mp 552 17909 18346
intro 18347
mp 460 1367 1367
intro 18349
intro 18350
mp 468 1367 18351
intro 18352
dne 18353
mp 460 1367 18354
mp 466 1367 1367
intro 18356
intro 18357
mp 468 1367 18358
intro 18359
dne 18360
+ 512 17
= 18362 17950
imp 18363 89
all 18364
imp 18365 89
= 17142 17
imp 18367 89
all 18368
+ 519 112
+ 16601 127
= 18370 18371
imp 18372 89
all 18373
imp 18374 89
* 8 16561
+ 18376 112
= 18362 18377
spec 18373 8 1367
* 18 16596
+ 18380 127
= 16204 18381
* 5 16561
+ 18383 112
subst 7643 512 18384 1367 7645
* 17 16596
+ 18386 127
+ 18387 1
= 18388 18381
* 16596 5
= 1 18390
refl 17142
law 18392
subst 18391 17142 17 1367 18393
subst 7812 17 17142 18394 7948
+ 18387 18390
= 18396 1
* 1 9180
* 5 9180
* 5 364
+ 18400 112
+ 18399 18401
+ 5 18402
+ 9538 18403
+ 18398 18404
+ 1 18405
= 1 18381
= 18381 1
+ 18399 18400
+ 5 18409
+ 9538 18410
+ 18398 18411
+ 1 18412
+ 18413 112
* 5 9183
* 5 512
* 17 9183
* 17 512
+ 18417 18418
+ 17 18419
+ 18416 18420
+ 18415 18421
+ 5 18422
+ 18423 127
= 18424 1
+ 18412 112
+ 1 18426
+ 18422 127
+ 5 18428
= 18429 8
= 18428 1
+ 18411 112
+ 18398 18432
+ 18421 127
+ 18415 18434
+ 18415 1
= 18435 18436
= 18434 1
+ 18410 112
+ 9538 18439
+ 18420 127
+ 18416 18441
+ 18416 1
= 18442 18443
= 18441 1
+ 18409 112
+ 5 18446
+ 18419 127
+ 17 18448
= 18449 25
+ 18419 1
+ 18418 1
+ 18417 18452
= 18451 18453
* 112 9269
+ 18455 5
+ 18456 1
+ 18455 8
= 18457 18458
all 18459
spec 23 18399 1367
spec 18460 18400 18461
spec 18454 112 18462
refl 18447
law 18464
subst 18450 18446 18402 18463 18465
+ 18420 1
+ 17 18451
= 18467 18468
+ 112 8
= 159 18470
all 18471
spec 23 5 1367
spec 18472 18409 18473
spec 18469 112 18474
subst 18445 18447 18403 18466 18475
refl 18440
law 18477
subst 18444 18439 18403 18476 18478
+ 18421 1
+ 18416 18467
= 18480 18481
* 17 519
+ 18483 5
+ 18484 1
+ 18483 8
= 18485 18486
all 18487
spec 23 9538 1367
spec 18488 18410 18489
spec 18482 112 18490
subst 18438 18440 18404 18479 18491
refl 18433
law 18493
subst 18437 18432 18404 18492 18494
+ 18422 1
+ 18415 18480
= 18496 18497
* 17 9269
+ 18499 5
+ 18500 1
+ 18499 8
= 18501 18502
all 18503
spec 23 18398 1367
spec 18504 18411 18505
spec 18498 112 18506
subst 18431 18433 18405 18495 18507
refl 18427
law 18509
subst 18430 18426 18405 18508 18510
+ 18423 1
+ 5 18496
= 18512 18513
spec 23 1 1367
spec 22 18412 18515
spec 18514 112 18516
subst 18425 18427 18406 18511 18517
= 18381 17314
= 18380 1
+ 9180 364
+ 51 18521
* 13 18522
+ 5 17
+ 9183 512
+ 51 18525
* 18524 18526
= 18527 1
+ 18398 9538
+ 1 18529
+ 18530 18410
+ 18415 18416
+ 5 18532
+ 18533 18420
= 18534 1
+ 18529 18410
+ 1 18536
+ 18532 18420
+ 5 18538
= 18539 8
+ 18532 1
+ 18415 18443
= 18541 18542
spec 18504 9538 18505
spec 18543 18410 18544
refl 18537
law 18546
subst 18540 18536 18412 18545 18547
+ 18533 1
+ 5 18541
= 18549 18550
spec 22 18529 18515
spec 18551 18410 18552
subst 18535 18537 18413 18548 18553
* 1 18522
* 5 18522
+ 18555 18556
* 5 18526
* 17 18526
+ 18558 18559
= 18560 1
+ 18530 18556
+ 18533 18559
= 18563 18549
= 18559 1
* 5 51
* 5 18521
+ 18566 18567
* 17 51
* 17 18525
+ 18569 18570
= 18571 1
+ 5 18567
+ 17 18570
= 18574 25
* 17 9265
+ 18417 70
= 18576 18577
* 112 8
+ 148 238
= 18579 18580
all 18581
spec 74 5 1367
spec 18582 9180 18583
spec 18578 364 18584
refl 18573
law 18586
subst 18575 18567 18409 18585 18587
+ 1 18570
= 18571 18589
spec 53 5 1367
refl 18568
law 18592
subst 18590 18566 5 18591 18593
subst 18572 18573 18410 18588 18594
* 17 216
+ 18569 70
= 18596 18597
spec 18582 51 18583
spec 18598 18521 18599
subst 18565 18568 18410 18595 18600
refl 18562
law 18602
subst 18564 18556 18410 18601 18603
+ 1 18559
= 18560 18605
= 18558 1
* 1 18521
+ 52 18608
* 5 18525
+ 18566 18610
= 18611 1
+ 1 18608
+ 5 18610
= 18614 8
* 5 9265
+ 18415 59
= 18616 18617
spec 74 1 1367
spec 73 9180 18619
spec 18618 364 18620
refl 18613
law 18622
subst 18615 18608 18529 18621 18623
+ 1 18610
= 18611 18625
spec 53 1 1367
refl 18609
law 18628
subst 18626 52 1 18627 18629
subst 18612 18613 18530 18624 18630
* 5 216
+ 18566 59
= 18632 18633
spec 73 51 18619
spec 18634 18521 18635
subst 18607 18609 18530 18631 18636
refl 18557
law 18638
subst 18606 18555 18530 18637 18639
subst 18561 18562 18531 18604 18640
* 18524 1
+ 59 70
= 18642 18643
spec 80 1 1367
spec 79 5 18645
spec 18644 18522 18646
subst 18528 18557 18531 18641 18647
subst 18528 18531 18413 18554 18648
* 13 16561
* 18524 16596
= 18651 18642
= 16596 1
+ 18521 51
+ 18525 51
= 18655 1
+ 51 364
+ 9180 18657
+ 9183 216
+ 51 9265
= 18659 18660
+ 9269 8
+ 9269 1
+ 5 18663
= 18662 18664
all 18665
spec 34 9180 1367
spec 18666 51 18667
spec 18661 364 18668
+ 364 51
+ 9180 18670
+ 512 51
+ 9183 18672
= 18673 9265
+ 1 512
= 14358 18675
spec 15 364 1367
spec 18676 51 18677
refl 18671
law 18679
subst 18674 18670 18657 18678 18680
+ 18525 1
+ 9183 14358
= 18682 18683
+ 9292 1
= 18685 18662
all 18686
spec 23 9180 1367
spec 18687 364 18688
spec 18684 51 18689
subst 18656 18671 18658 18681 18690
subst 18656 18658 18522 18669 18691
s 18521
= 1 18655
+ 18521 0
s 18695
+ 18525 0
s 18697
= 18698 193
add0 18521
law 18700
refl 18696
law 18702
subst 18699 18695 18521 18701 18703
addS 18521 0
law 18705
subst 18656 18696 18693 18704 18706
refl 18654
law 18708
subst 18694 18654 18693 18707 18709
= 16596 193
= 16595 1
+ 51 127
* 18713 364
* 18657 512
= 18715 1
+ 364 9180
spec 18676 9180 18677
+ 5061 9180
+ 836 9183
+ 1 9183
= 18720 18721
refl 18719
law 18723
subst 18722 5061 364 14405 18724
* 18657 1
+ 55 9211
= 18726 18727
spec 2365 127 2366
spec 18728 364 18729
subst 18716 18719 18717 18725 18730
subst 18716 18717 18521 18718 18731
= 16595 9228
= 563 1
+ 127 51
= 15917 17318
spec 15 127 1367
spec 18736 51 18737
= 1 18670
= 18670 1
+ 127 0
s 18741
+ 364 0
s 18743
= 18744 193
add0 127
law 18746
refl 18742
law 18748
subst 18745 18741 127 18747 18749
addS 127 0
law 18751
subst 18740 18742 561 18750 18752
refl 18735
law 18754
subst 18739 18735 561 18753 18755
subst 18734 18735 18713 18738 18756
refl 16560
law 18758
subst 18733 561 18713 18757 18759
subst 18712 18714 18521 18732 18760
refl 16561
law 18762
subst 18711 16560 18521 18761 18763
subst 18653 18693 18654 18710 18764
subst 18653 18654 18522 18692 18765
refl 18650
law 18767
subst 18652 16561 18522 18766 18768
= 18380 16601
spec 17891 1 17892
refl 18376
law 18772
subst 18770 8 13 18771 18773
subst 18520 18650 18523 18769 18774
subst 18520 18523 18413 18649 18775
refl 18377
law 18777
subst 18519 18376 18413 18776 18778
subst 18408 18414 18406 18518 18779
subst 18407 18377 18406 18780 18778
+ 18403 18530
+ 18418 127
+ 18417 18783
+ 17 18784
+ 18785 18533
= 18786 1
+ 9538 18402
+ 18398 18788
+ 1 18789
+ 5 18790
+ 18416 18784
+ 18415 18792
+ 5 18793
+ 17 18794
= 18795 1
+ 5 18789
+ 1 18797
+ 17 18793
+ 5 18799
= 18800 8
= 18799 1
+ 5 18788
+ 18398 18803
+ 17 18792
+ 18415 18805
= 18806 18436
+ 17 18443
+ 18416 25
= 18808 18809
+ 5 113
= 18470 18811
all 18812
spec 34 5 1367
spec 18813 9538 18814
spec 18810 18402 18815
refl 18804
law 18817
subst 18807 18803 18404 18816 18818
+ 17 18436
+ 18415 25
= 18820 18821
spec 18813 18398 18814
spec 18822 18788 18823
subst 18802 18804 18405 18819 18824
refl 18798
law 18826
subst 18801 18797 18405 18825 18827
spec 18813 1 18814
spec 32 18789 18829
subst 18796 18798 18406 18828 18830
+ 18402 18530
+ 5 18832
+ 18784 18533
+ 17 18834
= 18835 25
= 18834 1
+ 9538 18401
+ 18398 18838
+ 1 18839
+ 18399 18840
+ 18416 18783
+ 18415 18842
+ 5 18843
+ 18417 18844
= 18845 1
+ 18399 18839
+ 1 18847
+ 18417 18843
+ 5 18849
= 18850 8
= 18849 1
+ 18399 18838
+ 18398 18853
+ 18417 18842
+ 18415 18855
= 18856 18436
+ 18417 18443
+ 18417 1
+ 18416 18859
= 18858 18860
+ 18455 1
+ 5 18862
= 18458 18863
all 18864
spec 34 18399 1367
spec 18865 9538 18866
spec 18861 18401 18867
refl 18854
law 18869
subst 18857 18853 18788 18868 18870
+ 18417 18436
+ 18415 18859
= 18872 18873
spec 18865 18398 18866
spec 18874 18838 18875
subst 18852 18854 18789 18871 18876
refl 18848
law 18878
subst 18851 18847 18789 18877 18879
+ 18417 8
+ 5 18859
= 18881 18882
spec 18865 1 18866
spec 18883 18839 18884
subst 18846 18848 18790 18880 18885
+ 18401 18530
+ 18399 18887
+ 18783 18533
+ 18417 18889
= 18890 18859
= 18889 1
+ 9538 112
+ 18398 18893
+ 1 18894
+ 18400 18895
+ 18416 127
+ 18415 18897
+ 5 18898
+ 18418 18899
= 18900 1
+ 18400 18894
+ 1 18902
+ 18418 18898
+ 5 18904
= 18905 8
= 18904 1
+ 18400 18893
+ 18398 18908
+ 18418 18897
+ 18415 18910
= 18911 18436
+ 18418 18443
+ 18416 18452
= 18913 18914
* 112 519
+ 18916 8
+ 18916 1
+ 5 18918
= 18917 18919
all 18920
spec 34 18400 1367
spec 18921 9538 18922
spec 18915 112 18923
refl 18909
law 18925
subst 18912 18908 18838 18924 18926
+ 18418 18436
+ 18415 18452
= 18928 18929
spec 18921 18398 18922
spec 18930 18893 18931
subst 18907 18909 18839 18927 18932
refl 18903
law 18934
subst 18906 18902 18839 18933 18935
+ 18418 8
+ 5 18452
= 18937 18938
spec 18921 1 18922
spec 18939 18894 18940
subst 18901 18903 18840 18936 18941
+ 112 18530
+ 18400 18943
+ 127 18533
+ 18418 18945
= 18946 18452
= 18945 1
+ 112 18529
+ 1 18949
+ 127 18532
+ 5 18951
= 18952 8
= 18951 1
+ 112 9538
+ 18398 18955
+ 127 18416
+ 18415 18957
= 18958 18436
= 128 17314
spec 15 112 1367
spec 18960 9538 18961
refl 18956
law 18963
subst 18959 18955 18893 18962 18964
+ 127 18436
+ 18415 128
= 18966 18967
+ 364 8
+ 5 15917
= 18969 18970
all 18971
spec 34 112 1367
spec 18972 18398 18973
spec 18968 9538 18974
subst 18954 18956 18894 18965 18975
refl 18950
law 18977
subst 18953 18949 18894 18976 18978
+ 127 8
+ 5 128
= 18980 18981
spec 18972 1 18973
spec 18982 18529 18983
subst 18948 18950 18895 18979 18984
refl 18944
law 18986
subst 18947 18943 18895 18985 18987
+ 18783 1
+ 18418 128
= 18989 18990
+ 18916 5
+ 18992 1
= 18993 18917
all 18994
spec 23 18400 1367
spec 18995 112 18996
spec 18991 18530 18997
subst 18892 18944 18896 18988 18998
subst 18892 18896 18840 18942 18999
refl 18888
law 19001
subst 18891 18887 18840 19000 19002
+ 18784 1
+ 18417 18989
= 19004 19005
spec 18460 18401 18461
spec 19006 18530 19007
subst 18837 18888 18841 19003 19008
subst 18837 18841 18790 18886 19009
refl 18833
law 19011
subst 18836 18832 18790 19010 19012
+ 18785 1
+ 17 19004
= 19014 19015
spec 18472 18402 18473
spec 19016 18530 19017
subst 18787 18833 18791 19013 19018
subst 18787 18791 18406 18831 19019
+ 18403 17142
+ 18785 18390
= 19022 19014
= 18390 1
* 18522 1
* 18526 5
= 19026 1
* 18521 1
+ 55 19028
* 18525 5
+ 1979 19030
= 19031 1
+ 1 19028
+ 5 19030
= 19034 8
= 19030 1
* 9180 1
+ 19037 9211
* 9183 5
+ 19039 9218
= 19040 1
+ 18398 9211
+ 18415 9218
= 19043 18436
spec 9230 1 9231
refl 19042
law 19046
subst 19044 9211 9538 19045 19047
+ 1 9218
= 19040 19049
= 19039 1
* 127 9538
* 364 18416
= 19053 1
* 1 127
* 19055 364
* 18400 1
* 5 9211
= 19057 19058
spec 86 1 1367
spec 85 127 19060
spec 19059 364 19061
* 14575 364
* 364 5
* 19064 512
= 19065 9228
= 9211 9538
spec 66 127 1367
spec 19067 1 19068
refl 19063
law 19070
subst 19066 14575 19055 19069 19071
= 1 19065
* 19064 1
* 364 59
= 19074 19075
spec 9222 1 9223
spec 19076 364 19077
subst 19073 19063 19052 19078 19071
subst 19054 19063 19056 19072 19079
subst 19054 19056 18398 19062 19080
* 127 9211
* 364 9218
= 19083 9211
refl 19082
law 19085
subst 19084 9211 9538 19045 19086
spec 9217 1 9224
subst 19051 19082 19052 19087 19088
subst 19051 19052 18398 19081 19089
refl 19038
law 19091
subst 19050 19037 18398 19090 19092
subst 19041 19042 18529 19048 19093
* 18525 1
+ 9215 8107
= 19095 19096
spec 9296 364 9297
spec 19097 1 19098
subst 19036 19038 18529 19094 19099
refl 19033
law 19101
subst 19035 19028 18529 19100 19102
+ 1 19030
= 19031 19104
spec 56 1 1367
refl 19029
law 19107
subst 19105 55 1 19106 19108
subst 19032 19033 18530 19103 19109
* 18526 1
+ 55 19095
= 19111 19112
spec 2365 18521 2366
spec 19113 1 19114
subst 19027 19029 18530 19110 19115
= 18390 64
subst 19117 16561 18522 18766 18393
subst 19024 19025 18530 19116 19118
refl 19021
law 19120
subst 19023 17142 18530 19119 19121
+ 1 18390
= 18396 19123
= 18387 1
= 18387 17314
= 18386 1
= 18386 70
refl 18383
law 19129
subst 19128 16561 18522 18766 19130
subst 19127 18556 18410 18601 19131
refl 18384
law 19133
subst 19126 18383 18410 19132 19134
subst 19125 18439 18403 18476 19135
+ 18384 17142
refl 19137
law 19138
subst 19124 18384 18403 19136 19139
subst 18397 19021 18782 19122 19140
subst 18397 18782 18406 19020 19141
subst 18397 18406 18377 18781 19142
subst 18389 17142 17 18395 19143
subst 18382 18384 512 18385 19144
mp 18378 18379 19145
intro 19146
mp 18375 1367 19147
intro 19148
gen 19149
mp 18369 1367 19150
intro 19151
dne 19152
mp 18366 1367 19153
intro 19154
gen 19155
mp 465 18361 19156
intro 19157
dne 19158
mp 479 18355 19159
intro 19160
intro 19161
intro 19162
gen 19163
gen 19164
gen 19165
gen 19166
gen 19167
mp 489 18348 19168
intro 19169
+ 3869 17
* 666 19171
+ 112 19172
= 19173 1
* 5 112
* 1 19175
* 17 112
* 1 19177
* 17 803
* 1 19179
+ 17 19177
+ 5 19181
+ 19180 19182
+ 19178 19183
+ 19176 19184
+ 64 19185
* 5 19171
+ 19187 112
* 19188 561
+ 19189 17
= 1 19190
= 19190 1
+ 19180 19181
+ 19178 19193
+ 19176 19194
+ 64 19195
+ 19196 5
* 5 17
* 17 127
* 5 19199
* 112 127
* 5 19201
* 112 788
* 5 19203
+ 112 19201
+ 19204 19205
+ 19202 19206
+ 19200 19207
+ 19198 19208
+ 19209 17
= 19210 1
+ 19195 5
+ 64 19212
+ 19208 17
+ 19198 19214
+ 19198 1
= 19215 19216
= 19214 1
+ 19194 5
+ 19176 19219
+ 19207 17
+ 19200 19221
+ 19200 1
= 19222 19223
= 19221 1
+ 19193 5
+ 19178 19226
+ 19206 17
+ 19202 19228
+ 19202 1
= 19229 19230
= 19228 1
+ 19181 5
+ 19180 19233
+ 19205 17
+ 19204 19235
+ 19204 1
= 19236 19237
= 19235 1
+ 5 19177
+ 17 19240
+ 112 25
+ 17 113
= 19242 19243
all 18982
spec 34 17 1367
spec 19245 5 19246
spec 19244 19177 19247
+ 19177 5
+ 17 19249
+ 19201 17
+ 112 19251
= 19252 113
+ 19201 1
+ 1 19201
= 19254 19255
spec 15 19177 1367
spec 19256 5 19257
refl 19250
law 19259
subst 19253 19249 19240 19258 19260
+ 19205 1
+ 112 19254
= 19262 19263
+ 14594 1
= 19265 18980
all 19266
spec 23 17 1367
spec 19267 19177 19268
spec 19264 5 19269
subst 19239 19250 19241 19261 19270
subst 19239 19241 19182 19248 19271
refl 19234
law 19273
subst 19238 19233 19182 19272 19274
+ 19206 1
+ 19204 19262
= 19276 19277
* 17 8970
+ 19279 5
+ 19280 1
+ 19279 8
= 19281 19282
all 19283
spec 23 19180 1367
spec 19284 19181 19285
spec 19278 5 19286
subst 19232 19234 19183 19275 19287
refl 19227
law 19289
subst 19231 19226 19183 19288 19290
+ 19207 1
+ 19202 19276
= 19292 19293
* 17 9180
+ 19295 5
+ 19296 1
+ 19295 8
= 19297 19298
all 19299
spec 23 19178 1367
spec 19300 19193 19301
spec 19294 5 19302
subst 19225 19227 19184 19291 19303
refl 19220
law 19305
subst 19224 19219 19184 19304 19306
+ 19208 1
+ 19200 19292
= 19308 19309
* 112 364
* 17 19311
+ 19312 5
+ 19313 1
+ 19312 8
= 19314 19315
all 19316
spec 23 19176 1367
spec 19317 19194 19318
spec 19310 5 19319
subst 19218 19220 19185 19307 19320
refl 19213
law 19322
subst 19217 19212 19185 19321 19323
+ 19209 1
+ 19198 19308
= 19325 19326
+ 19249 1
+ 19177 8
= 19328 19329
all 19330
spec 23 64 1367
spec 19331 19195 19332
spec 19327 5 19333
subst 19211 19213 19186 19324 19334
= 19190 42
= 19189 1
+ 19178 17
+ 64 19338
+ 51 112
* 19339 19340
+ 19202 112
+ 19198 19342
* 19343 18713
= 19344 1
+ 64 19176
+ 19346 19194
+ 19198 19200
+ 19348 1
+ 19198 19223
= 19349 19350
spec 19331 19176 19332
spec 19351 19194 19352
* 64 19340
* 19338 19340
+ 19354 19355
* 19198 18713
* 19342 18713
+ 19357 19358
= 19359 1
+ 19346 19355
+ 19348 19358
= 19362 19349
= 19358 1
+ 19178 19180
+ 19365 19181
+ 19202 19204
+ 19367 1
+ 19202 19237
= 19368 19369
spec 19300 19180 19301
spec 19370 19181 19371
* 19178 19340
* 17 19340
+ 19373 19374
* 19202 18713
* 112 18713
+ 19376 19377
= 19378 1
+ 19365 19374
+ 19367 19377
= 19381 19368
= 19377 1
+ 18569 19177
* 112 51
+ 19385 19201
= 19386 19255
spec 53 17 1367
refl 19384
law 19389
subst 19387 18569 17 19388 19390
* 112 216
+ 19385 238
= 19392 19393
spec 14578 51 14579
spec 19394 112 19395
subst 19383 19384 19181 19391 19396
refl 19380
law 19398
subst 19382 19374 19181 19397 19399
+ 1 19377
= 19378 19401
= 19376 1
* 19178 51
* 19178 112
+ 19404 19405
* 19202 51
* 19202 127
+ 19407 19408
= 19409 1
+ 19178 19405
+ 19202 19408
= 19412 19230
= 19408 1
* 19177 112
* 1 19415
* 19201 127
* 5 19417
= 19418 59
* 19201 1
* 112 14575
= 19420 19421
* 14574 1
* 127 59
= 19423 19424
all 19425
spec 86 17 1367
spec 19426 112 19427
spec 19422 112 19428
refl 19416
law 19430
subst 19419 19415 19179 19429 19431
* 19202 1
* 5 19420
= 19433 19434
spec 85 19177 19060
spec 19435 112 19436
subst 19414 19416 19180 19432 19437
refl 19411
law 19439
subst 19413 19405 19180 19438 19440
+ 1 19408
= 19409 19442
spec 53 19178 1367
refl 19406
law 19445
subst 19443 19404 19178 19444 19446
subst 19410 19411 19365 19441 19447
* 19202 216
+ 19407 19433
= 19449 19450
* 19295 8
* 19295 5
* 19295 1
+ 19453 19454
= 19452 19455
all 19456
spec 74 19178 1367
spec 19457 51 19458
spec 19451 112 19459
subst 19403 19406 19365 19448 19460
refl 19375
law 19462
subst 19402 19373 19365 19461 19463
subst 19379 19380 19366 19400 19464
* 19342 1
+ 19433 238
= 19466 19467
* 19296 1
+ 19454 59
= 19469 19470
all 19471
spec 80 19178 1367
spec 19472 17 19473
spec 19468 19340 19474
subst 19364 19375 19366 19465 19475
subst 19364 19366 19194 19372 19476
refl 19361
law 19478
subst 19363 19355 19194 19477 19479
+ 1 19358
= 19359 19481
= 19357 1
* 64 51
* 64 112
+ 19484 19485
* 19198 51
* 19198 127
+ 19487 19488
= 19489 1
+ 64 19485
+ 19198 19488
= 19492 19216
* 19198 1
* 5 70
= 19494 19495
spec 85 5 19060
spec 19496 112 19497
refl 19491
law 19499
subst 19493 19485 19176 19498 19500
+ 1 19488
= 19489 19502
spec 53 64 1367
refl 19486
law 19505
subst 19503 19484 64 19504 19506
subst 19490 19491 19346 19501 19507
* 19198 216
+ 19487 19494
= 19509 19510
* 19177 8
* 19177 5
* 19177 1
+ 19513 19514
= 19512 19515
all 19516
spec 74 64 1367
spec 19517 51 19518
spec 19511 112 19519
subst 19483 19486 19346 19508 19520
refl 19356
law 19522
subst 19482 19354 19346 19521 19523
subst 19360 19361 19347 19480 19524
* 19343 1
+ 19494 19466
= 19526 19527
* 19249 1
+ 19514 59
= 19529 19530
all 19531
spec 80 64 1367
spec 19532 19338 19533
spec 19528 19340 19534
subst 19345 19356 19347 19525 19535
subst 19345 19347 19196 19353 19536
* 19339 283
* 19343 561
= 19539 19526
= 561 1
+ 112 51
spec 18960 51 18961
= 1 18735
= 18735 1
+ 112 0
s 19546
= 18742 193
add0 112
law 19549
refl 19547
law 19551
subst 19548 19546 112 19550 19552
addS 112 0
law 19554
subst 19545 19547 283 19553 19555
refl 19542
law 19557
subst 19544 19542 283 19556 19558
subst 19541 19542 19340 19543 19559
refl 19538
law 19561
subst 19540 283 19340 19560 19562
* 1 561
= 19189 19564
= 19188 1
+ 64 19178
+ 19567 17
+ 19198 19202
+ 19569 1
+ 19198 19230
= 19570 19571
spec 19331 19178 19332
spec 19572 17 19573
= 19188 16204
= 19187 1
* 1 19240
* 5 25
+ 19198 59
= 19578 19579
spec 73 5 18619
spec 19580 19177 19581
= 19187 59
= 19171 1
= 19171 42
= 14575 19055
spec 66 112 1367
spec 19586 17 19587
refl 445
law 19589
subst 19585 348 19177 19588 19590
subst 19584 19249 19240 19258 19591
refl 448
law 19593
subst 19583 445 19240 19592 19594
subst 19576 19577 19567 19582 19595
refl 449
law 19597
subst 19575 448 19567 19596 19598
subst 19566 19568 19339 19574 19599
refl 450
law 19601
subst 19565 449 19339 19600 19602
subst 19337 19538 19341 19563 19603
subst 19337 19341 19196 19537 19604
refl 451
law 19606
subst 19336 450 19196 19605 19607
subst 19192 19197 19186 19335 19608
subst 19191 451 19186 19609 19607
+ 19180 19240
+ 19178 19611
+ 19176 19612
+ 64 19613
+ 17 19614
+ 17 19201
+ 19204 19616
+ 19202 19617
+ 19200 19618
+ 19198 19619
+ 112 19620
= 19621 1
+ 17 19613
+ 64 19623
+ 112 19619
+ 19198 19625
= 19626 19216
= 19625 1
+ 17 19612
+ 19176 19629
+ 112 19618
+ 19200 19631
= 19632 19223
= 19631 1
+ 17 19611
+ 19178 19635
+ 112 19617
+ 19202 19637
= 19638 19230
= 19637 1
+ 19180 19241
+ 112 19616
+ 19204 19642
= 19643 19237
refl 19641
law 19645
subst 19644 19241 19182 19248 19646
+ 112 19237
+ 19204 113
= 19648 19649
spec 19245 19180 19246
spec 19650 19240 19651
subst 19640 19641 19183 19647 19652
refl 19636
law 19654
subst 19639 19635 19183 19653 19655
+ 112 19230
+ 19202 113
= 19657 19658
spec 19245 19178 19246
spec 19659 19611 19660
subst 19634 19636 19184 19656 19661
refl 19630
law 19663
subst 19633 19629 19184 19662 19664
+ 112 19223
+ 19200 113
= 19666 19667
spec 19245 19176 19246
spec 19668 19612 19669
subst 19628 19630 19185 19665 19670
refl 19624
law 19672
subst 19627 19623 19185 19671 19673
+ 112 19216
+ 19198 113
= 19675 19676
spec 19245 64 19246
spec 19677 19613 19678
subst 19622 19624 19186 19674 19679
= 19173 113
= 19172 1
+ 1 14629
+ 51 19683
* 19684 19240
* 5 127
+ 5 19686
+ 51 19687
* 19688 19616
= 19689 1
+ 19176 19365
+ 64 19691
+ 19240 19692
+ 19200 19367
+ 19198 19694
+ 19616 19695
= 19696 1
+ 19180 19177
+ 19178 19698
+ 19176 19699
+ 64 19700
+ 5 19701
+ 19204 19201
+ 19202 19703
+ 19200 19704
+ 19198 19705
+ 17 19706
= 19707 1
+ 5 19700
+ 64 19709
+ 17 19705
+ 19198 19711
= 19712 19216
= 19711 1
+ 5 19699
+ 19176 19715
+ 17 19704
+ 19200 19717
= 19718 19223
= 19717 1
+ 5 19698
+ 19178 19721
+ 17 19703
+ 19202 19723
= 19724 19230
+ 17 19237
+ 19204 25
= 19726 19727
spec 18813 19180 18814
spec 19728 19177 19729
refl 19722
law 19731
subst 19725 19721 19611 19730 19732
+ 17 19230
+ 19202 25
= 19734 19735
spec 18813 19178 18814
spec 19736 19698 19737
subst 19720 19722 19612 19733 19738
refl 19716
law 19740
subst 19719 19715 19612 19739 19741
+ 17 19223
+ 19200 25
= 19743 19744
spec 18813 19176 18814
spec 19745 19699 19746
subst 19714 19716 19613 19742 19747
refl 19710
law 19749
subst 19713 19709 19613 19748 19750
+ 17 19216
+ 19198 25
= 19752 19753
spec 18813 64 18814
spec 19754 19700 19755
subst 19708 19710 19614 19751 19756
+ 19177 19692
+ 5 19758
+ 19201 19695
+ 17 19760
= 19761 25
= 19760 1
+ 19177 19691
+ 64 19764
+ 19201 19694
+ 19198 19766
= 19767 19216
= 19766 1
+ 19177 19365
+ 19176 19770
+ 19201 19367
+ 19200 19772
= 19773 19223
= 19772 1
+ 19177 19180
+ 19178 19776
+ 19201 19204
+ 19202 19778
= 19779 19230
spec 19256 19180 19257
refl 19777
law 19782
subst 19780 19776 19698 19781 19783
+ 19201 19230
+ 19202 19254
= 19785 19786
+ 9180 8
+ 9180 1
+ 5 19789
= 19788 19790
all 19791
spec 34 19177 1367
spec 19792 19178 19793
spec 19787 19180 19794
subst 19775 19777 19699 19784 19795
refl 19771
law 19797
subst 19774 19770 19699 19796 19798
+ 19201 19223
+ 19200 19254
= 19800 19801
spec 19792 19176 19793
spec 19802 19365 19803
subst 19769 19771 19700 19799 19804
refl 19765
law 19806
subst 19768 19764 19700 19805 19807
+ 19201 19216
+ 19198 19254
= 19809 19810
spec 19792 64 19793
spec 19811 19691 19812
subst 19763 19765 19701 19808 19813
refl 19759
law 19815
subst 19762 19758 19701 19814 19816
+ 19616 1
+ 17 19254
= 19818 19819
spec 18472 19177 18473
spec 19820 19692 19821
subst 19697 19759 19702 19817 19822
subst 19697 19702 19614 19757 19823
* 51 19240
* 19683 19240
+ 19825 19826
* 51 19616
* 19687 19616
+ 19828 19829
= 19830 1
+ 19240 19826
+ 19616 19829
= 19833 19818
= 19829 1
+ 19176 19180
+ 19567 19836
+ 19200 19204
+ 19569 19838
= 19839 1
+ 19178 19836
+ 64 19841
+ 19202 19838
+ 19198 19843
= 19844 19216
+ 19202 19223
+ 19200 19230
= 19846 19847
+ 19295 1
+ 5 19849
= 19298 19850
all 19851
spec 34 19178 1367
spec 19852 19176 19853
spec 19848 19180 19854
refl 19842
law 19856
subst 19845 19841 19691 19855 19857
spec 19572 19836 19573
subst 19840 19842 19692 19858 19859
* 14629 19240
+ 19577 19861
* 5 19616
* 19686 19616
+ 19863 19864
= 19865 1
+ 19567 19861
+ 19569 19864
= 19868 19570
= 19864 1
* 14629 5
* 14629 19177
+ 19871 19872
* 19686 17
* 19686 19201
+ 19874 19875
= 19876 1
+ 19176 19872
+ 19200 19875
= 19879 19223
= 19875 1
* 112 19177
* 1 19882
* 127 19201
* 5 19884
= 19885 59
= 19884 1
* 348 112
* 3869 127
= 19889 19055
refl 19888
law 19891
subst 19890 348 19177 19588 19892
= 1 19889
* 3869 1
* 127 238
= 19895 19896
all 19076
spec 86 112 1367
spec 19898 17 19899
spec 19897 112 19900
subst 19894 19888 19882 19901 19892
subst 19887 19888 19415 19893 19902
subst 19887 19415 19179 19429 19903
refl 19883
law 19905
subst 19886 19882 19179 19904 19906
* 19686 1
* 5 14575
= 19908 19909
spec 85 112 19060
spec 19910 19177 19911
subst 19881 19883 19180 19907 19912
refl 19878
law 19914
subst 19880 19872 19180 19913 19915
+ 1 19875
= 19876 19917
= 19874 1
* 1 148
* 5 146
= 19921 59
spec 19586 5 19587
refl 19920
law 19924
subst 19922 148 19175 19923 19925
spec 19910 5 19911
subst 19919 19920 19176 19926 19927
refl 19873
law 19929
subst 19918 19871 19176 19928 19930
subst 19877 19878 19836 19916 19931
* 19686 25
+ 19874 19908
= 19933 19934
* 17 364
* 19936 8
* 19936 5
* 19936 1
+ 19938 19939
= 19937 19940
all 19941
spec 74 14629 1367
spec 19942 5 19943
spec 19935 19177 19944
subst 19870 19873 19836 19932 19945
refl 19867
law 19947
subst 19869 19861 19836 19946 19948
+ 1 19864
= 19865 19950
refl 19862
law 19952
subst 19951 19577 19567 19582 19953
subst 19866 19867 19837 19949 19954
* 19687 1
+ 59 19908
= 19956 19957
spec 79 14629 18645
spec 19958 19240 19959
subst 19835 19862 19837 19955 19960
subst 19835 19837 19692 19860 19961
refl 19832
law 19963
subst 19834 19826 19692 19962 19964
+ 1 19829
= 19830 19966
= 19828 1
* 51 19177
+ 1979 19969
* 51 19201
+ 5304 19971
= 19972 1
+ 5 19969
+ 17 19971
= 19975 25
spec 56 19177 1367
refl 19974
law 19978
subst 19976 19969 19177 19977 19979
+ 1 19971
= 19972 19981
spec 56 5 1367
refl 19970
law 19984
subst 19982 1979 5 19983 19985
subst 19973 19974 19240 19980 19986
* 51 25
+ 5304 55
= 19988 19989
spec 1982 5 1983
spec 19990 19177 19991
subst 19968 19970 19240 19987 19992
refl 19827
law 19994
subst 19967 19825 19240 19993 19995
subst 19831 19832 19693 19965 19996
* 19688 1
+ 55 19956
= 19998 19999
spec 2365 19683 2366
spec 20000 19240 20001
subst 19690 19827 19693 19997 20002
subst 19690 19693 19614 19824 20003
* 19684 445
* 19688 19171
= 20006 19998
refl 20005
law 20008
subst 20007 445 19240 19592 20009
* 1 19171
= 19172 20011
= 666 1
+ 19683 51
+ 19687 51
= 20015 1
+ 51 14629
+ 1 20017
+ 5 216
= 20019 1934
spec 34 1 1367
spec 33 51 20021
spec 20020 14629 20022
+ 14629 51
+ 1 20024
+ 19686 51
+ 5 20026
= 20027 8
+ 19686 1
+ 1 19686
= 20029 20030
spec 15 14629 1367
spec 20031 51 20032
refl 20025
law 20034
subst 20028 20024 20017 20033 20035
+ 19687 1
+ 5 20029
= 20037 20038
spec 22 14629 18515
spec 20039 51 20040
subst 20016 20025 20018 20036 20041
subst 20016 20018 19684 20023 20042
s 19683
= 1 20015
+ 19683 0
s 20046
+ 19687 0
s 20048
= 20049 193
add0 19683
law 20051
refl 20047
law 20053
subst 20050 20046 19683 20052 20054
addS 19683 0
law 20056
subst 20016 20047 20044 20055 20057
refl 20014
law 20059
subst 20045 20014 20044 20058 20060
= 666 193
= 568 1
* 19340 1
* 18713 5
= 20065 1
+ 55 238
+ 1979 14574
= 20068 1
+ 1 238
+ 5 14574
= 20071 8
spec 19586 1 19587
refl 20070
law 20074
subst 20072 238 14629 20073 20075
+ 1 14574
= 20068 20077
refl 20067
law 20079
subst 20078 55 1 19106 20080
subst 20069 20070 19683 20076 20081
* 18713 1
+ 55 14575
= 20083 20084
spec 2365 112 2366
spec 20085 1 20086
subst 20066 20067 19683 20082 20087
= 568 64
refl 288
law 20090
subst 20089 283 19340 19560 20091
subst 20063 20064 19683 20088 20092
refl 444
law 20094
subst 20062 288 19683 20093 20095
subst 20013 20044 20014 20061 20096
subst 20013 20014 19684 20043 20097
refl 446
law 20099
subst 20012 444 19684 20098 20100
subst 19682 20005 19685 20010 20101
subst 19682 19685 19614 20004 20102
refl 447
law 20104
subst 19681 446 19614 20103 20105
subst 19174 19615 19186 19680 20106
subst 19174 19186 451 19610 20107
gen 20108
gen 20109
gen 20110
gen 20111
mp 456 19170 20112
intro 20113
imp 423 17922
all 20115
imp 20116 89
all 20117
imp 20118 89
imp 204 20119
all 20120
spec 20120 1 1367
spec 92 1 1367
mp 92 20122 20123
intro 20124
imp 287 17922
all 20126
imp 20127 89
all 20128
imp 20129 89
imp 379 20130
imp 20120 20131
all 20132
= 7 0
imp 20134 89
all 20135
imp 20136 89
imp 20137 434
all 20138
imp 20139 89
all 20140
imp 20141 89
imp 97 20142
ind 20120
* 6 112
s 20145
* 20146 1
* 303 0
s 20148
= 20147 20149
imp 20150 89
all 20151
imp 20152 89
imp 20137 20153
all 20154
spec 20140 0 1367
spec 181 1 1367
imp 97 186
imp 16447 20158
= 665 17
imp 20160 89
all 20161
imp 20162 89
imp 108 16480
imp 20163 20164
all 20165
spec 125 193 1367
spec 20166 0 20167
spec 20159 1 20168
mp 20137 20169 1367
spec 97 1 1367
mp 97 20170 20171
mp 180 20157 20172
intro 20173
dne 20174
intro 20175
gen 20176
mp 20155 20156 20177
intro 20178
intro 20179
mp 20143 20144 20180
spec 17101 5 17102
mp 102 20182 17104
mp 379 20183 1367
mp 204 1367 20184
= 7 561
imp 20186 89
all 20187
imp 20188 89
* 16596 17
s 20190
= 17932 20191
imp 20192 89
all 20193
imp 20194 89
imp 20189 20195
all 20196
imp 20197 89
all 20198
imp 20199 89
* 384 5
= 20201 18143
imp 20202 89
all 20203
imp 20204 89
imp 20205 89
all 20206
= 113 112
imp 20208 89
all 20209
imp 20210 89
* 514 5
= 20212 18154
imp 20213 89
all 20214
imp 20215 89
imp 20216 89
all 20217
imp 20218 89
imp 17913 20219
imp 18082 20220
imp 16594 20221
imp 16587 20222
imp 16088 16644
imp 229 20224
all 20225
* 685 5
s 18179
= 20227 20228
imp 20229 89
all 20230
imp 20231 89
imp 20232 89
all 20233
imp 20234 89
imp 379 20235
imp 16725 20236
imp 20226 20237
imp 16640 20238
all 20239
= 216 519
imp 20241 89
all 20242
imp 20243 89
= 59 690
imp 20245 89
all 20246
imp 20247 89
imp 363 20248
imp 229 20249
all 20250
* 718 5
* 15738 1
s 20253
= 20252 20254
imp 20255 89
all 20256
imp 20257 89
imp 20258 89
all 20259
imp 20260 89
imp 379 20261
imp 375 20262
imp 20251 20263
imp 20244 20264
all 20265
all 20266
spec 400 112 1367
spec 20267 17 20268
spec 20240 17 20269
spec 20223 5 20270
mp 359 20271 1367
mp 371 20272 1367
spec 92 17 1367
mp 20211 20273 20274
mp 740 20275 1367
= 7 563
imp 20277 89
all 20278
imp 20279 89
* 18284 17
s 20281
= 18316 20282
imp 20283 89
all 20284
imp 20285 89
imp 20280 20286
all 20287
imp 20288 89
all 20289
imp 20290 89
= 7 876
imp 20292 89
all 20293
imp 20294 89
* 16887 1
* 5557 17
s 20297
= 20296 20298
imp 20299 89
all 20300
imp 20301 89
imp 20295 20302
all 20303
imp 20304 89
all 20305
imp 20306 89
* 127 20282
+ 20308 17
* 18284 20309
s 20310
= 18316 20311
imp 20312 89
all 20313
imp 20314 89
imp 20280 20315
all 20316
* 17 18143
+ 20318 1
spec 20305 20319 1367
* 718 1
= 20321 5
imp 20322 89
all 20323
imp 20324 89
s 18390
* 17981 20326
* 112 20326
+ 20328 5
* 16596 20329
s 20330
= 1 20311
* 18284 1
s 20333
* 127 20334
+ 20335 1
* 18284 20336
s 20337
* 18286 20334
= 20338 20339
* 5557 1
s 20341
* 5 20342
+ 20343 1
* 5557 20344
s 20345
* 5557 5
s 20347
* 20348 20342
= 20346 20349
all 20350
spec 411 16596 1367
spec 20351 112 20352
spec 20340 5 20353
refl 20331
law 20355
subst 20332 20331 20327 20354 20356
imp 7958 89
* 18286 20282
= 18316 20359
imp 20360 89
all 20361
imp 20362 89
* 5557 364
s 20364
= 20321 20365
imp 20366 89
all 20367
imp 20368 89
* 20365 5
= 20321 20370
imp 20371 89
all 20372
imp 20373 89
imp 20369 20374
= 18236 17
imp 20376 89
all 20377
imp 20378 89
= 18236 69
imp 20380 89
all 20381
imp 20382 89
imp 20379 20383
all 20384
* 193 512
s 20386
spec 249 20387 1367
spec 20385 17981 20388
spec 20375 20326 20389
= 7 364
imp 20391 89
all 20392
imp 20393 89
= 20296 20365
imp 20395 89
all 20396
imp 20397 89
imp 18313 20398
spec 20399 1 1367
spec 209 127 17865
spec 252 1 1367
spec 251 127 20402
mp 20280 20403 1367
mp 15925 20401 20404
mp 20358 20405 1367
mp 20394 20400 20406
mp 18320 20390 20407
mp 20363 1367 20408
intro 20409
* 5557 112
s 20411
* 20365 20412
= 20296 20413
imp 20414 89
all 20415
imp 20416 89
subst 7502 1 127 1367 7650
* 876 690
s 20419
* 20420 1
= 20421 5
imp 20422 89
all 20423
imp 20424 89
* 20326 17981
= 1 20359
* 18286 1
* 1 18286
= 20428 20429
spec 66 17981 1367
spec 20430 20326 20431
refl 20327
law 20433
subst 20427 20327 20426 20432 20434
* 15708 1
= 20436 20282
imp 20437 89
all 20438
imp 20439 89
= 20421 20412
imp 20441 89
all 20442
imp 20443 89
* 20412 5
= 20421 20445
imp 20446 89
all 20447
imp 20448 89
imp 20444 20449
* 5344 1
= 20451 17
imp 20452 89
all 20453
imp 20454 89
= 20451 69
imp 20456 89
all 20457
imp 20458 89
imp 20455 20459
all 20460
spec 249 15679 1367
spec 20461 20326 20462
spec 20450 17981 20463
* 15679 17
= 20465 20326
spec 20438 17 1367
mp 20466 20467 1367
intro 20468
mp 20440 20464 20469
subst 20425 20426 20327 20435 20470
subst 20417 127 1 20418 20471
mp 20363 1367 20472
intro 20473
mp 20358 20410 20474
intro 20475
dne 20476
subst 20325 20327 20331 20357 20477
intro 20478
gen 20479
mp 20317 20320 20480
intro 20481
mp 20307 1367 20482
intro 20483
gen 20484
mp 20204 1367 20485
intro 20486
dne 20487
mp 20291 1367 20488
intro 20489
gen 20490
mp 20207 20276 20491
intro 20492
dne 20493
mp 20200 1367 20494
intro 20495
gen 20496
mp 20118 20185 20497
intro 20498
dne 20499
intro 20500
intro 20501
gen 20502
mp 20133 20181 20503
mp 20121 20125 20504
intro 20505
intro 20506
gen 20507
gen 20508
mp 443 20114 20509
intro 20510
s 148
* 17 20512
+ 20513 5
* 112 20514
s 20515
= 20516 1
* 5 758
* 1 20518
* 1 17
+ 20520 19198
+ 20519 20521
+ 51 20522
s 348
* 20524 20512
= 1 20525
= 20525 1
+ 51 19198
+ 51 20520
* 20528 20529
+ 51 19177
+ 51 19175
* 20531 20532
= 20533 1
+ 20519 19198
+ 20529 20535
* 5 19179
+ 20537 19177
+ 20532 20538
= 20539 1
+ 20520 20535
+ 51 20541
+ 19175 20538
+ 51 20543
= 20544 216
+ 20537 1
+ 19175 20546
+ 19175 1
+ 20537 20548
= 20547 20549
+ 19199 8
+ 19199 1
+ 5 20552
= 20551 20553
all 20554
spec 34 20520 1367
spec 20555 20519 20556
spec 20550 19198 20557
refl 20542
law 20559
subst 20545 20541 20522 20558 20560
+ 20532 1
+ 51 20548
= 20562 20563
spec 1936 20520 1937
spec 20564 20535 20565
subst 20540 20542 20523 20561 20566
* 51 20529
* 19198 20529
+ 20568 20569
* 51 20532
* 19177 20532
+ 20571 20572
= 20573 1
+ 20529 20569
+ 20532 20572
= 20576 20562
= 20572 1
+ 19198 20519
+ 19177 1
+ 1 19177
= 20580 20581
spec 15 19198 1367
spec 20582 20519 20583
* 19198 20520
+ 19487 20585
* 19177 51
* 19177 19175
+ 20587 20588
= 20589 1
+ 19198 20585
+ 19177 20588
= 20592 20580
= 20588 1
* 5 15128
* 5 803
* 17 20596
= 20597 1
* 64 758
spec 19496 758 19497
* 59 758
* 69 803
= 20602 14676
= 70 20520
spec 66 5 1367
spec 20604 1 20605
refl 20601
law 20607
subst 20603 59 64 20606 20608
= 1 20602
* 148 1
* 112 59
= 20611 20612
all 20613
spec 86 5 1367
spec 20614 1 20615
spec 84 758 20616
subst 20610 20601 20595 20617 20608
subst 20598 20601 20599 20609 20618
subst 20598 20599 20519 20600 20619
* 17 20520
* 5 20621
* 112 19175
* 17 20623
= 20624 70
= 20623 1
* 20520 17
* 19175 1
* 5 238
= 20628 20629
spec 85 17 19060
spec 20630 17 20631
* 70 17
* 148 112
= 20634 14629
= 238 14629
spec 66 17 1367
spec 20636 1 20637
refl 20633
law 20639
subst 20635 70 20520 20638 20640
= 1 20634
spec 19426 1 19427
spec 20613 17 20643
subst 20642 20633 20621 20644 20640
subst 20626 20633 20627 20641 20645
subst 20626 20627 15128 20632 20646
refl 20622
law 20648
subst 20625 20621 15128 20647 20649
* 17 238
= 19514 20651
spec 20614 17 20615
spec 20652 20520 20653
subst 20594 20622 20595 20650 20654
subst 20594 20595 20519 20620 20655
refl 20591
law 20657
subst 20593 20585 20519 20656 20658
+ 1 20588
= 20589 20660
spec 53 19198 1367
refl 20586
law 20663
subst 20661 19487 19198 20662 20664
subst 20590 20591 20579 20659 20665
* 19177 216
+ 20587 19514
= 20667 20668
* 19201 8
* 19201 5
+ 20671 19420
= 20670 20672
all 20673
spec 74 19198 1367
spec 20674 51 20675
spec 20669 20520 20676
subst 20578 20586 20579 20666 20677
subst 20578 20579 20535 20584 20678
refl 20575
law 20680
subst 20577 20569 20535 20679 20681
+ 1 20572
= 20573 20683
= 20571 1
* 51 20520
+ 1551 20686
* 51 19175
+ 1551 20688
= 20689 1
+ 51 20686
+ 51 20688
= 20692 216
spec 56 20520 1367
refl 20691
law 20695
subst 20693 20686 20520 20694 20696
+ 1 20688
= 20689 20698
refl 20687
law 20700
subst 20699 1551 51 1965 20701
subst 20690 20691 20529 20697 20702
spec 1977 20520 1984
subst 20685 20687 20529 20703 20704
refl 20570
law 20706
subst 20684 20568 20529 20705 20707
subst 20574 20575 20536 20682 20708
* 20531 1
+ 55 19514
= 20710 20711
spec 2365 19198 2366
spec 20712 20529 20713
subst 20534 20570 20536 20709 20714
subst 20534 20536 20523 20567 20715
* 20528 402
* 20531 20512
= 20718 20710
= 20512 1
+ 20520 51
+ 1 19175
= 20548 20722
spec 15 20520 1367
spec 20723 51 20724
s 20520
+ 19175 51
= 1 20727
= 20727 1
+ 20520 0
s 20730
+ 19175 0
s 20732
= 20733 193
add0 20520
law 20735
refl 20731
law 20737
subst 20734 20730 20520 20736 20738
addS 20520 0
law 20740
subst 20729 20731 20726 20739 20741
refl 20721
law 20743
subst 20728 20721 20726 20742 20744
= 20512 193
refl 402
law 20747
subst 20746 70 20520 20638 20748
subst 20720 20726 20721 20745 20749
subst 20720 20721 20529 20725 20750
refl 20717
law 20752
subst 20719 402 20529 20751 20753
* 1 20512
= 20525 20755
= 20524 1
+ 19198 51
spec 20582 51 20583
s 19198
+ 19177 51
= 1 20761
= 20761 1
+ 19198 0
s 20764
+ 19177 0
s 20766
= 20767 193
add0 19198
law 20769
refl 20765
law 20771
subst 20768 20764 19198 20770 20772
addS 19198 0
law 20774
subst 20763 20765 20760 20773 20775
refl 20758
law 20777
subst 20762 20758 20760 20776 20778
= 20524 193
spec 20636 5 20637
refl 407
law 20782
subst 20780 69 19198 20781 20783
subst 20757 20760 20758 20779 20784
subst 20757 20758 20528 20759 20785
refl 408
law 20787
subst 20756 407 20528 20786 20788
subst 20527 20717 20530 20754 20789
subst 20527 20530 20523 20716 20790
subst 20526 408 20523 20791 20788
+ 20522 51
+ 19175 19177
+ 20537 20794
+ 20795 51
= 20796 1
+ 51 20521
+ 20519 20798
+ 20537 216
+ 51 20546
= 20800 20801
* 17 19203
+ 20803 8
+ 20803 1
+ 5 20805
= 20804 20806
all 20807
spec 34 20519 1367
spec 20808 51 20809
spec 20802 20521 20810
+ 20521 51
+ 20519 20812
+ 20794 51
+ 20537 20814
= 20815 20546
= 20814 1
+ 20520 20528
+ 19175 216
= 20819 20563
spec 20555 51 20556
spec 20820 19198 20821
+ 20520 20758
+ 19175 20761
= 20824 20548
refl 20823
law 20826
subst 20825 20758 20528 20759 20827
+ 20794 1
+ 19175 20580
= 20829 20830
+ 19199 5
+ 20832 1
= 20833 20551
all 20834
spec 23 20520 1367
spec 20835 19198 20836
spec 20831 51 20837
subst 20817 20823 20818 20828 20838
subst 20817 20818 20798 20822 20839
refl 20813
law 20841
subst 20816 20812 20798 20840 20842
+ 20795 1
+ 20537 20829
= 20844 20845
+ 20803 5
+ 20847 1
= 20848 20804
all 20849
spec 23 20519 1367
spec 20850 20521 20851
spec 20846 51 20852
subst 20797 20813 20799 20843 20853
subst 20797 20799 20523 20811 20854
s 20522
= 1 20796
+ 20522 0
s 20858
+ 20795 0
s 20860
= 20861 193
add0 20522
law 20863
refl 20859
law 20865
subst 20862 20858 20522 20864 20866
addS 20522 0
law 20868
subst 20797 20859 20856 20867 20869
refl 20793
law 20871
subst 20857 20793 20856 20870 20872
= 20516 193
= 20515 1
* 1 19198
+ 20876 5
+ 1 20877
* 17 20878
* 5 19177
+ 20880 17
+ 5 20881
* 112 20882
= 20883 1
* 17 20877
+ 70 20885
* 112 20881
+ 148 20887
= 20888 1
+ 20520 20885
+ 19175 20887
= 20891 20548
= 20887 1
* 17 20876
+ 20894 69
* 112 20880
+ 20896 348
= 20897 1
+ 20519 69
+ 20537 348
= 20900 20546
refl 20899
law 20902
subst 20901 69 19198 20781 20903
+ 1 348
= 20897 20905
= 20896 1
* 17 19198
* 1 20908
* 5 19882
= 20910 59
= 19882 1
* 19198 17
spec 20652 17 20653
* 69 17
= 19888 14629
refl 20915
law 20917
subst 20916 69 19198 20781 20918
= 1 19888
* 348 1
* 112 70
= 20921 20922
spec 19426 5 19427
spec 20923 17 20924
subst 20920 20915 20908 20925 20918
subst 20912 20915 20913 20919 20926
subst 20912 20913 20518 20914 20927
refl 20909
law 20929
subst 20911 20908 20518 20928 20930
* 20520 19198
spec 20630 19198 20631
* 70 19198
* 148 19177
= 20935 19178
refl 20934
law 20937
subst 20936 70 20520 20638 20938
= 1 20935
spec 20613 19198 20643
subst 20940 20934 20894 20941 20938
subst 20907 20934 20932 20939 20942
subst 20907 20932 20909 20933 20943
subst 20907 20909 20519 20931 20944
refl 20895
law 20946
subst 20906 20894 20519 20945 20947
subst 20898 20899 20535 20904 20948
+ 20880 1
* 112 20950
+ 20896 238
= 20951 20952
spec 14578 20876 14579
spec 20953 5 20954
subst 20893 20895 20535 20949 20955
refl 20890
law 20957
subst 20892 20885 20535 20956 20958
+ 1 20887
= 20888 20960
refl 20886
law 20962
subst 20961 70 20520 20638 20963
subst 20889 20890 20541 20959 20964
spec 14578 1 14579
spec 18581 20877 20966
subst 20884 20886 20541 20965 20967
subst 20884 20541 20522 20558 20968
= 20515 238
= 20514 1
+ 20877 1
+ 20881 5
= 20973 1
+ 20876 13
+ 20880 8
+ 5 20950
= 20976 20977
* 17 19201
+ 20979 8
+ 20979 1
+ 5 20981
= 20980 20982
all 20983
spec 34 20876 1367
spec 20984 1 20985
spec 20978 5 20986
+ 20876 8
+ 20880 18
= 20989 20950
refl 20988
law 20991
subst 20990 8 13 18771 20992
+ 20881 1
+ 20880 25
= 20994 20995
+ 20979 5
+ 20997 1
= 20998 20980
all 20999
spec 23 20876 1367
spec 21000 5 21001
spec 20996 1 21002
subst 20974 20988 20975 20993 21003
subst 20974 20975 20878 20987 21004
= 20514 13
= 20513 1
* 5 20529
* 17 20532
= 21009 1
+ 5 20876
spec 17891 20876 17892
* 5 20520
+ 18566 21013
* 17 19175
+ 18569 21015
= 21016 1
+ 5 21013
+ 17 21015
= 21019 25
= 21015 1
* 64 17
spec 19496 17 19497
* 59 17
* 69 112
= 21025 14629
refl 21024
law 21027
subst 21026 59 64 20606 21028
= 1 21025
spec 84 17 20616
subst 21030 21024 21013 21031 21028
subst 21021 21024 21022 21029 21032
subst 21021 21022 20876 21023 21033
refl 21018
law 21035
subst 21020 21013 20876 21034 21036
+ 1 21015
= 21016 21038
refl 21014
law 21040
subst 21039 18566 5 18591 21041
subst 21017 21018 21011 21037 21042
spec 18598 20520 18599
subst 21010 21014 21011 21043 21044
subst 21010 21011 20877 21012 21045
= 20513 70
refl 403
law 21048
subst 21047 402 20529 20751 21049
subst 21007 21008 20877 21046 21050
refl 404
law 21052
subst 21006 403 20877 21051 21053
subst 20971 20972 20878 21005 21054
refl 405
law 21056
subst 20970 404 20878 21055 21057
subst 20875 20879 20522 20969 21058
refl 406
law 21060
subst 20874 405 20522 21059 21061
subst 20517 20856 20793 20873 21062
subst 20517 20793 20523 20855 21063
subst 20517 20523 408 20792 21064
gen 21065
gen 21066
gen 21067
mp 412 20511 21068
intro 21069
* 16260 5
* 15679 1
s 21072
= 21071 21073
imp 21074 89
all 21075
imp 21076 89
imp 21077 89
all 21078
imp 21079 89
= 58 364
imp 21081 89
all 21082
spec 16593 193 1367
spec 220 1 1367
mp 220 21084 21085
= 113 127
imp 21087 89
all 21088
imp 21089 89
imp 635 186
imp 16409 21091
spec 20166 17 20167
spec 21092 112 21093
+ 193 5
= 21095 17
spec 421 5 1367
+ 6 17
= 21098 1
+ 51 13
+ 168 5
= 1 21101
= 21101 1
+ 51 17
+ 21104 5
= 21105 1
+ 51 18
= 21107 216
refl 1934
law 21109
subst 21108 8 13 18771 21110
+ 21104 1
+ 51 25
= 21112 21113
spec 1936 5 1937
spec 21114 1 21115
subst 21106 1934 21100 21111 21116
= 21101 13
= 168 1
+ 5 51
spec 17891 51 17892
+ 17 51
= 1 21122
= 21122 1
+ 5 0
s 21125
+ 17 0
s 21127
= 21128 193
add0 5
law 21130
refl 21126
law 21132
subst 21129 21125 5 21131 21133
addS 5 0
law 21135
subst 21124 21126 6 21134 21136
refl 21120
law 21138
subst 21123 21120 6 21137 21139
subst 21119 21120 1932 21121 21140
refl 7
law 21142
subst 21118 6 1932 21141 21143
subst 21103 1933 21100 21117 21144
subst 21102 7 21100 21145 21143
+ 216 5
spec 1936 1 1937
spec 1935 5 21148
= 21098 42
= 6 1
spec 15 1 1367
spec 14 51 21152
= 1 21120
= 21120 1
s 2017
= 21126 193
add0 1
law 21158
refl 21156
law 21160
subst 21157 2017 1 21159 21161
addS 1 0
law 21163
subst 21155 21156 193 21162 21164
refl 2098
law 21166
subst 21154 2098 193 21165 21167
subst 21151 2098 216 21153 21168
refl 21095
law 21170
subst 21150 193 216 21169 21171
subst 21099 21147 21100 21149 21172
subst 21099 21100 7 21146 21173
subst 21099 7 17 1367 21174
mp 21096 21097 21175
intro 21176
mp 423 21094 21177
mp 21090 21178 1367
mp 17913 21086 21179
* 16751 5
s 20436
= 21181 21182
imp 21183 89
all 21184
imp 21185 89
imp 21186 89
all 21187
imp 21188 89
* 16260 1
* 16259 16259
* 16259 21191
s 21192
= 21190 21193
imp 21194 89
all 21195
= 216 16259
imp 21197 89
all 21198
imp 21199 89
spec 346 380 1367
= 216 568
imp 21202 89
all 21203
imp 21204 89
imp 229 21205
imp 18090 21206
spec 236 168 1367
spec 21207 364 21208
mp 18086 21209 18121
mp 16640 21210 1367
mp 21200 21201 21211
* 563 690
s 21213
* 21214 5
s 20421
= 21215 21216
imp 21217 89
all 21218
imp 21219 89
imp 21220 89
all 21221
imp 21222 89
* 561 17
* 561 16750
* 21224 21225
+ 21226 5
* 16751 21227
= 21228 21182
imp 21229 89
all 21230
imp 21231 89
* 283 5
* 283 16259
* 21233 21234
+ 21235 1
spec 21221 21236 1367
* 16260 21236
* 15679 21235
s 21239
= 21238 21240
spec 21230 21235 1367
= 21228 1
* 16260 21235
+ 21244 21190
* 16751 21226
+ 21246 21181
= 21247 1
+ 21244 21193
* 16750 16750
* 16750 21250
s 21251
+ 21246 21252
= 21253 1
* 513 21235
s 21255
+ 21244 21256
* 15592 21226
s 21258
+ 21246 21259
= 21260 1
+ 16260 513
* 21262 21235
s 21263
+ 16751 15592
* 21265 21226
s 21266
* 1 21226
s 21268
= 21267 21269
= 1 15708
= 15708 1
+ 283 168
* 21273 512
s 21274
+ 561 283
* 21276 519
s 21277
= 21278 1
+ 16259 513
s 21280
= 1 21265
+ 16751 1
+ 16750 1
s 21284
= 21283 21285
spec 11 16259 1367
spec 21286 513 21287
refl 21262
law 21289
subst 21282 21262 21281 21288 21290
= 21278 193
* 21276 1
+ 571 288
= 21293 21294
+ 563 5
* 21296 1
+ 17329 59
= 21297 21298
all 21299
spec 80 283 1367
spec 21300 168 21301
spec 21295 512 21302
refl 21275
law 21304
subst 21292 21274 21280 21303 21305
subst 21279 21281 21262 21291 21306
* 1 519
s 21308
= 15708 21309
+ 283 17
s 21311
= 1 21276
addS 283 17
law 21314
refl 21273
law 21316
subst 21313 21273 21312 21315 21317
= 563 193
+ 561 112
= 1 21320
refl 21311
law 21322
subst 21321 21311 127 1367 21323
refl 561
law 21325
subst 21319 127 21311 21324 21326
subst 18734 21312 21273 21318 21327
refl 15679
law 21329
subst 21310 561 21273 21328 21330
subst 21272 21275 21262 21307 21331
subst 21271 15679 21262 21332 21330
refl 21264
law 21334
subst 21270 21262 15679 21333 21335
+ 21244 21255
s 21337
+ 21246 21258
s 21339
= 21340 193
= 1 21266
* 21265 1
* 16751 1
* 15592 1
+ 21344 21345
= 21343 21346
+ 21214 5
* 21348 1
* 21214 1
+ 21350 59
= 21349 21351
all 21352
spec 80 16260 1367
spec 21353 513 21354
spec 21347 21235 21355
refl 21263
law 21357
subst 21342 21263 21337 21356 21358
refl 21338
law 21360
subst 21341 21337 21263 21359 21361
addS 21244 21255
law 21363
subst 21261 21338 21264 21362 21364
subst 21261 21264 21240 21336 21365
+ 21246 193
= 21253 21367
= 1 21258
= 21258 1
* 168 21233
* 512 21234
* 21371 21372
* 519 21225
* 1 21374
= 21375 21251
* 283 21224
= 1 21377
= 21377 1
* 168 5
* 283 21380
* 283 17
* 561 21382
= 21383 571
refl 21381
law 21385
subst 21384 21380 512 1367 21386
+ 20880 19175
+ 19198 21388
+ 5 21389
= 1 21383
= 21383 1
+ 5 19198
* 19340 21393
* 18713 19181
= 21395 1
+ 21393 21388
+ 19181 1
+ 17 20580
= 21398 21399
spec 18472 19198 18473
spec 21400 21388 21401
* 51 21393
* 112 21393
+ 21403 21404
* 51 19181
* 127 19181
+ 21406 21407
= 21408 1
+ 21393 21404
+ 19181 21407
= 21411 21398
= 21407 1
+ 19175 20880
+ 1 19199
= 20552 21415
spec 15 19175 1367
spec 21416 20880 21417
* 112 19198
+ 148 21419
* 127 19177
+ 146 21421
= 21422 1
+ 19175 21419
+ 19199 21421
= 21425 20552
= 21421 1
* 5 348
* 17 3869
= 21429 70
refl 21428
law 21431
subst 21430 348 19177 19588 21432
* 19175 17
* 19199 1
* 17 14575
= 21435 21436
spec 20614 112 20615
spec 21437 17 21438
* 148 17
* 146 112
= 21441 14629
refl 21440
law 21443
subst 21442 148 19175 19923 21444
= 1 21441
* 146 1
* 127 70
= 21447 21448
spec 19898 5 19899
spec 21449 17 21450
subst 21446 21440 21419 21451 21444
subst 21427 21440 21434 21445 21452
subst 21427 21434 21428 21439 21453
subst 21427 21428 20880 21433 21454
refl 21424
law 21456
subst 21426 21419 20880 21455 21457
+ 1 21421
= 21422 21459
refl 21420
law 21461
subst 21460 148 19175 19923 21462
subst 21423 21424 21414 21458 21463
* 127 25
+ 146 14575
= 21465 21466
* 364 8
+ 19064 9211
= 21468 21469
all 21470
spec 74 112 1367
spec 21471 5 21472
spec 21467 19198 21473
subst 21413 21420 21414 21464 21474
subst 21413 21414 21388 21418 21475
refl 21410
law 21477
subst 21412 21404 21388 21476 21478
+ 1 21407
= 21408 21480
= 21406 1
* 51 19198
+ 1979 21483
+ 5304 19969
= 21485 1
+ 5 21483
+ 17 19969
= 21488 25
spec 56 19198 1367
refl 21487
law 21491
subst 21489 21483 19198 21490 21492
+ 1 19969
= 21485 21494
refl 21484
law 21496
subst 21495 1979 5 19983 21497
subst 21486 21487 21393 21493 21498
spec 19990 19198 19991
subst 21482 21484 21393 21499 21500
refl 21405
law 21502
subst 21481 21403 21393 21501 21503
subst 21409 21410 21397 21479 21504
spec 20085 21393 20086
subst 21396 21405 21397 21505 21506
subst 21396 21397 21390 21402 21507
* 19340 21380
* 18713 21382
= 21510 20083
= 21382 1
* 21104 5
* 19340 17
= 21514 1
+ 1979 69
+ 5304 348
= 21517 1
+ 5 69
+ 17 348
= 21520 25
refl 21519
law 21522
subst 21521 69 19198 20781 21523
= 21517 20905
refl 21516
law 21526
subst 21525 1979 5 19983 21527
subst 21518 21519 21393 21524 21528
= 20064 20067
spec 2365 17 2366
spec 21530 5 21531
subst 21515 21516 21393 21529 21532
= 21382 20520
= 283 1
spec 16205 51 16206
= 1 19542
= 19542 1
= 19547 193
add0 17
law 21540
refl 21128
law 21542
subst 21539 21127 17 21541 21543
addS 17 0
law 21545
subst 21538 21128 168 21544 21546
refl 21122
law 21548
subst 21537 21122 168 21547 21549
subst 21535 21122 21104 21536 21550
refl 21380
law 21552
subst 21534 168 21104 21551 21553
subst 21512 21513 21393 21533 21554
refl 21509
law 21556
subst 21511 21380 21393 21555 21557
* 1 21382
= 21383 21559
subst 21560 283 19340 19560 21386
subst 21392 21509 21394 21558 21561
subst 21392 21394 21390 21508 21562
subst 21391 21381 21390 21563 21386
+ 5 19175
* 21104 21565
+ 17 19199
* 19340 21567
= 21568 1
+ 19198 20880
+ 21565 21570
+ 19177 20979
+ 21567 21572
= 21573 1
+ 19175 21570
+ 5 21575
+ 19199 21572
+ 17 21577
= 21578 25
= 21577 1
+ 19198 21414
+ 19199 20979
+ 19177 21582
= 21583 20580
refl 21581
law 21585
subst 21584 21414 21388 21418 21586
+ 19199 20580
+ 19177 20552
= 21588 21589
+ 19311 8
+ 19311 1
+ 5 21592
= 21591 21593
all 21594
spec 34 19175 1367
spec 21595 19198 21596
spec 21590 20880 21597
subst 21580 21581 21389 21587 21598
refl 21576
law 21600
subst 21579 21575 21389 21599 21601
+ 21567 1
+ 17 20552
= 21603 21604
spec 18472 19175 18473
spec 21605 21570 21606
subst 21574 21576 21390 21602 21607
* 51 21565
* 17 21565
+ 21609 21610
* 51 21567
* 112 21567
+ 21612 21613
= 21614 1
+ 21565 21610
+ 21567 21613
= 21617 21603
= 21613 1
+ 69 21015
* 112 19199
+ 348 21621
= 21622 1
+ 19198 21015
+ 19177 21621
= 21625 20580
= 21621 1
* 19198 112
spec 20652 112 20653
* 348 127
= 21630 19055
refl 21025
law 21632
subst 21631 69 19198 20781 21633
= 1 21630
spec 20923 112 20924
subst 21635 21025 21015 21636 21633
subst 21627 21025 21628 21634 21637
subst 21627 21628 20880 21629 21638
refl 21624
law 21640
subst 21626 21015 20880 21639 21641
+ 1 21621
= 21622 21643
refl 21620
law 21645
subst 21644 69 19198 20781 21646
subst 21623 21624 21570 21642 21647
* 112 25
+ 348 238
= 21649 21650
spec 14578 5 14579
spec 21651 19175 21652
subst 21619 21620 21570 21648 21653
refl 21616
law 21655
subst 21618 21610 21570 21654 21656
+ 1 21613
= 21614 21658
= 21612 1
+ 1979 20688
* 51 19199
+ 5304 21662
= 21663 1
+ 5 20688
+ 17 21662
= 21666 25
spec 56 19175 1367
refl 21665
law 21669
subst 21667 20688 19175 21668 21670
+ 1 21662
= 21663 21672
refl 21661
law 21674
subst 21673 1979 5 19983 21675
subst 21664 21665 21565 21671 21676
spec 19990 19175 19991
subst 21660 21661 21565 21677 21678
refl 21611
law 21680
subst 21659 21609 21565 21679 21681
subst 21615 21616 21571 21657 21682
spec 21530 21565 21531
subst 21569 21611 21571 21683 21684
subst 21569 21571 21390 21608 21685
* 21104 21233
* 19340 21224
= 21688 20064
= 21224 1
* 19340 5
* 18713 17
= 21692 1
+ 1979 148
+ 5304 146
= 21695 1
+ 5 148
+ 17 146
= 21698 25
refl 21697
law 21700
subst 21699 148 19175 19923 21701
+ 1 146
= 21695 21703
refl 21694
law 21705
subst 21704 1979 5 19983 21706
subst 21696 21697 21565 21702 21707
spec 20085 5 20086
subst 21693 21694 21565 21708 21709
= 21224 20520
refl 21233
law 21712
subst 21711 283 19340 19560 21713
subst 21690 21691 21565 21710 21714
refl 21687
law 21716
subst 21689 21233 21565 21715 21717
* 1 21224
= 21377 21719
refl 21371
law 21721
subst 21720 168 21104 21551 21722
subst 21379 21687 21566 21718 21723
subst 21379 21566 21390 21686 21724
subst 21379 21390 21381 21564 21725
subst 21379 21381 16259 21387 21726
subst 21378 21371 16259 21727 21722
* 16750 1
= 21729 21251
= 1 21374
= 21374 1
* 512 283
* 21733 16259
* 519 561
* 21735 16750
* 1 16750
= 21736 21737
= 14363 21308
spec 66 512 1367
spec 21739 283 21740
refl 21734
law 21742
subst 21738 21733 16259 21741 21743
= 1 21736
* 21735 1
* 519 571
= 21746 21747
* 690 5
* 21749 1
* 690 59
= 21750 21751
all 21752
spec 86 512 1367
spec 21753 283 21754
spec 21748 16259 21755
subst 21745 21734 21372 21756 21743
subst 21732 21734 21191 21744 21757
refl 21372
law 21759
subst 21731 21372 21191 21758 21760
refl 21192
law 21762
subst 21730 21191 21372 21761 21763
subst 21376 16259 21371 21728 21764
* 21224 1
* 15592 21766
* 21377 14363
= 21767 21768
* 15638 59
* 690 1
* 568 21771
= 21770 21772
all 21773
* 17326 59
* 15879 70
= 21775 21776
all 21777
all 21778
spec 354 168 1367
spec 21779 512 21780
spec 21774 21233 21781
spec 21769 21234 21782
subst 21370 21373 21192 21765 21783
refl 21255
law 21785
subst 21369 21255 21192 21784 21786
refl 21249
law 21788
subst 21368 21192 21255 21787 21789
subst 21254 21257 21240 21366 21790
+ 21246 1
= 21247 21792
refl 21245
law 21794
subst 21793 21190 21193 1367 21795
subst 21248 21249 21240 21791 21796
+ 21226 1
* 16751 21798
+ 21246 21344
= 21799 21800
* 21214 8
+ 21215 21350
= 21802 21803
all 21804
spec 74 16260 1367
spec 21805 21235 21806
spec 21801 1 21807
subst 21243 21245 21240 21797 21808
mp 21241 21242 21809
intro 21810
mp 21232 21237 21811
intro 21812
mp 21223 1367 21813
intro 21814
gen 21815
mp 21196 21212 21816
intro 21817
dne 21818
mp 21189 1367 21819
intro 21820
gen 21821
mp 21083 21180 21822
intro 21823
dne 21824
mp 21080 1367 21825
intro 21826
gen 21827
mp 378 1367 21828
intro 21829
dne 21830
intro 21831
intro 21832
intro 21833
intro 21834
gen 21835
gen 21836
gen 21837
gen 21838
mp 401 21070 21839
intro 21840
* 3869 69
= 21842 1
* 112 83
* 112 69
* 127 21845
= 21846 1
* 112 19495
* 146 148
= 1 21849
spec 21449 70 21450
refl 350
law 21852
subst 21850 350 21848 21851 21853
= 21846 14575
= 21845 1
* 17 148
= 1 21857
= 21857 1
= 21857 70
refl 19495
law 21861
subst 21860 70 20520 20638 21862
subst 21859 21013 20876 21034 21863
subst 21858 19495 20876 21864 21862
* 17 64
= 21419 1
* 1 69
= 21428 59
refl 21868
law 21870
subst 21869 69 19198 20781 21871
* 20520 5
spec 20630 5 20631
* 70 5
= 21440 20520
refl 21875
law 21877
subst 21876 70 20520 20638 21878
= 1 21440
spec 20613 5 20643
subst 21880 21875 21866 21881 21878
subst 21867 21875 21873 21879 21882
subst 21867 21873 21868 21874 21883
subst 21867 21868 20876 21872 21884
= 21845 238
refl 83
law 21887
subst 21886 59 64 20606 21888
subst 21856 21866 20876 21885 21889
subst 21856 20876 19495 21865 21890
refl 21844
law 21892
subst 21855 83 19495 21891 21893
subst 21847 21848 350 21854 21894
spec 19897 59 19900
subst 21843 21844 350 21895 21896
gen 21897
gen 21898
gen 21899
gen 21900
mp 355 21841 21901
intro 21902
spec 337 1 1367
mp 229 21904 1367
* 168 1
* 17 758
s 21907
= 21906 21908
imp 21909 89
all 21910
imp 21911 89
s 59
* 6 21913
= 21914 341
spec 21910 21913 1367
s 64
* 193 21917
* 1 775
s 21919
= 21918 21920
subst 7663 5 193 1367 7803
* 6 5
s 21923
* 7627 21924
= 21925 1
+ 775 21919
+ 775 21927
+ 775 21928
+ 1 21929
+ 1 21930
+ 1 21931
+ 51 21932
+ 51 21933
* 193 193
* 193 21935
s 21936
* 6 6
* 6 21938
s 21939
= 1 21940
= 21940 1
+ 21933 51
+ 339 340
+ 339 21944
+ 339 21945
+ 5 21946
+ 5 21947
+ 5 21948
+ 51 21949
+ 21950 51
= 21951 1
+ 21932 51
+ 51 21953
+ 21949 51
+ 51 21955
= 21956 216
= 21955 1
+ 51 21931
+ 1 21959
spec 20020 21931 20022
+ 21931 51
+ 1 21962
+ 21948 51
+ 5 21964
= 21965 8
= 21964 1
+ 51 21930
+ 1 21968
spec 20020 21930 20022
+ 21930 51
+ 1 21971
+ 21947 51
+ 5 21973
= 21974 8
= 21973 1
+ 51 21929
+ 1 21977
spec 20020 21929 20022
+ 21929 51
+ 1 21980
+ 21946 51
+ 5 21982
= 21983 8
= 21982 1
+ 51 21928
+ 775 21986
+ 339 216
+ 339 1
+ 51 21989
= 21988 21990
+ 758 8
+ 5 14771
= 21992 21993
all 21994
spec 34 775 1367
spec 21995 51 21996
spec 21991 21928 21997
+ 21928 51
+ 775 21999
+ 21945 51
+ 339 22001
= 22002 21989
= 22001 1
+ 51 21927
+ 775 22005
spec 21991 21927 21997
+ 21927 51
+ 775 22008
+ 21944 51
+ 339 22010
= 22011 21989
= 22010 1
+ 51 21919
+ 775 22014
spec 21991 21919 21997
+ 21919 51
+ 775 22017
+ 340 51
+ 339 22019
= 22020 21989
+ 340 1
+ 1 340
= 22022 22023
spec 15 21919 1367
spec 22024 51 22025
refl 22018
law 22027
subst 22021 22017 22014 22026 22028
+ 21944 1
+ 339 22022
= 22030 22031
+ 758 5
+ 22033 1
= 22034 21992
all 22035
spec 23 775 1367
spec 22036 21919 22037
spec 22032 51 22038
subst 22013 22018 22015 22029 22039
subst 22013 22015 22005 22016 22040
refl 22009
law 22042
subst 22012 22008 22005 22041 22043
+ 21945 1
+ 339 22030
= 22045 22046
spec 22036 21927 22037
spec 22047 51 22048
subst 22004 22009 22006 22044 22049
subst 22004 22006 21986 22007 22050
refl 22000
law 22052
subst 22003 21999 21986 22051 22053
+ 21946 1
+ 339 22045
= 22055 22056
spec 22036 21928 22037
spec 22057 51 22058
subst 21985 22000 21987 22054 22059
subst 21985 21987 21977 21998 22060
refl 21981
law 22062
subst 21984 21980 21977 22061 22063
+ 21947 1
+ 5 22055
= 22065 22066
spec 22 21929 18515
spec 22067 51 22068
subst 21976 21981 21978 22064 22069
subst 21976 21978 21968 21979 22070
refl 21972
law 22072
subst 21975 21971 21968 22071 22073
+ 21948 1
+ 5 22065
= 22075 22076
spec 22 21930 18515
spec 22077 51 22078
subst 21967 21972 21969 22074 22079
subst 21967 21969 21959 21970 22080
refl 21963
law 22082
subst 21966 21962 21959 22081 22083
+ 21949 1
+ 5 22075
= 22085 22086
spec 22 21931 18515
spec 22087 51 22088
subst 21958 21963 21960 22084 22089
subst 21958 21960 21933 21961 22090
refl 21954
law 22092
subst 21957 21953 21933 22091 22093
+ 21950 1
+ 51 22085
= 22095 22096
spec 1936 21932 1937
spec 22097 51 22098
subst 21952 21954 21934 22094 22099
s 21933
= 1 21951
+ 21933 0
s 22103
+ 21950 0
s 22105
= 22106 193
add0 21933
law 22108
refl 22104
law 22110
subst 22107 22103 21933 22109 22111
addS 21933 0
law 22113
subst 21952 22104 22101 22112 22114
refl 21943
law 22116
subst 22102 21943 22101 22115 22117
= 21940 193
= 21939 1
+ 1 775
+ 1 22121
+ 51 22122
* 216 22123
+ 5 339
+ 5 22125
+ 51 22126
* 1932 22127
= 22128 1
+ 1 21928
+ 22123 22130
+ 5 21945
+ 22127 22132
= 22133 1
+ 22122 22130
+ 51 22135
+ 22126 22132
+ 51 22137
= 22138 216
= 22137 1
+ 22121 22130
+ 1 22141
+ 22125 22132
+ 5 22143
= 22144 8
= 22143 1
+ 775 22130
+ 1 22147
+ 339 22132
+ 5 22149
= 22150 8
+ 339 8
+ 5 21989
= 22152 22153
spec 21995 1 21996
spec 22154 21928 22155
refl 22148
law 22157
subst 22151 22147 21930 22156 22158
+ 22125 1
= 22160 22153
spec 22 775 18515
spec 22161 22130 22162
subst 22146 22148 21931 22159 22163
refl 22142
law 22165
subst 22145 22141 21931 22164 22166
+ 22126 1
+ 5 22160
= 22168 22169
spec 22 22121 18515
spec 22170 22130 22171
subst 22140 22142 21932 22167 22172
refl 22136
law 22174
subst 22139 22135 21932 22173 22175
+ 22127 1
+ 51 22168
= 22177 22178
spec 1936 22122 1937
spec 22179 22130 22180
subst 22134 22136 21933 22176 22181
* 51 22123
* 1 22123
+ 22183 22184
* 51 22127
* 5 22127
+ 22186 22187
= 22188 1
+ 22123 22184
+ 22127 22187
= 22191 22177
= 22187 1
* 1 22122
+ 52 22194
* 5 22126
+ 18566 22196
= 22197 1
+ 1 22194
+ 5 22196
= 22200 8
= 22196 1
* 1 22121
+ 775 22203
* 5 22125
+ 339 22205
= 22206 21989
* 5 8
+ 339 59
= 22208 22209
spec 73 1 18619
spec 22210 775 22211
refl 22204
law 22213
subst 22207 22203 21927 22212 22214
spec 22210 22121 22211
subst 22202 22204 21928 22215 22216
refl 22199
law 22218
subst 22201 22194 21928 22217 22219
+ 1 22196
= 22197 22221
refl 22195
law 22223
subst 22222 52 1 18627 22224
subst 22198 22199 22130 22220 22225
spec 18634 22122 18635
subst 22193 22195 22130 22226 22227
refl 22190
law 22229
subst 22192 22184 22130 22228 22230
+ 1 22187
= 22188 22232
= 22186 1
* 51 22122
+ 1551 22235
* 51 22126
+ 1551 22237
= 22238 1
+ 51 22235
+ 51 22237
= 22241 216
= 22237 1
* 51 22121
+ 55 22244
* 51 22125
+ 1979 22246
= 22247 1
+ 1 22244
+ 5 22246
= 22250 8
= 22246 1
* 51 775
+ 55 22253
+ 1979 15035
= 22255 1
+ 1 22253
+ 5 15035
= 22258 8
spec 56 775 1367
refl 22257
law 22261
subst 22259 22253 775 22260 22262
+ 1 15035
= 22255 22264
refl 22254
law 22266
subst 22265 55 1 19106 22267
subst 22256 22257 22121 22263 22268
spec 1982 1 1983
spec 1981 775 22270
subst 22252 22254 22121 22269 22271
refl 22249
law 22273
subst 22251 22244 22121 22272 22274
+ 1 22246
= 22247 22276
refl 22245
law 22278
subst 22277 55 1 19106 22279
subst 22248 22249 22122 22275 22280
spec 1981 22121 22270
subst 22243 22245 22122 22281 22282
refl 22240
law 22284
subst 22242 22235 22122 22283 22285
+ 1 22237
= 22238 22287
refl 22236
law 22289
subst 22288 1551 51 1965 22290
subst 22239 22240 22123 22286 22291
spec 1977 22122 1984
subst 22234 22236 22123 22292 22293
refl 22185
law 22295
subst 22233 22183 22123 22294 22296
subst 22189 22190 22131 22231 22297
spec 2365 1 2366
spec 2364 22123 22299
subst 22129 22185 22131 22298 22300
subst 22129 22131 21933 22182 22301
* 216 21935
* 1932 21938
= 22304 2362
= 21938 1
* 216 216
* 1932 1932
= 22308 1
+ 216 22121
spec 1935 22121 21148
* 1 216
+ 1975 22312
* 51 1932
* 5 1932
+ 22314 22315
= 22316 1
+ 216 22312
+ 1932 22315
= 22319 1933
= 22315 1
+ 52 775
+ 18566 339
+ 1 339
= 22323 22324
refl 22322
law 22326
subst 22325 52 1 18627 22327
spec 18634 1 18635
subst 22321 22322 22121 22328 22329
refl 22318
law 22331
subst 22320 22312 22121 22330 22332
+ 1 22315
= 22316 22334
= 22314 1
+ 1551 1979
= 22337 1
+ 51 55
+ 51 1979
= 22340 216
refl 22339
law 22342
subst 22341 55 1 19106 22343
+ 1 1979
= 22337 22345
refl 1976
law 22347
subst 22346 1551 51 1965 22348
subst 22338 22339 216 22344 22349
spec 1977 1 1984
subst 22336 1976 216 22350 22351
refl 22313
law 22353
subst 22335 1975 216 22352 22354
subst 22317 22318 22310 22333 22355
spec 2364 216 22299
subst 22309 22313 22310 22356 22357
subst 22309 22310 22123 22311 22358
* 216 193
* 1932 6
= 22361 2362
refl 22360
law 22363
subst 22362 193 216 21169 22364
* 1 6
= 21938 22366
refl 21935
law 22368
subst 22367 193 216 21169 22369
subst 22306 22360 22307 22365 22370
subst 22306 22307 22123 22359 22371
refl 22303
law 22373
subst 22305 21935 22123 22372 22374
* 1 21938
= 21939 22376
refl 21936
law 22378
subst 22377 193 216 21169 22379
subst 22120 22303 22124 22375 22380
subst 22120 22124 21933 22302 22381
refl 21937
law 22383
subst 22119 21936 21933 22382 22384
subst 21942 22101 21943 22118 22385
subst 21942 21943 21934 22100 22386
subst 21941 21937 21934 22387 22384
+ 51 22121
* 1930 22389
+ 51 1932
+ 51 22125
* 22391 22392
= 22393 1
+ 1 22130
+ 51 22395
+ 22389 22396
+ 5 22132
+ 51 22398
+ 22392 22399
= 22400 1
+ 22121 22396
+ 51 22402
+ 22125 22399
+ 51 22404
= 22405 216
= 22404 1
+ 775 22396
+ 1 22408
+ 339 22399
+ 5 22410
= 22411 8
= 22410 1
+ 775 22395
+ 51 22414
+ 339 22398
+ 51 22416
= 22417 216
= 22416 1
spec 22154 22130 22155
subst 22419 22148 21931 22159 22420
refl 22415
law 22422
subst 22418 22414 21931 22421 22423
spec 21991 22395 21997
subst 22413 22415 21959 22424 22425
refl 22409
law 22427
subst 22412 22408 21959 22426 22428
spec 22161 22396 22162
subst 22407 22409 21960 22429 22430
subst 22407 21960 21933 21961 22431
refl 22403
law 22433
subst 22406 22402 21933 22432 22434
+ 22392 1
+ 51 22160
= 22436 22437
spec 1936 22121 1937
spec 22438 22396 22439
subst 22401 22403 21934 22435 22440
* 51 22389
* 216 22389
+ 22442 22443
* 51 22392
* 1932 22392
+ 22445 22446
= 22447 1
+ 22389 22443
+ 22392 22446
= 22450 22436
= 22446 1
+ 1 21927
+ 22389 22453
+ 5 21944
+ 22392 22455
= 22456 1
+ 22121 22453
+ 51 22458
+ 22125 22455
+ 51 22460
= 22461 216
= 22460 1
+ 775 22453
+ 1 22464
+ 339 22455
+ 5 22466
= 22467 8
spec 22154 21927 22155
refl 22465
law 22470
subst 22468 22464 22130 22469 22471
spec 22161 22453 22162
subst 22463 22465 22395 22472 22473
refl 22459
law 22475
subst 22462 22458 22395 22474 22476
spec 22438 22453 22439
subst 22457 22459 22396 22477 22478
* 1 22389
+ 22442 22480
* 5 22392
+ 22445 22482
= 22483 1
+ 22389 22480
+ 22392 22482
= 22486 22436
= 22482 1
+ 52 22203
+ 18566 22205
= 22490 1
+ 1 22203
+ 5 22205
= 22493 8
refl 22492
law 22495
subst 22494 22203 21927 22212 22496
+ 1 22205
= 22490 22498
refl 22489
law 22500
subst 22499 52 1 18627 22501
subst 22491 22492 22453 22497 22502
spec 18634 22121 18635
subst 22488 22489 22453 22503 22504
refl 22485
law 22506
subst 22487 22480 22453 22505 22507
+ 1 22482
= 22483 22509
= 22445 1
+ 1551 22244
+ 1551 22246
= 22513 1
+ 51 22244
+ 51 22246
= 22516 216
refl 22515
law 22518
subst 22517 22244 22121 22272 22519
= 22513 22276
refl 22512
law 22522
subst 22521 1551 51 1965 22523
subst 22514 22515 22389 22520 22524
spec 1977 22121 1984
subst 22511 22512 22389 22525 22526
refl 22481
law 22528
subst 22510 22442 22389 22527 22529
subst 22484 22485 22454 22508 22530
spec 2364 22389 22299
subst 22452 22481 22454 22531 22532
subst 22452 22454 22396 22479 22533
refl 22449
law 22535
subst 22451 22443 22396 22534 22536
+ 1 22446
= 22447 22538
refl 22444
law 22540
subst 22539 22442 22389 22527 22541
subst 22448 22449 22397 22537 22542
* 22391 1
+ 55 2362
= 22544 22545
spec 2365 216 2366
spec 22546 22389 22547
subst 22394 22444 22397 22543 22548
subst 22394 22397 21934 22441 22549
* 193 1
s 22551
* 1930 22552
* 22391 21924
= 22554 22544
= 21924 1
+ 22121 51
+ 22125 51
= 22558 1
+ 51 775
+ 1 22560
spec 20020 775 20022
+ 775 51
+ 1 22563
+ 339 51
+ 5 22565
= 22566 8
= 21989 22324
spec 15 775 1367
spec 22568 51 22569
refl 22564
law 22571
subst 22567 22563 22560 22570 22572
spec 22161 51 22162
subst 22559 22564 22561 22573 22574
subst 22559 22561 22389 22562 22575
s 22121
= 1 22558
+ 22121 0
s 22579
+ 22125 0
s 22581
= 22582 193
add0 22121
law 22584
refl 22580
law 22586
subst 22583 22579 22121 22585 22587
addS 22121 0
law 22589
subst 22559 22580 22577 22588 22590
refl 22557
law 22592
subst 22578 22557 22577 22591 22593
= 21924 193
= 21923 1
* 216 1
* 1932 5
= 22598 1
+ 55 775
+ 1979 339
= 22601 22324
refl 22600
law 22603
subst 22602 55 1 19106 22604
spec 2364 1 22299
subst 22599 22600 22121 22605 22606
= 21923 64
refl 22551
law 22609
subst 22608 193 216 21169 22610
subst 22596 22597 22121 22607 22611
refl 22552
law 22613
subst 22595 22551 22121 22612 22614
subst 22556 22577 22557 22594 22615
subst 22556 22557 22389 22576 22616
refl 22553
law 22618
subst 22555 22552 22389 22617 22619
* 1 21924
= 21925 22621
s 193
= 7627 1
+ 216 51
+ 1932 51
= 22626 1
+ 51 2098
+ 51 21120
= 22629 216
refl 22628
law 22631
subst 22630 2098 216 21153 22632
spec 1935 51 21148
subst 22627 22628 1930 22633 22634
s 216
= 1 22626
+ 216 0
s 22638
+ 1932 0
s 22640
= 22641 193
add0 216
law 22643
refl 22639
law 22645
subst 22642 22638 216 22644 22646
addS 216 0
law 22648
subst 22627 22639 22636 22647 22649
refl 22625
law 22651
subst 22637 22625 22636 22650 22652
= 7627 193
refl 22623
law 22655
subst 22654 193 216 21169 22656
subst 22624 22636 22625 22653 22657
subst 22624 22625 1930 22635 22658
* 22623 22552
refl 22660
law 22661
subst 22622 22623 1930 22659 22662
subst 21926 22553 22390 22620 22663
subst 21926 22390 21934 22550 22664
subst 21926 21934 21937 22388 22665
subst 21921 193 5 21922 22666
mp 21915 21916 22667
intro 22668
mp 21912 1367 22669
intro 22670
gen 22671
mp 196 21905 22672
intro 22673
dne 22674
intro 22675
gen 22676
mp 347 21903 22677
intro 22678
spec 198 1 1367
= 0 1
imp 22681 89
imp 229 22682
spec 189 0 1367
spec 22683 1 22684
mp 229 22685 1367
subst 7502 1 0 1367 7650
mp 22681 22686 22687
intro 22688
mp 192 22680 22689
intro 22690
gen 22691
mp 338 22679 22692
intro 22693
imp 316 89
all 22695
= 17122 17
imp 22697 89
all 22698
imp 22699 89
imp 22700 89
imp 616 22701
imp 22702 89
imp 22703 89
all 22704
imp 22705 89
* 193 5
spec 300 22707 1367
spec 22706 17 22708
imp 624 89
all 22710
imp 22711 89
spec 22710 1 1367
imp 17129 624
* 381 1
+ 22715 5
= 22716 512
imp 22717 89
all 22718
imp 22719 89
imp 22720 89
imp 5798 22721
imp 22722 89
imp 22723 5807
all 22724
= 309 519
imp 22726 89
all 22727
imp 22728 89
imp 22729 89
imp 307 22730
imp 22731 89
= 519 318
imp 22733 89
all 22734
imp 22735 89
imp 22736 89
imp 307 22737
imp 22738 89
imp 22732 22739
all 22740
all 22741
spec 329 112 1367
spec 22742 17 22743
spec 22725 5 22744
spec 22714 1 22745
mp 316 22746 1367
mp 325 22713 22747
intro 22748
mp 22712 1367 22749
intro 22750
gen 22751
mp 22696 22709 22752
intro 22753
dne 22754
gen 22755
gen 22756
gen 22757
mp 336 22694 22758
intro 22759
mp 315 1367 17268
intro 22761
dne 22762
mp 307 1367 22763
mp 313 1367 1367
intro 22765
intro 22766
mp 315 1367 22767
intro 22768
dne 22769
spec 464 1 1367
= 1 17281
subst 22772 309 127 1367 17289
subst 8142 309 318 17290 22773
mp 319 22771 22774
intro 22775
mp 466 1367 22776
intro 22777
gen 22778
mp 312 22770 22779
intro 22780
dne 22781
mp 322 22764 22782
intro 22783
intro 22784
gen 22785
gen 22786
gen 22787
gen 22788
mp 330 22760 22789
intro 22790
= 289 168
imp 22792 89
all 22793
imp 22794 89
imp 22795 89
imp 287 22796
imp 22797 89
imp 22798 89
all 22799
imp 22800 89
imp 299 22801
all 22802
= 7 168
imp 22804 89
all 22805
imp 22806 89
+ 21906 5
= 22808 0
imp 22809 89
all 22810
imp 22811 89
imp 22812 89
imp 22807 22813
imp 22814 89
imp 22815 89
all 22816
imp 22817 89
ind 299
+ 58 0
= 22820 0
imp 22821 89
all 22822
imp 22823 89
imp 22824 89
imp 220 22825
imp 22826 89
spec 22816 0 1367
mp 220 1367 21085
* 193 0
+ 22830 0
= 22831 0
spec 22822 0 1367
* 6 0
+ 22834 0
= 22835 1
mul0 193
law 22837
add0 22830
law 22839
subst 22836 22830 0 22838 22840
mp 22832 22833 22841
intro 22842
mp 22824 22829 22843
intro 22844
mp 22827 22828 22845
intro 22846
mp 22818 22819 22847
+ 571 5
= 22849 283
imp 22850 89
all 22851
imp 22852 89
imp 22853 89
imp 20189 22854
imp 22855 89
imp 22856 89
all 22857
imp 22858 89
mp 293 1367 1367
intro 22860
intro 22861
mp 295 1367 22862
intro 22863
dne 22864
+ 17329 5
= 22866 561
imp 22867 89
all 22868
imp 22869 89
imp 22870 89
imp 20280 22871
imp 22872 89
imp 22873 89
all 22874
imp 22875 89
= 6 283
imp 22877 89
s 168
+ 22879 1
= 22880 561
imp 22881 89
all 22882
imp 22883 89
+ 571 168
= 22885 283
imp 22886 89
all 22887
imp 22888 89
imp 22889 89
imp 22884 22890
imp 22891 89
spec 22874 6 1367
imp 21119 89
s 283
+ 22895 1
= 22896 5
imp 22897 89
all 22898
imp 22899 89
imp 22894 22900
imp 16480 22901
spec 210 6 1367
spec 22902 283 22903
mp 16430 22904 1367
mp 22878 22905 1367
mp 22884 1367 22906
+ 288 6
= 22908 168
spec 22887 1 1367
+ 568 168
= 22911 1
s 289
s 17312
= 22914 193
refl 22913
law 22916
subst 22915 289 17 1367 22917
addS 288 5
law 22919
subst 22912 22913 168 22918 22920
mp 22909 22910 22921
intro 22922
mp 22889 22907 22923
intro 22924
mp 22892 22893 22925
intro 22926
mp 22876 1367 22927
intro 22928
+ 571 0
= 22930 283
imp 22931 89
all 22932
imp 22933 89
imp 22934 89
imp 18090 22935
imp 22936 89
spec 22874 0 1367
spec 220 112 1367
mp 18090 1367 22939
* 283 193
+ 22941 0
= 22942 168
spec 22932 193 1367
+ 17759 0
= 22945 1
+ 288 283
= 17599 1
+ 64 1
+ 64 168
= 22949 22950
= 1 561
= 1 168
refl 6
law 22954
subst 22953 6 283 1367 22955
refl 283
law 22957
subst 22952 283 6 22956 22958
+ 58 6
refl 22960
law 22961
subst 22951 6 283 22959 22962
subst 22948 22908 168 22921 22963
mulS 283 1
law 22965
add0 22941
law 22967
subst 22946 22941 22947 22966 22968
subst 22946 22947 168 22964 22969
mp 22943 22944 22970
intro 22971
mp 22934 22940 22972
intro 22973
mp 22937 22938 22974
intro 22975
mp 22876 1367 22976
intro 22977
mp 22878 22929 22978
intro 22979
dne 22980
mp 22876 1367 22981
intro 22982
gen 22983
mp 292 22865 22984
intro 22985
dne 22986
intro 22987
mp 295 1367 17488
intro 22989
dne 22990
mp 287 22988 22991
mp 22859 1367 22992
intro 22993
gen 22994
mp 298 1367 22995
intro 22996
dne 22997
intro 22998
gen 22999
mp 22803 22848 23000
gen 23001
mp 301 22791 23002
intro 23003
= 8 283
imp 23005 89
all 23006
imp 23007 89
imp 23008 268
imp 229 23009
all 23010
imp 23011 272
imp 23012 89
imp 23013 89
imp 229 23014
imp 23015 89
imp 23016 89
all 23017
imp 23018 89
imp 280 23019
all 23020
= 8 0
imp 23022 89
all 23023
imp 23024 89
imp 23025 268
imp 229 23026
all 23027
imp 23028 200
imp 23029 89
imp 23030 89
imp 229 23031
imp 23032 89
imp 23033 89
all 23034
imp 23035 89
ind 280
= 59 168
imp 23038 89
all 23039
imp 23040 89
imp 23025 23041
imp 229 23042
all 23043
imp 102 89
imp 23044 23045
imp 23046 89
imp 23047 89
imp 220 23048
imp 23049 89
spec 23034 193 1367
= 216 0
imp 23052 89
all 23053
imp 23054 89
spec 181 0 1367
imp 108 229
imp 225 23057
all 23058
spec 125 51 1367
spec 23059 1 23060
spec 23058 0 23061
mp 229 23062 1367
mp 23025 23063 1367
mp 23055 23056 23064
intro 23065
dne 23066
intro 23067
intro 23068
gen 23069
mp 23044 1367 23070
mp 102 23071 17104
intro 23072
mp 23047 22829 23073
intro 23074
mp 23050 23051 23075
intro 23076
mp 23036 23037 23077
= 8 561
imp 23079 89
all 23080
imp 23081 89
imp 23082 268
imp 229 23083
all 23084
imp 635 89
imp 23085 23086
imp 23087 89
imp 23088 89
imp 229 23089
imp 23090 89
imp 23091 89
all 23092
imp 23093 89
* 5 168
= 216 23095
imp 23096 89
all 23097
imp 23098 89
* 17 283
= 59 23100
imp 23101 89
all 23102
imp 23103 89
imp 23008 23104
imp 229 23105
all 23106
= 113 23095
imp 23108 89
all 23109
imp 23110 89
imp 23111 89
imp 23107 23112
imp 23113 89
imp 23114 89
imp 23099 23115
imp 23116 89
spec 23092 22366 1367
= 216 168
imp 23119 89
all 23120
imp 23121 89
spec 236 1 1367
spec 235 6 23123
mp 229 23124 1367
spec 220 5 1367
mp 23122 23125 23126
mp 23099 1367 23127
imp 22953 89
= 70 112
imp 23130 89
all 23131
imp 23132 89
= 70 148
imp 23134 89
all 23135
imp 23136 89
imp 23133 23137
spec 249 1 1367
spec 248 5 23139
spec 23138 168 23140
imp 363 416
imp 229 23142
spec 23143 1 1367
mp 229 23144 1367
spec 251 17 20402
spec 209 168 17865
mp 23008 23147 1367
mp 23129 23148 1367
mp 287 23146 23149
mp 264 23145 23150
mp 268 23141 23151
mp 23104 1367 23152
intro 23153
= 64 23095
spec 23102 5 1367
= 20520 23100
subst 7502 1 168 1367 7650
* 1 283
= 288 23159
spec 66 168 1367
spec 23160 5 23161
subst 23157 168 1 23158 23162
mp 23155 23156 23163
intro 23164
mp 23104 1367 23165
intro 23166
mp 23129 23154 23167
intro 23168
dne 23169
intro 23170
intro 23171
gen 23172
mp 23107 1367 23173
= 8 23095
imp 23175 89
all 23176
imp 23177 89
spec 16197 1 16198
spec 18032 22366 23179
mp 121 23180 1367
spec 259 1 1367
spec 258 6 23182
mp 23122 23183 23126
mp 23178 23181 23184
mp 23111 23174 23185
intro 23186
mp 23114 23128 23187
intro 23188
mp 23117 23118 23189
intro 23190
intro 23191
mp 121 1367 1367
intro 23193
intro 23194
mp 273 1367 23195
intro 23196
dne 23197
mp 121 23192 23198
intro 23199
mp 271 1367 1367
intro 23201
intro 23202
mp 273 1367 23203
intro 23204
dne 23205
mp 271 23200 23206
intro 23207
mp 274 1367 1367
intro 23209
intro 23210
mp 276 1367 23211
intro 23212
dne 23213
mp 274 23208 23214
intro 23215
mp 276 1367 16387
intro 23217
dne 23218
mp 229 23216 23219
intro 23220
mp 277 23221 1367
mp 23094 1367 23222
intro 23223
gen 23224
mp 279 1367 23225
intro 23226
dne 23227
intro 23228
gen 23229
mp 23021 23078 23230
gen 23231
mp 282 23004 23232
intro 23233
+ 18569 1
= 23235 69
imp 23236 89
all 23237
imp 23238 89
= 25 18569
imp 23240 89
all 23241
imp 23242 89
= 113 19385
imp 23244 89
all 23245
imp 23246 89
+ 19385 1
= 23248 5
imp 23249 89
all 23250
imp 23251 89
imp 23252 121
imp 23247 23253
spec 18033 18566 18034
spec 23254 59 23255
= 5 18566
spec 17872 18566 17873
= 1 18569
refl 18566
law 23260
subst 23259 18566 5 18591 23261
mp 23257 23258 23262
mp 23243 23256 23263
= 23248 148
imp 23265 89
all 23266
imp 23267 89
imp 229 23268
imp 20211 23269
= 147 14574
imp 23271 89
all 23272
imp 23273 89
imp 108 23274
imp 18082 23275
all 23276
= 15917 112
imp 23278 89
all 23279
imp 23280 89
* 364 17
+ 23282 1
= 23283 148
imp 23284 89
all 23285
imp 23286 89
imp 108 23287
imp 23281 23288
all 23289
all 23290
spec 157 5 1367
spec 23291 5 23292
spec 23277 51 23293
spec 23270 1 23294
mp 16422 23295 16424
mp 229 23296 1367
mp 23239 23264 23297
intro 23298
gen 23299
gen 23300
mp 260 23234 23301
intro 23302
+ 21122 1
= 23304 21120
imp 23305 89
all 23306
imp 23307 89
= 19265 18
imp 23309 89
all 23310
imp 23311 89
imp 23312 18030
all 23313
spec 166 5 1367
spec 23314 1 23315
spec 164 51 23316
= 169 21120
imp 23318 89
all 23319
imp 23320 89
= 23304 168
imp 23322 89
all 23323
imp 23324 89
+ 19542 1
= 23326 283
imp 23327 89
all 23328
imp 23329 89
= 23326 5
imp 23331 89
all 23332
imp 23333 89
imp 16480 23334
imp 23330 23335
+ 18735 1
= 23337 17
imp 23338 89
all 23339
imp 23340 89
= 23337 5
imp 23342 89
all 23343
imp 23344 89
imp 108 23345
imp 23341 23346
all 23347
spec 125 21120 1367
spec 23348 6 23349
spec 23336 2098 23350
= 21120 6
imp 21124 23334
spec 110 21120 1367
spec 23353 6 23354
subst 22953 6 1932 21141 22955
subst 21124 1932 6 23356 21121
mp 23352 23355 23357
mp 23325 23351 23358
= 7 21120
imp 23360 89
all 23361
imp 23362 89
= 665 168
imp 23364 89
all 23365
imp 23366 89
imp 186 16480
imp 23367 23368
spec 16493 193 16494
spec 23369 2098 23370
mp 173 23371 1367
= 193 2098
imp 21151 186
spec 110 193 1367
spec 23374 2098 23375
subst 21154 2098 216 21153 21167
subst 21151 216 2098 23377 21169
mp 23373 23376 23378
mp 23363 23372 23379
mp 23321 23359 23380
mp 23308 23317 23381
intro 23382
gen 23383
gen 23384
mp 253 23303 23385
intro 23386
= 14575 348
imp 23388 89
all 23389
imp 23390 89
* 112 64
= 23392 69
spec 23389 64 1367
* 127 19198
= 23395 1
* 238 5
* 14574 17
= 23398 20520
refl 23397
law 23400
subst 23399 238 17 1367 23401
= 1 23398
spec 19898 1 19899
spec 19425 5 23404
subst 23403 23397 23392 23405 23401
subst 23396 23397 69 23402 23406
mp 23393 23394 23407
intro 23408
mp 23391 1367 23409
intro 23410
gen 23411
mp 241 1367 23412
intro 23413
dne 23414
intro 23415
gen 23416
gen 23417
gen 23418
mp 250 23387 23419
intro 23420
+ 1551 1
= 23422 69
imp 23423 89
all 23424
imp 23425 89
= 216 1551
imp 23427 89
all 23428
imp 23429 89
= 23422 5
imp 23431 89
all 23432
imp 23433 89
imp 23434 229
imp 23430 23435
spec 23059 1551 23060
spec 23436 59 23437
= 51 1551
= 51 1
imp 23440 229
spec 110 51 1367
spec 23441 1551 23442
= 1 1551
refl 1551
law 23445
subst 23444 1551 51 1965 23446
mp 23439 23443 23447
mp 23430 23438 23448
= 23422 148
imp 23450 89
all 23451
imp 23452 89
imp 229 23453
imp 493 23454
= 18101 14574
imp 23456 89
all 23457
imp 23458 89
imp 108 23459
imp 359 23460
all 23461
spec 18116 5 18117
spec 23462 51 23463
spec 23455 1 23464
mp 225 23465 1367
mp 229 23466 1367
mp 23426 23449 23467
intro 23468
intro 23469
gen 23470
gen 23471
mp 237 23421 23472
intro 23473
imp 97 220
spec 175 0 1367
spec 23475 1 23476
mp 97 23477 20171
gen 23478
mp 221 23474 23479
intro 23480
spec 16493 1 16494
spec 20165 5 23482
spec 16870 1 16871
mp 108 23484 1367
mp 187 23485 1367
mp 186 23483 23486
mp 204 23487 1367
mp 16471 16472 23488
intro 23489
dne 23490
intro 23491
intro 23492
gen 23493
gen 23494
mp 215 23481 23495
intro 23496
mp 192 22680 1367
= 562 112
imp 23499 89
all 23500
imp 23501 89
spec 23500 1 1367
+ 561 5
= 23504 1
= 1 133
refl 135
law 23507
subst 23506 135 17 1367 23508
subst 7812 17 135 23509 7948
= 23504 128
+ 51 16204
+ 112 193
+ 127 6
= 1 23514
= 23514 1
+ 112 216
+ 127 1932
= 23518 1
+ 51 113
+ 51 14594
= 23521 216
spec 18960 1 18961
refl 23520
law 23524
subst 23522 113 16204 23523 23525
+ 127 216
+ 51 128
= 23527 23528
spec 18972 51 18973
spec 23529 1 23530
subst 23519 23520 23512 23526 23531
= 23514 128
refl 23513
law 23534
subst 23533 193 216 21169 23535
subst 23516 23517 23512 23532 23536
subst 23515 23513 23512 23537 23535
+ 19340 1
+ 18713 5
= 23540 1
+ 18713 1
= 23542 23528
spec 1936 112 1937
spec 23543 1 23544
subst 23541 23520 23512 23526 23545
= 23504 13
refl 665
law 23548
subst 23547 283 19340 19560 23549
subst 23505 23539 23512 23546 23550
subst 23505 23512 23513 23538 23551
subst 23511 193 5 21922 23552
subst 23505 135 17 23510 23553
mp 20160 23503 23554
intro 23555
mp 23502 1367 23556
intro 23557
gen 23558
mp 196 23498 23559
intro 23560
dne 23561
mp 20163 1367 23562
intro 23563
= 112 113
= 1 19546
refl 21127
law 23567
subst 23566 21127 17 21541 23568
subst 23565 0 1 22687 23569
subst 7839 25 5 1367 23570
mp 37 1367 23571
intro 23572
dne 23573
mp 20163 1367 23574
intro 23575
mp 192 23564 23576
intro 23577
dne 23578
mp 20163 1367 23579
intro 23580
gen 23581
mp 107 1367 23582
intro 23583
dne 23584
intro 23585
intro 23586
gen 23587
gen 23588
mp 211 23497 23589
intro 23590
imp 186 89
= 8 168
imp 23593 89
all 23594
imp 23595 89
imp 23592 23596
all 23597
imp 206 23598
all 23599
imp 97 89
imp 23601 23025
all 23602
ind 206
mp 97 1367 20171
intro 23605
dne 23606
intro 23607
gen 23608
mp 23603 23604 23609
= 25 283
imp 23611 89
all 23612
imp 23613 89
spec 175 1 1367
spec 174 17 23615
imp 23086 363
spec 23617 1 1367
= 562 6
imp 23619 89
all 23620
imp 23621 89
imp 635 23622
spec 175 17 1367
spec 23623 1 23624
mp 121 23625 1367
subst 16490 193 5 21922 23626
mp 20163 1367 23627
intro 23628
mp 272 23618 23629
mp 264 23616 23630
subst 23082 193 5 21922 23631
mp 23614 1367 23632
intro 23633
gen 23634
mp 196 23498 23635
intro 23636
dne 23637
mp 23596 1367 23638
intro 23639
spec 97 6 1367
subst 23008 0 1 22687 23641
mp 23596 1367 23642
intro 23643
mp 192 23640 23644
intro 23645
dne 23646
intro 23647
gen 23648
intro 23649
gen 23650
mp 23600 23610 23651
mp 207 23591 23652
intro 23653
= 193 0
imp 23655 89
= 6 193
imp 23657 89
all 23658
imp 23659 89
imp 23656 23660
imp 198 23661
all 23662
= 0 0
imp 23664 89
= 0 193
imp 23666 89
all 23667
imp 23668 89
imp 23665 23669
ind 198
refl 0
law 23672
mp 23664 1367 23673
intro 23674
dne 23675
intro 23676
mp 23670 23671 23677
= 193 193
spec 23658 1 1367
refl 193
law 23681
mp 23679 23680 23682
intro 23683
intro 23684
intro 23685
gen 23686
mp 23663 23678 23687
mp 199 23654 23688
intro 23689
mp 186 23483 1367
spec 110 1 1367
spec 109 5 23692
subst 7663 5 1 1367 7803
mp 7502 23693 23694
mp 204 23691 23695
mp 16471 16472 23696
intro 23697
intro 23698
gen 23699
gen 23700
mp 190 23690 23701
intro 23702
nz 1
law 23704
+ 5 193
= 23706 21125
+ 1 6
= 23708 2017
= 6 0
imp 23709 23710
+ 1 168
= 23712 13
= 168 5
imp 23713 23714
all 23715
spec 46 193 1367
spec 23716 0 23717
spec 23711 5 23718
+ 17 6
= 23720 1
= 1 21127
refl 21125
law 23723
subst 23722 21125 5 21131 23724
subst 21103 5 21125 23725 1367
+ 17 1932
= 23727 1
+ 17 216
= 23729 21113
spec 18813 51 18814
spec 23730 1 23731
subst 23728 1934 21100 21111 23732
= 23720 25
refl 23706
law 23735
subst 23734 193 216 21169 23736
subst 23721 20019 21100 23733 23737
subst 23721 21100 7 21146 23738
subst 23721 7 21125 23726 23739
mp 23707 23719 23740
mp 23655 23705 23741
mp 89 1367 23742
intro 23743
gen 23744
mp 179 1367 23745
intro 23746
dne 23747
intro 23748
gen 23749
mp 182 23703 23750
intro 23751
spec 23365 1 1367
+ 283 5
= 23754 193
= 1 135
refl 25
law 23757
subst 23756 25 5 1367 23758
subst 7663 5 25 23759 7803
= 23754 1
+ 51 42
s 25
s 135
= 1 23764
= 23764 1
+ 42 51
+ 5 112
+ 23768 51
= 23769 1
+ 1 21104
spec 20020 17 20022
+ 1 21122
+ 5 19542
= 23774 8
refl 23773
law 23776
subst 23775 21122 21104 21536 23777
+ 23768 1
= 23779 18811
spec 22 17 18515
spec 23780 51 23781
subst 23770 23773 23771 23778 23782
subst 23770 23771 23762 23772 23783
s 42
= 1 23769
+ 42 0
s 23787
+ 23768 0
s 23789
= 23790 193
add0 42
law 23792
refl 23788
law 23794
subst 23791 23787 42 23793 23795
addS 42 0
law 23797
subst 23770 23788 23785 23796 23798
refl 23767
law 23800
subst 23786 23767 23785 23799 23801
= 23764 193
spec 16205 1 16206
refl 23763
law 23805
subst 23803 25 42 23804 23806
subst 23766 23785 23767 23802 23807
subst 23766 23767 23762 23784 23808
subst 23765 23763 23762 23809 23806
+ 19340 5
= 23811 1
+ 51 135
= 23813 216
refl 21113
law 23815
subst 23814 25 42 23804 23816
= 23539 23520
spec 1936 17 1937
spec 23818 1 23819
subst 23812 21113 23762 23817 23820
= 23754 13
refl 169
law 23823
subst 23822 168 21104 21551 23824
subst 23761 21112 23762 23821 23825
subst 23761 23762 23763 23810 23826
subst 23755 25 5 23760 23827
mp 170 23753 23828
intro 23829
mp 23367 1367 23830
intro 23831
gen 23832
mp 107 1367 23833
intro 23834
dne 23835
intro 23836
gen 23837
gen 23838
mp 176 23752 23839
intro 23840
spec 130 1 1367
+ 113 5
= 23843 18
= 19265 113
= 14594 112
imp 23845 23846
= 15849 8
= 15848 5
imp 23848 23849
all 23850
spec 40 113 1367
spec 23851 17 23852
spec 23847 5 23853
+ 14594 17
= 23855 1
+ 1 23768
+ 133 5
= 1 23858
= 23858 1
+ 17 127
+ 23861 5
= 23862 1
+ 5 16204
spec 32 112 18829
+ 17 14594
= 23866 25
refl 18811
law 23868
subst 23867 113 16204 23523 23869
+ 23861 1
+ 17 128
= 23871 23872
spec 18472 112 18473
spec 23873 1 23874
subst 23863 18811 23864 23870 23875
subst 23863 23864 23857 23865 23876
= 23858 13
spec 18960 5 18961
refl 159
law 23880
subst 23878 135 23768 23879 23881
subst 23860 23779 23857 23877 23882
subst 23859 159 23857 23883 23881
+ 16204 5
+ 5 127
+ 23886 17
= 23887 1
+ 1 135
+ 5 133
= 23890 8
refl 23889
law 23892
subst 23891 135 23768 23879 23893
+ 23886 1
= 23895 18981
spec 22 112 18515
spec 23896 5 23897
subst 23888 23889 23857 23894 23898
= 23855 42
refl 23843
law 23901
subst 23900 113 16204 23523 23902
subst 23856 23885 23857 23899 23903
subst 23856 23857 159 23884 23904
subst 23856 159 18 1367 23905
mp 23844 23854 23906
mp 114 23842 23907
intro 23908
mp 132 1367 23909
intro 23910
gen 23911
mp 162 1367 23912
intro 23913
dne 23914
intro 23915
gen 23916
gen 23917
gen 23918
mp 167 23841 23919
intro 23920
* 364 112
+ 23922 1
= 23923 146
imp 23924 89
all 23925
imp 23926 89
* 512 127
+ 23928 1
= 23929 23922
imp 23930 89
all 23931
imp 23932 89
+ 19175 14575
+ 23922 23934
= 23935 146
spec 23931 23934 1367
+ 19199 64
+ 23928 23938
= 23939 14629
= 1 18362
refl 475
law 23942
subst 23941 475 127 1367 23943
subst 8117 127 475 23944 8249
* 18362 5
+ 19199 23946
+ 23928 23947
* 18362 1
= 23948 23949
= 1 14594
refl 113
law 23952
subst 23951 113 17 1367 23953
subst 7812 17 113 23954 7948
= 23948 1
+ 19175 19311
+ 9538 23957
+ 64 23958
* 475 113
* 18362 14594
= 1 23961
= 23961 1
+ 5 364
* 23964 16204
+ 17 512
* 23966 23886
= 23967 1
+ 64 19175
+ 9538 19311
+ 23969 23970
+ 19198 19199
* 127 512
+ 18416 23973
+ 23972 23974
= 23975 1
+ 19175 23970
+ 64 23977
+ 19199 23974
+ 19198 23979
= 23980 19216
+ 19199 18443
+ 18416 20552
= 23982 23983
spec 21595 9538 21596
spec 23984 19311 23985
refl 23978
law 23987
subst 23981 23977 23958 23986 23988
+ 23972 1
+ 19198 20552
= 23990 23991
spec 19331 19175 19332
spec 23992 23970 23993
subst 23976 23978 23959 23989 23994
* 5 16204
* 364 16204
+ 23996 23997
* 17 23886
* 512 23886
+ 23999 24000
= 24001 1
+ 23969 23997
+ 23972 24000
= 24004 23990
= 24000 1
+ 9211 23922
+ 9218 23928
= 24008 1
+ 9538 23922
+ 18416 23928
= 24011 18443
spec 9230 112 9231
refl 24010
law 24014
subst 24012 23922 19311 24013 24015
+ 1 23928
= 24008 24017
refl 24007
law 24019
subst 24018 9211 9538 19045 24020
subst 24009 24010 23970 24016 24021
* 512 8
+ 9218 8107
= 24023 24024
spec 14366 1 14367
spec 24025 112 24026
subst 24006 24007 23970 24022 24027
refl 24003
law 24029
subst 24005 23997 23970 24028 24030
+ 1 24000
= 24001 24032
= 23999 1
+ 59 19175
+ 69 19199
= 24036 21415
refl 24035
law 24038
subst 24037 59 64 20606 24039
spec 18582 1 18583
spec 72 112 24041
subst 24034 24035 23969 24040 24042
refl 23998
law 24044
subst 24033 23996 23969 24043 24045
subst 24002 24003 23971 24031 24046
* 23966 1
+ 70 8107
= 24048 24049
* 135 1
+ 238 59
= 24051 24052
all 24053
spec 80 5 1367
spec 24054 364 24055
spec 24050 16204 24056
subst 23968 23998 23971 24047 24057
subst 23968 23971 23959 23995 24058
* 23964 113
* 23966 14594
= 24061 24048
refl 24060
law 24063
subst 24062 113 16204 23523 24064
* 1 14594
= 23961 24066
spec 18676 5 18677
refl 23960
law 24069
subst 24067 475 23964 24068 24070
subst 23963 24060 23965 24065 24071
subst 23963 23965 23959 24059 24072
subst 23962 23960 23959 24073 24070
+ 9538 19175
+ 64 24075
+ 19311 24076
+ 18416 19199
+ 19198 24078
+ 23973 24079
= 24080 1
+ 19311 24075
+ 64 24082
+ 23973 24078
+ 19198 24084
= 24085 19216
= 24084 1
+ 19311 19175
+ 9538 24088
+ 23973 19199
+ 18416 24090
= 24091 18443
+ 23973 1
+ 1 23973
= 24093 24094
spec 15 19311 1367
spec 24095 19175 24096
refl 24089
law 24098
subst 24092 24088 23957 24097 24099
+ 23973 18443
+ 18416 24093
= 24101 24102
* 364 519
+ 24104 8
+ 24104 1
+ 5 24106
= 24105 24107
all 24108
spec 34 19311 1367
spec 24109 9538 24110
spec 24103 19175 24111
subst 24087 24089 23958 24100 24112
refl 24083
law 24114
subst 24086 24082 23958 24113 24115
+ 23973 19216
+ 19198 24093
= 24117 24118
spec 24109 64 24110
spec 24119 24075 24120
subst 24081 24083 23959 24116 24121
* 475 1
+ 19175 24123
+ 19311 24124
+ 23973 23947
= 24126 24093
= 23947 1
+ 64 9538
+ 19175 24129
+ 19198 18416
+ 19199 24131
= 24132 1
+ 19175 9538
+ 64 24134
+ 19199 18416
+ 19198 24136
= 24137 19216
spec 21416 9538 21417
refl 24135
law 24140
subst 24138 24134 24075 24139 24141
+ 19199 19216
= 24143 23991
spec 21595 64 21596
spec 24144 9538 24145
subst 24133 24135 24076 24142 24146
= 23947 20552
= 23946 1
* 23964 1
* 23966 5
= 24151 1
+ 59 9211
+ 69 9218
= 24154 1
+ 64 9211
+ 19198 9218
= 24157 19216
refl 24156
law 24159
subst 24158 9211 9538 19045 24160
= 24154 19049
refl 24153
law 24163
subst 24162 59 64 20606 24164
subst 24155 24156 24129 24161 24165
spec 24050 1 24056
subst 24152 24153 24129 24166 24167
= 23946 64
refl 24123
law 24170
subst 24169 475 23964 24068 24171
subst 24149 24150 24129 24168 24172
refl 24124
law 24174
subst 24148 24123 24129 24173 24175
subst 24128 24130 24076 24147 24176
refl 24125
law 24178
subst 24127 24124 24076 24177 24179
+ 1 23947
= 23948 24181
+ 23922 24124
refl 24183
law 24184
subst 24182 23922 19311 24013 24185
subst 23956 24125 24077 24180 24186
subst 23956 24077 23959 24122 24187
subst 23956 23959 23960 24074 24188
subst 23950 113 17 23955 24189
subst 23940 475 127 23945 24190
mp 23936 23937 24191
intro 24192
mp 23933 1367 24193
intro 24194
gen 24195
mp 116 1367 24196
intro 24197
dne 24198
mp 23927 1367 24199
intro 24200
gen 24201
mp 131 1367 24202
intro 24203
dne 24204
intro 24205
intro 24206
gen 24207
gen 24208
gen 24209
gen 24210
mp 158 23921 24211
intro 24212
+ 364 112
+ 24214 1
= 24215 133
imp 24216 89
all 24217
imp 24218 89
+ 512 127
+ 24220 1
= 24221 24214
imp 24222 89
all 24223
imp 24224 89
+ 24214 8
= 24226 133
spec 24223 8 1367
+ 24220 18
= 24229 16204
+ 18362 1
= 24229 24231
= 24229 1
+ 112 364
+ 5 24234
+ 1 24235
+ 475 113
+ 18362 14594
= 1 24238
= 24238 1
+ 23964 16204
+ 23966 23886
= 24242 1
+ 1 24234
+ 5 24244
spec 32 24234 18829
+ 364 16204
+ 5 24247
+ 512 23886
+ 17 24249
= 24250 25
= 24249 1
+ 1 24214
+ 5 24220
= 24254 8
spec 18676 112 18677
refl 24253
law 24257
subst 24255 24214 24234 24256 24258
+ 512 8
+ 5 14358
= 24260 24261
+ 519 8
+ 5 7468
= 24263 24264
all 24265
spec 34 364 1367
spec 24266 1 24267
spec 24262 112 24268
subst 24252 24253 24244 24259 24269
refl 24248
law 24271
subst 24251 24247 24244 24270 24272
+ 23966 1
+ 17 14358
= 24274 24275
spec 18472 364 18473
spec 24276 16204 24277
subst 24243 24248 24245 24273 24278
subst 24243 24245 24236 24246 24279
+ 23964 113
+ 23966 14594
= 24282 24274
refl 24281
law 24284
subst 24283 113 16204 23523 24285
+ 1 14594
= 24238 24287
refl 24237
law 24289
subst 24288 475 23964 24068 24290
subst 24240 24281 24241 24286 24291
subst 24240 24241 24236 24280 24292
subst 24239 24237 24236 24293 24290
+ 24234 13
+ 127 512
+ 24296 18524
= 24297 1
+ 1 23964
+ 112 24299
+ 5 23966
+ 127 24301
= 24302 1
+ 112 23964
+ 1 24304
+ 127 23966
+ 5 24306
= 24307 8
+ 127 25
= 24309 23872
spec 18972 5 18973
spec 24310 364 24311
refl 24305
law 24313
subst 24308 24304 24235 24312 24314
spec 18982 23964 18983
subst 24303 24305 24236 24315 24316
+ 364 13
+ 112 24318
+ 512 18524
+ 127 24320
= 24321 128
= 24320 1
+ 1 475
+ 5 18362
= 24325 8
refl 24324
law 24327
subst 24326 475 23964 24068 24328
spec 24262 5 24268
subst 24323 24324 24299 24329 24330
refl 24319
law 24332
subst 24322 24318 24299 24331 24333
+ 24296 1
+ 127 14358
= 24335 24336
+ 475 1
= 24338 18969
all 24339
spec 23 112 1367
spec 24340 364 24341
spec 24337 13 24342
subst 24298 24319 24300 24334 24343
subst 24298 24300 24236 24317 24344
+ 24234 8
+ 24296 18
= 24347 24335
refl 24346
law 24349
subst 24348 8 13 18771 24350
+ 1 18
= 24229 24352
refl 24226
law 24354
subst 24353 24214 24234 24256 24355
subst 24233 24346 24295 24351 24356
subst 24233 24295 24236 24345 24357
subst 24233 24236 24237 24294 24358
subst 24232 113 17 23955 24359
subst 24230 475 127 23945 24360
mp 24227 24228 24361
intro 24362
mp 24225 1367 24363
intro 24364
gen 24365
mp 116 1367 24366
intro 24367
dne 24368
mp 24219 1367 24369
intro 24370
gen 24371
mp 131 1367 24372
intro 24373
dne 24374
intro 24375
intro 24376
gen 24377
gen 24378
gen 24379
gen 24380
mp 145 24213 24381
intro 24382
= 18980 17
spec 23279 8 1367
+ 364 18
= 24386 1
= 24386 13
= 1 15848
subst 24389 14594 112 1367 16006
subst 7958 112 14594 24390 8102
+ 1 23886
+ 15848 5
= 1 24393
= 24393 1
+ 16201 5
= 24396 1
+ 5 17314
spec 32 127 18829
+ 17 475
= 24400 25
spec 18736 1 18737
refl 18981
law 24403
subst 24401 128 17314 24402 24404
+ 16201 1
+ 17 15917
= 24406 24407
spec 18472 127 18473
spec 24408 1 24409
subst 24397 18981 24398 24405 24410
subst 24397 24398 24392 24399 24411
= 24393 13
spec 18736 5 18737
refl 19265
law 24415
subst 24413 14594 23886 24414 24416
subst 24395 23895 24392 24412 24417
subst 24394 19265 24392 24418 24416
+ 127 13
+ 364 18524
= 24421 1
+ 5 15848
= 24423 8
refl 24287
law 24425
subst 24424 14594 23886 24414 24426
all 24262
spec 34 127 1367
spec 24428 1 24429
spec 18971 5 24430
subst 24422 24287 24392 24427 24431
= 24386 15917
refl 18980
law 24434
subst 24433 8 13 18771 24435
subst 24387 24420 24392 24432 24436
subst 24387 24392 19265 24419 24437
subst 24388 14594 112 24391 24438
subst 24387 113 17 23955 24439
mp 24384 24385 24440
intro 24441
mp 23281 1367 24442
intro 24443
gen 24444
mp 116 1367 24445
intro 24446
dne 24447
mp 18030 1367 24448
intro 24449
gen 24450
mp 116 1367 24451
intro 24452
dne 24453
intro 24454
intro 24455
gen 24456
gen 24457
gen 24458
mp 126 24383 24459
intro 24460
= 21125 1
spec 106 0 1367
= 21127 1
subst 24464 5 1 1367 21131
mp 24462 24463 24465
intro 24466
intro 24467
gen 24468
gen 24469
mp 111 24461 24470
intro 24471
= 2098 193
spec 100 51 1367
= 1 6
subst 24475 193 216 21169 23682
subst 21155 216 193 24476 21153
mp 24473 24474 24477
intro 24478
gen 24479
mp 103 24472 24480
intro 24481
spec 95 1 1367
spec 3 1 1367
mp 3 24483 24484
intro 24485
gen 24486
mp 98 24482 24487
intro 24488
= 2017 1
spec 90 0 1367
mp 24490 24491 21159
intro 24492
gen 24493
mp 93 24489 24494
intro 24495
* 69 193
* 5 193
* 17 24498
= 24497 24499
imp 84 24500
all 24501
* 59 0
* 1 0
* 5 24504
= 24503 24505
ind 84
* 69 0
= 24508 1
* 5 0
* 17 0
= 24511 70
= 1 24510
mul0 1
law 24514
refl 24504
law 24516
subst 24513 24504 0 24515 24517
refl 24510
law 24519
subst 24512 0 24504 24518 24520
= 1 24511
mul0 5
law 24523
subst 24522 24510 0 24524 24520
subst 22681 24510 24505 24521 24525
mul0 59
law 24527
subst 24509 0 24505 24526 24528
mp 24506 24507 24529
* 348 6
= 24531 1
+ 82 69
* 348 5
+ 24534 348
= 24535 1
+ 83 69
+ 21845 348
= 24538 1
+ 59 5
* 17 24540
+ 69 17
* 112 24542
= 24543 238
* 17 6
= 1 24545
mulS 5 1
law 24547
refl 24498
law 24549
subst 24546 24498 24540 24548 24550
refl 24541
law 24552
subst 24544 24540 24498 24551 24553
= 1 24543
+ 69 1
* 112 24556
+ 21845 238
= 24557 24558
spec 14578 59 14579
spec 24559 5 24560
subst 24555 24541 24537 24561 24553
subst 24539 24541 24499 24554 24562
= 24535 20905
refl 24533
law 24565
subst 24564 82 83 1367 24566
subst 24536 24537 24499 24563 24567
mulS 69 1
law 24569
subst 24532 24533 24499 24568 24570
intro 24571
gen 24572
mp 24502 24530 24573
gen 24574
gen 24575
mp 87 24496 24576
intro 24577
+ 112 17
* 24579 5
= 24580 1
* 1 18
* 5 24579
= 24583 1
+ 20520 64
+ 19175 19198
= 24586 1
+ 70 64
+ 148 19198
+ 148 1
= 24589 24590
spec 66 1 1367
spec 65 5 24592
refl 24588
law 24594
subst 24591 64 59 24593 24595
+ 1 19198
= 24586 24597
spec 65 17 24592
refl 24585
law 24600
subst 24598 20520 70 24599 24601
subst 24587 24588 77 24596 24602
* 5 113
+ 19175 59
= 24604 24605
spec 73 17 18619
spec 24606 5 24607
subst 24584 24585 77 24603 24608
* 24579 1
* 1 24579
= 24610 24611
spec 66 18 1367
spec 24612 1 24613
subst 24581 24582 77 24609 24614
gen 24615
gen 24616
gen 24617
mp 81 24578 24618
intro 24619
* 17 23706
* 17 193
+ 69 24622
= 24621 24623
imp 72 24624
all 24625
* 5 2017
+ 59 24510
= 24627 24628
ind 72
* 17 21125
= 24631 1
= 69 1
+ 59 0
+ 69 0
= 24635 24556
refl 24634
law 24637
subst 24636 0 24510 24525 24638
= 1 24635
add0 59
law 24641
subst 24640 24634 59 24642 24638
subst 24633 24634 24628 24639 24643
= 24631 70
refl 24627
law 24646
subst 24645 2017 1 21159 24647
subst 24632 59 24628 24644 24648
mp 24629 24630 24649
* 112 23720
= 24651 1
* 17 9
s 18
* 112 24654
= 24655 1
+ 68 17
* 112 18
+ 24658 112
= 24659 1
+ 71 17
+ 348 148
+ 24662 112
= 24663 1
+ 70 17
+ 69 24665
+ 148 112
+ 348 24667
+ 348 1
= 24668 24669
* 112 6
= 1 24671
mulS 17 1
law 24673
refl 24622
law 24675
subst 24672 24622 24665 24674 24676
refl 24666
law 24678
subst 24670 24665 24622 24677 24679
+ 24662 1
+ 348 24590
= 24681 24682
+ 3869 5
+ 24684 1
+ 3869 8
= 24685 24686
all 24687
spec 23 69 1367
spec 24688 70 24689
spec 24683 17 24690
subst 24664 24666 24623 24680 24691
= 24659 16204
refl 24657
law 24694
subst 24693 68 71 1367 24695
subst 24660 24661 24623 24692 24696
mulS 17 8
law 24698
subst 24656 24657 24623 24697 24699
= 24651 238
addS 5 1
law 24702
refl 24621
law 24704
subst 24701 23706 9 24703 24705
subst 24652 24653 24623 24700 24706
intro 24707
gen 24708
mp 24626 24650 24709
gen 24710
gen 24711
mp 75 24620 24712
intro 24713
= 24498 22707
imp 65 24715
all 24716
= 24504 48
ind 65
= 24510 1
* 0 5
= 1 24721
spec 49 1 1367
refl 48
law 24724
subst 24722 48 0 24723 24725
subst 24720 0 48 24726 24515
mp 24718 24719 24727
= 24545 1
= 24542 1
+ 64 5
* 6 17
= 1 24732
spec 62 1 1367
spec 61 5 24734
refl 22707
law 24736
subst 24733 22707 24731 24735 24737
= 24542 42
refl 24540
law 24740
subst 24739 59 64 1367 24741
subst 24730 24731 22707 24738 24742
subst 24729 24540 22707 24743 24548
intro 24744
gen 24745
mp 24717 24728 24746
gen 24747
mp 67 24714 24748
intro 24749
* 6 193
+ 24498 193
= 24751 24752
imp 61 24753
all 24754
+ 24504 0
= 22830 24756
ind 61
= 22834 1
+ 24510 0
= 1 24760
add0 24504
law 24762
refl 24756
law 24764
subst 24761 24756 24504 24763 24765
subst 22681 24504 24756 24766 24518
subst 24759 0 24756 24767 22838
mp 24757 24758 24768
* 168 6
= 24770 1
+ 21380 168
= 24772 1
+ 60 6
+ 69 5
+ 24775 168
= 24776 1
+ 60 5
s 24778
+ 24775 17
s 24780
= 24781 1
+ 24540 1
s 24783
+ 24542 5
s 24785
= 24786 1
+ 24540 193
+ 24542 6
= 24789 23708
refl 24788
law 24791
subst 24790 24540 24498 24551 24792
= 1 24789
addS 24540 1
law 24795
subst 24794 24788 24784 24796 24792
subst 24787 24788 24752 24793 24797
= 24781 193
+ 24775 1
+ 24556 5
= 24800 24801
+ 445 1
+ 24669 5
= 24803 24804
all 24805
spec 29 59 1367
spec 24806 1 24807
spec 24802 5 24808
refl 24779
law 24810
subst 24799 24778 24783 24809 24811
subst 24782 24784 24752 24798 24812
addS 60 5
law 24814
subst 24777 24779 24752 24813 24815
= 24772 23712
subst 24817 58 60 1367 22962
subst 24773 24774 24752 24816 24818
mulS 6 1
law 24820
subst 24771 22960 24752 24819 24821
intro 24822
gen 24823
mp 24755 24769 24824
gen 24825
mp 63 24750 24826
intro 24827
* 51 193
= 24829 193
imp 56 24830
all 24831
* 51 0
= 24833 0
ind 56
mul0 51
law 24836
mp 24834 24835 24837
* 51 6
= 24839 1
+ 55 51
+ 1979 51
= 24842 1
+ 55 0
s 24844
+ 1979 0
s 24846
= 24847 1
s 55
= 5518 193
refl 24849
law 24851
subst 24850 55 1 1367 24852
= 24847 193
add0 55
law 24855
refl 24845
law 24857
subst 24854 24844 55 24856 24858
subst 24848 24849 193 24853 24859
addS 55 0
law 24861
subst 24843 24845 193 24860 24862
mulS 51 1
law 24864
subst 24840 24841 193 24863 24865
intro 24866
gen 24867
mp 24832 24838 24868
mp 57 24828 24869
intro 24870
= 18566 1
+ 24504 1
+ 24510 5
= 24874 1
= 24874 13
refl 24873
law 24877
subst 24876 24504 0 24515 24878
subst 24875 2 1 24484 24879
mulS 1 0
law 24881
subst 24872 24873 1 24880 24882
gen 24883
mp 54 24871 24884
intro 24885
* 0 193
= 24887 0
imp 49 24888
all 24889
* 0 0
= 24891 0
ind 49
mul0 0
law 24894
mp 24892 24893 24895
* 0 6
= 24897 1
+ 48 0
+ 24721 0
= 24900 1
add0 48
law 24902
subst 24901 48 0 1367 24903
mulS 0 1
law 24905
subst 24898 24899 0 24904 24906
intro 24907
gen 24908
mp 24890 24896 24909
mp 50 24886 24910
intro 24911
= 113 25
imp 24913 17311
= 128 8
= 127 5
imp 24915 24916
all 24917
spec 40 17 1367
spec 24918 5 24919
spec 24914 1 24920
= 135 1
= 23768 1
spec 14 5 21152
subst 24923 13 8 24924 1367
subst 24922 42 8 24925 23804
mp 36 24921 24926
intro 24927
gen 24928
gen 24929
gen 24930
mp 47 24912 24931
intro 24932
+ 17 193
= 24934 23706
imp 24935 37
imp 38 24936
all 24937
= 21125 2017
imp 24939 104
ind 38
subst 24464 2017 1 21159 1367
subst 7692 21125 1 24942 23725
intro 24943
mp 24940 24941 24944
= 23763 9
inj 25 8
law 24947
+ 112 6
= 24949 1
subst 24950 23706 9 24703 1367
= 1 24949
addS 17 1
law 24953
refl 24934
law 24955
subst 24952 24934 23763 24954 24956
subst 23766 24934 9 24951 24957
mp 24946 24948 24958
mp 36 1367 24959
intro 24960
intro 24961
gen 24962
mp 24938 24945 24963
gen 24964
gen 24965
mp 41 24933 24966
intro 24967
+ 112 18
= 24969 1
+ 24579 5
= 24971 1
+ 18524 1
+ 17 112
+ 24974 1
= 24975 19243
spec 18472 17 18473
spec 24976 1 24977
= 24971 13
spec 16205 5 16206
refl 19
law 24981
subst 24979 18 18524 24980 24982
subst 24972 24973 31 24978 24983
= 1 24971
+ 24579 1
= 24986 19242
spec 19267 5 19268
spec 24987 1 24988
subst 24985 19 20 24989 24982
subst 24970 19 31 24984 24990
gen 24991
gen 24992
gen 24993
mp 35 24968 24994
intro 24995
+ 17 13
+ 135 17
= 1 24998
spec 19267 1 19268
spec 18471 5 25000
refl 26
law 25002
subst 24999 26 24997 25001 25003
= 24969 113
refl 20
law 25006
subst 25005 8 13 18771 25007
subst 24970 24997 26 25004 25008
subst 24972 20 26 25009 24989
gen 25010
gen 25011
gen 25012
mp 30 24996 25013
intro 25014
+ 18 193
+ 17 23706
= 25016 25017
imp 21 25018
all 25019
+ 8 0
+ 5 2017
= 25021 25022
ind 21
+ 18 0
= 25025 1
= 18 25
= 1 21125
refl 2017
law 25029
subst 25028 2017 1 21159 25030
refl 8
law 25032
subst 25027 1 2017 25031 25033
add0 8
law 25035
subst 25026 8 25022 25034 25036
mp 25023 25024 25037
+ 24579 6
= 25039 1
s 19
s 24971
= 25042 1
s 20
s 24969
= 25045 1
+ 17 9
+ 112 24654
= 25048 113
= 1 23720
subst 25050 23706 9 24703 23736
refl 25047
law 25052
subst 25049 9 23706 25051 25053
= 1 25048
addS 17 8
law 25056
subst 25055 25047 25044 25057 25053
subst 25046 25047 25017 25054 25058
= 25042 193
refl 25041
law 25061
subst 25060 19 20 1367 25062
subst 25043 25044 25017 25059 25063
addS 18 1
law 25065
subst 25040 25041 25017 25064 25066
intro 25067
gen 25068
mp 25020 25038 25069
gen 25070
gen 25071
mp 24 25015 25072
intro 25073
= 23706 21095
imp 14 25075
all 25076
= 2017 2
ind 14
+ 0 5
= 1 25080
refl 2
law 25082
subst 25081 2 1 24484 25083
subst 24462 1 2 25084 21159
mp 25078 25079 25085
= 24654 1
s 13
= 1 21098
spec 11 1 1367
spec 10 5 25090
subst 25089 21095 25088 25091 21171
= 24654 193
refl 9
law 25094
subst 25093 8 13 1367 25095
subst 25087 25088 21095 25092 25096
subst 23721 9 21095 25097 24703
intro 25098
gen 25099
mp 25077 25086 25100
gen 25101
mp 16 25074 25102
intro 25103
+ 6 193
s 23706
= 25105 25106
imp 10 25107
all 25108
+ 193 0
= 25110 21156
ind 10
+ 6 0
= 25113 1
subst 23657 1 2017 25031 23682
add0 193
law 25116
subst 25114 193 21156 25115 25117
mp 25111 25112 25118
+ 168 6
= 25120 1
s 7
s 21101
= 25123 1
s 9
s 24654
= 25126 193
refl 25125
law 25128
subst 25127 9 23706 25051 25129
= 25123 193
refl 25122
law 25132
subst 25131 7 9 1367 25133
subst 25124 25125 25106 25130 25134
addS 6 1
law 25136
subst 25121 25122 25106 25135 25137
intro 25138
gen 25139
mp 25109 25119 25140
gen 25141
mp 12 25104 25142
intro 25143
+ 0 193
= 25145 193
imp 3 25146
all 25147
+ 0 0
= 25149 0
ind 3
add0 0
law 25152
mp 25150 25151 25153
+ 0 6
= 25155 1
s 2
s 25080
= 25158 193
refl 25157
law 25160
subst 25159 2 1 1367 25161
addS 0 1
law 25163
subst 25156 25157 193 25162 25164
intro 25165
gen 25166
mp 25148 25154 25167
mp 4 25144 25168"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n10) = (Nat.succ ((Nat.succ 0) * n2))) → False)) → False) → (((∀ n10 : Nat, ((n1 = ((n10 * (Nat.succ ((Nat.succ 0) * n2))) + (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n10 : Nat, ((n3 = ((n10 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) + n10) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n10) + n17) = n0) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n11) + n17) = (Nat.succ ((Nat.succ n10) * n2))) → False)) → False) → (((∀ n17 : Nat, ((n1 = ((n17 * (Nat.succ ((Nat.succ n10) * n2))) + n11)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ n10) * n4))) → False)) → False) → (((∀ n17 : Nat, ((n3 = ((n17 * (Nat.succ ((Nat.succ n10) * n4))) + n12)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n10) * n6))) → False)) → False) → (((∀ n17 : Nat, ((n5 = ((n17 * (Nat.succ ((Nat.succ n10) * n6))) + n13)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n2))) → False)) → False) → (((∀ n17 : Nat, ((n1 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n2))) + n14)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n4))) → False)) → False) → (((∀ n17 : Nat, ((n3 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n4))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n6))) → False)) → False) → (((∀ n17 : Nat, ((n5 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n6))) + n16)) → False)) → False) → False)) → False) → (((n14 = ((n11 * n11) + ((Nat.succ (Nat.succ (Nat.succ 0))) * (n12 * n12)))) → ((((n15 = ((Nat.succ (Nat.succ 0)) * (n11 * n12))) → (((n16 + (Nat.succ (Nat.succ 0))) = (n13 * n13)) → False)) → False) → False)) → False))))))))))))))) → (((((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n0) * n2))) → False)) → False) → (((∀ n10 : Nat, ((n1 = ((n10 * (Nat.succ ((Nat.succ n0) * n2))) + n7)) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n10 : Nat, ((n3 = ((n10 * (Nat.succ ((Nat.succ n0) * n4))) + n8)) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n0) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n0) * n6))) + n9)) → False)) → False) → False)) → False) → (((((n7 * n7) = ((Nat.succ 0) + ((Nat.succ (Nat.succ (Nat.succ 0))) * (n8 * n8)))) → ((n9 = ((Nat.succ (Nat.succ 0)) * n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n10) = (Nat.succ ((Nat.succ 0) * n2)))) ∧ (∃ n10 : Nat, (n1 = ((n10 * (Nat.succ ((Nat.succ 0) * n2))) + (Nat.succ (Nat.succ 0)))))) ∧ (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n10 : Nat, (n3 = ((n10 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ (((∃ n10 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) + n10) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n10) + n17) = n0)) → (((∃ n17 : Nat, (((Nat.succ n11) + n17) = (Nat.succ ((Nat.succ n10) * n2)))) ∧ (∃ n17 : Nat, (n1 = ((n17 * (Nat.succ ((Nat.succ n10) * n2))) + n11)))) → (((∃ n17 : Nat, (((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ n10) * n4)))) ∧ (∃ n17 : Nat, (n3 = ((n17 * (Nat.succ ((Nat.succ n10) * n4))) + n12)))) → (((∃ n17 : Nat, (((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n10) * n6)))) ∧ (∃ n17 : Nat, (n5 = ((n17 * (Nat.succ ((Nat.succ n10) * n6))) + n13)))) → (((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n2)))) ∧ (∃ n17 : Nat, (n1 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n2))) + n14)))) → (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n4)))) ∧ (∃ n17 : Nat, (n3 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n4))) + n15)))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n6)))) ∧ (∃ n17 : Nat, (n5 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n6))) + n16)))) → ((n14 = ((n11 * n11) + ((Nat.succ (Nat.succ (Nat.succ 0))) * (n12 * n12)))) ∧ ((n15 = ((Nat.succ (Nat.succ 0)) * (n11 * n12))) ∧ ((n16 + (Nat.succ (Nat.succ 0))) = (n13 * n13)))))))))))))))))) ∧ (((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n0) * n2)))) ∧ (∃ n10 : Nat, (n1 = ((n10 * (Nat.succ ((Nat.succ n0) * n2))) + n7)))) ∧ (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n10 : Nat, (n3 = ((n10 * (Nat.succ ((Nat.succ n0) * n4))) + n8)))) ∧ (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n0) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n0) * n6))) + n9)))) ∧ (((n7 * n7) = ((Nat.succ 0) + ((Nat.succ (Nat.succ (Nat.succ 0))) * (n8 * n8)))) ∧ (n9 = ((Nat.succ (Nat.succ 0)) * n7)))))))))))))))))))) :=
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
