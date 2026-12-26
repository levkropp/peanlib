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
v n3
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n4
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
+ 1 3
v n1
* 1 24
s 25
= 23 26
imp 27 9
all 28
imp 29 9
v n2
* 3 26
+ 32 0
= 31 33
imp 34 9
all 35
imp 36 9
imp 37 9
imp 30 38
imp 39 9
v n5
s 41
+ 42 3
v n12
= 43 44
imp 45 9
all 46
imp 47 9
s 13
+ 49 3
v n8
* 42 51
s 52
= 50 53
imp 54 9
all 55
imp 56 9
v n9
* 3 53
+ 59 13
= 58 60
imp 61 9
all 62
imp 63 9
imp 64 9
imp 57 65
imp 66 9
s 5
+ 68 3
v n6
* 42 70
s 71
= 69 72
imp 73 9
all 74
imp 75 9
v n7
* 3 72
+ 78 5
= 77 79
imp 80 9
all 81
imp 82 9
imp 83 9
imp 76 84
imp 85 9
s 31
+ 87 3
s 42
* 89 51
s 90
= 88 91
imp 92 9
all 93
imp 94 9
* 3 91
+ 96 31
= 58 97
imp 98 9
all 99
imp 100 9
imp 101 9
imp 95 102
imp 103 9
s 24
+ 105 3
* 89 70
s 107
= 106 108
imp 109 9
all 110
imp 111 9
* 3 108
+ 113 24
= 77 114
imp 115 9
all 116
imp 117 9
imp 118 9
imp 112 119
imp 120 9
v n13
= 88 122
imp 123 9
all 124
imp 125 9
= 106 122
imp 127 9
all 128
imp 129 9
imp 130 9
imp 126 131
imp 132 9
* 2 41
s 2
* 135 1
* 136 13
+ 134 137
v n14
* 139 24
+ 138 140
* 139 3
+ 5 142
= 141 143
imp 144 9
all 145
imp 146 9
imp 147 9
all 148
imp 149 9
* 1 41
* 2 13
+ 151 152
+ 153 140
+ 31 142
= 154 155
imp 156 9
all 157
imp 158 9
imp 159 9
all 160
imp 161 9
imp 162 9
imp 150 163
imp 164 9
imp 165 9
imp 133 166
imp 167 9
imp 121 168
imp 104 169
imp 86 170
imp 67 171
imp 48 172
all 173
all 174
all 175
all 176
all 177
s 70
+ 179 3
s 77
* 181 5
s 182
= 180 183
imp 184 9
all 185
imp 186 9
* 3 183
+ 188 70
= 13 189
imp 190 9
all 191
imp 192 9
imp 193 9
imp 187 194
imp 195 9
* 181 24
s 197
= 43 198
imp 199 9
all 200
imp 201 9
* 3 198
+ 203 41
= 31 204
imp 205 9
all 206
imp 207 9
imp 208 9
imp 202 209
imp 210 9
imp 211 9
imp 196 212
imp 213 9
imp 214 9
imp 178 215
imp 216 9
imp 217 9
imp 40 218
imp 219 9
imp 220 9
imp 22 221
imp 222 9
imp 223 9
all 224
imp 225 9
imp 226 9
all 227
imp 228 9
imp 229 9
all 230
imp 231 9
imp 232 9
all 233
imp 234 9
* 135 13
+ 134 236
+ 237 140
= 238 143
imp 239 9
all 240
imp 241 9
imp 242 9
all 243
imp 244 9
+ 41 152
+ 246 140
= 247 155
imp 248 9
all 249
imp 250 9
imp 251 9
all 252
imp 253 9
imp 254 9
imp 245 255
imp 256 9
imp 257 9
imp 133 258
imp 259 9
imp 121 260
imp 104 261
imp 86 262
imp 67 263
imp 48 264
all 265
all 266
all 267
all 268
all 269
imp 270 215
imp 271 9
imp 272 9
imp 40 273
imp 274 9
imp 275 9
imp 22 276
imp 277 9
imp 278 9
all 279
imp 280 9
imp 281 9
all 282
imp 283 9
imp 284 9
all 285
imp 286 9
imp 287 9
all 288
imp 289 9
imp 235 290
all 291
all 292
all 293
all 294"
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
* 39 1
= 40 1
all 41
* 6 1
* 5 1
+ 44 1
= 43 45
all 46
all 47
* 1 5
= 44 49
all 50
all 51
* 17 8
* 17 5
* 17 1
+ 54 55
= 53 56
all 57
all 58
all 59
* 18 1
+ 55 44
= 61 62
all 63
all 64
all 65
s 39
+ 67 1
v n3
* 39 69
s 70
= 68 71
bot
imp 72 73
all 74
imp 75 73
v n4
* 1 71
+ 78 39
= 77 79
imp 80 73
all 81
imp 82 73
imp 83 73
imp 76 84
imp 85 73
+ 39 1
* 39 5
s 88
= 87 89
imp 90 73
all 91
imp 92 73
* 1 89
+ 94 0
= 17 95
imp 96 73
all 97
imp 98 73
imp 99 73
imp 93 100
imp 101 73
v n5
s 103
+ 104 1
v n12
= 105 106
imp 107 73
all 108
imp 109 73
s 77
+ 111 1
v n8
* 104 113
s 114
= 112 115
imp 116 73
all 117
imp 118 73
v n9
* 1 115
+ 121 77
= 120 122
imp 123 73
all 124
imp 125 73
imp 126 73
imp 119 127
imp 128 73
s 69
+ 130 1
v n6
* 104 132
s 133
= 131 134
imp 135 73
all 136
imp 137 73
v n7
* 1 134
+ 140 69
= 139 141
imp 142 73
all 143
imp 144 73
imp 145 73
imp 138 146
imp 147 73
s 17
+ 149 1
s 104
* 151 113
s 152
= 150 153
imp 154 73
all 155
imp 156 73
* 1 153
+ 158 17
= 120 159
imp 160 73
all 161
imp 162 73
imp 163 73
imp 157 164
imp 165 73
* 151 132
s 167
= 7 168
imp 169 73
all 170
imp 171 73
* 1 168
+ 173 5
= 139 174
imp 175 73
all 176
imp 177 73
imp 178 73
imp 172 179
imp 180 73
v n13
= 150 182
imp 183 73
all 184
imp 185 73
= 7 182
imp 187 73
all 188
imp 189 73
imp 190 73
imp 186 191
imp 192 73
* 67 103
s 67
* 195 39
* 196 77
+ 194 197
v n14
* 199 5
+ 198 200
* 199 1
+ 69 202
= 201 203
imp 204 73
all 205
imp 206 73
imp 207 73
all 208
imp 209 73
* 39 103
* 67 77
+ 211 212
+ 213 200
+ 17 202
= 214 215
imp 216 73
all 217
imp 218 73
imp 219 73
all 220
imp 221 73
imp 222 73
imp 210 223
imp 224 73
imp 225 73
imp 193 226
imp 227 73
imp 181 228
imp 166 229
imp 148 230
imp 129 231
imp 110 232
all 233
all 234
all 235
all 236
all 237
s 132
+ 239 1
s 139
* 241 69
s 242
= 240 243
imp 244 73
all 245
imp 246 73
* 1 243
+ 248 132
= 77 249
imp 250 73
all 251
imp 252 73
imp 253 73
imp 247 254
imp 255 73
* 241 5
s 257
= 105 258
imp 259 73
all 260
imp 261 73
* 1 258
+ 263 103
= 17 264
imp 265 73
all 266
imp 267 73
imp 268 73
imp 262 269
imp 270 73
imp 271 73
imp 256 272
imp 273 73
imp 274 73
imp 238 275
imp 276 73
imp 277 73
imp 102 278
imp 279 73
imp 280 73
imp 86 281
imp 282 73
imp 283 73
all 284
imp 285 73
imp 286 73
all 287
imp 288 73
imp 289 73
all 290
imp 291 73
imp 292 73
all 293
hyp
= 105 182
imp 296 73
all 297
imp 298 73
= 150 199
imp 300 73
all 301
imp 302 73
= 7 199
imp 304 73
all 305
imp 306 73
imp 307 73
imp 303 308
imp 309 73
* 195 77
+ 194 311
v n15
* 313 5
+ 312 314
* 313 1
+ 69 316
= 315 317
imp 318 73
all 319
imp 320 73
imp 321 73
all 322
imp 323 73
+ 103 212
+ 325 314
+ 17 316
= 326 327
imp 328 73
all 329
imp 330 73
imp 331 73
all 332
imp 333 73
imp 334 73
imp 324 335
imp 336 73
imp 337 73
imp 310 338
imp 339 73
imp 181 340
imp 166 341
imp 148 342
imp 129 343
imp 299 344
all 345
all 346
all 347
all 348
all 349
+ 241 1
s 113
* 352 69
s 353
= 351 354
imp 355 73
all 356
imp 357 73
* 1 354
+ 359 139
= 77 360
imp 361 73
all 362
imp 363 73
imp 364 73
imp 358 365
imp 366 73
* 352 5
s 368
= 240 369
imp 370 73
all 371
imp 372 73
* 1 369
+ 374 132
= 17 375
imp 376 73
all 377
imp 378 73
imp 379 73
imp 373 380
imp 381 73
imp 382 73
imp 367 383
imp 384 73
imp 385 73
imp 350 386
imp 387 73
imp 388 73
imp 102 389
imp 390 73
imp 391 73
imp 86 392
imp 393 73
imp 394 73
all 395
imp 396 73
imp 397 73
all 398
imp 399 73
imp 400 73
all 401
imp 402 73
imp 403 73
all 404
imp 405 73
= 105 199
imp 407 73
all 408
imp 409 73
= 150 313
imp 411 73
all 412
imp 413 73
= 7 313
imp 415 73
all 416
imp 417 73
imp 418 73
imp 414 419
imp 420 73
v n16
* 422 5
+ 312 423
* 422 1
+ 69 425
= 424 426
imp 427 73
all 428
imp 429 73
imp 430 73
all 431
imp 432 73
+ 325 423
+ 17 425
= 434 435
imp 436 73
all 437
imp 438 73
imp 439 73
all 440
imp 441 73
imp 442 73
imp 433 443
imp 444 73
imp 445 73
imp 421 446
imp 447 73
imp 181 448
imp 166 449
imp 148 450
imp 129 451
imp 410 452
all 453
all 454
all 455
all 456
all 457
+ 352 1
s 120
* 460 69
s 461
= 459 462
imp 463 73
all 464
imp 465 73
* 1 462
+ 467 113
= 77 468
imp 469 73
all 470
imp 471 73
imp 472 73
imp 466 473
imp 474 73
* 460 5
s 476
= 351 477
imp 478 73
all 479
imp 480 73
* 1 477
+ 482 139
= 17 483
imp 484 73
all 485
imp 486 73
imp 487 73
imp 481 488
imp 489 73
imp 490 73
imp 475 491
imp 492 73
imp 493 73
imp 458 494
imp 495 73
imp 496 73
imp 102 497
imp 498 73
imp 499 73
imp 86 500
imp 501 73
imp 502 73
all 503
imp 504 73
imp 505 73
all 506
imp 507 73
imp 508 73
all 509
imp 510 73
imp 511 73
all 512
imp 513 73
= 105 313
imp 515 73
all 516
imp 517 73
= 150 422
imp 519 73
all 520
imp 521 73
= 7 422
imp 523 73
all 524
imp 525 73
imp 526 73
imp 522 527
imp 528 73
v n17
* 530 5
+ 312 531
* 530 1
+ 69 533
= 532 534
imp 535 73
all 536
imp 537 73
imp 538 73
all 539
imp 540 73
+ 325 531
+ 17 533
= 542 543
imp 544 73
all 545
imp 546 73
imp 547 73
all 548
imp 549 73
imp 550 73
imp 541 551
imp 552 73
imp 553 73
imp 529 554
imp 555 73
imp 181 556
imp 166 557
imp 148 558
imp 129 559
imp 518 560
all 561
all 562
all 563
all 564
all 565
+ 460 1
v n10
s 568
* 569 69
s 570
= 567 571
imp 572 73
all 573
imp 574 73
* 1 571
+ 576 120
= 77 577
imp 578 73
all 579
imp 580 73
imp 581 73
imp 575 582
imp 583 73
* 569 5
s 585
= 459 586
imp 587 73
all 588
imp 589 73
* 1 586
+ 591 113
= 17 592
imp 593 73
all 594
imp 595 73
imp 596 73
imp 590 597
imp 598 73
imp 599 73
imp 584 600
imp 601 73
imp 602 73
imp 566 603
imp 604 73
imp 605 73
imp 102 606
imp 607 73
imp 608 73
imp 86 609
imp 610 73
imp 611 73
all 612
imp 613 73
imp 614 73
all 615
imp 616 73
imp 617 73
all 618
imp 619 73
imp 620 73
all 621
imp 622 73
= 105 422
imp 624 73
all 625
imp 626 73
= 150 530
imp 628 73
all 629
imp 630 73
= 7 530
imp 632 73
all 633
imp 634 73
imp 635 73
imp 631 636
imp 637 73
v n18
* 639 5
+ 312 640
* 639 1
+ 69 642
= 641 643
imp 644 73
all 645
imp 646 73
imp 647 73
all 648
imp 649 73
+ 325 640
+ 17 642
= 651 652
imp 653 73
all 654
imp 655 73
imp 656 73
all 657
imp 658 73
imp 659 73
imp 650 660
imp 661 73
imp 662 73
imp 638 663
imp 664 73
imp 181 665
imp 166 666
imp 148 667
imp 129 668
imp 627 669
all 670
all 671
all 672
all 673
all 674
+ 569 1
v n11
s 677
* 678 69
s 679
= 676 680
imp 681 73
all 682
imp 683 73
* 1 680
+ 685 568
= 77 686
imp 687 73
all 688
imp 689 73
imp 690 73
imp 684 691
imp 692 73
* 678 5
s 694
= 567 695
imp 696 73
all 697
imp 698 73
* 1 695
+ 700 120
= 17 701
imp 702 73
all 703
imp 704 73
imp 705 73
imp 699 706
imp 707 73
imp 708 73
imp 693 709
imp 710 73
imp 711 73
imp 675 712
imp 713 73
imp 714 73
imp 102 715
imp 716 73
imp 717 73
imp 86 718
imp 719 73
imp 720 73
all 721
imp 722 73
imp 723 73
all 724
imp 725 73
imp 726 73
all 727
imp 728 73
imp 729 73
all 730
imp 731 73
= 139 79
imp 733 73
all 734
imp 735 73
imp 736 73
imp 76 737
imp 738 73
= 106 122
imp 740 73
all 741
imp 742 73
imp 743 73
imp 119 744
imp 745 73
= 106 159
imp 747 73
all 748
imp 749 73
imp 750 73
imp 157 751
imp 752 73
imp 753 557
imp 148 754
imp 746 755
imp 518 756
all 757
all 758
all 759
all 760
all 761
= 139 577
imp 763 73
all 764
imp 765 73
imp 766 73
imp 575 767
imp 768 73
imp 769 600
imp 770 73
imp 771 73
imp 762 772
imp 773 73
imp 774 73
imp 102 775
imp 776 73
imp 777 73
imp 739 778
imp 779 73
imp 780 73
all 781
imp 782 73
imp 783 73
all 784
imp 785 73
imp 786 73
all 787
imp 788 73
spec 730 69 295
s 211
= 68 791
imp 792 73
all 793
imp 794 73
* 1 791
+ 796 39
= 132 797
imp 798 73
all 799
imp 800 73
imp 801 73
imp 795 802
imp 803 73
* 104 568
s 805
= 112 806
imp 807 73
all 808
imp 809 73
* 1 806
+ 811 77
= 677 812
imp 813 73
all 814
imp 815 73
imp 816 73
imp 810 817
imp 818 73
* 151 568
s 820
= 150 821
imp 822 73
all 823
imp 824 73
* 1 821
+ 826 17
= 677 827
imp 828 73
all 829
imp 830 73
imp 831 73
imp 825 832
imp 833 73
imp 834 449
imp 148 835
imp 819 836
imp 410 837
all 838
all 839
all 840
all 841
all 842
* 460 103
s 844
= 459 845
imp 846 73
all 847
imp 848 73
* 1 845
+ 850 113
= 132 851
imp 852 73
all 853
imp 854 73
imp 855 73
imp 849 856
imp 857 73
imp 858 491
imp 859 73
imp 860 73
imp 843 861
imp 862 73
imp 863 73
imp 102 864
imp 865 73
imp 866 73
imp 804 867
imp 868 73
imp 869 73
all 870
imp 871 73
imp 872 73
all 873
imp 874 73
spec 787 17 295
* 39 77
s 877
= 68 878
imp 879 73
all 880
imp 881 73
* 1 878
+ 883 39
= 103 884
imp 885 73
all 886
imp 887 73
imp 888 73
imp 882 889
imp 890 73
= 69 95
imp 892 73
all 893
imp 894 73
imp 895 73
imp 93 896
imp 897 73
* 104 120
s 899
= 112 900
imp 901 73
all 902
imp 903 73
* 1 900
+ 905 77
= 568 906
imp 907 73
all 908
imp 909 73
imp 910 73
imp 904 911
imp 912 73
= 113 141
imp 914 73
all 915
imp 916 73
imp 917 73
imp 138 918
imp 919 73
* 151 120
s 921
= 150 922
imp 923 73
all 924
imp 925 73
* 1 922
+ 927 17
= 568 928
imp 929 73
all 930
imp 931 73
imp 932 73
imp 926 933
imp 934 73
= 113 174
imp 936 73
all 937
imp 938 73
imp 939 73
imp 172 940
imp 941 73
imp 942 340
imp 935 943
imp 920 944
imp 913 945
imp 299 946
all 947
all 948
all 949
all 950
all 951
* 352 77
s 953
= 351 954
imp 955 73
all 956
imp 957 73
* 1 954
+ 959 139
= 103 960
imp 961 73
all 962
imp 963 73
imp 964 73
imp 958 965
imp 966 73
= 69 375
imp 968 73
all 969
imp 970 73
imp 971 73
imp 373 972
imp 973 73
imp 974 73
imp 967 975
imp 976 73
imp 977 73
imp 952 978
imp 979 73
imp 980 73
imp 898 981
imp 982 73
imp 983 73
imp 891 984
imp 985 73
imp 986 73
all 987
imp 988 73
spec 873 5 295
+ 312 200
= 991 203
imp 992 73
all 993
imp 994 73
imp 995 73
all 996
imp 997 73
+ 325 200
= 999 215
imp 1000 73
all 1001
imp 1002 73
imp 1003 73
all 1004
imp 1005 73
imp 1006 73
imp 998 1007
imp 1008 73
imp 1009 73
imp 193 1010
imp 1011 73
imp 181 1012
imp 166 1013
imp 148 1014
imp 129 1015
imp 110 1016
all 1017
all 1018
all 1019
all 1020
all 1021
imp 1022 275
imp 1023 73
imp 1024 73
imp 102 1025
imp 1026 73
imp 1027 73
imp 86 1028
imp 1029 73
spec 987 1 295
mp 86 295 295
mp 102 295 295
mp 193 295 295
* 67 132
* 195 103
+ 1035 1036
+ 1037 314
= 1038 327
imp 1039 73
all 1040
imp 1041 73
imp 1042 73
all 1043
imp 1044 73
refl 5
law 1046
+ 17 314
+ 77 316
= 1048 1049
imp 1050 73
all 1051
imp 1052 73
imp 1053 73
all 1054
imp 1055 73
* 67 69
* 196 17
+ 1057 1058
* 195 17
+ 1057 1060
* 196 69
+ 212 1062
= 1063 1
+ 69 69
+ 17 1065
+ 17 1066
+ 17 1067
* 195 69
+ 212 1069
= 1 1070
= 1070 1
+ 17 17
+ 17 1073
+ 1065 1074
+ 77 77
+ 69 1065
+ 1076 1077
= 1078 1
+ 17 69
+ 17 1080
+ 17 1081
+ 69 1082
+ 69 77
+ 69 1084
+ 69 1085
+ 77 1086
= 1087 1
+ 69 1081
+ 17 1089
+ 77 1085
+ 69 1091
+ 69 1
= 1092 1093
= 1091 1
+ 69 1080
+ 17 1096
+ 77 1084
+ 69 1098
= 1099 1093
+ 77 1093
+ 77 1
+ 69 1102
= 1101 1103
+ 103 8
+ 103 1
+ 5 1106
= 1105 1107
all 1108
spec 34 69 295
spec 1109 17 1110
spec 1104 69 1111
refl 1097
law 1113
subst 1100 1096 1066 1112 1114
spec 1104 1080 1111
subst 1095 1097 1067 1115 1116
refl 1090
law 1118
subst 1094 1089 1067 1117 1119
spec 1104 1081 1111
subst 1088 1090 1068 1120 1121
+ 69 1074
+ 69 1123
+ 77 1077
+ 77 1125
= 1126 1102
= 1125 1
+ 69 1073
+ 17 1129
+ 77 1065
+ 69 1131
= 1132 1093
= 1131 1
+ 69 17
+ 17 1135
+ 77 69
+ 69 1137
= 1138 1093
+ 1 77
= 1102 1140
spec 15 69 295
spec 1141 17 1142
refl 1136
law 1144
subst 1139 1135 1080 1143 1145
spec 1104 17 1111
subst 1134 1136 1081 1146 1147
refl 1130
law 1149
subst 1133 1129 1081 1148 1150
spec 1104 1073 1111
subst 1128 1130 1082 1151 1152
refl 1124
law 1154
subst 1127 1123 1082 1153 1155
+ 1076 1
+ 77 1102
= 1157 1158
+ 103 5
+ 1160 1
= 1161 1105
all 1162
spec 23 69 295
spec 1163 69 1164
spec 1159 1074 1165
subst 1079 1124 1083 1156 1166
subst 1079 1083 1068 1122 1167
+ 1065 1060
+ 1076 1069
= 1170 1157
= 1069 1
+ 39 39
+ 39 1173
* 1174 17
* 1174 69
= 1176 1
* 39 17
* 1173 17
+ 1178 1179
* 1173 69
+ 70 1181
= 1182 1
+ 17 1179
+ 69 1181
= 1185 1093
= 1181 1
+ 1178 1178
+ 70 70
= 1189 1
+ 17 1178
+ 69 70
= 1192 1093
spec 41 17 295
refl 1191
law 1195
subst 1193 1178 17 1194 1196
+ 1 70
= 1189 1198
refl 1188
law 1200
subst 1199 1178 17 1194 1201
subst 1190 1191 1073 1197 1202
* 1173 1
+ 40 40
= 1204 1205
+ 39 5
* 1207 1
+ 40 44
= 1208 1209
all 1210
spec 65 39 295
spec 1211 39 1212
spec 1206 17 1213
subst 1187 1188 1073 1203 1214
refl 1184
law 1216
subst 1186 1179 1073 1215 1217
+ 1 1181
= 1182 1219
refl 1180
law 1221
subst 1220 1178 17 1194 1222
subst 1183 1184 1074 1218 1223
* 1174 1
+ 40 1204
= 1225 1226
spec 1211 1173 1212
spec 1227 17 1228
subst 1177 1180 1074 1224 1229
* 1 69
= 1069 1231
= 195 1
+ 1173 39
+ 1173 1
+ 39 87
= 1235 1236
+ 1207 1
+ 39 8
= 1238 1239
all 1240
spec 23 39 295
spec 1241 39 1242
spec 1237 39 1243
s 1173
= 1 1234
= 1234 1
+ 1173 0
s 1248
s 1
= 1249 1250
add0 1173
law 1252
refl 1249
law 1254
subst 1251 1248 1173 1253 1255
addS 1173 0
law 1257
subst 1247 1249 1245 1256 1258
refl 1234
law 1260
subst 1246 1234 1245 1259 1261
= 195 1250
= 1 1173
= 1173 1
+ 39 0
s 1266
= 1267 1250
add0 39
law 1269
refl 1267
law 1271
subst 1268 1266 39 1270 1272
addS 39 0
law 1274
subst 1265 1267 67 1273 1275
refl 1173
law 1277
subst 1264 1173 67 1276 1278
refl 195
law 1280
subst 1263 67 1173 1279 1281
subst 1233 1245 1234 1262 1282
subst 1233 1234 1174 1244 1283
refl 1060
law 1285
subst 1232 195 1174 1284 1286
subst 1172 1175 1074 1230 1287
refl 1169
law 1289
subst 1171 1060 1074 1288 1290
+ 1 1069
= 1070 1292
= 212 1
* 1173 77
= 1295 1
+ 877 877
= 1297 1
+ 77 877
= 1299 1102
spec 41 69 295
refl 1192
law 1302
subst 1300 70 69 1301 1303
+ 1 877
= 1297 1305
refl 1189
law 1307
subst 1306 70 69 1301 1308
subst 1298 1192 1065 1304 1309
spec 1206 69 1213
subst 1296 1189 1065 1310 1311
* 1 77
= 212 1313
refl 1057
law 1315
subst 1314 67 1173 1279 1316
subst 1294 1181 1065 1312 1317
refl 1061
law 1319
subst 1293 1057 1065 1318 1320
subst 1072 1169 1075 1291 1321
subst 1072 1075 1068 1168 1322
subst 1071 1061 1068 1323 1320
+ 1065 1058
+ 1076 1062
= 1326 1157
= 1062 1
= 1062 1231
= 196 1
* 1174 39
= 1331 1
* 39 39
* 1173 39
+ 1333 1334
= 1335 1
+ 39 1334
= 1337 87
= 1334 1
+ 1333 1333
= 1340 1
+ 39 1333
= 1342 87
spec 41 39 295
refl 1342
law 1345
subst 1343 1333 39 1344 1346
+ 1 1333
= 1340 1348
refl 1340
law 1350
subst 1349 1333 39 1344 1351
subst 1341 1342 1173 1347 1352
spec 1206 39 1213
subst 1339 1340 1173 1353 1354
refl 1337
law 1356
subst 1338 1334 1173 1355 1357
+ 1 1334
= 1335 1359
refl 1335
law 1361
subst 1360 1333 39 1344 1362
subst 1336 1337 1174 1358 1363
spec 1227 39 1228
subst 1332 1335 1174 1364 1365
* 1 39
= 196 1367
refl 196
law 1369
subst 1368 195 1174 1284 1370
subst 1330 1331 1174 1366 1371
refl 1058
law 1373
subst 1329 196 1174 1372 1374
subst 1328 1175 1074 1230 1375
refl 1325
law 1377
subst 1327 1058 1074 1376 1378
+ 1 1062
= 1063 1380
refl 1059
law 1382
subst 1381 1057 1065 1318 1383
subst 1064 1325 1075 1379 1384
subst 1064 1075 1068 1168 1385
subst 1064 1068 1061 1324 1386
mp 210 295 295
intro 1388
intro 1389
mp 224 295 1390
intro 1391
dne 1392
subst 1056 1059 1061 1387 1393
subst 1045 5 5 1047 1394
mp 998 295 1395
+ 132 194
+ 1397 314
= 1398 327
imp 1399 73
all 1400
imp 1401 73
imp 1402 73
all 1403
imp 1404 73
refl 1
law 1406
= 1048 317
imp 1408 73
all 1409
imp 1410 73
imp 1411 73
all 1412
imp 1413 73
* 67 17
+ 70 1415
+ 69 1415
+ 877 1057
= 1418 1
+ 77 1057
= 1 1420
= 1420 1
= 1420 1102
= 1057 1
= 1057 1231
refl 1415
law 1426
subst 1425 67 1173 1279 1427
subst 1424 1179 1073 1215 1428
refl 1417
law 1430
subst 1423 1415 1073 1429 1431
subst 1422 1129 1081 1148 1432
subst 1421 1417 1081 1433 1431
+ 1 1057
= 1418 1435
refl 1416
law 1437
subst 1436 70 69 1301 1438
subst 1419 1417 1129 1432 1439
subst 1419 1129 1081 1148 1440
subst 1419 1081 1417 1434 1441
mp 222 295 295
intro 1443
intro 1444
mp 224 295 1445
intro 1446
dne 1447
subst 1414 1416 1417 1442 1448
subst 1405 1 1 1407 1449
mp 1006 1396 1450
intro 1451
mp 1009 1034 1452
intro 1453
intro 1454
mp 225 295 295
intro 1456
intro 1457
mp 227 295 1458
intro 1459
dne 1460
mp 225 1455 1461
intro 1462
intro 1034
intro 1464
mp 227 295 1465
intro 1466
dne 1467
mp 193 1463 1468
intro 1469
= 240 182
imp 1471 73
all 1472
imp 1473 73
* 239 120
s 1475
= 105 1476
imp 1477 73
all 1478
imp 1479 73
* 1 1476
+ 1481 103
= 568 1482
imp 1483 73
all 1484
imp 1485 73
imp 1486 73
imp 1480 1487
imp 1488 73
* 239 139
s 1490
= 112 1491
imp 1492 73
all 1493
imp 1494 73
* 1 1491
+ 1496 77
= 113 1497
imp 1498 73
all 1499
imp 1500 73
imp 1501 73
imp 1495 1502
imp 1503 73
s 239
* 1505 120
s 1506
= 131 1507
imp 1508 73
all 1509
imp 1510 73
* 1 1507
+ 1512 69
= 568 1513
imp 1514 73
all 1515
imp 1516 73
imp 1517 73
imp 1511 1518
imp 1519 73
* 1505 139
s 1521
= 7 1522
imp 1523 73
all 1524
imp 1525 73
* 1 1522
+ 1527 5
= 113 1528
imp 1529 73
all 1530
imp 1531 73
imp 1532 73
imp 1526 1533
imp 1534 73
= 131 199
imp 1536 73
all 1537
imp 1538 73
imp 1539 308
imp 1540 73
* 196 103
+ 1035 1542
+ 1543 314
= 1544 1049
imp 1545 73
all 1546
imp 1547 73
imp 1548 73
all 1549
imp 1550 73
* 39 132
+ 1552 194
+ 1553 314
= 1554 327
imp 1555 73
all 1556
imp 1557 73
imp 1558 73
all 1559
imp 1560 73
imp 1561 73
imp 1551 1562
imp 1563 73
imp 1564 73
imp 1541 1565
imp 1566 73
imp 1535 1567
imp 1520 1568
imp 1504 1569
imp 1489 1570
imp 1474 1571
= 351 199
imp 1573 73
all 1574
imp 1575 73
* 241 568
s 1577
= 240 1578
imp 1579 73
all 1580
imp 1581 73
* 1 1578
+ 1583 132
= 677 1584
imp 1585 73
all 1586
imp 1587 73
imp 1588 73
imp 1582 1589
imp 1590 73
* 241 113
s 1592
= 105 1593
imp 1594 73
all 1595
imp 1596 73
* 1 1593
+ 1598 103
= 120 1599
imp 1600 73
all 1601
imp 1602 73
imp 1603 73
imp 1597 1604
imp 1605 73
s 241
* 1607 568
s 1608
= 150 1609
imp 1610 73
all 1611
imp 1612 73
* 1 1609
+ 1614 17
= 677 1615
imp 1616 73
all 1617
imp 1618 73
imp 1619 73
imp 1613 1620
imp 1621 73
* 1607 113
s 1623
= 7 1624
imp 1625 73
all 1626
imp 1627 73
* 1 1624
+ 1629 5
= 120 1630
imp 1631 73
all 1632
imp 1633 73
imp 1634 73
imp 1628 1635
imp 1636 73
* 67 139
* 196 132
+ 1638 1639
+ 1640 423
= 1641 426
imp 1642 73
all 1643
imp 1644 73
imp 1645 73
all 1646
imp 1647 73
* 39 139
+ 1649 1035
+ 1650 423
= 1651 435
imp 1652 73
all 1653
imp 1654 73
imp 1655 73
all 1656
imp 1657 73
imp 1658 73
imp 1648 1659
imp 1660 73
imp 1661 73
imp 421 1662
imp 1663 73
imp 1637 1664
imp 1622 1665
imp 1606 1666
imp 1591 1667
imp 1576 1668
all 1669
= 459 313
imp 1671 73
all 1672
imp 1673 73
* 352 677
s 1675
= 351 1676
imp 1677 73
all 1678
imp 1679 73
* 1 1676
+ 1681 139
= 106 1682
imp 1683 73
all 1684
imp 1685 73
imp 1686 73
imp 1680 1687
imp 1688 73
* 352 120
s 1690
= 131 1691
imp 1692 73
all 1693
imp 1694 73
* 1 1691
+ 1696 69
= 568 1697
imp 1698 73
all 1699
imp 1700 73
imp 1701 73
imp 1695 1702
imp 1703 73
s 352
* 1705 677
s 1706
= 150 1707
imp 1708 73
all 1709
imp 1710 73
* 1 1707
+ 1712 17
= 106 1713
imp 1714 73
all 1715
imp 1716 73
imp 1717 73
imp 1711 1718
imp 1719 73
* 1705 120
s 1721
= 7 1722
imp 1723 73
all 1724
imp 1725 73
* 1 1722
+ 1727 5
= 568 1728
imp 1729 73
all 1730
imp 1731 73
imp 1732 73
imp 1726 1733
imp 1734 73
* 67 113
+ 1736 197
+ 1737 531
= 1738 534
imp 1739 73
all 1740
imp 1741 73
imp 1742 73
all 1743
imp 1744 73
* 39 113
+ 1746 212
+ 1747 531
= 1748 543
imp 1749 73
all 1750
imp 1751 73
imp 1752 73
all 1753
imp 1754 73
imp 1755 73
imp 1745 1756
imp 1757 73
imp 1758 73
imp 529 1759
imp 1760 73
imp 1735 1761
imp 1720 1762
imp 1704 1763
imp 1689 1764
imp 1674 1765
all 1766
all 1767
= 567 422
imp 1769 73
all 1770
imp 1771 73
* 460 106
s 1773
= 112 1774
imp 1775 73
all 1776
imp 1777 73
* 1 1774
+ 1779 77
= 182 1780
imp 1781 73
all 1782
imp 1783 73
imp 1784 73
imp 1778 1785
imp 1786 73
* 460 568
s 1788
= 131 1789
imp 1790 73
all 1791
imp 1792 73
* 1 1789
+ 1794 69
= 677 1795
imp 1796 73
all 1797
imp 1798 73
imp 1799 73
imp 1793 1800
imp 1801 73
s 460
* 1803 106
s 1804
= 150 1805
imp 1806 73
all 1807
imp 1808 73
* 1 1805
+ 1810 17
= 182 1811
imp 1812 73
all 1813
imp 1814 73
imp 1815 73
imp 1809 1816
imp 1817 73
* 1803 568
s 1819
= 7 1820
imp 1821 73
all 1822
imp 1823 73
* 1 1820
+ 1825 5
= 677 1826
imp 1827 73
all 1828
imp 1829 73
imp 1830 73
imp 1824 1831
imp 1832 73
+ 198 640
= 1834 643
imp 1835 73
all 1836
imp 1837 73
imp 1838 73
all 1839
imp 1840 73
+ 213 640
= 1842 652
imp 1843 73
all 1844
imp 1845 73
imp 1846 73
all 1847
imp 1848 73
imp 1849 73
imp 1841 1850
imp 1851 73
imp 1852 73
imp 638 1853
imp 1854 73
imp 1833 1855
imp 1818 1856
imp 1802 1857
imp 1787 1858
imp 1772 1859
all 1860
all 1861
all 1862
= 105 530
imp 1864 73
all 1865
imp 1866 73
* 104 182
s 1868
= 112 1869
imp 1870 73
all 1871
imp 1872 73
* 1 1869
+ 1874 77
= 199 1875
imp 1876 73
all 1877
imp 1878 73
imp 1879 73
imp 1873 1880
imp 1881 73
* 104 677
s 1883
= 131 1884
imp 1885 73
all 1886
imp 1887 73
* 1 1884
+ 1889 69
= 106 1890
imp 1891 73
all 1892
imp 1893 73
imp 1894 73
imp 1888 1895
imp 1896 73
* 151 182
s 1898
= 150 1899
imp 1900 73
all 1901
imp 1902 73
* 1 1899
+ 1904 17
= 199 1905
imp 1906 73
all 1907
imp 1908 73
imp 1909 73
imp 1903 1910
imp 1911 73
* 151 677
s 1913
= 7 1914
imp 1915 73
all 1916
imp 1917 73
* 1 1914
+ 1919 5
= 106 1920
imp 1921 73
all 1922
imp 1923 73
imp 1924 73
imp 1918 1925
imp 1926 73
= 150 639
imp 1928 73
all 1929
imp 1930 73
= 7 639
imp 1932 73
all 1933
imp 1934 73
imp 1935 73
imp 1931 1936
imp 1937 73
v n19
* 1939 5
+ 198 1940
* 1939 1
+ 69 1942
= 1941 1943
imp 1944 73
all 1945
imp 1946 73
imp 1947 73
all 1948
imp 1949 73
+ 213 1940
+ 17 1942
= 1951 1952
imp 1953 73
all 1954
imp 1955 73
imp 1956 73
all 1957
imp 1958 73
imp 1959 73
imp 1950 1960
imp 1961 73
imp 1962 73
imp 1938 1963
imp 1964 73
imp 1927 1965
imp 1912 1966
imp 1897 1967
imp 1882 1968
imp 1867 1969
all 1970
all 1971
all 1972
all 1973
spec 1974 77 295
spec 1863 69 1975
spec 1768 17 1976
spec 1670 5 1977
spec 1572 1 1978
mp 110 1979 295
mp 129 1980 295
mp 148 1981 295
mp 166 1982 295
mp 181 1983 295
mp 228 1470 1984
intro 1985
intro 1986
intro 1987
intro 1988
intro 1989
gen 1990
gen 1991
gen 1992
gen 1993
gen 1994
mp 1022 295 1995
mp 256 295 295
mp 271 1997 295
intro 1998
mp 274 1996 1999
intro 2000
mp 1024 1033 2001
intro 2002
mp 1027 1032 2003
intro 2004
mp 1030 1031 2005
intro 2006
mp 989 990 2007
intro 2008
mp 875 876 2009
intro 2010
mp 789 790 2011
intro 2012
intro 2013
mp 271 295 295
intro 2015
intro 2016
mp 273 295 2017
intro 2018
dne 2019
mp 271 2014 2020
intro 2021
intro 1997
intro 2023
mp 273 295 2024
intro 2025
dne 2026
mp 256 2022 2027
intro 2028
mp 274 295 295
intro 2030
intro 2031
mp 276 295 2032
intro 2033
dne 2034
mp 274 2029 2035
intro 2036
mp 238 295 295
intro 2038
intro 2039
mp 276 295 2040
intro 2041
dne 2042
mp 238 2037 2043
intro 2044
mp 277 295 295
intro 2046
intro 2047
mp 279 295 2048
intro 2049
dne 2050
mp 277 2045 2051
intro 2052
intro 1033
intro 2054
mp 279 295 2055
intro 2056
dne 2057
mp 102 2053 2058
intro 2059
mp 280 295 295
intro 2061
intro 2062
mp 282 295 2063
intro 2064
dne 2065
mp 280 2060 2066
intro 2067
intro 1032
intro 2069
mp 282 295 2070
intro 2071
dne 2072
mp 86 2068 2073
intro 2074
mp 283 2075 295
mp 732 295 2076
intro 2077
gen 2078
mp 285 295 2079
intro 2080
dne 2081
mp 623 295 2082
intro 2083
gen 2084
mp 288 295 2085
intro 2086
dne 2087
mp 514 295 2088
intro 2089
gen 2090
mp 291 295 2091
intro 2092
dne 2093
mp 406 295 2094
intro 2095
gen 2096
mp 294 295 2097
intro 2098
dne 2099
intro 2100
gen 2101
gen 2102
gen 2103
gen 2104
intro 2105
* 1135 5
= 2107 1
* 1 18
* 5 1135
= 2110 1
* 1 17
+ 2112 49
* 5 69
* 5 17
+ 2114 2115
= 2116 1
+ 55 49
* 69 5
+ 2119 2115
+ 2119 1
= 2120 2121
spec 51 1 295
spec 50 5 2123
refl 2118
law 2125
subst 2122 49 44 2124 2126
+ 1 2115
= 2116 2128
spec 50 17 2123
refl 2113
law 2131
subst 2129 2112 55 2130 2132
subst 2117 2118 62 2127 2133
* 5 1093
+ 2114 44
= 2135 2136
spec 59 1 295
spec 58 17 2138
spec 2137 5 2139
subst 2111 2113 62 2134 2140
* 1135 1
* 1 1135
= 2142 2143
spec 51 18 295
spec 2144 1 2145
subst 2108 2109 62 2141 2146
gen 2147
gen 2148
gen 2149
mp 66 2106 2150
intro 2151
+ 5 1250
* 17 2153
* 17 1250
+ 54 2155
= 2154 2156
imp 57 2157
all 2158
+ 1 0
* 5 2160
* 5 0
+ 44 2162
= 2161 2163
ind 57
+ 5 0
* 17 2166
= 2167 1
= 54 1
+ 44 0
+ 54 0
+ 54 1
= 2171 2172
* 17 0
= 1 2174
mul0 5
law 2176
refl 2162
law 2178
subst 2175 2162 0 2177 2179
refl 2170
law 2181
subst 2173 0 2162 2180 2182
= 1 2171
add0 44
law 2185
subst 2184 2170 44 2186 2182
subst 2169 2170 2163 2183 2187
= 2167 55
add0 1
law 2190
refl 2161
law 2192
subst 2189 2160 1 2191 2193
subst 2168 44 2163 2188 2194
mp 2164 2165 2195
+ 17 6
* 69 2197
= 2198 1
* 17 9
s 18
* 69 2201
= 2202 1
+ 53 17
* 69 18
+ 2205 69
= 2206 1
+ 56 17
* 69 17
+ 2209 2119
+ 2210 69
= 2211 1
+ 55 17
+ 54 2213
+ 2119 69
+ 2209 2215
+ 2209 1
= 2216 2217
* 69 6
= 1 2219
mulS 17 1
law 2221
refl 2155
law 2223
subst 2220 2155 2213 2222 2224
refl 2214
law 2226
subst 2218 2213 2155 2225 2227
+ 2210 1
+ 2209 2121
= 2229 2230
* 77 69
+ 2232 5
+ 2233 1
+ 2232 8
= 2234 2235
all 2236
spec 23 54 295
spec 2237 55 2238
spec 2231 17 2239
subst 2212 2214 2156 2228 2240
+ 1 69
= 2206 2242
refl 2204
law 2244
subst 2243 53 56 295 2245
subst 2207 2208 2156 2241 2246
mulS 17 8
law 2248
subst 2203 2204 2156 2247 2249
* 69 1
= 2198 2251
addS 5 1
law 2253
refl 2154
law 2255
subst 2252 2153 9 2254 2256
subst 2199 2200 2156 2250 2257
intro 2258
gen 2259
mp 2159 2196 2260
gen 2261
gen 2262
mp 60 2152 2263
intro 2264
* 5 1250
* 1250 5
= 2266 2267
imp 50 2268
all 2269
* 1 0
= 2271 36
ind 50
= 2162 1
* 0 5
= 1 2275
spec 37 1 295
refl 36
law 2278
subst 2276 36 0 2277 2279
mul0 1
law 2281
subst 2274 0 36 2280 2282
mp 2272 2273 2283
* 17 6
= 2285 1
+ 44 5
+ 54 17
= 2288 1
+ 49 5
* 6 17
= 1 2291
spec 47 1 295
spec 46 5 2293
refl 2267
law 2295
subst 2292 2267 2290 2294 2296
+ 1 17
= 2288 2298
refl 2287
law 2300
subst 2299 44 49 295 2301
subst 2289 2290 2267 2297 2302
mulS 5 1
law 2304
subst 2286 2287 2267 2303 2305
intro 2306
gen 2307
mp 2270 2284 2308
gen 2309
mp 52 2265 2310
intro 2311
* 6 1250
+ 2266 1250
= 2313 2314
imp 46 2315
all 2316
* 1250 0
+ 2271 0
= 2318 2319
ind 46
* 6 0
= 2322 1
= 0 1
+ 2162 0
= 1 2325
add0 2271
law 2327
refl 2319
law 2329
subst 2326 2319 2271 2328 2330
= 1 2162
refl 2271
law 2333
subst 2332 2271 0 2282 2334
subst 2324 2271 2319 2331 2335
mul0 1250
law 2337
subst 2323 0 2319 2336 2338
mp 2320 2321 2339
* 149 6
= 2341 1
+ 43 6
* 149 5
+ 2344 149
= 2345 1
+ 45 6
+ 54 5
+ 2348 149
= 2349 1
+ 45 5
s 2351
+ 2348 17
s 2353
= 2354 1
+ 2287 1
s 2356
+ 2288 5
s 2358
= 2359 1
+ 2287 1250
+ 2288 6
+ 1 6
= 2362 2363
= 1 2285
refl 2266
law 2366
subst 2365 2266 2287 2305 2367
refl 2361
law 2369
subst 2364 2287 2266 2368 2370
= 1 2362
addS 2287 1
law 2373
subst 2372 2361 2357 2374 2370
subst 2360 2361 2314 2371 2375
= 2354 1250
+ 2348 1
+ 2172 5
= 2378 2379
+ 2209 5
+ 2381 1
+ 2217 5
= 2382 2383
all 2384
spec 29 44 295
spec 2385 1 2386
spec 2380 5 2387
refl 2352
law 2389
subst 2377 2351 2356 2388 2390
subst 2355 2357 2314 2376 2391
addS 45 5
law 2393
subst 2350 2352 2314 2392 2394
+ 1 149
= 2345 2396
refl 2343
law 2398
subst 2397 43 45 295 2399
subst 2346 2347 2314 2395 2400
mulS 6 1
law 2402
subst 2342 2343 2314 2401 2403
intro 2404
gen 2405
mp 2317 2340 2406
gen 2407
mp 48 2312 2408
intro 2409
* 39 1250
= 2411 1250
imp 41 2412
all 2413
* 39 0
= 2415 0
ind 41
mul0 39
law 2418
mp 2416 2417 2419
* 39 6
= 2421 1
+ 40 39
+ 88 39
= 2424 1
+ 40 0
s 2426
+ 88 0
s 2428
= 2429 1
s 40
= 89 1250
refl 2431
law 2433
subst 2432 40 1 295 2434
= 2429 1250
add0 40
law 2437
refl 2427
law 2439
subst 2436 2426 40 2438 2440
subst 2430 2431 1250 2435 2441
addS 40 0
law 2443
subst 2425 2427 1250 2442 2444
mulS 39 1
law 2446
subst 2422 2423 1250 2445 2447
intro 2448
gen 2449
mp 2414 2420 2450
mp 42 2410 2451
intro 2452
* 0 1250
= 2454 0
imp 37 2455
all 2456
* 0 0
= 2458 0
ind 37
mul0 0
law 2461
mp 2459 2460 2462
* 0 6
= 2464 1
+ 36 0
+ 2275 0
= 2467 1
add0 36
law 2469
subst 2468 36 0 295 2470
mulS 0 1
law 2472
subst 2465 2466 0 2471 2473
intro 2474
gen 2475
mp 2457 2463 2476
mp 38 2453 2477
intro 2478
+ 69 18
= 2480 1
+ 1135 5
= 2482 1
+ 5 17
+ 2484 1
+ 1080 1
+ 17 1093
= 2486 2487
+ 69 5
+ 2489 1
+ 69 8
= 2490 2491
all 2492
spec 23 5 295
spec 2493 17 2494
spec 2488 1 2495
= 2482 13
= 1093 2242
spec 15 17 295
spec 2498 5 2499
refl 19
law 2501
subst 2497 18 2484 2500 2502
subst 2483 2485 31 2496 2503
= 1 2482
+ 1135 1
+ 69 25
= 2506 2507
+ 77 5
+ 2509 1
+ 77 8
= 2510 2511
all 2512
spec 23 17 295
spec 2513 5 2514
spec 2508 1 2515
subst 2505 19 20 2516 2502
subst 2481 19 31 2504 2517
gen 2518
gen 2519
gen 2520
mp 35 2479 2521
intro 2522
+ 17 13
+ 2489 17
= 1 2525
spec 2513 1 2514
spec 2492 5 2527
refl 26
law 2529
subst 2526 26 2524 2528 2530
= 2480 1093
= 25 2298
spec 15 5 295
spec 2533 1 2534
refl 20
law 2536
subst 2532 8 13 2535 2537
subst 2481 2524 26 2531 2538
subst 2483 20 26 2539 2516
gen 2540
gen 2541
gen 2542
mp 30 2523 2543
intro 2544
+ 18 1250
+ 17 2153
= 2546 2547
imp 21 2548
all 2549
+ 8 0
+ 5 2160
= 2551 2552
ind 21
+ 18 0
= 2555 1
= 18 25
= 1 2166
refl 2160
law 2559
subst 2558 2160 1 2191 2560
refl 8
law 2562
subst 2557 1 2160 2561 2563
add0 8
law 2565
subst 2556 8 2552 2564 2566
mp 2553 2554 2567
+ 1135 6
= 2569 1
s 19
s 2482
= 2572 1
s 20
s 2480
= 2575 1
+ 17 9
+ 69 2201
= 2578 1093
= 1 2197
refl 2153
law 2581
subst 2580 2153 9 2254 2582
refl 2577
law 2584
subst 2579 9 2153 2583 2585
= 1 2578
addS 17 8
law 2588
subst 2587 2577 2574 2589 2585
subst 2576 2577 2547 2586 2590
= 2572 1250
refl 2571
law 2593
subst 2592 19 20 295 2594
subst 2573 2574 2547 2591 2595
addS 18 1
law 2597
subst 2570 2571 2547 2596 2598
intro 2599
gen 2600
mp 2550 2568 2601
gen 2602
gen 2603
mp 24 2545 2604
intro 2605
+ 1250 5
= 2153 2607
imp 14 2608
all 2609
= 2160 2
ind 14
= 2166 1
+ 0 5
= 1 2614
spec 3 1 295
refl 2
law 2617
subst 2615 2 1 2616 2618
subst 2613 1 2 2619 2191
mp 2611 2612 2620
= 2197 1
= 2201 1
s 13
+ 6 17
= 1 2625
spec 11 1 295
spec 10 5 2627
refl 2607
law 2629
subst 2626 2607 2624 2628 2630
= 2201 1250
refl 9
law 2633
subst 2632 8 13 295 2634
subst 2623 2624 2607 2631 2635
subst 2622 9 2607 2636 2254
intro 2637
gen 2638
mp 2610 2621 2639
gen 2640
mp 16 2606 2641
intro 2642
+ 6 1250
s 2153
= 2644 2645
imp 10 2646
all 2647
+ 1250 0
s 2160
= 2649 2650
ind 10
+ 6 0
= 2653 1
= 6 1250
refl 1250
law 2656
subst 2655 1 2160 2561 2657
add0 1250
law 2659
subst 2654 1250 2650 2658 2660
mp 2651 2652 2661
+ 149 6
= 2663 1
s 7
+ 149 5
s 2666
= 2667 1
s 9
s 2201
= 2670 1250
refl 2669
law 2672
subst 2671 9 2153 2583 2673
= 2667 1250
refl 2665
law 2676
subst 2675 7 9 295 2677
subst 2668 2669 2645 2674 2678
addS 6 1
law 2680
subst 2664 2665 2645 2679 2681
intro 2682
gen 2683
mp 2648 2662 2684
gen 2685
mp 12 2643 2686
intro 2687
+ 0 1250
= 2689 1250
imp 3 2690
all 2691
+ 0 0
= 2693 0
ind 3
add0 0
law 2696
mp 2694 2695 2697
+ 0 6
= 2699 1
s 2
s 2614
= 2702 1250
refl 2701
law 2704
subst 2703 2 1 295 2705
addS 0 1
law 2707
subst 2700 2701 1250 2706 2708
intro 2709
gen 2710
mp 2692 2698 2711
mp 4 2688 2712"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n8) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ n8) * n5))) + n9)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ n8) * n7))) + n10)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n12)) → False)) → False) → False)) → False) → ((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n0) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, ((((((Nat.succ (Nat.succ 0)) * n9) + (((Nat.succ (Nat.succ (Nat.succ 0))) * (Nat.succ 0)) * n10)) + (n0 * n13)) = (n11 + (n0 * n14))) → False)) → False) → False)) → False) → (((∀ n13 : Nat, (((∀ n14 : Nat, ((((((Nat.succ 0) * n9) + ((Nat.succ (Nat.succ 0)) * n10)) + (n0 * n13)) = (n12 + (n0 * n14))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n8 : Nat, ((((Nat.succ n2) + n8) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n8) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ n8) * n5))) + n9)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ n8) * n7))) + n10)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n12)) → False)) → False) → False)) → False) → ((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n0) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, ((((((Nat.succ (Nat.succ 0)) * n9) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10)) + (n0 * n13)) = (n11 + (n0 * n14))) → False)) → False) → False)) → False) → (((∀ n13 : Nat, (((∀ n14 : Nat, ((((n9 + ((Nat.succ (Nat.succ 0)) * n10)) + (n0 * n13)) = (n12 + (n0 * n14))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n8 : Nat, ((((Nat.succ n2) + n8) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n8) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ n8) * n5))) + n9)))) → (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ n8) * n7))) + n10)))) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n12)))) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) ∧ (∃ n13 : Nat, (((Nat.succ n12) + n13) = n0))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((((Nat.succ (Nat.succ 0)) * n9) + (((Nat.succ (Nat.succ (Nat.succ 0))) * (Nat.succ 0)) * n10)) + (n0 * n13)) = (n11 + (n0 * n14))))) ∧ (∃ n13 : Nat, (∃ n14 : Nat, (((((Nat.succ 0) * n9) + ((Nat.succ (Nat.succ 0)) * n10)) + (n0 * n13)) = (n12 + (n0 * n14))))))))))))))))) ∧ (((∃ n8 : Nat, (((Nat.succ n2) + n8) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n3)))))))))))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n8) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ n8) * n5))) + n9)))) → (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ n8) * n7))) + n10)))) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n12)))) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) ∧ (∃ n13 : Nat, (((Nat.succ n12) + n13) = n0))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((((Nat.succ (Nat.succ 0)) * n9) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10)) + (n0 * n13)) = (n11 + (n0 * n14))))) ∧ (∃ n13 : Nat, (∃ n14 : Nat, (((n9 + ((Nat.succ (Nat.succ 0)) * n10)) + (n0 * n13)) = (n12 + (n0 * n14))))))))))))))))) ∧ (((∃ n8 : Nat, (((Nat.succ n2) + n8) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n3))))))))))))))))) :=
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
