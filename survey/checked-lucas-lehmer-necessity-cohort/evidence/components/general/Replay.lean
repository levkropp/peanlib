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
= 43 0
imp 44 9
all 45
imp 46 9
s 13
+ 48 3
v n8
* 42 50
s 51
= 49 52
imp 53 9
all 54
imp 55 9
v n9
* 3 52
+ 58 13
= 57 59
imp 60 9
all 61
imp 62 9
imp 63 9
imp 56 64
imp 65 9
s 5
+ 67 3
v n6
* 42 69
s 70
= 68 71
imp 72 9
all 73
imp 74 9
v n7
* 3 71
+ 77 5
= 76 78
imp 79 9
all 80
imp 81 9
imp 82 9
imp 75 83
imp 84 9
s 31
+ 86 3
s 42
* 88 50
s 89
= 87 90
imp 91 9
all 92
imp 93 9
* 3 90
+ 95 31
= 57 96
imp 97 9
all 98
imp 99 9
imp 100 9
imp 94 101
imp 102 9
s 24
+ 104 3
* 88 69
s 106
= 105 107
imp 108 9
all 109
imp 110 9
* 3 107
+ 112 24
= 76 113
imp 114 9
all 115
imp 116 9
imp 117 9
imp 111 118
imp 119 9
v n12
= 87 121
imp 122 9
all 123
imp 124 9
= 105 121
imp 126 9
all 127
imp 128 9
imp 129 9
imp 125 130
imp 131 9
* 121 41
s 2
v n11
* 134 135
* 136 13
+ 133 137
v n13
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
* 135 41
* 121 13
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
imp 132 166
imp 167 9
imp 120 168
imp 103 169
imp 85 170
imp 66 171
imp 47 172
all 173
all 174
all 175
all 176
all 177
imp 40 9
imp 22 179
imp 180 9
imp 181 9
imp 178 182
imp 183 9
imp 184 9
imp 40 185
imp 186 9
imp 187 9
imp 22 188
imp 189 9
imp 190 9
all 191
imp 192 9
imp 193 9
all 194
imp 195 9
imp 196 9
all 197
imp 198 9
imp 199 9
all 200
imp 201 9
all 202
all 203
all 204
v n14
= 43 206
imp 207 9
all 208
imp 209 9
v n17
= 87 211
imp 212 9
all 213
imp 214 9
= 105 211
imp 216 9
all 217
imp 218 9
imp 219 9
imp 215 220
imp 221 9
* 211 41
v n16
* 134 224
* 225 13
+ 223 226
v n18
* 228 24
+ 227 229
* 228 3
+ 5 231
= 230 232
imp 233 9
all 234
imp 235 9
imp 236 9
all 237
imp 238 9
* 224 41
* 211 13
+ 240 241
+ 242 229
+ 31 231
= 243 244
imp 245 9
all 246
imp 247 9
imp 248 9
all 249
imp 250 9
imp 251 9
imp 239 252
imp 253 9
imp 254 9
imp 222 255
imp 256 9
imp 120 257
imp 103 258
imp 85 259
imp 66 260
imp 210 261
all 262
all 263
all 264
all 265
all 266
s 50
+ 268 3
s 57
* 270 5
s 271
= 269 272
imp 273 9
all 274
imp 275 9
* 3 272
+ 277 50
= 13 278
imp 279 9
all 280
imp 281 9
imp 282 9
imp 276 283
imp 284 9
s 76
+ 286 3
* 270 24
s 288
= 287 289
imp 290 9
all 291
imp 292 9
* 3 289
+ 294 76
= 31 295
imp 296 9
all 297
imp 298 9
imp 299 9
imp 293 300
imp 301 9
imp 302 9
imp 285 303
imp 304 9
imp 305 9
imp 267 306
imp 307 9
imp 308 9
imp 40 309
imp 310 9
imp 311 9
imp 22 312
imp 313 9
imp 314 9
all 315
imp 316 9
imp 317 9
all 318
imp 319 9
imp 320 9
all 321
imp 322 9
imp 323 9
all 324
imp 325 9
= 87 50
imp 327 9
all 328
imp 329 9
= 105 50
imp 331 9
all 332
imp 333 9
imp 334 9
imp 330 335
imp 336 9
* 50 41
* 134 76
* 339 13
+ 338 340
* 57 24
+ 341 342
* 57 3
+ 5 344
= 343 345
imp 346 9
all 347
imp 348 9
imp 349 9
all 350
imp 351 9
* 76 41
* 50 13
+ 353 354
+ 355 342
+ 31 344
= 356 357
imp 358 9
all 359
imp 360 9
imp 361 9
all 362
imp 363 9
imp 364 9
imp 352 365
imp 366 9
s 206
= 43 368
imp 369 9
all 370
imp 371 9
imp 372 261
all 373
all 374
all 375
all 376
all 377
s 69
+ 379 3
s 270
* 381 5
s 382
= 380 383
imp 384 9
all 385
imp 386 9
* 3 383
+ 388 69
= 13 389
imp 390 9
all 391
imp 392 9
imp 393 9
imp 387 394
imp 395 9
* 381 24
s 397
= 43 398
imp 399 9
all 400
imp 401 9
* 3 398
+ 403 41
= 31 404
imp 405 9
all 406
imp 407 9
imp 408 9
imp 402 409
imp 410 9
imp 411 9
imp 396 412
imp 413 9
imp 414 9
imp 378 415
imp 416 9
imp 417 9
imp 40 418
imp 419 9
imp 420 9
imp 22 421
imp 422 9
imp 423 9
all 424
imp 425 9
imp 426 9
all 427
imp 428 9
imp 429 9
all 430
imp 431 9
imp 432 9
all 433
imp 434 9
imp 367 435
imp 337 436
imp 326 437
all 438
all 439
all 440
all 441
all 442
all 443
all 444
all 445
= 87 206
imp 447 9
all 448
imp 449 9
= 105 206
imp 451 9
all 452
imp 453 9
imp 454 9
imp 450 455
imp 456 9
* 206 41
* 134 139
* 459 13
+ 458 460
v n15
* 462 24
+ 461 463
* 462 3
+ 5 465
= 464 466
imp 467 9
all 468
imp 469 9
imp 470 9
all 471
imp 472 9
* 139 41
* 206 13
+ 474 475
+ 476 463
+ 31 465
= 477 478
imp 479 9
all 480
imp 481 9
imp 482 9
all 483
imp 484 9
imp 485 9
imp 473 486
imp 487 9
imp 488 9
imp 457 489
imp 490 9
imp 120 491
imp 103 492
imp 85 493
imp 66 494
imp 47 495
all 496
all 497
all 498
all 499
all 500
= 380 7
imp 502 9
all 503
imp 504 9
+ 14 69
= 13 506
imp 507 9
all 508
imp 509 9
imp 510 9
imp 505 511
imp 512 9
= 43 26
imp 514 9
all 515
imp 516 9
+ 32 41
= 31 518
imp 519 9
all 520
imp 521 9
imp 522 9
imp 517 523
imp 524 9
imp 525 9
imp 513 526
imp 527 9
imp 528 9
imp 501 529
imp 530 9
imp 531 9
imp 40 532
imp 533 9
imp 534 9
imp 22 535
imp 536 9
imp 537 9
all 538
imp 539 9
imp 540 9
all 541
imp 542 9
imp 543 9
all 544
imp 545 9
imp 546 9
all 547
imp 548 9
= 24 1
= 3 0
imp 551 9
imp 550 552
imp 553 9
imp 549 554
all 555
all 556
all 557
all 558
all 559
s 121
= 43 561
imp 562 9
all 563
imp 564 9
= 87 462
imp 566 9
all 567
imp 568 9
= 105 462
imp 570 9
all 571
imp 572 9
imp 573 9
imp 569 574
imp 575 9
* 462 41
* 134 206
* 578 13
+ 577 579
* 224 24
+ 580 581
* 224 3
+ 5 583
= 582 584
imp 585 9
all 586
imp 587 9
imp 588 9
all 589
imp 590 9
* 462 13
+ 458 592
+ 593 581
+ 31 583
= 594 595
imp 596 9
all 597
imp 598 9
imp 599 9
all 600
imp 601 9
imp 602 9
imp 591 603
imp 604 9
imp 605 9
imp 576 606
imp 607 9
imp 120 608
imp 103 609
imp 85 610
imp 66 611
imp 565 612
all 613
all 614
all 615
all 616
all 617
s 286
* 619 5
s 620
= 380 621
imp 622 9
all 623
imp 624 9
* 3 621
+ 626 69
= 13 627
imp 628 9
all 629
imp 630 9
imp 631 9
imp 625 632
imp 633 9
* 619 24
s 635
= 43 636
imp 637 9
all 638
imp 639 9
* 3 636
+ 641 41
= 31 642
imp 643 9
all 644
imp 645 9
imp 646 9
imp 640 647
imp 648 9
imp 649 9
imp 634 650
imp 651 9
imp 652 9
imp 618 653
imp 654 9
imp 655 9
imp 40 656
imp 657 9
imp 658 9
imp 22 659
imp 660 9
imp 661 9
all 662
imp 663 9
imp 664 9
all 665
imp 666 9
imp 667 9
all 668
imp 669 9
imp 670 9
all 671
imp 672 9
= 380 272
imp 674 9
all 675
imp 676 9
+ 277 69
= 13 678
imp 679 9
all 680
imp 681 9
imp 682 9
imp 677 683
imp 684 9
= 43 289
imp 686 9
all 687
imp 688 9
+ 294 41
= 31 690
imp 691 9
all 692
imp 693 9
imp 694 9
imp 689 695
imp 696 9
imp 697 9
imp 685 698
imp 699 9
imp 700 9
imp 267 701
imp 702 9
imp 703 9
imp 40 704
imp 705 9
imp 706 9
imp 22 707
imp 708 9
imp 709 9
all 710
imp 711 9
imp 712 9
all 713
imp 714 9
imp 715 9
all 716
imp 717 9
imp 718 9
all 719
imp 720 9
= 49 50
imp 722 9
all 723
imp 724 9
= 68 50
imp 726 9
all 727
imp 728 9
imp 729 9
imp 725 730
imp 731 9
* 50 5
* 339 31
+ 733 734
+ 735 342
+ 41 344
= 736 737
imp 738 9
all 739
imp 740 9
imp 741 9
all 742
imp 743 9
* 76 5
* 50 31
+ 745 746
+ 747 342
+ 13 344
= 748 749
imp 750 9
all 751
imp 752 9
imp 753 9
all 754
imp 755 9
imp 756 9
imp 744 757
imp 758 9
imp 759 9
imp 732 760
imp 761 9
imp 762 9
imp 721 763
imp 764 9
imp 765 9
all 766
imp 767 9
imp 768 9
all 769
imp 770 9
imp 673 771
all 772
all 773
all 774
all 775
all 776
all 777
= 23 5
imp 779 9
all 780
imp 781 9
= 43 121
imp 783 9
all 784
imp 785 9
imp 786 612
all 787
all 788
all 789
all 790
all 791
* 286 5
s 793
= 380 794
imp 795 9
all 796
imp 797 9
* 3 794
+ 799 69
= 13 800
imp 801 9
all 802
imp 803 9
imp 804 9
imp 798 805
imp 806 9
* 286 24
s 808
= 43 809
imp 810 9
all 811
imp 812 9
* 3 809
+ 814 41
= 31 815
imp 816 9
all 817
imp 818 9
imp 819 9
imp 813 820
imp 821 9
imp 822 9
imp 807 823
imp 824 9
imp 825 9
imp 792 826
imp 827 9
imp 828 9
imp 40 829
imp 830 9
imp 831 9
imp 22 832
imp 833 9
imp 834 9
all 835
imp 836 9
imp 837 9
all 838
imp 839 9
imp 840 9
all 841
imp 842 9
imp 843 9
all 844
imp 845 9
imp 846 9
all 847
imp 848 9
imp 849 9
all 850
imp 851 9
all 852
imp 782 853
all 854
all 855
all 856
= 5 24
= 31 3
imp 859 9
imp 858 860
imp 861 9
imp 721 862
imp 326 863
all 864
all 865
all 866
all 867
all 868
all 869
all 870
all 871
imp 367 9
imp 337 873
imp 874 9
imp 435 875
imp 326 876
all 877
all 878
all 879
all 880
all 881
all 882
all 883
all 884
= 4 69
imp 886 9
all 887
imp 888 9
= 87 69
imp 890 9
all 891
imp 892 9
= 105 69
imp 894 9
all 895
imp 896 9
imp 897 9
imp 893 898
imp 899 9
imp 846 900
imp 889 901
all 902
all 903
all 904
all 905
all 906
all 907
v n20
= 87 909
imp 910 9
all 911
imp 912 9
= 105 909
imp 914 9
all 915
imp 916 9
imp 917 9
imp 913 918
imp 919 9
* 909 41
v n19
* 134 922
* 923 13
+ 921 924
v n21
* 926 24
+ 925 927
* 926 3
+ 5 929
= 928 930
imp 931 9
all 932
imp 933 9
imp 934 9
all 935
imp 936 9
* 922 41
* 909 13
+ 938 939
+ 940 927
+ 31 929
= 941 942
imp 943 9
all 944
imp 945 9
imp 946 9
all 947
imp 948 9
imp 949 9
imp 937 950
imp 951 9
imp 952 9
imp 920 953
imp 954 9
imp 120 955
imp 103 956
imp 85 957
imp 66 958
imp 210 959
all 960
all 961
all 962
all 963
all 964
imp 965 306
imp 966 9
imp 967 9
imp 40 968
imp 969 9
imp 970 9
imp 22 971
imp 972 9
imp 973 9
all 974
imp 975 9
imp 976 9
all 977
imp 978 9
imp 979 9
all 980
imp 981 9
imp 982 9
all 983
imp 984 9
+ 211 206
= 43 986
imp 987 9
all 988
imp 989 9
imp 990 959
all 991
all 992
all 993
all 994
all 995
+ 121 57
s 997
* 998 5
s 999
= 380 1000
imp 1001 9
all 1002
imp 1003 9
* 3 1000
+ 1005 69
= 13 1006
imp 1007 9
all 1008
imp 1009 9
imp 1010 9
imp 1004 1011
imp 1012 9
* 998 24
s 1014
= 43 1015
imp 1016 9
all 1017
imp 1018 9
* 3 1015
+ 1020 41
= 31 1021
imp 1022 9
all 1023
imp 1024 9
imp 1025 9
imp 1019 1026
imp 1027 9
imp 1028 9
imp 1013 1029
imp 1030 9
imp 1031 9
imp 996 1032
imp 1033 9
imp 1034 9
imp 40 1035
imp 1036 9
imp 1037 9
imp 22 1038
imp 1039 9
imp 1040 9
all 1041
imp 1042 9
imp 1043 9
all 1044
imp 1045 9
imp 1046 9
all 1047
imp 1048 9
imp 1049 9
all 1050
imp 1051 9
* 76 13
* 134 1053
+ 338 1054
* 121 24
+ 1055 1056
* 121 3
+ 5 1058
= 1057 1059
imp 1060 9
all 1061
imp 1062 9
imp 1063 9
all 1064
imp 1065 9
+ 354 353
+ 1067 1056
+ 31 1058
= 1068 1069
imp 1070 9
all 1071
imp 1072 9
imp 1073 9
all 1074
imp 1075 9
imp 1076 9
imp 1066 1077
imp 1078 9
imp 1052 1079
imp 985 1080
all 1081
all 1082
all 1083
all 1084
all 1085
imp 846 1086
all 1087
all 1088
all 1089
all 1090
all 1091
all 1092
imp 1093 9
imp 908 1094
imp 1095 9
imp 1096 9
imp 885 1097
imp 1098 9
imp 1099 9
imp 872 1100
imp 1101 9
imp 1102 9
imp 857 1103
imp 1104 9
imp 1105 9
imp 778 1106
imp 1107 9
imp 1108 9
imp 560 1109
imp 1110 9
imp 1111 9
imp 446 1112
imp 1113 9
imp 1114 9
imp 205 1115
imp 1116 9"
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
s 51
+ 221 1
* 51 117
s 223
= 222 224
imp 225 89
all 226
imp 227 89
* 1 224
+ 229 51
= 132 230
imp 231 89
all 232
imp 233 89
imp 234 89
imp 228 235
imp 236 89
+ 51 1
* 51 5
s 239
= 238 240
imp 241 89
all 242
imp 243 89
* 1 240
+ 245 0
= 17 246
imp 247 89
all 248
imp 249 89
imp 250 89
imp 244 251
imp 252 89
v n5
s 254
+ 255 1
= 256 0
imp 257 89
all 258
imp 259 89
s 132
+ 261 1
v n8
* 255 263
s 264
= 262 265
imp 266 89
all 267
imp 268 89
v n9
* 1 265
+ 271 132
= 270 272
imp 273 89
all 274
imp 275 89
imp 276 89
imp 269 277
imp 278 89
s 117
+ 280 1
v n6
* 255 282
s 283
= 281 284
imp 285 89
all 286
imp 287 89
v n7
* 1 284
+ 290 117
= 289 291
imp 292 89
all 293
imp 294 89
imp 295 89
imp 288 296
imp 297 89
s 255
* 299 263
s 300
= 174 301
imp 302 89
all 303
imp 304 89
* 1 301
+ 306 17
= 270 307
imp 308 89
all 309
imp 310 89
imp 311 89
imp 305 312
imp 313 89
* 299 282
s 315
= 7 316
imp 317 89
all 318
imp 319 89
* 1 316
+ 321 5
= 289 322
imp 323 89
all 324
imp 325 89
imp 326 89
imp 320 327
imp 328 89
v n12
= 174 330
imp 331 89
all 332
imp 333 89
= 7 330
imp 335 89
all 336
imp 337 89
imp 338 89
imp 334 339
imp 340 89
* 330 254
s 221
v n11
* 343 344
* 345 132
+ 342 346
v n13
* 348 5
+ 347 349
* 348 1
+ 117 351
= 350 352
imp 353 89
all 354
imp 355 89
imp 356 89
all 357
imp 358 89
* 344 254
* 330 132
+ 360 361
+ 362 349
+ 17 351
= 363 364
imp 365 89
all 366
imp 367 89
imp 368 89
all 369
imp 370 89
imp 371 89
imp 359 372
imp 373 89
imp 374 89
imp 341 375
imp 376 89
imp 329 377
imp 314 378
imp 298 379
imp 279 380
imp 260 381
all 382
all 383
all 384
all 385
all 386
imp 253 89
imp 237 388
imp 389 89
imp 390 89
imp 387 391
imp 392 89
imp 393 89
imp 253 394
imp 395 89
imp 396 89
imp 237 397
imp 398 89
imp 399 89
all 400
imp 401 89
imp 402 89
all 403
imp 404 89
imp 405 89
all 406
imp 407 89
imp 408 89
all 409
imp 410 89
all 411
all 412
all 413
= 238 6
imp 415 89
all 416
imp 417 89
all 418
= 238 17
imp 420 89
all 421
imp 422 89
= 238 5
imp 424 89
all 425
imp 426 89
= 238 69
imp 428 89
all 429
imp 430 89
imp 427 431
imp 423 432
all 433
all 434
* 117 1
= 436 17
imp 437 89
all 438
imp 439 89
= 436 69
imp 441 89
all 442
imp 443 89
imp 440 444
all 445
all 446
all 447
imp 178 113
all 449
all 450
= 25 69
imp 452 89
all 453
imp 454 89
imp 427 455
all 456
all 457
= 8 117
imp 459 89
all 460
imp 461 89
= 59 17
imp 463 89
all 464
imp 465 89
imp 462 466
imp 427 467
all 468
imp 126 89
imp 469 470
imp 471 89
imp 472 89
imp 427 473
imp 474 89
imp 475 89
all 476
imp 477 89
all 478
all 479
= 7 280
imp 481 89
all 482
imp 483 89
* 280 1
+ 485 5
= 486 17
imp 487 89
all 488
imp 489 89
imp 490 89
imp 484 491
imp 492 89
imp 493 89
all 494
imp 495 89
all 496
all 497
* 173 117
s 499
= 7 500
imp 501 89
all 502
imp 503 89
* 500 1
+ 505 5
= 506 132
imp 507 89
all 508
imp 509 89
imp 510 89
imp 504 511
imp 512 89
* 1 500
+ 514 5
= 132 515
imp 516 89
all 517
imp 518 89
imp 519 89
imp 504 520
imp 521 89
imp 513 522
all 523
all 524
all 525
all 526
imp 522 89
all 528
imp 529 89
all 530
all 531
all 532
imp 427 202
all 534
* 5 5
* 5 536
s 537
= 58 538
imp 539 89
all 540
imp 541 89
imp 427 542
all 543
* 117 17
* 545 59
* 153 70
= 546 547
all 548
all 549
all 550
all 551
= 238 132
imp 553 89
all 554
imp 555 89
= 8 132
imp 557 89
all 558
imp 559 89
= 59 254
imp 561 89
all 562
imp 563 89
imp 560 564
imp 427 565
all 566
= 25 117
imp 568 89
all 569
imp 570 89
= 7 17
imp 572 89
all 573
imp 574 89
* 173 254
s 576
* 577 5
* 280 254
s 579
* 580 1
s 581
= 578 582
imp 583 89
all 584
imp 585 89
imp 586 89
all 587
imp 588 89
imp 575 589
imp 571 590
imp 567 591
imp 556 592
all 593
all 594
all 595
all 596
s 70
* 5 598
+ 599 1
* 17 600
s 601
s 69
* 603 598
= 602 604
all 605
all 606
all 607
= 59 117
imp 609 89
all 610
imp 611 89
imp 209 612
imp 427 613
all 614
= 7 117
imp 616 89
all 617
imp 618 89
* 6 132
s 620
* 621 1
* 280 132
s 623
* 624 17
s 625
= 622 626
imp 627 89
all 628
imp 629 89
imp 619 630
all 631
imp 632 89
all 633
imp 634 89
imp 615 635
imp 423 636
all 637
all 638
s 485
+ 545 5
* 640 641
+ 17 642
* 1 641
+ 644 17
* 645 280
+ 646 5
= 643 647
all 648
all 649
all 650
all 651
= 174 624
imp 653 89
all 654
imp 655 89
* 1 624
+ 657 17
= 254 658
imp 659 89
all 660
imp 661 89
imp 662 89
imp 656 663
imp 664 89
* 624 1
= 666 5
imp 667 89
all 668
imp 669 89
+ 254 5
= 671 658
imp 672 89
all 673
imp 674 89
imp 675 89
imp 656 676
imp 677 89
imp 670 678
imp 665 679
all 680
all 681
all 682
all 683
all 684
= 238 117
imp 686 89
all 687
imp 688 89
= 59 132
imp 690 89
all 691
imp 692 89
imp 462 693
imp 427 694
all 695
= 5 658
imp 697 89
all 698
imp 699 89
imp 700 89
imp 656 701
imp 702 89
= 174 254
imp 704 89
all 705
imp 706 89
* 173 282
s 708
= 7 709
imp 710 89
all 711
imp 712 89
* 1 709
+ 714 5
= 289 715
imp 716 89
all 717
imp 718 89
imp 719 89
imp 713 720
imp 721 89
= 117 715
imp 723 89
all 724
imp 725 89
imp 726 89
imp 713 727
imp 728 89
imp 722 729
imp 707 730
all 731
all 732
imp 733 89
imp 703 734
imp 735 89
imp 736 89
all 737
imp 738 89
imp 462 739
imp 696 740
imp 689 741
all 742
all 743
all 744
all 745
imp 522 560
all 747
all 748
all 749
all 750
imp 205 575
all 752
all 753
= 262 255
imp 755 89
all 756
imp 757 89
* 261 5
+ 759 117
= 760 254
* 261 1
+ 762 17
= 763 254
imp 764 209
imp 761 765
imp 758 766
all 767
all 768
all 769
all 770
all 771
all 772
= 174 280
imp 774 89
all 775
imp 776 89
+ 485 17
= 778 132
imp 779 89
all 780
imp 781 89
imp 782 89
imp 777 783
imp 784 89
= 486 132
imp 786 89
all 787
imp 788 89
imp 789 89
imp 484 790
imp 791 89
imp 792 109
imp 785 793
all 794
all 795
all 796
all 797
imp 522 513
all 799
all 800
all 801
all 802
= 7 624
imp 804 89
all 805
imp 806 89
+ 657 5
= 254 808
imp 809 89
all 810
imp 811 89
imp 812 89
imp 807 813
imp 814 89
imp 815 109
imp 665 816
all 817
all 818
all 819
all 820
all 821
= 133 5
imp 823 89
all 824
imp 825 89
* 173 132
s 827
= 7 828
imp 829 89
all 830
imp 831 89
* 1 828
+ 833 5
= 117 834
imp 835 89
all 836
imp 837 89
imp 838 89
imp 832 839
imp 840 89
imp 722 841
imp 707 842
all 843
all 844
imp 845 89
all 846
imp 847 89
imp 826 848
imp 469 849
imp 427 850
all 851
all 852
all 853
all 854
s 759
= 281 856
imp 857 89
all 858
imp 859 89
* 1 856
+ 861 117
= 17 862
imp 863 89
all 864
imp 865 89
imp 866 89
imp 860 867
imp 868 89
= 174 282
imp 870 89
all 871
imp 872 89
* 173 289
s 874
= 7 875
imp 876 89
all 877
imp 878 89
* 1 875
+ 880 5
= 263 881
imp 882 89
all 883
imp 884 89
imp 885 89
imp 879 886
imp 887 89
imp 888 522
imp 873 889
all 890
all 891
imp 892 89
imp 869 893
imp 894 89
imp 895 89
all 896
imp 897 89
imp 898 89
all 899
imp 900 89
all 901
all 902
all 903
all 904
* 173 263
s 906
= 7 907
imp 908 89
all 909
imp 910 89
* 1 907
+ 912 5
= 270 913
imp 914 89
all 915
imp 916 89
imp 917 89
imp 911 918
imp 919 89
imp 920 722
imp 707 921
all 922
all 923
= 174 117
imp 925 89
all 926
imp 927 89
= 254 834
imp 929 89
all 930
imp 931 89
imp 932 89
imp 832 933
imp 934 89
imp 935 722
imp 928 936
imp 924 937
all 938
all 939
all 940
all 941
all 942
all 943
all 944
v n14
= 256 946
imp 947 89
all 948
imp 949 89
v n17
= 174 951
imp 952 89
all 953
imp 954 89
= 7 951
imp 956 89
all 957
imp 958 89
imp 959 89
imp 955 960
imp 961 89
* 951 254
v n16
* 343 964
* 965 132
+ 963 966
v n18
* 968 5
+ 967 969
* 968 1
+ 117 971
= 970 972
imp 973 89
all 974
imp 975 89
imp 976 89
all 977
imp 978 89
* 964 254
* 951 132
+ 980 981
+ 982 969
+ 17 971
= 983 984
imp 985 89
all 986
imp 987 89
imp 988 89
all 989
imp 990 89
imp 991 89
imp 979 992
imp 993 89
imp 994 89
imp 962 995
imp 996 89
imp 329 997
imp 314 998
imp 298 999
imp 279 1000
imp 950 1001
all 1002
all 1003
all 1004
all 1005
all 1006
s 263
+ 1008 1
s 270
* 1010 117
s 1011
= 1009 1012
imp 1013 89
all 1014
imp 1015 89
* 1 1012
+ 1017 263
= 132 1018
imp 1019 89
all 1020
imp 1021 89
imp 1022 89
imp 1016 1023
imp 1024 89
s 289
+ 1026 1
* 1010 5
s 1028
= 1027 1029
imp 1030 89
all 1031
imp 1032 89
* 1 1029
+ 1034 289
= 17 1035
imp 1036 89
all 1037
imp 1038 89
imp 1039 89
imp 1033 1040
imp 1041 89
imp 1042 89
imp 1025 1043
imp 1044 89
imp 1045 89
imp 1007 1046
imp 1047 89
imp 1048 89
imp 253 1049
imp 1050 89
imp 1051 89
imp 237 1052
imp 1053 89
imp 1054 89
all 1055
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
= 174 263
imp 1067 89
all 1068
imp 1069 89
= 7 263
imp 1071 89
all 1072
imp 1073 89
imp 1074 89
imp 1070 1075
imp 1076 89
* 263 254
* 343 289
* 1079 132
+ 1078 1080
* 270 5
+ 1081 1082
* 270 1
+ 117 1084
= 1083 1085
imp 1086 89
all 1087
imp 1088 89
imp 1089 89
all 1090
imp 1091 89
* 289 254
* 263 132
+ 1093 1094
+ 1095 1082
+ 17 1084
= 1096 1097
imp 1098 89
all 1099
imp 1100 89
imp 1101 89
all 1102
imp 1103 89
imp 1104 89
imp 1092 1105
imp 1106 89
s 946
= 256 1108
imp 1109 89
all 1110
imp 1111 89
imp 1112 1001
all 1113
all 1114
all 1115
all 1116
all 1117
s 282
+ 1119 1
s 1010
* 1121 117
s 1122
= 1120 1123
imp 1124 89
all 1125
imp 1126 89
* 1 1123
+ 1128 282
= 132 1129
imp 1130 89
all 1131
imp 1132 89
imp 1133 89
imp 1127 1134
imp 1135 89
* 1121 5
s 1137
= 256 1138
imp 1139 89
all 1140
imp 1141 89
* 1 1138
+ 1143 254
= 17 1144
imp 1145 89
all 1146
imp 1147 89
imp 1148 89
imp 1142 1149
imp 1150 89
imp 1151 89
imp 1136 1152
imp 1153 89
imp 1154 89
imp 1118 1155
imp 1156 89
imp 1157 89
imp 253 1158
imp 1159 89
imp 1160 89
imp 237 1161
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
imp 1107 1175
imp 1077 1176
imp 1066 1177
all 1178
all 1179
all 1180
all 1181
all 1182
all 1183
all 1184
all 1185
= 174 946
imp 1187 89
all 1188
imp 1189 89
= 7 946
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
imp 1190 1195
imp 1196 89
* 946 254
* 343 348
* 1199 132
+ 1198 1200
v n15
* 1202 5
+ 1201 1203
* 1202 1
+ 117 1205
= 1204 1206
imp 1207 89
all 1208
imp 1209 89
imp 1210 89
all 1211
imp 1212 89
* 348 254
* 946 132
+ 1214 1215
+ 1216 1203
+ 17 1205
= 1217 1218
imp 1219 89
all 1220
imp 1221 89
imp 1222 89
all 1223
imp 1224 89
imp 1225 89
imp 1213 1226
imp 1227 89
imp 1228 89
imp 1197 1229
imp 1230 89
imp 329 1231
imp 314 1232
imp 298 1233
imp 279 1234
imp 260 1235
all 1236
all 1237
all 1238
all 1239
all 1240
= 1120 224
imp 1242 89
all 1243
imp 1244 89
+ 229 282
= 132 1246
imp 1247 89
all 1248
imp 1249 89
imp 1250 89
imp 1245 1251
imp 1252 89
= 256 240
imp 1254 89
all 1255
imp 1256 89
+ 245 254
= 17 1258
imp 1259 89
all 1260
imp 1261 89
imp 1262 89
imp 1257 1263
imp 1264 89
imp 1265 89
imp 1253 1266
imp 1267 89
imp 1268 89
imp 1241 1269
imp 1270 89
imp 1271 89
imp 253 1272
imp 1273 89
imp 1274 89
imp 237 1275
imp 1276 89
imp 1277 89
all 1278
imp 1279 89
imp 1280 89
all 1281
imp 1282 89
imp 1283 89
all 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
= 5 51
imp 1290 197
imp 1291 89
imp 1289 1292
all 1293
all 1294
all 1295
all 1296
all 1297
s 330
= 256 1299
imp 1300 89
all 1301
imp 1302 89
= 174 1202
imp 1304 89
all 1305
imp 1306 89
= 7 1202
imp 1308 89
all 1309
imp 1310 89
imp 1311 89
imp 1307 1312
imp 1313 89
* 1202 254
* 343 946
* 1316 132
+ 1315 1317
* 964 5
+ 1318 1319
* 964 1
+ 117 1321
= 1320 1322
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
all 1327
imp 1328 89
* 1202 132
+ 1198 1330
+ 1331 1319
+ 17 1321
= 1332 1333
imp 1334 89
all 1335
imp 1336 89
imp 1337 89
all 1338
imp 1339 89
imp 1340 89
imp 1329 1341
imp 1342 89
imp 1343 89
imp 1314 1344
imp 1345 89
imp 329 1346
imp 314 1347
imp 298 1348
imp 279 1349
imp 1303 1350
all 1351
all 1352
all 1353
all 1354
all 1355
s 1026
* 1357 117
s 1358
= 1120 1359
imp 1360 89
all 1361
imp 1362 89
* 1 1359
+ 1364 282
= 132 1365
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
imp 1363 1370
imp 1371 89
* 1357 5
s 1373
= 256 1374
imp 1375 89
all 1376
imp 1377 89
* 1 1374
+ 1379 254
= 17 1380
imp 1381 89
all 1382
imp 1383 89
imp 1384 89
imp 1378 1385
imp 1386 89
imp 1387 89
imp 1372 1388
imp 1389 89
imp 1390 89
imp 1356 1391
imp 1392 89
imp 1393 89
imp 253 1394
imp 1395 89
imp 1396 89
imp 237 1397
imp 1398 89
imp 1399 89
all 1400
imp 1401 89
imp 1402 89
all 1403
imp 1404 89
imp 1405 89
all 1406
imp 1407 89
imp 1408 89
all 1409
imp 1410 89
= 1120 1012
imp 1412 89
all 1413
imp 1414 89
+ 1017 282
= 132 1416
imp 1417 89
all 1418
imp 1419 89
imp 1420 89
imp 1415 1421
imp 1422 89
= 256 1029
imp 1424 89
all 1425
imp 1426 89
+ 1034 254
= 17 1428
imp 1429 89
all 1430
imp 1431 89
imp 1432 89
imp 1427 1433
imp 1434 89
imp 1435 89
imp 1423 1436
imp 1437 89
imp 1438 89
imp 1007 1439
imp 1440 89
imp 1441 89
imp 253 1442
imp 1443 89
imp 1444 89
imp 237 1445
imp 1446 89
imp 1447 89
all 1448
imp 1449 89
imp 1450 89
all 1451
imp 1452 89
imp 1453 89
all 1454
imp 1455 89
imp 1456 89
all 1457
imp 1458 89
= 262 263
imp 1460 89
all 1461
imp 1462 89
= 281 263
imp 1464 89
all 1465
imp 1466 89
imp 1467 89
imp 1463 1468
imp 1469 89
* 263 117
* 1079 17
+ 1471 1472
+ 1473 1082
+ 254 1084
= 1474 1475
imp 1476 89
all 1477
imp 1478 89
imp 1479 89
all 1480
imp 1481 89
* 289 117
* 263 17
+ 1483 1484
+ 1485 1082
+ 132 1084
= 1486 1487
imp 1488 89
all 1489
imp 1490 89
imp 1491 89
all 1492
imp 1493 89
imp 1494 89
imp 1482 1495
imp 1496 89
imp 1497 89
imp 1470 1498
imp 1499 89
imp 1500 89
imp 1459 1501
imp 1502 89
imp 1503 89
all 1504
imp 1505 89
imp 1506 89
all 1507
imp 1508 89
imp 1411 1509
all 1510
all 1511
all 1512
all 1513
all 1514
all 1515
+ 69 1
= 1517 117
imp 1518 89
imp 619 1519
imp 1520 89
imp 1521 89
all 1522
imp 1523 89
imp 1524 89
all 1525
imp 1526 89
imp 427 1527
all 1528
all 1529
= 17 0
= 1 117
imp 1531 1532
+ 436 5
= 1534 132
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
imp 619 1539
imp 1540 89
imp 689 1541
imp 1542 89
imp 1533 1543
imp 1544 89
imp 1521 1545
all 1546
all 1547
all 1548
all 1549
= 5 0
= 1 17
imp 1551 1552
+ 70 5
= 1554 117
imp 1555 89
all 1556
imp 1557 89
imp 1558 89
imp 575 1559
imp 1560 89
imp 423 1561
imp 1562 89
imp 1553 1563
imp 1564 89
imp 1565 89
all 1566
imp 1567 89
all 1568
all 1569
* 132 5
+ 117 1571
* 132 1
+ 17 1573
= 1572 1574
imp 1575 89
all 1576
imp 1577 89
imp 1578 89
all 1579
imp 1580 89
+ 17 1571
+ 117 1573
= 1582 1583
imp 1584 89
all 1585
imp 1586 89
imp 1587 89
all 1588
imp 1589 89
imp 1581 1590
all 1591
all 1592
all 1593
imp 1531 1551
= 7 132
imp 1596 89
all 1597
imp 1598 89
+ 545 1
= 1600 132
imp 1601 89
imp 1599 1602
imp 1603 89
imp 1604 89
all 1605
imp 1606 89
imp 689 1607
imp 1608 89
imp 1595 1609
imp 1610 89
imp 1521 1611
all 1612
all 1613
all 1614
all 1615
imp 1551 196
imp 423 1524
imp 1618 89
imp 1617 1619
imp 1620 89
imp 1621 89
all 1622
imp 1623 89
all 1624
all 1625
= 281 254
imp 1627 89
all 1628
imp 1629 89
* 132 117
+ 1631 17
= 1632 254
imp 1633 89
imp 1630 1634
imp 1635 89
= 7 254
imp 1637 89
all 1638
imp 1639 89
+ 1571 1
= 1641 254
imp 1642 89
imp 1640 1643
imp 1644 89
= 117 5
= 17 1
imp 1647 89
imp 1646 1648
imp 1649 89
imp 1645 1650
imp 1636 1651
all 1652
all 1653
all 1654
all 1655
all 1656
all 1657
imp 1545 1521
imp 1611 1659
imp 689 1660
all 1661
all 1662
all 1663
all 1664
imp 1545 1518
imp 1611 1666
all 1667
all 1668
all 1669
all 1670
+ 17 153
+ 132 436
= 1672 1673
imp 1674 89
all 1675
imp 1676 89
imp 1677 89
all 1678
imp 1679 89
imp 1565 1680
all 1681
all 1682
all 1683
= 238 254
imp 1685 89
all 1686
imp 1687 89
= 174 289
imp 1689 89
all 1690
imp 1691 89
= 7 289
imp 1693 89
all 1694
imp 1695 89
imp 1696 89
imp 1692 1697
imp 1698 89
* 343 282
* 1700 132
+ 1093 1701
* 263 5
+ 1702 1703
* 263 1
+ 117 1705
= 1704 1706
imp 1707 89
all 1708
imp 1709 89
imp 1710 89
all 1711
imp 1712 89
* 282 254
* 289 132
+ 1714 1715
+ 1716 1703
+ 17 1705
= 1717 1718
imp 1719 89
all 1720
imp 1721 89
imp 1722 89
all 1723
imp 1724 89
imp 1725 89
imp 1713 1726
imp 1727 89
imp 1728 89
imp 1699 1729
imp 1730 89
imp 1731 89
all 1732
imp 1733 89
imp 1734 89
all 1735
imp 1736 89
imp 1688 1737
all 1738
all 1739
all 1740
all 1741
all 1742
= 256 330
imp 1744 89
all 1745
imp 1746 89
imp 1747 1350
all 1748
all 1749
all 1750
all 1751
all 1752
* 1026 117
s 1754
= 1120 1755
imp 1756 89
all 1757
imp 1758 89
* 1 1755
+ 1760 282
= 132 1761
imp 1762 89
all 1763
imp 1764 89
imp 1765 89
imp 1759 1766
imp 1767 89
* 1026 5
s 1769
= 256 1770
imp 1771 89
all 1772
imp 1773 89
* 1 1770
+ 1775 254
= 17 1776
imp 1777 89
all 1778
imp 1779 89
imp 1780 89
imp 1774 1781
imp 1782 89
imp 1783 89
imp 1768 1784
imp 1785 89
imp 1786 89
imp 1753 1787
imp 1788 89
imp 1789 89
imp 253 1790
imp 1791 89
imp 1792 89
imp 237 1793
imp 1794 89
imp 1795 89
all 1796
imp 1797 89
imp 1798 89
all 1799
imp 1800 89
imp 1801 89
all 1802
imp 1803 89
imp 1804 89
all 1805
imp 1806 89
imp 1807 89
all 1808
imp 1809 89
imp 1810 89
all 1811
imp 1812 89
all 1813
imp 689 1814
all 1815
all 1816
all 1817
= 70 5
imp 1819 89
all 1820
imp 1821 89
imp 197 113
imp 1822 1823
all 1824
all 1825
= 8 0
imp 1827 89
all 1828
imp 1829 89
imp 1830 196
all 1831
= 436 18
imp 1833 89
all 1834
imp 1835 89
= 436 5
imp 1837 89
all 1838
imp 1839 89
imp 1836 1840
imp 440 1841
all 1842
all 1843
all 1844
imp 1836 440
imp 1840 1846
all 1847
all 1848
all 1849
+ 0 436
= 1672 1851
imp 1852 89
all 1853
imp 1854 89
imp 1855 89
all 1856
imp 1857 89
imp 1858 1822
all 1859
all 1860
+ 17 132
* 254 5
+ 1862 1863
+ 17 117
* 254 1
+ 1865 1866
= 1864 1867
imp 1868 89
all 1869
imp 1870 89
imp 1871 89
all 1872
imp 1873 89
+ 132 1863
+ 117 1866
= 1875 1876
imp 1877 89
all 1878
imp 1879 89
imp 1880 89
all 1881
imp 1882 89
imp 1874 1883
all 1884
all 1885
all 1886
all 1887
imp 1883 1874
all 1889
all 1890
all 1891
all 1892
imp 1822 1858
all 1894
all 1895
+ 117 17
+ 1897 1573
= 1572 1898
imp 1899 89
all 1900
imp 1901 89
imp 1902 89
all 1903
imp 1904 89
imp 1905 1840
imp 1840 1905
imp 1907 89
imp 1906 1908
imp 1909 89
all 1910
all 1911
all 1912
+ 1865 1
= 1914 5
imp 1915 89
all 1916
imp 1917 89
imp 191 1918
imp 1581 1919
all 1920
all 1921
all 1922
+ 5 117
= 174 1924
imp 1925 89
all 1926
imp 1927 89
imp 1928 113
imp 1581 1929
all 1930
all 1931
all 1932
imp 619 109
imp 928 1934
imp 1581 1935
all 1936
all 1937
all 1938
+ 117 1863
+ 17 1866
= 1940 1941
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
= 1875 1941
imp 1949 89
all 1950
imp 1951 89
imp 1952 89
all 1953
imp 1954 89
imp 1948 1955
imp 1883 1956
all 1957
all 1958
all 1959
all 1960
= 262 270
imp 1962 89
all 1963
imp 1964 89
= 281 270
imp 1966 89
all 1967
imp 1968 89
imp 1969 89
imp 1965 1970
imp 1971 89
= 174 270
imp 1973 89
all 1974
imp 1975 89
= 7 270
imp 1977 89
all 1978
imp 1979 89
imp 1980 89
imp 1976 1981
imp 1982 89
* 270 289
* 343 263
* 1985 282
+ 1984 1986
v n10
* 1988 5
+ 1987 1989
* 1988 1
+ 254 1991
= 1990 1992
imp 1993 89
all 1994
imp 1995 89
imp 1996 89
all 1997
imp 1998 89
* 263 289
* 270 282
+ 2000 2001
+ 2002 1989
+ 132 1991
= 2003 2004
imp 2005 89
all 2006
imp 2007 89
imp 2008 89
all 2009
imp 2010 89
imp 2011 89
imp 1999 2012
imp 2013 89
+ 117 1991
= 1990 2015
imp 2016 89
all 2017
imp 2018 89
imp 2019 89
all 2020
imp 2021 89
+ 17 1991
= 2003 2023
imp 2024 89
all 2025
imp 2026 89
imp 2027 89
all 2028
imp 2029 89
imp 2030 89
imp 2022 2031
imp 2032 89
imp 2033 1650
imp 2014 2034
imp 1983 2035
imp 1972 2036
all 2037
all 2038
all 2039
all 2040
all 2041
all 2042
all 2043
all 2044
all 2045
imp 1459 1650
imp 1066 2047
all 2048
all 2049
all 2050
all 2051
all 2052
all 2053
all 2054
all 2055
imp 1107 89
imp 1077 2057
imp 2058 89
imp 1175 2059
imp 1066 2060
all 2061
all 2062
all 2063
all 2064
all 2065
all 2066
all 2067
all 2068
= 222 282
imp 2070 89
all 2071
imp 2072 89
= 7 282
imp 2074 89
all 2075
imp 2076 89
imp 2077 89
imp 873 2078
imp 2079 89
imp 1807 2080
imp 2073 2081
all 2082
all 2083
all 2084
all 2085
all 2086
all 2087
+ 17 436
= 1672 2089
imp 2090 89
all 2091
imp 2092 89
imp 2093 89
all 2094
imp 2095 89
all 2096
all 2097
* 117 51
* 17 0
* 343 2100
+ 2099 2101
+ 2102 1571
= 2103 1583
imp 2104 89
all 2105
imp 2106 89
imp 2107 89
all 2108
imp 2109 89
* 117 0
* 17 51
+ 2111 2112
+ 2113 1571
= 2114 1574
imp 2115 89
all 2116
imp 2117 89
imp 2118 89
all 2119
imp 2120 89
imp 2121 89
imp 2110 2122
imp 2123 89
all 2124
all 2125
all 2126
+ 138 1863
+ 1897 1866
= 2128 2129
imp 2130 89
all 2131
imp 2132 89
imp 2133 89
all 2134
imp 2135 89
imp 1883 2136
all 2137
all 2138
all 2139
all 2140
* 282 5
+ 254 2142
* 282 1
+ 132 2144
= 2143 2145
imp 2146 89
all 2147
imp 2148 89
imp 2149 89
all 2150
imp 2151 89
+ 117 2142
+ 17 2144
= 2153 2154
imp 2155 89
all 2156
imp 2157 89
imp 2158 89
all 2159
imp 2160 89
+ 254 117
+ 2162 2142
+ 138 2144
= 2163 2164
imp 2165 89
all 2166
imp 2167 89
imp 2168 89
all 2169
imp 2170 89
imp 2161 2171
imp 2152 2172
all 2173
all 2174
all 2175
all 2176
all 2177
+ 151 1863
+ 545 1866
= 2179 2180
imp 2181 89
all 2182
imp 2183 89
imp 2184 89
all 2185
imp 2186 89
imp 1883 2187
all 2188
all 2189
all 2190
all 2191
* 17 132
+ 2193 1863
* 17 117
+ 2195 1866
= 2194 2196
imp 2197 89
all 2198
imp 2199 89
imp 2200 89
all 2201
imp 2202 89
imp 1883 2203
all 2204
all 2205
all 2206
all 2207
* 254 117
+ 2209 2142
+ 151 2144
= 2210 2211
imp 2212 89
all 2213
imp 2214 89
imp 2215 89
all 2216
imp 2217 89
imp 2161 2218
imp 2152 2219
all 2220
all 2221
all 2222
all 2223
all 2224
* 344 270
* 1988 263
* 343 2227
+ 2226 2228
* 946 5
+ 2229 2230
* 946 1
+ 254 2232
= 2231 2233
imp 2234 89
all 2235
imp 2236 89
imp 2237 89
all 2238
imp 2239 89
* 344 263
* 1988 270
+ 2241 2242
+ 2243 2230
+ 132 2232
= 2244 2245
imp 2246 89
all 2247
imp 2248 89
imp 2249 89
all 2250
imp 2251 89
imp 2252 89
imp 2240 2253
imp 2254 89
* 348 270
* 343 330
* 2257 263
+ 2256 2258
+ 2259 2230
+ 289 2232
= 2260 2261
imp 2262 89
all 2263
imp 2264 89
imp 2265 89
all 2266
imp 2267 89
* 330 270
* 348 263
+ 2269 2270
+ 2271 2230
+ 282 2232
= 2272 2273
imp 2274 89
all 2275
imp 2276 89
imp 2277 89
all 2278
imp 2279 89
imp 2280 89
imp 2268 2281
imp 2282 89
* 2257 132
+ 1214 2284
+ 2285 2230
+ 117 2232
= 2286 2287
imp 2288 89
all 2289
imp 2290 89
imp 2291 89
all 2292
imp 2293 89
* 348 132
+ 342 2295
+ 2296 2230
+ 17 2232
= 2297 2298
imp 2299 89
all 2300
imp 2301 89
imp 2302 89
all 2303
imp 2304 89
imp 2305 89
imp 2294 2306
imp 2307 89
* 344 289
* 1988 282
* 343 2310
+ 2309 2311
+ 2312 2230
= 2313 2287
imp 2314 89
all 2315
imp 2316 89
imp 2317 89
all 2318
imp 2319 89
* 344 282
* 1988 289
+ 2321 2322
+ 2323 2230
= 2324 2298
imp 2325 89
all 2326
imp 2327 89
imp 2328 89
all 2329
imp 2330 89
imp 2331 89
imp 2320 2332
imp 2333 89
imp 2308 2334
imp 2283 2335
imp 2255 2336
all 2337
all 2338
all 2339
all 2340
all 2341
all 2342
all 2343
all 2344
all 2345
all 2346
all 2347
all 2348
all 2349
v n20
= 174 2351
imp 2352 89
all 2353
imp 2354 89
= 7 2351
imp 2356 89
all 2357
imp 2358 89
imp 2359 89
imp 2355 2360
imp 2361 89
* 2351 254
v n19
* 343 2364
* 2365 132
+ 2363 2366
v n21
* 2368 5
+ 2367 2369
* 2368 1
+ 117 2371
= 2370 2372
imp 2373 89
all 2374
imp 2375 89
imp 2376 89
all 2377
imp 2378 89
* 2364 254
* 2351 132
+ 2380 2381
+ 2382 2369
+ 17 2371
= 2383 2384
imp 2385 89
all 2386
imp 2387 89
imp 2388 89
all 2389
imp 2390 89
imp 2391 89
imp 2379 2392
imp 2393 89
imp 2394 89
imp 2362 2395
imp 2396 89
imp 329 2397
imp 314 2398
imp 298 2399
imp 279 2400
imp 950 2401
all 2402
all 2403
all 2404
all 2405
all 2406
imp 2407 1046
imp 2408 89
imp 2409 89
imp 253 2410
imp 2411 89
imp 2412 89
imp 237 2413
imp 2414 89
imp 2415 89
all 2416
imp 2417 89
imp 2418 89
all 2419
imp 2420 89
imp 2421 89
all 2422
imp 2423 89
imp 2424 89
all 2425
imp 2426 89
+ 951 946
= 256 2428
imp 2429 89
all 2430
imp 2431 89
imp 2432 2401
all 2433
all 2434
all 2435
all 2436
all 2437
+ 330 270
s 2439
* 2440 117
s 2441
= 1120 2442
imp 2443 89
all 2444
imp 2445 89
* 1 2442
+ 2447 282
= 132 2448
imp 2449 89
all 2450
imp 2451 89
imp 2452 89
imp 2446 2453
imp 2454 89
* 2440 5
s 2456
= 256 2457
imp 2458 89
all 2459
imp 2460 89
* 1 2457
+ 2462 254
= 17 2463
imp 2464 89
all 2465
imp 2466 89
imp 2467 89
imp 2461 2468
imp 2469 89
imp 2470 89
imp 2455 2471
imp 2472 89
imp 2473 89
imp 2438 2474
imp 2475 89
imp 2476 89
imp 253 2477
imp 2478 89
imp 2479 89
imp 237 2480
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
all 2486
imp 2487 89
imp 2488 89
all 2489
imp 2490 89
imp 2491 89
all 2492
imp 2493 89
* 343 1715
+ 1078 2495
* 330 5
+ 2496 2497
* 330 1
+ 117 2499
= 2498 2500
imp 2501 89
all 2502
imp 2503 89
imp 2504 89
all 2505
imp 2506 89
+ 1094 1093
+ 2508 2497
+ 17 2499
= 2509 2510
imp 2511 89
all 2512
imp 2513 89
imp 2514 89
all 2515
imp 2516 89
imp 2517 89
imp 2507 2518
imp 2519 89
imp 2494 2520
imp 2427 2521
all 2522
all 2523
all 2524
all 2525
all 2526
imp 1807 2527
all 2528
all 2529
all 2530
all 2531
all 2532
all 2533
imp 2534 89
imp 2088 2535
imp 2536 89
imp 2537 89
imp 2069 2538
imp 2539 89
imp 2540 89
imp 2056 2541
imp 2542 89
imp 2543 89
imp 1818 2544
imp 2545 89
imp 2546 89
imp 1516 2547
imp 2548 89
imp 2549 89
imp 1298 2550
imp 2551 89
imp 2552 89
imp 1186 2553
imp 2554 89
hyp
mp 414 2556 2556
mp 1186 2556 2556
mp 1298 2556 2556
mp 1516 2556 2556
mp 1818 2556 2556
mp 2056 2556 2556
mp 2069 2556 2556
mp 2088 2556 2556
mp 2534 2564 2556
intro 2565
mp 2537 2563 2566
intro 2567
mp 2540 2562 2568
intro 2569
mp 2543 2561 2570
intro 2571
mp 2546 2560 2572
intro 2573
mp 2549 2559 2574
intro 2575
mp 2552 2558 2576
intro 2577
mp 2555 2557 2578
intro 2579
intro 2580
imp 1112 2401
all 2582
all 2583
all 2584
all 2585
all 2586
= 1009 1123
imp 2588 89
all 2589
imp 2590 89
+ 1128 263
= 132 2592
imp 2593 89
all 2594
imp 2595 89
imp 2596 89
imp 2591 2597
imp 2598 89
= 1027 1138
imp 2600 89
all 2601
imp 2602 89
+ 1143 289
= 17 2604
imp 2605 89
all 2606
imp 2607 89
imp 2608 89
imp 2603 2609
imp 2610 89
imp 2611 89
imp 2599 2612
imp 2613 89
imp 2614 89
imp 2587 2615
imp 2616 89
imp 2617 89
imp 253 2618
imp 2619 89
imp 2620 89
imp 237 2621
imp 2622 89
imp 2623 89
all 2624
imp 2625 89
imp 2626 89
all 2627
imp 2628 89
imp 2629 89
all 2630
imp 2631 89
imp 2632 89
all 2633
imp 2634 89
+ 951 1108
= 256 2636
imp 2637 89
all 2638
imp 2639 89
imp 2640 2401
all 2641
all 2642
all 2643
all 2644
all 2645
+ 330 1010
s 2647
* 2648 117
s 2649
= 1120 2650
imp 2651 89
all 2652
imp 2653 89
* 1 2650
+ 2655 282
= 132 2656
imp 2657 89
all 2658
imp 2659 89
imp 2660 89
imp 2654 2661
imp 2662 89
* 2648 5
s 2664
= 256 2665
imp 2666 89
all 2667
imp 2668 89
* 1 2665
+ 2670 254
= 17 2671
imp 2672 89
all 2673
imp 2674 89
imp 2675 89
imp 2669 2676
imp 2677 89
imp 2678 89
imp 2663 2679
imp 2680 89
imp 2681 89
imp 2646 2682
imp 2683 89
imp 2684 89
imp 253 2685
imp 2686 89
imp 2687 89
imp 237 2688
imp 2689 89
imp 2690 89
all 2691
imp 2692 89
imp 2693 89
all 2694
imp 2695 89
imp 2696 89
all 2697
imp 2698 89
imp 2699 89
all 2700
imp 2701 89
imp 2702 2520
imp 2635 2703
all 2704
all 2705
all 2706
all 2707
imp 2526 2708
all 2709
= 174 2364
imp 2711 89
all 2712
imp 2713 89
= 7 2364
imp 2715 89
all 2716
imp 2717 89
imp 2718 89
imp 2714 2719
imp 2720 89
* 343 968
* 2722 132
+ 2380 2723
* 2351 5
+ 2724 2725
* 2351 1
+ 117 2727
= 2726 2728
imp 2729 89
all 2730
imp 2731 89
imp 2732 89
all 2733
imp 2734 89
* 968 254
* 2364 132
+ 2736 2737
+ 2738 2725
+ 17 2727
= 2739 2740
imp 2741 89
all 2742
imp 2743 89
imp 2744 89
all 2745
imp 2746 89
imp 2747 89
imp 2735 2748
imp 2749 89
imp 2750 89
imp 2721 2751
imp 2752 89
imp 329 2753
imp 314 2754
imp 298 2755
imp 279 2756
imp 260 2757
all 2758
all 2759
all 2760
all 2761
all 2762
= 1009 224
imp 2764 89
all 2765
imp 2766 89
+ 229 263
= 132 2768
imp 2769 89
all 2770
imp 2771 89
imp 2772 89
imp 2767 2773
imp 2774 89
= 1027 240
imp 2776 89
all 2777
imp 2778 89
+ 245 289
= 17 2780
imp 2781 89
all 2782
imp 2783 89
imp 2784 89
imp 2779 2785
imp 2786 89
imp 2787 89
imp 2775 2788
imp 2789 89
imp 2790 89
imp 2763 2791
imp 2792 89
imp 2793 89
imp 253 2794
imp 2795 89
imp 2796 89
imp 237 2797
imp 2798 89
imp 2799 89
all 2800
imp 2801 89
imp 2802 89
all 2803
imp 2804 89
imp 2805 89
all 2806
imp 2807 89
imp 2808 89
all 2809
imp 2810 89
+ 964 0
= 256 2812
imp 2813 89
all 2814
imp 2815 89
imp 2816 2757
all 2817
all 2818
all 2819
all 2820
all 2821
+ 344 0
s 2823
* 2824 117
s 2825
= 1120 2826
imp 2827 89
all 2828
imp 2829 89
* 1 2826
+ 2831 282
= 132 2832
imp 2833 89
all 2834
imp 2835 89
imp 2836 89
imp 2830 2837
imp 2838 89
* 2824 5
s 2840
= 256 2841
imp 2842 89
all 2843
imp 2844 89
* 1 2841
+ 2846 254
= 17 2847
imp 2848 89
all 2849
imp 2850 89
imp 2851 89
imp 2845 2852
imp 2853 89
imp 2854 89
imp 2839 2855
imp 2856 89
imp 2857 89
imp 2822 2858
imp 2859 89
imp 2860 89
imp 253 2861
imp 2862 89
imp 2863 89
imp 237 2864
imp 2865 89
imp 2866 89
all 2867
imp 2868 89
imp 2869 89
all 2870
imp 2871 89
imp 2872 89
all 2873
imp 2874 89
imp 2875 89
all 2876
imp 2877 89
* 282 132
* 343 2879
+ 1093 2880
* 344 5
+ 2881 2882
* 344 1
+ 117 2884
= 2883 2885
imp 2886 89
all 2887
imp 2888 89
imp 2889 89
all 2890
imp 2891 89
+ 1715 1714
+ 2893 2882
+ 17 2884
= 2894 2895
imp 2896 89
all 2897
imp 2898 89
imp 2899 89
all 2900
imp 2901 89
imp 2902 89
imp 2892 2903
imp 2904 89
imp 2878 2905
imp 2811 2906
all 2907
all 2908
all 2909
all 2910
ind 2526
* 263 282
* 289 17
* 343 2914
+ 2913 2915
+ 2916 2497
+ 132 2499
= 2917 2918
imp 2919 89
all 2920
imp 2921 89
imp 2922 89
all 2923
imp 2924 89
* 289 282
+ 1484 2926
+ 2927 2497
= 2928 2500
imp 2929 89
all 2930
imp 2931 89
imp 2932 89
all 2933
imp 2934 89
imp 2935 89
imp 2925 2936
imp 2937 89
= 117 51
imp 1531 89
imp 2939 2940
imp 260 2401
all 2942
all 2943
all 2944
all 2945
all 2946
+ 1010 1
= 2948 224
imp 2949 89
all 2950
imp 2951 89
+ 229 270
= 132 2953
imp 2954 89
all 2955
imp 2956 89
imp 2957 89
imp 2952 2958
imp 2959 89
imp 2960 1266
imp 2961 89
imp 2962 89
imp 2947 2963
imp 2964 89
imp 2965 89
imp 253 2966
imp 2967 89
imp 2968 89
imp 237 2969
imp 2970 89
imp 2971 89
all 2972
imp 2973 89
imp 2974 89
all 2975
imp 2976 89
imp 2977 89
all 2978
imp 2979 89
imp 2980 89
all 2981
imp 2982 89
= 132 51
imp 2984 197
imp 2985 89
imp 2983 2986
= 174 2368
imp 2988 89
all 2989
imp 2990 89
= 7 2368
imp 2992 89
all 2993
imp 2994 89
imp 2995 89
imp 2991 2996
imp 2997 89
* 2368 254
* 343 2351
* 3000 132
+ 2999 3001
v n22
* 3003 5
+ 3002 3004
* 3003 1
+ 117 3006
= 3005 3007
imp 3008 89
all 3009
imp 3010 89
imp 3011 89
all 3012
imp 3013 89
* 2368 132
+ 2363 3015
+ 3016 3004
+ 17 3006
= 3017 3018
imp 3019 89
all 3020
imp 3021 89
imp 3022 89
all 3023
imp 3024 89
imp 3025 89
imp 3014 3026
imp 3027 89
imp 3028 89
imp 2998 3029
imp 3030 89
imp 329 3031
imp 314 3032
imp 298 3033
imp 279 3034
imp 260 3035
all 3036
all 3037
all 3038
all 3039
all 3040
imp 3041 1269
imp 3042 89
imp 3043 89
imp 253 3044
imp 3045 89
imp 3046 89
imp 237 3047
imp 3048 89
imp 3049 89
all 3050
imp 3051 89
imp 3052 89
all 3053
imp 3054 89
imp 3055 89
all 3056
imp 3057 89
imp 3058 89
all 3059
imp 3060 89
imp 3061 1292
all 3062
= 174 3003
imp 3064 89
all 3065
imp 3066 89
= 7 3003
imp 3068 89
all 3069
imp 3070 89
imp 3071 89
imp 3067 3072
imp 3073 89
* 3003 254
+ 3075 1200
v n23
* 3077 5
+ 3076 3078
* 3077 1
+ 117 3080
= 3079 3081
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
all 3086
imp 3087 89
* 3003 132
+ 1214 3089
+ 3090 3078
+ 17 3080
= 3091 3092
imp 3093 89
all 3094
imp 3095 89
imp 3096 89
all 3097
imp 3098 89
imp 3099 89
imp 3088 3100
imp 3101 89
imp 3102 89
imp 3074 3103
imp 3104 89
imp 329 3105
imp 314 3106
imp 298 3107
imp 279 3108
imp 260 3109
all 3110
all 3111
all 3112
all 3113
all 3114
imp 3115 1269
imp 3116 89
imp 3117 89
imp 253 3118
imp 3119 89
imp 3120 89
imp 237 3121
imp 3122 89
imp 3123 89
all 3124
imp 3125 89
imp 3126 89
all 3127
imp 3128 89
imp 3129 89
all 3130
imp 3131 89
imp 3132 89
all 3133
imp 3134 89
imp 3135 1292
all 3136
all 3137
= 174 3077
imp 3139 89
all 3140
imp 3141 89
= 7 3077
imp 3143 89
all 3144
imp 3145 89
imp 3146 89
imp 3142 3147
imp 3148 89
v n24
* 3150 5
+ 1201 3151
* 3150 1
+ 117 3153
= 3152 3154
imp 3155 89
all 3156
imp 3157 89
imp 3158 89
all 3159
imp 3160 89
+ 1216 3151
+ 17 3153
= 3162 3163
imp 3164 89
all 3165
imp 3166 89
imp 3167 89
all 3168
imp 3169 89
imp 3170 89
imp 3161 3171
imp 3172 89
imp 3173 89
imp 3149 3174
imp 3175 89
imp 329 3176
imp 314 3177
imp 298 3178
imp 279 3179
imp 260 3180
all 3181
all 3182
all 3183
all 3184
all 3185
imp 3186 1269
imp 3187 89
imp 3188 89
imp 253 3189
imp 3190 89
imp 3191 89
imp 237 3192
imp 3193 89
imp 3194 89
all 3195
imp 3196 89
imp 3197 89
all 3198
imp 3199 89
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
imp 3206 1292
all 3207
all 3208
all 3209
spec 1297 270 2556
spec 3210 263 3211
spec 3138 289 3212
spec 3063 117 3213
spec 2987 17 3214
mp 2811 3215 2556
mp 1531 2556 2556
intro 3217
intro 3218
mp 2941 3216 3219
intro 3220
dne 3221
refl 17
law 3223
subst 1532 17 0 3222 3224
* 289 0
* 343 3226
+ 1484 3227
+ 3228 2497
= 3229 2918
imp 3230 89
all 3231
imp 3232 89
imp 3233 89
all 3234
imp 3235 89
* 263 0
+ 3237 2914
+ 3238 2497
= 3239 2500
imp 3240 89
all 3241
imp 3242 89
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
imp 3236 3247
imp 3248 89
= 1 132
mp 2939 2556 2556
intro 3251
intro 3252
mp 2941 3216 3253
intro 3254
dne 3255
refl 117
law 3257
subst 3250 117 51 3256 3258
* 263 51
+ 3260 3227
+ 3261 2497
= 3262 2918
imp 3263 89
all 3264
imp 3265 89
imp 3266 89
all 3267
imp 3268 89
* 289 51
+ 3237 3270
+ 3271 2497
= 3272 2510
imp 3273 89
all 3274
imp 3275 89
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
imp 3269 3280
imp 3281 89
= 254 5
= 132 1
imp 3284 89
imp 3283 3285
= 256 964
imp 3287 89
all 3288
imp 3289 89
imp 3290 2757
all 3291
all 3292
all 3293
all 3294
all 3295
s 344
* 3297 117
s 3298
= 1120 3299
imp 3300 89
all 3301
imp 3302 89
* 1 3299
+ 3304 282
= 132 3305
imp 3306 89
all 3307
imp 3308 89
imp 3309 89
imp 3303 3310
imp 3311 89
* 3297 5
s 3313
= 256 3314
imp 3315 89
all 3316
imp 3317 89
* 1 3314
+ 3319 254
= 17 3320
imp 3321 89
all 3322
imp 3323 89
imp 3324 89
imp 3318 3325
imp 3326 89
imp 3327 89
imp 3312 3328
imp 3329 89
imp 3330 89
imp 3296 3331
imp 3332 89
imp 3333 89
imp 253 3334
imp 3335 89
imp 3336 89
imp 237 3337
imp 3338 89
imp 3339 89
all 3340
imp 3341 89
imp 3342 89
all 3343
imp 3344 89
imp 3345 89
all 3346
imp 3347 89
imp 3348 89
all 3349
imp 3350 89
s 1988
+ 3352 1
= 3353 3299
imp 3354 89
all 3355
imp 3356 89
+ 3304 1988
= 132 3358
imp 3359 89
all 3360
imp 3361 89
imp 3362 89
imp 3357 3363
imp 3364 89
= 2948 3314
imp 3366 89
all 3367
imp 3368 89
+ 3319 270
= 17 3370
imp 3371 89
all 3372
imp 3373 89
imp 3374 89
imp 3369 3375
imp 3376 89
imp 3377 89
imp 3365 3378
imp 3379 89
imp 3380 89
imp 3296 3381
imp 3382 89
imp 3383 89
imp 253 3384
imp 3385 89
imp 3386 89
imp 237 3387
imp 3388 89
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
all 3393
imp 3394 89
imp 3395 89
all 3396
imp 3397 89
imp 3398 89
all 3399
imp 3400 89
= 256 951
imp 3402 89
all 3403
imp 3404 89
imp 3405 2401
all 3406
all 3407
all 3408
all 3409
all 3410
+ 3297 1
* 1299 117
s 3413
= 3412 3414
imp 3415 89
all 3416
imp 3417 89
* 1 3414
+ 3419 344
= 132 3420
imp 3421 89
all 3422
imp 3423 89
imp 3424 89
imp 3418 3425
imp 3426 89
* 1299 5
s 3428
= 3353 3429
imp 3430 89
all 3431
imp 3432 89
* 1 3429
+ 3434 1988
= 17 3435
imp 3436 89
all 3437
imp 3438 89
imp 3439 89
imp 3433 3440
imp 3441 89
imp 3442 89
imp 3427 3443
imp 3444 89
imp 3445 89
imp 3411 3446
imp 3447 89
imp 3448 89
imp 253 3449
imp 3450 89
imp 3451 89
imp 237 3452
imp 3453 89
imp 3454 89
all 3455
imp 3456 89
imp 3457 89
all 3458
imp 3459 89
imp 3460 89
all 3461
imp 3462 89
imp 3463 89
all 3464
imp 3465 89
= 1027 3414
imp 3467 89
all 3468
imp 3469 89
+ 3419 289
= 132 3471
imp 3472 89
all 3473
imp 3474 89
imp 3475 89
imp 3470 3476
imp 3477 89
= 256 3429
imp 3479 89
all 3480
imp 3481 89
+ 3434 254
= 17 3483
imp 3484 89
all 3485
imp 3486 89
imp 3487 89
imp 3482 3488
imp 3489 89
imp 3490 89
imp 3478 3491
imp 3492 89
imp 3493 89
imp 3411 3494
imp 3495 89
imp 3496 89
imp 253 3497
imp 3498 89
imp 3499 89
imp 237 3500
imp 3501 89
imp 3502 89
all 3503
imp 3504 89
imp 3505 89
all 3506
imp 3507 89
imp 3508 89
all 3509
imp 3510 89
imp 3511 89
all 3512
imp 3513 89
= 282 17
= 254 1
imp 3516 89
imp 3515 3517
imp 3518 89
imp 3514 3519
imp 3466 3520
= 256 968
imp 3522 89
all 3523
imp 3524 89
imp 3525 3035
all 3526
all 3527
all 3528
all 3529
all 3530
+ 1299 1
s 348
* 3533 117
s 3534
= 3532 3535
imp 3536 89
all 3537
imp 3538 89
* 1 3535
+ 3540 330
= 132 3541
imp 3542 89
all 3543
imp 3544 89
imp 3545 89
imp 3539 3546
imp 3547 89
* 3533 5
s 3549
= 3412 3550
imp 3551 89
all 3552
imp 3553 89
* 1 3550
+ 3555 344
= 17 3556
imp 3557 89
all 3558
imp 3559 89
imp 3560 89
imp 3554 3561
imp 3562 89
imp 3563 89
imp 3548 3564
imp 3565 89
imp 3566 89
imp 3531 3567
imp 3568 89
imp 3569 89
imp 253 3570
imp 3571 89
imp 3572 89
imp 237 3573
imp 3574 89
imp 3575 89
all 3576
imp 3577 89
imp 3578 89
all 3579
imp 3580 89
imp 3581 89
all 3582
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
= 1120 3535
imp 3588 89
all 3589
imp 3590 89
+ 3540 282
= 132 3592
imp 3593 89
all 3594
imp 3595 89
imp 3596 89
imp 3591 3597
imp 3598 89
= 256 3550
imp 3600 89
all 3601
imp 3602 89
+ 3555 254
= 17 3604
imp 3605 89
all 3606
imp 3607 89
imp 3608 89
imp 3603 3609
imp 3610 89
imp 3611 89
imp 3599 3612
imp 3613 89
imp 3614 89
imp 3531 3615
imp 3616 89
imp 3617 89
imp 253 3618
imp 3619 89
imp 3620 89
imp 237 3621
imp 3622 89
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
all 3627
imp 3628 89
imp 3629 89
all 3630
imp 3631 89
imp 3632 89
all 3633
imp 3634 89
= 289 5
= 282 1
imp 3637 89
imp 3636 3638
imp 3639 89
imp 3635 3640
imp 3587 3641
all 3642
= 256 2364
imp 3644 89
all 3645
imp 3646 89
* 343 2368
* 3648 132
+ 3075 3649
+ 3650 3078
= 3651 3081
imp 3652 89
all 3653
imp 3654 89
imp 3655 89
all 3656
imp 3657 89
+ 2999 3089
+ 3659 3078
= 3660 3092
imp 3661 89
all 3662
imp 3663 89
imp 3664 89
all 3665
imp 3666 89
imp 3667 89
imp 3658 3668
imp 3669 89
imp 3670 89
imp 3074 3671
imp 3672 89
imp 329 3673
imp 314 3674
imp 298 3675
imp 279 3676
imp 3647 3677
all 3678
all 3679
all 3680
all 3681
all 3682
+ 3533 1
* 1108 117
s 3685
= 3684 3686
imp 3687 89
all 3688
imp 3689 89
* 1 3686
+ 3691 348
= 132 3692
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
imp 3690 3697
imp 3698 89
* 1108 5
s 3700
= 1027 3701
imp 3702 89
all 3703
imp 3704 89
* 1 3701
+ 3706 289
= 17 3707
imp 3708 89
all 3709
imp 3710 89
imp 3711 89
imp 3705 3712
imp 3713 89
imp 3714 89
imp 3699 3715
imp 3716 89
imp 3717 89
imp 3683 3718
imp 3719 89
imp 3720 89
imp 253 3721
imp 3722 89
imp 3723 89
imp 237 3724
imp 3725 89
imp 3726 89
all 3727
imp 3728 89
imp 3729 89
all 3730
imp 3731 89
imp 3732 89
all 3733
imp 3734 89
imp 3735 89
all 3736
imp 3737 89
= 1120 3686
imp 3739 89
all 3740
imp 3741 89
+ 3691 282
= 132 3743
imp 3744 89
all 3745
imp 3746 89
imp 3747 89
imp 3742 3748
imp 3749 89
= 256 3701
imp 3751 89
all 3752
imp 3753 89
+ 3706 254
= 17 3755
imp 3756 89
all 3757
imp 3758 89
imp 3759 89
imp 3754 3760
imp 3761 89
imp 3762 89
imp 3750 3763
imp 3764 89
imp 3765 89
imp 3683 3766
imp 3767 89
imp 3768 89
imp 253 3769
imp 3770 89
imp 3771 89
imp 237 3772
imp 3773 89
imp 3774 89
all 3775
imp 3776 89
imp 3777 89
all 3778
imp 3779 89
imp 3780 89
all 3781
imp 3782 89
imp 3783 89
all 3784
imp 3785 89
= 263 5
imp 3787 1648
imp 3788 89
imp 3786 3789
imp 3738 3790
all 3791
all 3792
= 256 2351
imp 3794 89
all 3795
imp 3796 89
* 3077 254
* 343 3003
* 3799 132
+ 3798 3800
+ 3801 3151
= 3802 3154
imp 3803 89
all 3804
imp 3805 89
imp 3806 89
all 3807
imp 3808 89
* 3077 132
+ 3075 3810
+ 3811 3151
= 3812 3163
imp 3813 89
all 3814
imp 3815 89
imp 3816 89
all 3817
imp 3818 89
imp 3819 89
imp 3809 3820
imp 3821 89
imp 3822 89
imp 3149 3823
imp 3824 89
imp 329 3825
imp 314 3826
imp 298 3827
imp 279 3828
imp 3797 3829
all 3830
all 3831
all 3832
all 3833
all 3834
s 1202
* 3836 117
s 3837
= 1009 3838
imp 3839 89
all 3840
imp 3841 89
* 1 3838
+ 3843 263
= 132 3844
imp 3845 89
all 3846
imp 3847 89
imp 3848 89
imp 3842 3849
imp 3850 89
* 3836 5
s 3852
= 1027 3853
imp 3854 89
all 3855
imp 3856 89
* 1 3853
+ 3858 289
= 17 3859
imp 3860 89
all 3861
imp 3862 89
imp 3863 89
imp 3857 3864
imp 3865 89
imp 3866 89
imp 3851 3867
imp 3868 89
imp 3869 89
imp 3835 3870
imp 3871 89
imp 3872 89
imp 253 3873
imp 3874 89
imp 3875 89
imp 237 3876
imp 3877 89
imp 3878 89
all 3879
imp 3880 89
imp 3881 89
all 3882
imp 3883 89
imp 3884 89
all 3885
imp 3886 89
imp 3887 89
all 3888
imp 3889 89
= 1120 3838
imp 3891 89
all 3892
imp 3893 89
+ 3843 282
= 132 3895
imp 3896 89
all 3897
imp 3898 89
imp 3899 89
imp 3894 3900
imp 3901 89
= 256 3853
imp 3903 89
all 3904
imp 3905 89
+ 3858 254
= 17 3907
imp 3908 89
all 3909
imp 3910 89
imp 3911 89
imp 3906 3912
imp 3913 89
imp 3914 89
imp 3902 3915
imp 3916 89
imp 3917 89
imp 3835 3918
imp 3919 89
imp 3920 89
imp 253 3921
imp 3922 89
imp 3923 89
imp 237 3924
imp 3925 89
imp 3926 89
all 3927
imp 3928 89
imp 3929 89
all 3930
imp 3931 89
imp 3932 89
all 3933
imp 3934 89
imp 3935 89
all 3936
imp 3937 89
imp 3938 1650
imp 3890 3939
all 3940
all 3941
all 3942
= 174 3150
imp 3944 89
all 3945
imp 3946 89
= 7 3150
imp 3948 89
all 3949
imp 3950 89
imp 3951 89
imp 3947 3952
imp 3953 89
* 3150 254
* 343 3077
* 3956 132
+ 3955 3957
v n25
* 3959 5
+ 3958 3960
* 3959 1
+ 117 3962
= 3961 3963
imp 3964 89
all 3965
imp 3966 89
imp 3967 89
all 3968
imp 3969 89
* 3150 132
+ 3798 3971
+ 3972 3960
+ 17 3962
= 3973 3974
imp 3975 89
all 3976
imp 3977 89
imp 3978 89
all 3979
imp 3980 89
imp 3981 89
imp 3970 3982
imp 3983 89
imp 3984 89
imp 3954 3985
imp 3986 89
imp 329 3987
imp 314 3988
imp 298 3989
imp 279 3990
imp 950 3991
all 3992
all 3993
all 3994
all 3995
all 3996
imp 3997 1046
imp 3998 89
imp 3999 89
imp 253 4000
imp 4001 89
imp 4002 89
imp 237 4003
imp 4004 89
imp 4005 89
all 4006
imp 4007 89
imp 4008 89
all 4009
imp 4010 89
imp 4011 89
all 4012
imp 4013 89
imp 4014 89
all 4015
imp 4016 89
imp 3997 1439
imp 4018 89
imp 4019 89
imp 253 4020
imp 4021 89
imp 4022 89
imp 237 4023
imp 4024 89
imp 4025 89
all 4026
imp 4027 89
imp 4028 89
all 4029
imp 4030 89
imp 4031 89
all 4032
imp 4033 89
imp 4034 89
all 4035
imp 4036 89
imp 4037 1650
imp 4017 4038
all 4039
all 4040
all 4041
all 4042
= 174 3959
imp 4044 89
all 4045
imp 4046 89
= 7 3959
imp 4048 89
all 4049
imp 4050 89
imp 4051 89
imp 4047 4052
imp 4053 89
* 3959 254
+ 4055 966
v n26
* 4057 5
+ 4056 4058
* 4057 1
+ 117 4060
= 4059 4061
imp 4062 89
all 4063
imp 4064 89
imp 4065 89
all 4066
imp 4067 89
* 3959 132
+ 980 4069
+ 4070 4058
+ 17 4060
= 4071 4072
imp 4073 89
all 4074
imp 4075 89
imp 4076 89
all 4077
imp 4078 89
imp 4079 89
imp 4068 4080
imp 4081 89
imp 4082 89
imp 4054 4083
imp 4084 89
imp 329 4085
imp 314 4086
imp 298 4087
imp 279 4088
imp 950 4089
all 4090
all 4091
all 4092
all 4093
all 4094
imp 4095 1046
imp 4096 89
imp 4097 89
imp 253 4098
imp 4099 89
imp 4100 89
imp 237 4101
imp 4102 89
imp 4103 89
all 4104
imp 4105 89
imp 4106 89
all 4107
imp 4108 89
imp 4109 89
all 4110
imp 4111 89
imp 4112 89
all 4113
imp 4114 89
imp 4095 1439
imp 4116 89
imp 4117 89
imp 253 4118
imp 4119 89
imp 4120 89
imp 237 4121
imp 4122 89
imp 4123 89
all 4124
imp 4125 89
imp 4126 89
all 4127
imp 4128 89
imp 4129 89
all 4130
imp 4131 89
imp 4132 89
all 4133
imp 4134 89
imp 4135 1650
imp 4115 4136
all 4137
all 4138
all 4139
all 4140
all 4141
= 174 4057
imp 4143 89
all 4144
imp 4145 89
= 7 4057
imp 4147 89
all 4148
imp 4149 89
imp 4150 89
imp 4146 4151
imp 4152 89
v n27
* 4154 5
+ 967 4155
* 4154 1
+ 117 4157
= 4156 4158
imp 4159 89
all 4160
imp 4161 89
imp 4162 89
all 4163
imp 4164 89
+ 982 4155
+ 17 4157
= 4166 4167
imp 4168 89
all 4169
imp 4170 89
imp 4171 89
all 4172
imp 4173 89
imp 4174 89
imp 4165 4175
imp 4176 89
imp 4177 89
imp 4153 4178
imp 4179 89
imp 329 4180
imp 314 4181
imp 298 4182
imp 279 4183
imp 950 4184
all 4185
all 4186
all 4187
all 4188
all 4189
imp 4190 1046
imp 4191 89
imp 4192 89
imp 253 4193
imp 4194 89
imp 4195 89
imp 237 4196
imp 4197 89
imp 4198 89
all 4199
imp 4200 89
imp 4201 89
all 4202
imp 4203 89
imp 4204 89
all 4205
imp 4206 89
imp 4207 89
all 4208
imp 4209 89
imp 4190 1439
imp 4211 89
imp 4212 89
imp 253 4213
imp 4214 89
imp 4215 89
imp 237 4216
imp 4217 89
imp 4218 89
all 4219
imp 4220 89
imp 4221 89
all 4222
imp 4223 89
imp 4224 89
all 4225
imp 4226 89
imp 4227 89
all 4228
imp 4229 89
imp 4230 1650
imp 4210 4231
all 4232
all 4233
all 4234
all 4235
all 4236
all 4237
spec 2055 270 2556
spec 4238 263 4239
spec 4142 289 4240
spec 4043 282 4241
spec 3943 254 4242
spec 3793 132 4243
spec 3643 5 4244
spec 3521 1 4245
mp 3401 4246 2556
= 256 1988
imp 4248 89
all 4249
imp 4250 89
imp 4251 2401
all 4252
all 4253
all 4254
all 4255
all 4256
* 255 117
s 4258
= 1027 4259
imp 4260 89
all 4261
imp 4262 89
* 1 4259
+ 4264 289
= 132 4265
imp 4266 89
all 4267
imp 4268 89
imp 4269 89
imp 4263 4270
imp 4271 89
* 255 5
s 4273
= 1120 4274
imp 4275 89
all 4276
imp 4277 89
* 1 4274
+ 4279 282
= 17 4280
imp 4281 89
all 4282
imp 4283 89
imp 4284 89
imp 4278 4285
imp 4286 89
imp 4287 89
imp 4272 4288
imp 4289 89
imp 4290 89
imp 4257 4291
imp 4292 89
imp 4293 89
imp 253 4294
imp 4295 89
imp 4296 89
imp 237 4297
imp 4298 89
imp 4299 89
all 4300
imp 4301 89
imp 4302 89
all 4303
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
imp 4308 89
all 4309
imp 4310 89
+ 282 0
add0 282
law 4313
subst 4311 4312 282 4314 2556
mp 3351 4247 4315
mp 3284 2556 2556
intro 4317
intro 4318
mp 3286 4316 4319
intro 4320
dne 4321
= 3262 2510
imp 4323 89
all 4324
imp 4325 89
imp 4326 89
all 4327
imp 4328 89
+ 289 2499
= 3272 4330
imp 4331 89
all 4332
imp 4333 89
imp 4334 89
all 4335
imp 4336 89
imp 4337 89
imp 4329 4338
imp 4339 89
mp 3283 2556 2556
intro 4341
intro 4342
mp 3286 4316 4343
intro 4344
dne 4345
+ 3260 2101
+ 4347 2497
+ 263 2499
= 4348 4349
imp 4350 89
all 4351
imp 4352 89
imp 4353 89
all 4354
imp 4355 89
+ 3237 2112
+ 4357 2497
= 4358 2510
imp 4359 89
all 4360
imp 4361 89
imp 4362 89
all 4363
imp 4364 89
imp 4365 89
imp 4356 4366
imp 4367 89
+ 2102 349
= 4369 352
imp 4370 89
all 4371
imp 4372 89
imp 4373 89
all 4374
imp 4375 89
+ 2113 349
= 4377 364
imp 4378 89
all 4379
imp 4380 89
imp 4381 89
all 4382
imp 4383 89
imp 4384 89
imp 4376 4385
imp 4386 89
all 4387
spec 2126 270 2556
spec 4388 254 4389
spec 4368 132 4390
subst 4340 254 5 4346 4391
subst 3282 132 1 4322 4392
subst 3249 51 117 3259 4393
subst 2938 0 17 3225 4394
intro 4395
intro 4396
gen 4397
gen 4398
gen 4399
gen 4400
mp 2911 2912 4401
imp 3290 3677
all 4403
all 4404
all 4405
all 4406
all 4407
imp 4408 3331
imp 4409 89
imp 4410 89
imp 253 4411
imp 4412 89
imp 4413 89
imp 237 4414
imp 4415 89
imp 4416 89
all 4417
imp 4418 89
imp 4419 89
all 4420
imp 4421 89
imp 4422 89
all 4423
imp 4424 89
imp 4425 89
all 4426
imp 4427 89
= 1120 348
imp 4429 89
all 4430
imp 4431 89
= 256 348
imp 4433 89
all 4434
imp 4435 89
imp 4436 89
imp 4432 4437
imp 4438 89
* 348 117
* 2257 17
+ 4440 4441
+ 4442 2230
= 4443 2261
imp 4444 89
all 4445
imp 4446 89
imp 4447 89
all 4448
imp 4449 89
* 330 117
* 348 17
+ 4451 4452
+ 4453 2230
= 4454 2273
imp 4455 89
all 4456
imp 4457 89
imp 4458 89
all 4459
imp 4460 89
imp 4461 89
imp 4450 4462
imp 4463 89
imp 4464 89
imp 4439 4465
imp 4466 89
imp 4467 89
imp 4428 4468
imp 4469 89
imp 4470 89
all 4471
imp 4472 89
imp 4473 89
all 4474
= 256 3836
imp 4476 89
all 4477
imp 4478 89
imp 4479 3035
all 4480
all 4481
all 4482
all 4483
all 4484
s 3352
* 4486 117
s 4487
= 2948 4488
imp 4489 89
all 4490
imp 4491 89
* 1 4488
+ 4493 270
= 132 4494
imp 4495 89
all 4496
imp 4497 89
imp 4498 89
imp 4492 4499
imp 4500 89
* 4486 5
s 4502
= 256 4503
imp 4504 89
all 4505
imp 4506 89
* 1 4503
+ 4508 254
= 17 4509
imp 4510 89
all 4511
imp 4512 89
imp 4513 89
imp 4507 4514
imp 4515 89
imp 4516 89
imp 4501 4517
imp 4518 89
imp 4519 89
imp 4485 4520
imp 4521 89
imp 4522 89
imp 253 4523
imp 4524 89
imp 4525 89
imp 237 4526
imp 4527 89
imp 4528 89
all 4529
imp 4530 89
imp 4531 89
all 4532
imp 4533 89
imp 4534 89
all 4535
imp 4536 89
imp 4537 89
all 4538
imp 4539 89
imp 3405 3829
all 4541
all 4542
all 4543
all 4544
all 4545
= 1120 3414
imp 4547 89
all 4548
imp 4549 89
+ 3419 282
= 132 4551
imp 4552 89
all 4553
imp 4554 89
imp 4555 89
imp 4550 4556
imp 4557 89
imp 4558 3491
imp 4559 89
imp 4560 89
imp 4546 4561
imp 4562 89
imp 4563 89
imp 253 4564
imp 4565 89
imp 4566 89
imp 237 4567
imp 4568 89
imp 4569 89
all 4570
imp 4571 89
imp 4572 89
all 4573
imp 4574 89
imp 4575 89
all 4576
imp 4577 89
imp 4578 89
all 4579
imp 4580 89
= 1027 946
imp 4582 89
all 4583
imp 4584 89
= 281 946
imp 4586 89
all 4587
imp 4588 89
imp 4589 89
imp 4585 4590
imp 4591 89
* 946 117
* 1199 17
+ 4593 4594
+ 4595 1203
+ 263 1205
= 4596 4597
imp 4598 89
all 4599
imp 4600 89
imp 4601 89
all 4602
imp 4603 89
* 946 17
+ 4440 4605
+ 4606 1203
+ 132 1205
= 4607 4608
imp 4609 89
all 4610
imp 4611 89
imp 4612 89
all 4613
imp 4614 89
imp 4615 89
imp 4604 4616
imp 4617 89
imp 4618 89
imp 4592 4619
imp 4620 89
imp 4621 89
imp 4581 4622
imp 4623 89
imp 4624 89
all 4625
imp 4626 89
imp 4627 89
all 4628
imp 4629 89
imp 4540 4630
s 964
= 256 4632
imp 4633 89
all 4634
imp 4635 89
imp 4636 3677
all 4637
all 4638
all 4639
all 4640
all 4641
s 3297
* 4643 117
s 4644
= 1120 4645
imp 4646 89
all 4647
imp 4648 89
* 1 4645
+ 4650 282
= 132 4651
imp 4652 89
all 4653
imp 4654 89
imp 4655 89
imp 4649 4656
imp 4657 89
* 4643 5
s 4659
= 256 4660
imp 4661 89
all 4662
imp 4663 89
* 1 4660
+ 4665 254
= 17 4666
imp 4667 89
all 4668
imp 4669 89
imp 4670 89
imp 4664 4671
imp 4672 89
imp 4673 89
imp 4658 4674
imp 4675 89
imp 4676 89
imp 4642 4677
imp 4678 89
imp 4679 89
imp 253 4680
imp 4681 89
imp 4682 89
imp 237 4683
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
imp 3525 3991
all 4698
all 4699
all 4700
all 4701
all 4702
imp 4703 3615
imp 4704 89
imp 4705 89
imp 253 4706
imp 4707 89
imp 4708 89
imp 237 4709
imp 4710 89
imp 4711 89
all 4712
imp 4713 89
imp 4714 89
all 4715
imp 4716 89
imp 4717 89
all 4718
imp 4719 89
imp 4720 89
all 4721
imp 4722 89
= 262 1202
imp 4724 89
all 4725
imp 4726 89
= 281 1202
imp 4728 89
all 4729
imp 4730 89
imp 4731 89
imp 4727 4732
imp 4733 89
* 1202 117
* 1316 17
+ 4735 4736
+ 4737 1319
+ 254 1321
= 4738 4739
imp 4740 89
all 4741
imp 4742 89
imp 4743 89
all 4744
imp 4745 89
* 1202 17
+ 4593 4747
+ 4748 1319
+ 132 1321
= 4749 4750
imp 4751 89
all 4752
imp 4753 89
imp 4754 89
all 4755
imp 4756 89
imp 4757 89
imp 4746 4758
imp 4759 89
imp 4760 89
imp 4734 4761
imp 4762 89
imp 4763 89
imp 4723 4764
imp 4765 89
imp 4766 89
all 4767
imp 4768 89
imp 4769 89
all 4770
imp 4771 89
imp 4697 4772
all 4773
imp 1303 3829
all 4775
all 4776
all 4777
all 4778
all 4779
imp 4780 1391
imp 4781 89
imp 4782 89
imp 253 4783
imp 4784 89
imp 4785 89
imp 237 4786
imp 4787 89
imp 4788 89
all 4789
imp 4790 89
imp 4791 89
all 4792
imp 4793 89
imp 4794 89
all 4795
imp 4796 89
imp 4797 89
all 4798
imp 4799 89
* 343 3150
* 4801 132
+ 4055 4802
+ 4803 4058
= 4804 4061
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
all 4809
imp 4810 89
+ 3955 4069
+ 4812 4058
= 4813 4072
imp 4814 89
all 4815
imp 4816 89
imp 4817 89
all 4818
imp 4819 89
imp 4820 89
imp 4811 4821
imp 4822 89
imp 4823 89
imp 4054 4824
imp 4825 89
imp 329 4826
imp 314 4827
imp 298 4828
imp 279 4829
imp 950 4830
all 4831
all 4832
all 4833
all 4834
all 4835
imp 4836 1439
imp 4837 89
imp 4838 89
imp 253 4839
imp 4840 89
imp 4841 89
imp 237 4842
imp 4843 89
imp 4844 89
all 4845
imp 4846 89
imp 4847 89
all 4848
imp 4849 89
imp 4850 89
all 4851
imp 4852 89
imp 4853 89
all 4854
imp 4855 89
= 262 964
imp 4857 89
all 4858
imp 4859 89
= 281 964
imp 4861 89
all 4862
imp 4863 89
imp 4864 89
imp 4860 4865
imp 4866 89
* 964 117
* 343 1202
* 4869 17
+ 4868 4870
* 951 5
+ 4871 4872
* 951 1
+ 254 4874
= 4873 4875
imp 4876 89
all 4877
imp 4878 89
imp 4879 89
all 4880
imp 4881 89
* 964 17
+ 4735 4883
+ 4884 4872
+ 132 4874
= 4885 4886
imp 4887 89
all 4888
imp 4889 89
imp 4890 89
all 4891
imp 4892 89
imp 4893 89
imp 4882 4894
imp 4895 89
imp 4896 89
imp 4867 4897
imp 4898 89
imp 4899 89
imp 4856 4900
imp 4901 89
imp 4902 89
all 4903
imp 4904 89
imp 4905 89
all 4906
imp 4907 89
imp 4800 4908
all 4909
all 4910
+ 3955 1317
+ 4912 3960
= 4913 3963
imp 4914 89
all 4915
imp 4916 89
imp 4917 89
all 4918
imp 4919 89
+ 1198 3971
+ 4921 3960
= 4922 3974
imp 4923 89
all 4924
imp 4925 89
imp 4926 89
all 4927
imp 4928 89
imp 4929 89
imp 4920 4930
imp 4931 89
imp 4932 89
imp 3954 4933
imp 4934 89
imp 329 4935
imp 314 4936
imp 298 4937
imp 279 4938
imp 1303 4939
all 4940
all 4941
all 4942
all 4943
all 4944
imp 4945 1391
imp 4946 89
imp 4947 89
imp 253 4948
imp 4949 89
imp 4950 89
imp 237 4951
imp 4952 89
imp 4953 89
all 4954
imp 4955 89
imp 4956 89
all 4957
imp 4958 89
imp 4959 89
all 4960
imp 4961 89
imp 4962 89
all 4963
imp 4964 89
* 4057 254
+ 4966 966
+ 4967 4155
= 4968 4158
imp 4969 89
all 4970
imp 4971 89
imp 4972 89
all 4973
imp 4974 89
* 4057 132
+ 980 4976
+ 4977 4155
= 4978 4167
imp 4979 89
all 4980
imp 4981 89
imp 4982 89
all 4983
imp 4984 89
imp 4985 89
imp 4975 4986
imp 4987 89
imp 4988 89
imp 4153 4989
imp 4990 89
imp 329 4991
imp 314 4992
imp 298 4993
imp 279 4994
imp 950 4995
all 4996
all 4997
all 4998
all 4999
all 5000
imp 5001 1439
imp 5002 89
imp 5003 89
imp 253 5004
imp 5005 89
imp 5006 89
imp 237 5007
imp 5008 89
imp 5009 89
all 5010
imp 5011 89
imp 5012 89
all 5013
imp 5014 89
imp 5015 89
all 5016
imp 5017 89
imp 5018 89
all 5019
imp 5020 89
= 262 951
imp 5022 89
all 5023
imp 5024 89
= 281 951
imp 5026 89
all 5027
imp 5028 89
imp 5029 89
imp 5025 5030
imp 5031 89
* 951 117
+ 5033 1472
+ 5034 969
+ 254 971
= 5035 5036
imp 5037 89
all 5038
imp 5039 89
imp 5040 89
all 5041
imp 5042 89
* 951 17
+ 1483 5044
+ 5045 969
+ 132 971
= 5046 5047
imp 5048 89
all 5049
imp 5050 89
imp 5051 89
all 5052
imp 5053 89
imp 5054 89
imp 5043 5055
imp 5056 89
imp 5057 89
imp 5032 5058
imp 5059 89
imp 5060 89
imp 5021 5061
imp 5062 89
imp 5063 89
all 5064
imp 5065 89
imp 5066 89
all 5067
imp 5068 89
imp 4965 5069
all 5070
all 5071
all 5072
+ 1318 4058
= 5074 4061
imp 5075 89
all 5076
imp 5077 89
imp 5078 89
all 5079
imp 5080 89
+ 1331 4058
= 5082 4072
imp 5083 89
all 5084
imp 5085 89
imp 5086 89
all 5087
imp 5088 89
imp 5089 89
imp 5081 5090
imp 5091 89
imp 5092 89
imp 4054 5093
imp 5094 89
imp 329 5095
imp 314 5096
imp 298 5097
imp 279 5098
imp 1303 5099
all 5100
all 5101
all 5102
all 5103
all 5104
imp 5105 1391
imp 5106 89
imp 5107 89
imp 253 5108
imp 5109 89
imp 5110 89
imp 237 5111
imp 5112 89
imp 5113 89
all 5114
imp 5115 89
imp 5116 89
all 5117
imp 5118 89
imp 5119 89
all 5120
imp 5121 89
imp 5122 89
all 5123
imp 5124 89
= 174 4154
imp 5126 89
all 5127
imp 5128 89
= 7 4154
imp 5130 89
all 5131
imp 5132 89
imp 5133 89
imp 5129 5134
imp 5135 89
v n28
* 5137 5
+ 967 5138
* 5137 1
+ 117 5140
= 5139 5141
imp 5142 89
all 5143
imp 5144 89
imp 5145 89
all 5146
imp 5147 89
+ 982 5138
+ 17 5140
= 5149 5150
imp 5151 89
all 5152
imp 5153 89
imp 5154 89
all 5155
imp 5156 89
imp 5157 89
imp 5148 5158
imp 5159 89
imp 5160 89
imp 5136 5161
imp 5162 89
imp 329 5163
imp 314 5164
imp 298 5165
imp 279 5166
imp 950 5167
all 5168
all 5169
all 5170
all 5171
all 5172
imp 5173 1439
imp 5174 89
imp 5175 89
imp 253 5176
imp 5177 89
imp 5178 89
imp 237 5179
imp 5180 89
imp 5181 89
all 5182
imp 5183 89
imp 5184 89
all 5185
imp 5186 89
imp 5187 89
all 5188
imp 5189 89
imp 5190 89
all 5191
imp 5192 89
= 262 968
imp 5194 89
all 5195
imp 5196 89
= 281 968
imp 5198 89
all 5199
imp 5200 89
imp 5201 89
imp 5197 5202
imp 5203 89
* 2364 5
+ 1473 5205
* 2364 1
+ 254 5207
= 5206 5208
imp 5209 89
all 5210
imp 5211 89
imp 5212 89
all 5213
imp 5214 89
+ 1485 5205
+ 132 5207
= 5216 5217
imp 5218 89
all 5219
imp 5220 89
imp 5221 89
all 5222
imp 5223 89
imp 5224 89
imp 5215 5225
imp 5226 89
imp 5227 89
imp 5204 5228
imp 5229 89
imp 5230 89
imp 5193 5231
imp 5232 89
imp 5233 89
all 5234
imp 5235 89
imp 5236 89
all 5237
imp 5238 89
imp 5125 5239
all 5240
all 5241
all 5242
all 5243
spec 1515 1988 2556
spec 5244 270 5245
spec 5073 263 5246
spec 4911 132 5247
spec 4774 117 5248
spec 4631 17 5249
mp 2635 5250 2556
* 343 1078
+ 2001 5252
+ 5253 349
+ 132 351
= 5254 5255
imp 5256 89
all 5257
imp 5258 89
imp 5259 89
all 5260
imp 5261 89
* 270 254
+ 5263 2913
+ 5264 349
= 5265 352
imp 5266 89
all 5267
imp 5268 89
imp 5269 89
all 5270
imp 5271 89
imp 5272 89
imp 5262 5273
imp 5274 89
* 343 2001
+ 2322 5276
+ 5277 2230
= 5278 2233
imp 5279 89
all 5280
imp 5281 89
imp 5282 89
all 5283
imp 5284 89
+ 2310 1984
+ 5286 2230
= 5287 2245
imp 5288 89
all 5289
imp 5290 89
imp 5291 89
all 5292
imp 5293 89
imp 5294 89
imp 5285 5295
imp 5296 89
+ 2368 968
= 256 5298
imp 5299 89
all 5300
imp 5301 89
imp 5302 3991
all 5303
all 5304
all 5305
all 5306
all 5307
+ 964 348
s 5309
* 5310 117
s 5311
= 1120 5312
imp 5313 89
all 5314
imp 5315 89
* 1 5312
+ 5317 282
= 132 5318
imp 5319 89
all 5320
imp 5321 89
imp 5322 89
imp 5316 5323
imp 5324 89
* 5310 5
s 5326
= 256 5327
imp 5328 89
all 5329
imp 5330 89
* 1 5327
+ 5332 254
= 17 5333
imp 5334 89
all 5335
imp 5336 89
imp 5337 89
imp 5331 5338
imp 5339 89
imp 5340 89
imp 5325 5341
imp 5342 89
imp 5343 89
imp 5308 5344
imp 5345 89
imp 5346 89
imp 253 5347
imp 5348 89
imp 5349 89
imp 237 5350
imp 5351 89
imp 5352 89
all 5353
imp 5354 89
imp 5355 89
all 5356
imp 5357 89
imp 5358 89
all 5359
imp 5360 89
imp 5361 89
all 5362
imp 5363 89
= 1120 1202
imp 5365 89
all 5366
imp 5367 89
= 256 1202
imp 5369 89
all 5370
imp 5371 89
imp 5372 89
imp 5368 5373
imp 5374 89
+ 289 1321
= 4738 5376
imp 5377 89
all 5378
imp 5379 89
imp 5380 89
all 5381
imp 5382 89
+ 282 1321
= 4749 5384
imp 5385 89
all 5386
imp 5387 89
imp 5388 89
all 5389
imp 5390 89
imp 5391 89
imp 5383 5392
imp 5393 89
imp 5394 89
imp 5375 5395
imp 5396 89
imp 5397 89
imp 5364 5398
imp 5399 89
imp 5400 89
all 5401
imp 5402 89
imp 5403 89
all 5404
+ 2364 964
s 5406
= 256 5407
imp 5408 89
all 5409
imp 5410 89
imp 5411 3677
all 5412
all 5413
all 5414
all 5415
all 5416
+ 946 344
s 5418
s 5419
* 5420 117
s 5421
= 1009 5422
imp 5423 89
all 5424
imp 5425 89
* 1 5422
+ 5427 263
= 132 5428
imp 5429 89
all 5430
imp 5431 89
imp 5432 89
imp 5426 5433
imp 5434 89
* 5420 5
s 5436
= 1027 5437
imp 5438 89
all 5439
imp 5440 89
* 1 5437
+ 5442 289
= 17 5443
imp 5444 89
all 5445
imp 5446 89
imp 5447 89
imp 5441 5448
imp 5449 89
imp 5450 89
imp 5435 5451
imp 5452 89
imp 5453 89
imp 5417 5454
imp 5455 89
imp 5456 89
imp 253 5457
imp 5458 89
imp 5459 89
imp 237 5460
imp 5461 89
imp 5462 89
all 5463
imp 5464 89
imp 5465 89
all 5466
imp 5467 89
imp 5468 89
all 5469
imp 5470 89
imp 5471 89
all 5472
imp 5473 89
+ 2351 951
s 5475
= 256 5476
imp 5477 89
all 5478
imp 5479 89
imp 5480 3829
all 5481
all 5482
all 5483
all 5484
all 5485
+ 1202 330
s 5487
s 5488
* 5489 117
s 5490
= 2948 5491
imp 5492 89
all 5493
imp 5494 89
* 1 5491
+ 5496 270
= 132 5497
imp 5498 89
all 5499
imp 5500 89
imp 5501 89
imp 5495 5502
imp 5503 89
* 5489 5
s 5505
= 256 5506
imp 5507 89
all 5508
imp 5509 89
* 1 5506
+ 5511 254
= 17 5512
imp 5513 89
all 5514
imp 5515 89
imp 5516 89
imp 5510 5517
imp 5518 89
imp 5519 89
imp 5504 5520
imp 5521 89
imp 5522 89
imp 5486 5523
imp 5524 89
imp 5525 89
imp 253 5526
imp 5527 89
imp 5528 89
imp 237 5529
imp 5530 89
imp 5531 89
all 5532
imp 5533 89
imp 5534 89
all 5535
imp 5536 89
imp 5537 89
all 5538
imp 5539 89
imp 5540 89
all 5541
imp 5542 89
+ 3003 2364
= 256 5544
imp 5545 89
all 5546
imp 5547 89
imp 5548 4830
all 5549
all 5550
all 5551
all 5552
all 5553
s 2428
* 5555 117
s 5556
= 1120 5557
imp 5558 89
all 5559
imp 5560 89
* 1 5557
+ 5562 282
= 132 5563
imp 5564 89
all 5565
imp 5566 89
imp 5567 89
imp 5561 5568
imp 5569 89
* 5555 5
s 5571
= 256 5572
imp 5573 89
all 5574
imp 5575 89
* 1 5572
+ 5577 254
= 17 5578
imp 5579 89
all 5580
imp 5581 89
imp 5582 89
imp 5576 5583
imp 5584 89
imp 5585 89
imp 5570 5586
imp 5587 89
imp 5588 89
imp 5554 5589
imp 5590 89
imp 5591 89
imp 253 5592
imp 5593 89
imp 5594 89
imp 237 5595
imp 5596 89
imp 5597 89
all 5598
imp 5599 89
imp 5600 89
all 5601
imp 5602 89
imp 5603 89
all 5604
imp 5605 89
imp 5606 89
all 5607
imp 5608 89
= 1027 964
imp 5610 89
all 5611
imp 5612 89
imp 5613 4865
imp 5614 89
+ 263 4874
= 4873 5616
imp 5617 89
all 5618
imp 5619 89
imp 5620 89
all 5621
imp 5622 89
imp 5623 4894
imp 5624 89
imp 5625 89
imp 5615 5626
imp 5627 89
imp 5628 89
imp 5609 5629
imp 5630 89
imp 5631 89
all 5632
imp 5633 89
imp 5634 89
all 5635
imp 5636 89
imp 5543 5637
s 5298
= 256 5639
imp 5640 89
all 5641
imp 5642 89
imp 5643 3991
all 5644
all 5645
all 5646
all 5647
all 5648
s 5310
* 5650 117
s 5651
= 1120 5652
imp 5653 89
all 5654
imp 5655 89
* 1 5652
+ 5657 282
= 132 5658
imp 5659 89
all 5660
imp 5661 89
imp 5662 89
imp 5656 5663
imp 5664 89
* 5650 5
s 5666
= 256 5667
imp 5668 89
all 5669
imp 5670 89
* 1 5667
+ 5672 254
= 17 5673
imp 5674 89
all 5675
imp 5676 89
imp 5677 89
imp 5671 5678
imp 5679 89
imp 5680 89
imp 5665 5681
imp 5682 89
imp 5683 89
imp 5649 5684
imp 5685 89
imp 5686 89
imp 253 5687
imp 5688 89
imp 5689 89
imp 237 5690
imp 5691 89
imp 5692 89
all 5693
imp 5694 89
imp 5695 89
all 5696
imp 5697 89
imp 5698 89
all 5699
imp 5700 89
imp 5701 89
all 5702
imp 5703 89
+ 3077 2351
= 256 5705
imp 5706 89
all 5707
imp 5708 89
* 343 3959
* 5710 132
+ 4966 5711
+ 5712 4155
= 5713 4158
imp 5714 89
all 5715
imp 5716 89
imp 5717 89
all 5718
imp 5719 89
+ 4055 4976
+ 5721 4155
= 5722 4167
imp 5723 89
all 5724
imp 5725 89
imp 5726 89
all 5727
imp 5728 89
imp 5729 89
imp 5720 5730
imp 5731 89
imp 5732 89
imp 4153 5733
imp 5734 89
imp 329 5735
imp 314 5736
imp 298 5737
imp 279 5738
imp 5709 5739
all 5740
all 5741
all 5742
all 5743
all 5744
+ 968 1202
s 5746
* 5747 117
s 5748
= 1120 5749
imp 5750 89
all 5751
imp 5752 89
* 1 5749
+ 5754 282
= 132 5755
imp 5756 89
all 5757
imp 5758 89
imp 5759 89
imp 5753 5760
imp 5761 89
* 5747 5
s 5763
= 256 5764
imp 5765 89
all 5766
imp 5767 89
* 1 5764
+ 5769 254
= 17 5770
imp 5771 89
all 5772
imp 5773 89
imp 5774 89
imp 5768 5775
imp 5776 89
imp 5777 89
imp 5762 5778
imp 5779 89
imp 5780 89
imp 5745 5781
imp 5782 89
imp 5783 89
imp 253 5784
imp 5785 89
imp 5786 89
imp 237 5787
imp 5788 89
imp 5789 89
all 5790
imp 5791 89
imp 5792 89
all 5793
imp 5794 89
imp 5795 89
all 5796
imp 5797 89
imp 5798 89
all 5799
imp 5800 89
* 965 17
+ 5033 5802
+ 5803 969
= 5804 5036
imp 5805 89
all 5806
imp 5807 89
imp 5808 89
all 5809
imp 5810 89
+ 4868 5044
+ 5812 969
= 5813 5047
imp 5814 89
all 5815
imp 5816 89
imp 5817 89
all 5818
imp 5819 89
imp 5820 89
imp 5811 5821
imp 5822 89
imp 5823 89
imp 5032 5824
imp 5825 89
imp 5826 89
imp 5801 5827
imp 5828 89
imp 5829 89
all 5830
imp 5831 89
imp 5832 89
all 5833
imp 5834 89
imp 5704 5835
all 5836
imp 1303 4830
all 5838
all 5839
all 5840
all 5841
all 5842
imp 5843 1391
imp 5844 89
imp 5845 89
imp 253 5846
imp 5847 89
imp 5848 89
imp 237 5849
imp 5850 89
imp 5851 89
all 5852
imp 5853 89
imp 5854 89
all 5855
imp 5856 89
imp 5857 89
all 5858
imp 5859 89
imp 5860 89
all 5861
imp 5862 89
* 4154 254
* 343 4057
* 5865 132
+ 5864 5866
+ 5867 5138
= 5868 5141
imp 5869 89
all 5870
imp 5871 89
imp 5872 89
all 5873
imp 5874 89
* 4154 132
+ 4966 5876
+ 5877 5138
= 5878 5150
imp 5879 89
all 5880
imp 5881 89
imp 5882 89
all 5883
imp 5884 89
imp 5885 89
imp 5875 5886
imp 5887 89
imp 5888 89
imp 5136 5889
imp 5890 89
imp 329 5891
imp 314 5892
imp 298 5893
imp 279 5894
imp 950 5895
all 5896
all 5897
all 5898
all 5899
all 5900
imp 5901 1439
imp 5902 89
imp 5903 89
imp 253 5904
imp 5905 89
imp 5906 89
imp 237 5907
imp 5908 89
imp 5909 89
all 5910
imp 5911 89
imp 5912 89
all 5913
imp 5914 89
imp 5915 89
all 5916
imp 5917 89
imp 5918 89
all 5919
imp 5920 89
* 968 117
* 343 951
* 5923 17
+ 5922 5924
+ 5925 5205
= 5926 5208
imp 5927 89
all 5928
imp 5929 89
imp 5930 89
all 5931
imp 5932 89
* 968 17
+ 5033 5934
+ 5935 5205
= 5936 5217
imp 5937 89
all 5938
imp 5939 89
imp 5940 89
all 5941
imp 5942 89
imp 5943 89
imp 5933 5944
imp 5945 89
imp 5946 89
imp 5204 5947
imp 5948 89
imp 5949 89
imp 5921 5950
imp 5951 89
imp 5952 89
all 5953
imp 5954 89
imp 5955 89
all 5956
imp 5957 89
imp 5863 5958
all 5959
all 5960
+ 270 282
+ 4966 1317
+ 5963 4155
= 5964 4158
imp 5965 89
all 5966
imp 5967 89
imp 5968 89
all 5969
imp 5970 89
+ 1198 4976
+ 5972 4155
= 5973 4167
imp 5974 89
all 5975
imp 5976 89
imp 5977 89
all 5978
imp 5979 89
imp 5980 89
imp 5971 5981
imp 5982 89
imp 5983 89
imp 4153 5984
imp 5985 89
imp 329 5986
imp 314 5987
imp 298 5988
imp 279 5989
imp 1303 5990
all 5991
all 5992
all 5993
all 5994
all 5995
imp 5996 1391
imp 5997 89
imp 5998 89
imp 253 5999
imp 6000 89
imp 6001 89
imp 237 6002
imp 6003 89
imp 6004 89
all 6005
imp 6006 89
imp 6007 89
all 6008
imp 6009 89
imp 6010 89
all 6011
imp 6012 89
imp 6013 89
all 6014
imp 6015 89
= 174 5137
imp 6017 89
all 6018
imp 6019 89
= 7 5137
imp 6021 89
all 6022
imp 6023 89
imp 6024 89
imp 6020 6025
imp 6026 89
* 5137 254
+ 6028 966
v n29
* 6030 5
+ 6029 6031
* 6030 1
+ 117 6033
= 6032 6034
imp 6035 89
all 6036
imp 6037 89
imp 6038 89
all 6039
imp 6040 89
* 5137 132
+ 980 6042
+ 6043 6031
+ 17 6033
= 6044 6045
imp 6046 89
all 6047
imp 6048 89
imp 6049 89
all 6050
imp 6051 89
imp 6052 89
imp 6041 6053
imp 6054 89
imp 6055 89
imp 6027 6056
imp 6057 89
imp 329 6058
imp 314 6059
imp 298 6060
imp 279 6061
imp 950 6062
all 6063
all 6064
all 6065
all 6066
all 6067
imp 6068 1439
imp 6069 89
imp 6070 89
imp 253 6071
imp 6072 89
imp 6073 89
imp 237 6074
imp 6075 89
imp 6076 89
all 6077
imp 6078 89
imp 6079 89
all 6080
imp 6081 89
imp 6082 89
all 6083
imp 6084 89
imp 6085 89
all 6086
imp 6087 89
= 262 2364
imp 6089 89
all 6090
imp 6091 89
= 281 2364
imp 6093 89
all 6094
imp 6095 89
imp 6096 89
imp 6092 6097
imp 6098 89
* 2364 117
+ 6100 1472
+ 6101 2725
+ 254 2727
= 6102 6103
imp 6104 89
all 6105
imp 6106 89
imp 6107 89
all 6108
imp 6109 89
* 2364 17
+ 1483 6111
+ 6112 2725
+ 132 2727
= 6113 6114
imp 6115 89
all 6116
imp 6117 89
imp 6118 89
all 6119
imp 6120 89
imp 6121 89
imp 6110 6122
imp 6123 89
imp 6124 89
imp 6099 6125
imp 6126 89
imp 6127 89
imp 6088 6128
imp 6129 89
imp 6130 89
all 6131
imp 6132 89
imp 6133 89
all 6134
imp 6135 89
imp 6016 6136
all 6137
all 6138
all 6139
+ 1318 5138
= 6141 5141
imp 6142 89
all 6143
imp 6144 89
imp 6145 89
all 6146
imp 6147 89
+ 1331 5138
= 6149 5150
imp 6150 89
all 6151
imp 6152 89
imp 6153 89
all 6154
imp 6155 89
imp 6156 89
imp 6148 6157
imp 6158 89
imp 6159 89
imp 5136 6160
imp 6161 89
imp 329 6162
imp 314 6163
imp 298 6164
imp 279 6165
imp 1303 6166
all 6167
all 6168
all 6169
all 6170
all 6171
imp 6172 1391
imp 6173 89
imp 6174 89
imp 253 6175
imp 6176 89
imp 6177 89
imp 237 6178
imp 6179 89
imp 6180 89
all 6181
imp 6182 89
imp 6183 89
all 6184
imp 6185 89
imp 6186 89
all 6187
imp 6188 89
imp 6189 89
all 6190
imp 6191 89
= 174 6030
imp 6193 89
all 6194
imp 6195 89
= 7 6030
imp 6197 89
all 6198
imp 6199 89
imp 6200 89
imp 6196 6201
imp 6202 89
v n30
* 6204 5
+ 967 6205
* 6204 1
+ 117 6207
= 6206 6208
imp 6209 89
all 6210
imp 6211 89
imp 6212 89
all 6213
imp 6214 89
+ 982 6205
+ 17 6207
= 6216 6217
imp 6218 89
all 6219
imp 6220 89
imp 6221 89
all 6222
imp 6223 89
imp 6224 89
imp 6215 6225
imp 6226 89
imp 6227 89
imp 6203 6228
imp 6229 89
imp 329 6230
imp 314 6231
imp 298 6232
imp 279 6233
imp 950 6234
all 6235
all 6236
all 6237
all 6238
all 6239
imp 6240 1439
imp 6241 89
imp 6242 89
imp 253 6243
imp 6244 89
imp 6245 89
imp 237 6246
imp 6247 89
imp 6248 89
all 6249
imp 6250 89
imp 6251 89
all 6252
imp 6253 89
imp 6254 89
all 6255
imp 6256 89
imp 6257 89
all 6258
imp 6259 89
= 262 2351
imp 6261 89
all 6262
imp 6263 89
= 281 2351
imp 6265 89
all 6266
imp 6267 89
imp 6268 89
imp 6264 6269
imp 6270 89
+ 1473 2369
+ 254 2371
= 6272 6273
imp 6274 89
all 6275
imp 6276 89
imp 6277 89
all 6278
imp 6279 89
+ 1485 2369
+ 132 2371
= 6281 6282
imp 6283 89
all 6284
imp 6285 89
imp 6286 89
all 6287
imp 6288 89
imp 6289 89
imp 6280 6290
imp 6291 89
imp 6292 89
imp 6271 6293
imp 6294 89
imp 6295 89
imp 6260 6296
imp 6297 89
imp 6298 89
all 6299
imp 6300 89
imp 6301 89
all 6302
imp 6303 89
imp 6192 6304
all 6305
all 6306
all 6307
all 6308
spec 1515 330 2556
spec 6309 344 6310
spec 6140 1988 6311
spec 5961 5962 6312
spec 5837 117 6313
spec 5638 17 6314
imp 4251 3829
all 6316
all 6317
all 6318
all 6319
all 6320
= 2948 4259
imp 6322 89
all 6323
imp 6324 89
+ 4264 270
= 132 6326
imp 6327 89
all 6328
imp 6329 89
imp 6330 89
imp 6325 6331
imp 6332 89
= 1009 4274
imp 6334 89
all 6335
imp 6336 89
+ 4279 263
= 17 6338
imp 6339 89
all 6340
imp 6341 89
imp 6342 89
imp 6337 6343
imp 6344 89
imp 6345 89
imp 6333 6346
imp 6347 89
imp 6348 89
imp 6321 6349
imp 6350 89
imp 6351 89
imp 253 6352
imp 6353 89
imp 6354 89
imp 237 6355
imp 6356 89
imp 6357 89
all 6358
imp 6359 89
imp 6360 89
all 6361
imp 6362 89
imp 6363 89
all 6364
imp 6365 89
imp 6366 89
all 6367
imp 6368 89
+ 270 1119
s 5962
+ 1988 1026
= 6372 1
+ 282 270
+ 51 6374
+ 1988 289
s 6376
= 1 6377
= 6377 1
+ 6374 51
+ 289 1988
+ 6381 51
= 6382 1
+ 51 270
+ 282 6384
+ 289 238
+ 289 1
+ 51 6387
= 6386 6388
+ 263 8
+ 263 1
+ 5 6391
= 6390 6392
all 6393
spec 34 282 2556
spec 6394 51 6395
spec 6389 270 6396
+ 270 51
+ 282 6398
+ 1988 51
+ 289 6400
= 6401 6387
+ 1988 1
+ 1 1988
= 6403 6404
spec 15 270 2556
spec 6405 51 6406
refl 6399
law 6408
subst 6402 6398 6384 6407 6409
+ 6381 1
+ 289 6403
= 6411 6412
+ 263 5
+ 6414 1
= 6415 6390
all 6416
spec 23 282 2556
spec 6417 270 6418
spec 6413 51 6419
subst 6383 6399 6385 6410 6420
subst 6383 6385 6375 6397 6421
s 6374
= 1 6382
+ 6374 0
s 6425
+ 6381 0
s 6427
= 6428 198
add0 6374
law 6430
refl 6426
law 6432
subst 6429 6425 6374 6431 6433
addS 6374 0
law 6435
subst 6383 6426 6423 6434 6436
refl 6380
law 6438
subst 6424 6380 6423 6437 6439
= 6377 198
spec 6405 282 6406
refl 6371
law 6443
subst 6441 5962 6374 6442 6444
subst 6379 6423 6380 6440 6445
subst 6379 6380 6375 6422 6446
subst 6378 6371 6375 6447 6444
+ 51 282
+ 270 6449
+ 51 289
+ 1988 6451
= 6452 1
+ 51 5962
+ 51 6376
= 6455 238
refl 6454
law 6457
subst 6456 5962 6374 6442 6458
+ 1988 238
+ 51 6403
= 6460 6461
+ 344 8
+ 344 1
+ 5 6464
= 6463 6465
all 6466
spec 34 270 2556
spec 6467 51 6468
spec 6462 282 6469
subst 6453 6454 6375 6459 6470
= 6372 6403
= 1026 1
+ 282 51
+ 1 289
= 6387 6475
spec 15 282 2556
spec 6476 51 6477
+ 289 51
= 1 6479
= 6479 1
s 4312
+ 289 0
s 6483
= 6484 198
refl 6482
law 6486
subst 6485 4312 282 4314 6487
addS 282 0
law 6489
subst 6481 6482 1119 6488 6490
refl 6474
law 6492
subst 6480 6474 1119 6491 6493
subst 6473 6474 6449 6478 6494
refl 6370
law 6496
subst 6472 1119 6449 6495 6497
subst 6373 6450 6375 6471 6498
subst 6373 6375 6371 6448 6499
subst 6369 6370 6371 6500 2556
mp 5474 6315 6501
* 343 2322
+ 2241 6503
+ 6504 1203
+ 282 1205
= 6505 6506
imp 6507 89
all 6508
imp 6509 89
imp 6510 89
all 6511
imp 6512 89
+ 2309 2227
+ 6514 1203
+ 254 1205
= 6515 6516
imp 6517 89
all 6518
imp 6519 89
imp 6520 89
all 6521
imp 6522 89
imp 6523 89
imp 6513 6524
imp 6525 89
* 343 2241
+ 2269 6527
+ 6528 1319
= 6529 5376
imp 6530 89
all 6531
imp 6532 89
imp 6533 89
all 6534
imp 6535 89
* 330 263
+ 6537 2226
+ 6538 1319
= 6539 5384
imp 6540 89
all 6541
imp 6542 89
imp 6543 89
all 6544
imp 6545 89
imp 6546 89
imp 6536 6547
imp 6548 89
+ 270 1321
= 1320 6550
imp 6551 89
all 6552
imp 6553 89
imp 6554 89
all 6555
imp 6556 89
+ 263 1321
= 1332 6558
imp 6559 89
all 6560
imp 6561 89
imp 6562 89
all 6563
imp 6564 89
imp 6565 89
imp 6557 6566
imp 6567 89
* 344 132
* 343 6569
+ 342 6570
+ 6571 1319
= 6572 1322
imp 6573 89
all 6574
imp 6575 89
imp 6576 89
all 6577
imp 6578 89
+ 361 360
+ 6580 1319
= 6581 1333
imp 6582 89
all 6583
imp 6584 89
imp 6585 89
all 6586
imp 6587 89
imp 6588 89
imp 6579 6589
imp 6590 89
* 348 282
* 343 342
+ 6592 6593
+ 6594 4872
= 6595 4886
imp 6596 89
all 6597
imp 6598 89
imp 6599 89
all 6600
imp 6601 89
* 330 282
+ 1214 6603
+ 6604 4872
+ 117 4874
= 6605 6606
imp 6607 89
all 6608
imp 6609 89
imp 6610 89
all 6611
imp 6612 89
imp 6613 89
imp 6602 6614
imp 6615 89
* 964 282
* 4869 254
+ 6617 6618
+ 6619 4872
+ 1988 4874
= 6620 6621
imp 6622 89
all 6623
imp 6624 89
imp 6625 89
all 6626
imp 6627 89
* 1202 282
+ 6629 980
+ 6630 4872
+ 270 4874
= 6631 6632
imp 6633 89
all 6634
imp 6635 89
imp 6636 89
all 6637
imp 6638 89
imp 6639 89
imp 6628 6640
imp 6641 89
* 964 132
* 4869 117
+ 6643 6644
+ 6645 4872
= 6646 5616
imp 6647 89
all 6648
imp 6649 89
imp 6650 89
all 6651
imp 6652 89
+ 1330 4868
+ 6654 4872
+ 17 4874
= 6655 6656
imp 6657 89
all 6658
imp 6659 89
imp 6660 89
all 6661
imp 6662 89
imp 6663 89
imp 6653 6664
imp 6665 89
* 348 1988
* 343 2269
+ 6667 6668
+ 6669 4872
= 6670 5616
imp 6671 89
all 6672
imp 6673 89
imp 6674 89
all 6675
imp 6676 89
* 330 1988
+ 2256 6678
+ 6679 4872
= 6680 6656
imp 6681 89
all 6682
imp 6683 89
imp 6684 89
all 6685
imp 6686 89
imp 6687 89
imp 6677 6688
imp 6689 89
imp 6666 6690
imp 6642 6691
imp 6616 6692
* 946 289
* 343 6592
+ 6694 6695
+ 6696 969
= 6697 5036
imp 6698 89
all 6699
imp 6700 89
imp 6701 89
all 6702
imp 6703 89
* 946 282
* 348 289
+ 6705 6706
+ 6707 969
= 6708 5047
imp 6709 89
all 6710
imp 6711 89
imp 6712 89
all 6713
imp 6714 89
imp 6715 89
imp 6704 6716
imp 6717 89
* 951 289
* 965 282
+ 6719 6720
+ 6721 969
+ 344 971
= 6722 6723
imp 6724 89
all 6725
imp 6726 89
imp 6727 89
all 6728
imp 6729 89
* 964 289
* 951 282
+ 6731 6732
+ 6733 969
+ 1988 971
= 6734 6735
imp 6736 89
all 6737
imp 6738 89
imp 6739 89
all 6740
imp 6741 89
imp 6742 89
imp 6730 6743
imp 6744 89
* 946 344
* 343 6667
+ 6746 6747
+ 6748 969
= 6749 972
imp 6750 89
all 6751
imp 6752 89
imp 6753 89
all 6754
imp 6755 89
* 946 1988
* 348 344
+ 6757 6758
+ 6759 969
= 6760 984
imp 6761 89
all 6762
imp 6763 89
imp 6764 89
all 6765
imp 6766 89
imp 6767 89
imp 6756 6768
imp 6769 89
imp 994 6770
imp 6745 6771
imp 6718 6772
all 6773
* 1202 263
* 343 6694
+ 6775 6776
+ 6777 5205
+ 282 5207
= 6778 6779
imp 6780 89
all 6781
imp 6782 89
imp 6783 89
all 6784
imp 6785 89
* 1202 289
* 946 263
+ 6787 6788
+ 6789 5205
= 6790 5217
imp 6791 89
all 6792
imp 6793 89
imp 6794 89
all 6795
imp 6796 89
imp 6797 89
imp 6786 6798
imp 6799 89
* 968 263
* 5923 289
+ 6801 6802
+ 6803 5205
+ 330 5207
= 6804 6805
imp 6806 89
all 6807
imp 6808 89
imp 6809 89
all 6810
imp 6811 89
* 951 263
* 968 289
+ 6813 6814
+ 6815 5205
+ 344 5207
= 6816 6817
imp 6818 89
all 6819
imp 6820 89
imp 6821 89
all 6822
imp 6823 89
imp 6824 89
imp 6812 6825
imp 6826 89
* 968 282
* 5923 132
+ 6828 6829
+ 6830 5205
+ 117 5207
= 6831 6832
imp 6833 89
all 6834
imp 6835 89
imp 6836 89
all 6837
imp 6838 89
* 968 132
+ 6732 6840
+ 6841 5205
+ 17 5207
= 6842 6843
imp 6844 89
all 6845
imp 6846 89
imp 6847 89
all 6848
imp 6849 89
imp 6850 89
imp 6839 6851
imp 6852 89
* 1202 330
* 343 6746
+ 6854 6855
+ 6856 5205
= 6857 6832
imp 6858 89
all 6859
imp 6860 89
imp 6861 89
all 6862
imp 6863 89
* 1202 344
* 946 330
+ 6865 6866
+ 6867 5205
= 6868 6843
imp 6869 89
all 6870
imp 6871 89
imp 6872 89
all 6873
imp 6874 89
imp 6875 89
imp 6864 6876
imp 6877 89
imp 6853 6878
imp 6827 6879
imp 6800 6880
all 6881
all 6882
* 964 270
* 343 6775
+ 6884 6885
+ 6886 2725
= 6887 6103
imp 6888 89
all 6889
imp 6890 89
imp 6891 89
all 6892
imp 6893 89
* 964 263
* 1202 270
+ 6895 6896
+ 6897 2725
= 6898 6114
imp 6899 89
all 6900
imp 6901 89
imp 6902 89
all 6903
imp 6904 89
imp 6905 89
imp 6894 6906
imp 6907 89
* 2364 270
* 2722 263
+ 6909 6910
+ 6911 2725
+ 348 2727
= 6912 6913
imp 6914 89
all 6915
imp 6916 89
imp 6917 89
all 6918
imp 6919 89
* 968 270
* 2364 263
+ 6921 6922
+ 6923 2725
+ 330 2727
= 6924 6925
imp 6926 89
all 6927
imp 6928 89
imp 6929 89
all 6930
imp 6931 89
imp 6932 89
imp 6920 6933
imp 6934 89
* 964 348
* 343 6854
+ 6936 6937
+ 6938 2725
= 6939 2728
imp 6940 89
all 6941
imp 6942 89
imp 6943 89
all 6944
imp 6945 89
* 964 330
* 1202 348
+ 6947 6948
+ 6949 2725
= 6950 2740
imp 6951 89
all 6952
imp 6953 89
imp 6954 89
all 6955
imp 6956 89
imp 6957 89
imp 6946 6958
imp 6959 89
imp 2750 6960
imp 6935 6961
imp 6908 6962
all 6963
all 6964
all 6965
* 951 1988
* 343 6884
+ 6967 6968
+ 6969 2369
= 6970 6273
imp 6971 89
all 6972
imp 6973 89
imp 6974 89
all 6975
imp 6976 89
* 951 270
* 964 1988
+ 6978 6979
+ 6980 2369
= 6981 6282
imp 6982 89
all 6983
imp 6984 89
imp 6985 89
all 6986
imp 6987 89
imp 6988 89
imp 6977 6989
imp 6990 89
* 2351 1988
* 2365 270
+ 6992 6993
+ 6994 2369
+ 946 2371
= 6995 6996
imp 6997 89
all 6998
imp 6999 89
imp 7000 89
all 7001
imp 7002 89
* 2364 1988
* 2351 270
+ 7004 7005
+ 7006 2369
+ 282 2371
= 7007 7008
imp 7009 89
all 7010
imp 7011 89
imp 7012 89
all 7013
imp 7014 89
imp 7015 89
imp 7003 7016
imp 7017 89
* 951 946
* 343 6617
+ 7019 7020
+ 7021 2369
= 7022 2372
imp 7023 89
all 7024
imp 7025 89
imp 7026 89
all 7027
imp 7028 89
* 964 946
+ 6732 7030
+ 7031 2369
= 7032 2384
imp 7033 89
all 7034
imp 7035 89
imp 7036 89
all 7037
imp 7038 89
imp 7039 89
imp 7029 7040
imp 7041 89
imp 2394 7042
imp 7018 7043
imp 6991 7044
all 7045
all 7046
all 7047
all 7048
* 968 344
* 343 6967
+ 7050 7051
+ 7052 3004
+ 254 3006
= 7053 7054
imp 7055 89
all 7056
imp 7057 89
imp 7058 89
all 7059
imp 7060 89
* 968 1988
* 951 344
+ 7062 7063
+ 7064 3004
+ 132 3006
= 7065 7066
imp 7067 89
all 7068
imp 7069 89
imp 7070 89
all 7071
imp 7072 89
imp 7073 89
imp 7061 7074
imp 7075 89
* 2368 344
* 3000 1988
+ 7077 7078
+ 7079 3004
+ 289 3006
= 7080 7081
imp 7082 89
all 7083
imp 7084 89
imp 7085 89
all 7086
imp 7087 89
* 2351 344
* 2368 1988
+ 7089 7090
+ 7091 3004
+ 282 3006
= 7092 7093
imp 7094 89
all 7095
imp 7096 89
imp 7097 89
all 7098
imp 7099 89
imp 7100 89
imp 7088 7101
imp 7102 89
* 343 6732
+ 6814 7104
+ 7105 3004
= 7106 3007
imp 7107 89
all 7108
imp 7109 89
imp 7110 89
all 7111
imp 7112 89
+ 6828 6719
+ 7114 3004
= 7115 3018
imp 7116 89
all 7117
imp 7118 89
imp 7119 89
all 7120
imp 7121 89
imp 7122 89
imp 7113 7123
imp 7124 89
imp 3028 7125
imp 7103 7126
imp 7076 7127
all 7128
all 7129
all 7130
all 7131
all 7132
* 2364 330
* 343 6801
+ 7134 7135
+ 7136 3078
+ 254 3080
= 7137 7138
imp 7139 89
all 7140
imp 7141 89
imp 7142 89
all 7143
imp 7144 89
* 968 330
+ 6922 7146
+ 7147 3078
+ 132 3080
= 7148 7149
imp 7150 89
all 7151
imp 7152 89
imp 7153 89
all 7154
imp 7155 89
imp 7156 89
imp 7145 7157
imp 7158 89
* 3003 330
* 3648 263
+ 7160 7161
+ 7162 3078
+ 289 3080
= 7163 7164
imp 7165 89
all 7166
imp 7167 89
imp 7168 89
all 7169
imp 7170 89
* 2368 330
* 3003 263
+ 7172 7173
+ 7174 3078
+ 282 3080
= 7175 7176
imp 7177 89
all 7178
imp 7179 89
imp 7180 89
all 7181
imp 7182 89
imp 7183 89
imp 7171 7184
imp 7185 89
* 2364 289
* 343 6828
+ 7187 7188
+ 7189 3078
= 7190 3081
imp 7191 89
all 7192
imp 7193 89
imp 7194 89
all 7195
imp 7196 89
* 2364 282
+ 7198 6814
+ 7199 3078
= 7200 3092
imp 7201 89
all 7202
imp 7203 89
imp 7204 89
all 7205
imp 7206 89
imp 7207 89
imp 7197 7208
imp 7209 89
imp 3670 7210
imp 7186 7211
imp 7159 7212
all 7213
all 7214
all 7215
all 7216
all 7217
all 7218
* 343 6922
+ 7005 7220
+ 7221 3151
+ 254 3153
= 7222 7223
imp 7224 89
all 7225
imp 7226 89
imp 7227 89
all 7228
imp 7229 89
* 2351 263
+ 7231 6909
+ 7232 3151
+ 132 3153
= 7233 7234
imp 7235 89
all 7236
imp 7237 89
imp 7238 89
all 7239
imp 7240 89
imp 7241 89
imp 7230 7242
imp 7243 89
* 3077 270
* 3799 263
+ 7245 7246
+ 7247 3151
+ 289 3153
= 7248 7249
imp 7250 89
all 7251
imp 7252 89
imp 7253 89
all 7254
imp 7255 89
* 3003 270
* 3077 263
+ 7257 7258
+ 7259 3151
+ 282 3153
= 7260 7261
imp 7262 89
all 7263
imp 7264 89
imp 7265 89
all 7266
imp 7267 89
imp 7268 89
imp 7256 7269
imp 7270 89
* 2351 289
* 343 7198
+ 7272 7273
+ 7274 3151
= 7275 3154
imp 7276 89
all 7277
imp 7278 89
imp 7279 89
all 7280
imp 7281 89
* 2351 282
+ 7283 7187
+ 7284 3151
= 7285 3163
imp 7286 89
all 7287
imp 7288 89
imp 7289 89
all 7290
imp 7291 89
imp 7292 89
imp 7282 7293
imp 7294 89
imp 3822 7295
imp 7271 7296
imp 7244 7297
all 7298
all 7299
all 7300
all 7301
all 7302
all 7303
all 7304
* 2368 270
+ 7306 2228
+ 7307 3960
+ 254 3962
= 7308 7309
imp 7310 89
all 7311
imp 7312 89
imp 7313 89
all 7314
imp 7315 89
* 2368 263
+ 7317 2242
+ 7318 3960
+ 132 3962
= 7319 7320
imp 7321 89
all 7322
imp 7323 89
imp 7324 89
all 7325
imp 7326 89
imp 7327 89
imp 7316 7328
imp 7329 89
* 3150 270
* 3956 263
+ 7331 7332
+ 7333 3960
+ 289 3962
= 7334 7335
imp 7336 89
all 7337
imp 7338 89
imp 7339 89
all 7340
imp 7341 89
* 3150 263
+ 7245 7343
+ 7344 3960
+ 282 3962
= 7345 7346
imp 7347 89
all 7348
imp 7349 89
imp 7350 89
all 7351
imp 7352 89
imp 7353 89
imp 7342 7354
imp 7355 89
* 2368 289
+ 7357 2311
+ 7358 3960
= 7359 3963
imp 7360 89
all 7361
imp 7362 89
imp 7363 89
all 7364
imp 7365 89
* 2368 282
+ 7367 2322
+ 7368 3960
= 7369 3974
imp 7370 89
all 7371
imp 7372 89
imp 7373 89
all 7374
imp 7375 89
imp 7376 89
imp 7366 7377
imp 7378 89
imp 3984 7379
imp 7356 7380
imp 7330 7381
all 7382
all 7383
all 7384
all 7385
all 7386
all 7387
all 7388
all 7389
+ 2229 4058
+ 254 4060
= 7391 7392
imp 7393 89
all 7394
imp 7395 89
imp 7396 89
all 7397
imp 7398 89
+ 2243 4058
+ 132 4060
= 7400 7401
imp 7402 89
all 7403
imp 7404 89
imp 7405 89
all 7406
imp 7407 89
imp 7408 89
imp 7399 7409
imp 7410 89
* 3959 270
* 4801 263
+ 7412 7413
+ 7414 4058
+ 289 4060
= 7415 7416
imp 7417 89
all 7418
imp 7419 89
imp 7420 89
all 7421
imp 7422 89
* 3959 263
+ 7331 7424
+ 7425 4058
+ 282 4060
= 7426 7427
imp 7428 89
all 7429
imp 7430 89
imp 7431 89
all 7432
imp 7433 89
imp 7434 89
imp 7423 7435
imp 7436 89
+ 2312 4058
= 7438 4061
imp 7439 89
all 7440
imp 7441 89
imp 7442 89
all 7443
imp 7444 89
+ 2323 4058
= 7446 4072
imp 7447 89
all 7448
imp 7449 89
imp 7450 89
all 7451
imp 7452 89
imp 7453 89
imp 7445 7454
imp 7455 89
imp 4823 7456
imp 7437 7457
imp 7411 7458
all 7459
all 7460
all 7461
all 7462
all 7463
all 7464
all 7465
all 7466
all 7467
+ 2229 4155
+ 254 4157
= 7469 7470
imp 7471 89
all 7472
imp 7473 89
imp 7474 89
all 7475
imp 7476 89
+ 2243 4155
+ 132 4157
= 7478 7479
imp 7480 89
all 7481
imp 7482 89
imp 7483 89
all 7484
imp 7485 89
imp 7486 89
imp 7477 7487
imp 7488 89
* 4057 270
+ 7490 2258
+ 7491 4155
+ 289 4157
= 7492 7493
imp 7494 89
all 7495
imp 7496 89
imp 7497 89
all 7498
imp 7499 89
* 4057 263
+ 2269 7501
+ 7502 4155
+ 282 4157
= 7503 7504
imp 7505 89
all 7506
imp 7507 89
imp 7508 89
all 7509
imp 7510 89
imp 7511 89
imp 7500 7512
imp 7513 89
+ 4966 2284
+ 7515 4155
= 7516 4158
imp 7517 89
all 7518
imp 7519 89
imp 7520 89
all 7521
imp 7522 89
+ 342 4976
+ 7524 4155
= 7525 4167
imp 7526 89
all 7527
imp 7528 89
imp 7529 89
all 7530
imp 7531 89
imp 7532 89
imp 7523 7533
imp 7534 89
+ 2312 4155
= 7536 4158
imp 7537 89
all 7538
imp 7539 89
imp 7540 89
all 7541
imp 7542 89
+ 2323 4155
= 7544 4167
imp 7545 89
all 7546
imp 7547 89
imp 7548 89
all 7549
imp 7550 89
imp 7551 89
imp 7543 7552
imp 7553 89
imp 7535 7554
imp 7514 7555
imp 7489 7556
all 7557
all 7558
all 7559
all 7560
all 7561
all 7562
all 7563
all 7564
all 7565
all 7566
+ 2229 5138
+ 254 5140
= 7568 7569
imp 7570 89
all 7571
imp 7572 89
imp 7573 89
all 7574
imp 7575 89
+ 2243 5138
+ 132 5140
= 7577 7578
imp 7579 89
all 7580
imp 7581 89
imp 7582 89
all 7583
imp 7584 89
imp 7585 89
imp 7576 7586
imp 7587 89
+ 2259 5138
+ 289 5140
= 7589 7590
imp 7591 89
all 7592
imp 7593 89
imp 7594 89
all 7595
imp 7596 89
+ 2271 5138
+ 282 5140
= 7598 7599
imp 7600 89
all 7601
imp 7602 89
imp 7603 89
all 7604
imp 7605 89
imp 7606 89
imp 7597 7607
imp 7608 89
+ 2285 5138
= 7610 5141
imp 7611 89
all 7612
imp 7613 89
imp 7614 89
all 7615
imp 7616 89
+ 2296 5138
= 7618 5150
imp 7619 89
all 7620
imp 7621 89
imp 7622 89
all 7623
imp 7624 89
imp 7625 89
imp 7617 7626
imp 7627 89
+ 2312 5138
= 7629 5141
imp 7630 89
all 7631
imp 7632 89
imp 7633 89
all 7634
imp 7635 89
+ 2323 5138
= 7637 5150
imp 7638 89
all 7639
imp 7640 89
imp 7641 89
all 7642
imp 7643 89
imp 7644 89
imp 7636 7645
imp 7646 89
imp 7628 7647
imp 7609 7648
imp 7588 7649
all 7650
all 7651
all 7652
all 7653
all 7654
all 7655
all 7656
all 7657
all 7658
all 7659
all 7660
spec 2349 946 2556
spec 7661 348 7662
spec 7567 330 7663
spec 7468 1988 7664
spec 7390 270 7665
spec 7305 117 7666
spec 7219 17 7667
spec 7133 289 7668
spec 7049 282 7669
spec 6966 5 7670
spec 6883 1 7671
spec 6774 254 7672
spec 6693 132 7673
= 1009 3535
imp 7675 89
all 7676
imp 7677 89
+ 3540 263
= 132 7679
imp 7680 89
all 7681
imp 7682 89
imp 7683 89
imp 7678 7684
imp 7685 89
= 1027 3550
imp 7687 89
all 7688
imp 7689 89
+ 3555 289
= 17 7691
imp 7692 89
all 7693
imp 7694 89
imp 7695 89
imp 7690 7696
imp 7697 89
imp 7698 89
imp 7686 7699
imp 7700 89
imp 7701 89
imp 4703 7702
imp 7703 89
imp 7704 89
imp 253 7705
imp 7706 89
imp 7707 89
imp 237 7708
imp 7709 89
imp 7710 89
all 7711
imp 7712 89
imp 7713 89
all 7714
imp 7715 89
imp 7716 89
all 7717
imp 7718 89
imp 7719 89
all 7720
imp 7721 89
imp 3647 4830
all 7723
all 7724
all 7725
all 7726
all 7727
= 2948 3686
imp 7729 89
all 7730
imp 7731 89
+ 3691 270
= 132 7733
imp 7734 89
all 7735
imp 7736 89
imp 7737 89
imp 7732 7738
imp 7739 89
= 1009 3701
imp 7741 89
all 7742
imp 7743 89
+ 3706 263
= 17 7745
imp 7746 89
all 7747
imp 7748 89
imp 7749 89
imp 7744 7750
imp 7751 89
imp 7752 89
imp 7740 7753
imp 7754 89
imp 7755 89
imp 7728 7756
imp 7757 89
imp 7758 89
imp 253 7759
imp 7760 89
imp 7761 89
imp 237 7762
imp 7763 89
imp 7764 89
all 7765
imp 7766 89
imp 7767 89
all 7768
imp 7769 89
imp 7770 89
all 7771
imp 7772 89
imp 7773 89
all 7774
imp 7775 89
= 1027 5557
imp 7777 89
all 7778
imp 7779 89
+ 5562 289
= 132 7781
imp 7782 89
all 7783
imp 7784 89
imp 7785 89
imp 7780 7786
imp 7787 89
imp 7788 5586
imp 7789 89
imp 7790 89
imp 5554 7791
imp 7792 89
imp 7793 89
imp 253 7794
imp 7795 89
imp 7796 89
imp 237 7797
imp 7798 89
imp 7799 89
all 7800
imp 7801 89
imp 7802 89
all 7803
imp 7804 89
imp 7805 89
all 7806
imp 7807 89
imp 7808 89
all 7809
imp 7810 89
= 6605 6656
imp 7812 89
all 7813
imp 7814 89
imp 7815 89
all 7816
imp 7817 89
imp 7818 89
imp 6602 7819
imp 7820 89
imp 7811 7821
imp 7776 7822
imp 3797 5739
all 7824
all 7825
all 7826
all 7827
all 7828
= 3353 3838
imp 7830 89
all 7831
imp 7832 89
+ 3843 1988
= 132 7834
imp 7835 89
all 7836
imp 7837 89
imp 7838 89
imp 7833 7839
imp 7840 89
= 2948 3853
imp 7842 89
all 7843
imp 7844 89
+ 3858 270
= 17 7846
imp 7847 89
all 7848
imp 7849 89
imp 7850 89
imp 7845 7851
imp 7852 89
imp 7853 89
imp 7841 7854
imp 7855 89
imp 7856 89
imp 7829 7857
imp 7858 89
imp 7859 89
imp 253 7860
imp 7861 89
imp 7862 89
imp 237 7863
imp 7864 89
imp 7865 89
all 7866
imp 7867 89
imp 7868 89
all 7869
imp 7870 89
imp 7871 89
all 7872
imp 7873 89
imp 7874 89
all 7875
imp 7876 89
= 6697 972
imp 7878 89
all 7879
imp 7880 89
imp 7881 89
all 7882
imp 7883 89
= 6708 984
imp 7885 89
all 7886
imp 7887 89
imp 7888 89
all 7889
imp 7890 89
imp 7891 89
imp 7884 7892
imp 7893 89
imp 5801 7894
imp 7877 7895
all 7896
= 256 2368
imp 7898 89
all 7899
imp 7900 89
imp 7901 5895
all 7902
all 7903
all 7904
all 7905
all 7906
* 4632 117
s 7908
= 3412 7909
imp 7910 89
all 7911
imp 7912 89
* 1 7909
+ 7914 344
= 132 7915
imp 7916 89
all 7917
imp 7918 89
imp 7919 89
imp 7913 7920
imp 7921 89
* 4632 5
s 7923
= 1027 7924
imp 7925 89
all 7926
imp 7927 89
* 1 7924
+ 7929 289
= 17 7930
imp 7931 89
all 7932
imp 7933 89
imp 7934 89
imp 7928 7935
imp 7936 89
imp 7937 89
imp 7922 7938
imp 7939 89
imp 7940 89
imp 7907 7941
imp 7942 89
imp 7943 89
imp 253 7944
imp 7945 89
imp 7946 89
imp 237 7947
imp 7948 89
imp 7949 89
all 7950
imp 7951 89
imp 7952 89
all 7953
imp 7954 89
imp 7955 89
all 7956
imp 7957 89
imp 7958 89
all 7959
imp 7960 89
+ 3150 2368
= 256 7962
imp 7963 89
all 7964
imp 7965 89
imp 7966 5895
all 7967
all 7968
all 7969
all 7970
all 7971
* 5407 117
s 7973
= 1120 7974
imp 7975 89
all 7976
imp 7977 89
* 1 7974
+ 7979 282
= 132 7980
imp 7981 89
all 7982
imp 7983 89
imp 7984 89
imp 7978 7985
imp 7986 89
* 5407 5
s 7988
= 256 7989
imp 7990 89
all 7991
imp 7992 89
* 1 7989
+ 7994 254
= 17 7995
imp 7996 89
all 7997
imp 7998 89
imp 7999 89
imp 7993 8000
imp 8001 89
imp 8002 89
imp 7987 8003
imp 8004 89
imp 8005 89
imp 7972 8006
imp 8007 89
imp 8008 89
imp 253 8009
imp 8010 89
imp 8011 89
imp 237 8012
imp 8013 89
imp 8014 89
all 8015
imp 8016 89
imp 8017 89
all 8018
imp 8019 89
imp 8020 89
all 8021
imp 8022 89
imp 8023 89
all 8024
imp 8025 89
* 343 1215
+ 6775 8027
+ 8028 5205
= 8029 6832
imp 8030 89
all 8031
imp 8032 89
imp 8033 89
all 8034
imp 8035 89
+ 1330 6788
+ 8037 5205
= 8038 6843
imp 8039 89
all 8040
imp 8041 89
imp 8042 89
all 8043
imp 8044 89
imp 8045 89
imp 8036 8046
imp 8047 89
imp 8026 8048
imp 7961 8049
all 8050
all 8051
= 256 3003
imp 8053 89
all 8054
imp 8055 89
* 343 4154
* 8057 132
+ 6028 8058
+ 8059 6031
= 8060 6034
imp 8061 89
all 8062
imp 8063 89
imp 8064 89
all 8065
imp 8066 89
+ 5864 6042
+ 8068 6031
= 8069 6045
imp 8070 89
all 8071
imp 8072 89
imp 8073 89
all 8074
imp 8075 89
imp 8076 89
imp 8067 8077
imp 8078 89
imp 8079 89
imp 6027 8080
imp 8081 89
imp 329 8082
imp 314 8083
imp 298 8084
imp 279 8085
imp 8056 8086
all 8087
all 8088
all 8089
all 8090
all 8091
s 951
* 8093 117
s 8094
= 1009 8095
imp 8096 89
all 8097
imp 8098 89
* 1 8095
+ 8100 263
= 132 8101
imp 8102 89
all 8103
imp 8104 89
imp 8105 89
imp 8099 8106
imp 8107 89
* 8093 5
s 8109
= 1027 8110
imp 8111 89
all 8112
imp 8113 89
* 1 8110
+ 8115 289
= 17 8116
imp 8117 89
all 8118
imp 8119 89
imp 8120 89
imp 8114 8121
imp 8122 89
imp 8123 89
imp 8108 8124
imp 8125 89
imp 8126 89
imp 8092 8127
imp 8128 89
imp 8129 89
imp 253 8130
imp 8131 89
imp 8132 89
imp 237 8133
imp 8134 89
imp 8135 89
all 8136
imp 8137 89
imp 8138 89
all 8139
imp 8140 89
imp 8141 89
all 8142
imp 8143 89
imp 8144 89
all 8145
imp 8146 89
+ 3959 3003
= 256 8148
imp 8149 89
all 8150
imp 8151 89
imp 8152 8086
all 8153
all 8154
all 8155
all 8156
all 8157
* 5476 117
s 8159
= 1120 8160
imp 8161 89
all 8162
imp 8163 89
* 1 8160
+ 8165 282
= 132 8166
imp 8167 89
all 8168
imp 8169 89
imp 8170 89
imp 8164 8171
imp 8172 89
* 5476 5
s 8174
= 256 8175
imp 8176 89
all 8177
imp 8178 89
* 1 8175
+ 8180 254
= 17 8181
imp 8182 89
all 8183
imp 8184 89
imp 8185 89
imp 8179 8186
imp 8187 89
imp 8188 89
imp 8173 8189
imp 8190 89
imp 8191 89
imp 8158 8192
imp 8193 89
imp 8194 89
imp 253 8195
imp 8196 89
imp 8197 89
imp 237 8198
imp 8199 89
imp 8200 89
all 8201
imp 8202 89
imp 8203 89
all 8204
imp 8205 89
imp 8206 89
all 8207
imp 8208 89
imp 8209 89
all 8210
imp 8211 89
* 343 1330
+ 980 8213
+ 8214 2725
= 8215 2728
imp 8216 89
all 8217
imp 8218 89
imp 8219 89
all 8220
imp 8221 89
+ 6643 1315
+ 8223 2725
= 8224 2740
imp 8225 89
all 8226
imp 8227 89
imp 8228 89
all 8229
imp 8230 89
imp 8231 89
imp 8222 8232
imp 8233 89
imp 8212 8234
imp 8147 8235
all 8236
all 8237
all 8238
spec 8239 117 2556
spec 8052 17 8240
spec 7897 5 8241
spec 7823 1 8242
mp 7722 8243 2556
mp 5364 8244 2556
mp 6591 7674 8245
mp 6568 8246 2556
mp 5394 8247 2556
intro 8248
mp 5394 2556 2556
intro 8250
intro 8251
mp 5396 2556 8252
intro 8253
dne 8254
mp 5394 8249 8255
intro 8256
mp 5375 2556 2556
intro 8258
intro 8259
mp 5396 2556 8260
intro 8261
dne 8262
mp 5375 8257 8263
intro 8264
mp 5397 2556 2556
intro 8266
intro 8267
mp 5399 2556 8268
intro 8269
dne 8270
mp 5397 8265 8271
intro 8272
mp 5364 2556 2556
intro 8274
intro 8275
mp 5399 2556 8276
intro 8277
dne 8278
mp 5364 8273 8279
intro 8280
mp 5400 8281 2556
mp 6549 2556 8282
intro 8283
gen 8284
mp 5402 2556 8285
intro 8286
dne 8287
mp 6526 2556 8288
intro 8289
gen 8290
mp 5405 6502 8291
intro 8292
dne 8293
intro 8294
mp 4464 2556 2556
intro 8296
intro 8297
mp 4466 2556 8298
intro 8299
dne 8300
mp 4464 8295 8301
intro 8302
mp 4439 2556 2556
intro 8304
intro 8305
mp 4466 2556 8306
intro 8307
dne 8308
mp 4439 8303 8309
intro 8310
mp 4467 2556 2556
intro 8312
intro 8313
mp 4469 2556 8314
intro 8315
dne 8316
mp 4467 8311 8317
intro 8318
mp 4428 2556 2556
intro 8320
intro 8321
mp 4469 2556 8322
intro 8323
dne 8324
mp 4428 8319 8325
intro 8326
mp 4470 8327 2556
mp 5297 2556 8328
intro 8329
gen 8330
mp 4472 2556 8331
intro 8332
dne 8333
mp 5275 2556 8334
intro 8335
gen 8336
mp 4475 5251 8337
intro 8338
dne 8339
intro 8340
intro 8341
gen 8342
gen 8343
gen 8344
gen 8345
intro 8346
gen 8347
mp 2710 4402 8348
intro 8349
gen 8350
gen 8351
gen 8352
gen 8353
gen 8354
gen 8355
mp 2534 2581 8356
intro 8357
+ 2285 2232
= 2313 8359
imp 8360 89
all 8361
imp 8362 89
imp 8363 89
all 8364
imp 8365 89
* 343 2309
+ 6537 8367
+ 8368 1203
* 1199 254
+ 6705 8370
+ 8371 1205
= 8369 8372
imp 8373 89
all 8374
imp 8375 89
imp 8376 89
all 8377
imp 8378 89
+ 8371 1203
= 8380 1218
imp 8381 89
all 8382
imp 8383 89
imp 8384 89
all 8385
imp 8386 89
= 8369 1218
imp 8388 89
all 8389
imp 8390 89
imp 8391 89
all 8392
imp 8393 89
imp 8387 8394
imp 8379 8395
* 343 6537
+ 2256 8397
+ 8398 1319
= 8399 1322
imp 8400 89
all 8401
imp 8402 89
imp 8403 89
all 8404
imp 8405 89
+ 117 1319
= 8407 1333
imp 8408 89
all 8409
imp 8410 89
imp 8411 89
all 8412
imp 8413 89
= 8399 1333
imp 8415 89
all 8416
imp 8417 89
imp 8418 89
all 8419
imp 8420 89
imp 8414 8421
imp 8406 8422
all 8423
* 344 117
* 343 1988
* 8426 17
+ 8425 8427
+ 132 4872
= 8429 6606
imp 8430 89
all 8431
imp 8432 89
imp 8433 89
all 8434
imp 8435 89
+ 117 4872
= 8437 6656
imp 8438 89
all 8439
imp 8440 89
imp 8441 89
all 8442
imp 8443 89
= 8429 6656
imp 8445 89
all 8446
imp 8447 89
imp 8448 89
all 8449
imp 8450 89
imp 8444 8451
imp 8436 8452
all 8453
all 8454
* 343 1094
+ 5263 8456
spec 1960 330 2556
spec 8455 8457 8458
spec 8424 8428 8459
spec 8396 5 8460
* 348 2229
* 2257 2243
+ 8462 8463
+ 8464 2230
= 8465 8359
imp 8466 89
all 8467
imp 8468 89
imp 8469 89
all 8470
imp 8471 89
+ 8464 2232
= 2313 8473
imp 8474 89
all 8475
imp 8476 89
imp 8477 89
all 8478
imp 8479 89
* 343 2226
+ 6678 8481
* 946 8482
* 344 1988
+ 2269 8484
* 1199 8485
+ 8483 8486
+ 8487 1205
= 8369 8488
imp 8489 89
all 8490
imp 8491 89
imp 8492 89
all 8493
imp 8494 89
+ 8487 1203
= 8496 1218
imp 8497 89
all 8498
imp 8499 89
imp 8500 89
all 8501
imp 8502 89
imp 8503 8394
imp 8495 8504
* 343 2913
+ 1984 8506
* 344 8507
+ 2001 2000
* 8426 8509
+ 8508 8510
spec 8424 8511 8459
spec 8505 8428 8512
* 8426 282
+ 2309 8514
* 270 8515
+ 2322 2321
* 1985 8517
+ 8516 8518
* 345 289
+ 6537 8520
* 1988 8521
* 343 270
* 330 289
+ 2241 8524
* 8523 8525
+ 8522 8526
= 8527 1
* 263 344
* 282 8529
* 270 1988
* 282 8531
* 263 1988
* 289 8533
* 270 344
* 289 8535
+ 8534 8536
+ 8534 8537
+ 8534 8538
+ 8532 8539
+ 8532 8540
+ 8532 8541
+ 8530 8542
+ 8530 8543
+ 8530 8544
* 343 1984
+ 2227 8546
* 330 8547
* 270 263
+ 2322 8549
* 345 8550
+ 8548 8551
= 1 8552
= 8552 1
+ 8530 8536
+ 8530 8555
+ 8530 8556
+ 8534 8534
+ 8534 8558
+ 8532 8559
+ 8532 8560
+ 8532 8561
+ 8557 8562
* 270 330
* 289 8564
* 1988 330
* 263 8566
+ 8565 8567
+ 8565 8568
+ 8565 8569
* 1988 344
* 289 8571
* 263 8535
+ 8573 8573
+ 8573 8574
+ 8572 8575
+ 8572 8576
+ 8572 8577
+ 8570 8578
= 8579 1
+ 8556 8562
+ 8530 8581
+ 8569 8578
+ 8565 8583
+ 8565 1
= 8584 8585
= 8583 1
+ 8555 8562
+ 8530 8588
+ 8568 8578
+ 8565 8590
= 8591 8585
= 8590 1
+ 8536 8562
+ 8530 8594
+ 8567 8578
+ 8565 8596
= 8597 8585
= 8596 1
+ 8536 8561
+ 8532 8600
+ 8567 8577
+ 8572 8602
+ 8572 1
= 8603 8604
= 8602 1
+ 8536 8560
+ 8532 8607
+ 8567 8576
+ 8572 8609
= 8610 8604
= 8609 1
+ 8536 8559
+ 8532 8613
+ 8567 8575
+ 8572 8615
= 8616 8604
= 8615 1
+ 8536 8558
+ 8534 8619
+ 8567 8574
+ 8573 8621
+ 8573 1
= 8622 8623
= 8621 1
+ 8536 8534
+ 8534 8626
+ 8567 8573
+ 8573 8628
= 8629 8623
+ 8567 1
+ 1 8567
= 8631 8632
spec 15 8536 2556
spec 8633 8534 8634
refl 8627
law 8636
subst 8630 8626 8537 8635 8637
+ 8567 8623
+ 8573 8631
= 8639 8640
* 344 348
* 270 8642
+ 8643 8
+ 8643 1
+ 5 8645
= 8644 8646
all 8647
spec 34 8536 2556
spec 8648 8534 8649
spec 8641 8534 8650
subst 8625 8627 8538 8638 8651
refl 8620
law 8653
subst 8624 8619 8538 8652 8654
spec 8641 8558 8650
subst 8618 8620 8539 8655 8656
refl 8614
law 8658
subst 8617 8613 8539 8657 8659
+ 8567 8604
+ 8572 8631
= 8661 8662
spec 8648 8532 8649
spec 8663 8559 8664
subst 8612 8614 8540 8660 8665
refl 8608
law 8667
subst 8611 8607 8540 8666 8668
spec 8663 8560 8664
subst 8606 8608 8541 8669 8670
refl 8601
law 8672
subst 8605 8600 8541 8671 8673
spec 8663 8561 8664
subst 8599 8601 8542 8674 8675
refl 8595
law 8677
subst 8598 8594 8542 8676 8678
+ 8568 1
+ 8565 8631
= 8680 8681
* 1988 348
* 263 8683
+ 8684 5
+ 8685 1
+ 8684 8
= 8686 8687
all 8688
spec 23 8530 2556
spec 8689 8536 8690
spec 8682 8562 8691
subst 8593 8595 8543 8679 8692
refl 8589
law 8694
subst 8592 8588 8543 8693 8695
+ 8569 1
+ 8565 8680
= 8697 8698
spec 8689 8555 8690
spec 8699 8562 8700
subst 8587 8589 8544 8696 8701
refl 8582
law 8703
subst 8586 8581 8544 8702 8704
+ 8570 1
+ 8565 8697
= 8706 8707
spec 8689 8556 8690
spec 8708 8562 8709
subst 8580 8582 8545 8705 8710
+ 8557 8510
+ 8570 8551
= 8713 8706
= 8551 1
+ 1988 1988
+ 1988 8716
* 282 270
* 289 263
+ 8718 8719
* 8717 8720
+ 344 344
+ 344 8722
* 289 1988
* 263 270
+ 8724 8725
* 8723 8726
= 8727 1
+ 8532 8534
+ 8532 8558
+ 8532 8730
+ 8729 8731
+ 8572 8573
+ 8572 8574
+ 8572 8734
+ 8733 8735
= 8736 1
+ 8534 8731
+ 8532 8738
+ 8573 8735
+ 8572 8740
= 8741 8604
= 8740 1
+ 8534 8730
+ 8532 8744
+ 8573 8734
+ 8572 8746
= 8747 8604
+ 8573 8604
+ 8572 8623
= 8749 8750
* 270 8566
+ 8752 8
+ 8752 1
+ 5 8754
= 8753 8755
all 8756
spec 34 8534 2556
spec 8757 8532 8758
spec 8751 8558 8759
refl 8745
law 8761
subst 8748 8744 8560 8760 8762
spec 8751 8730 8759
subst 8743 8745 8561 8763 8764
refl 8739
law 8766
subst 8742 8738 8561 8765 8767
+ 8733 1
= 8769 8750
* 344 330
* 263 8771
+ 8772 5
+ 8773 1
+ 8772 8
= 8774 8775
all 8776
spec 23 8532 2556
spec 8777 8534 8778
spec 8770 8731 8779
subst 8737 8739 8562 8768 8780
* 1988 8720
* 8716 8720
+ 8782 8783
* 344 8726
* 8722 8726
+ 8785 8786
= 8787 1
+ 8729 8783
+ 8733 8786
= 8790 8769
= 8786 1
+ 8729 8729
+ 8733 8733
= 8794 1
+ 8534 8729
+ 8532 8796
+ 8573 8733
+ 8572 8798
= 8799 8604
spec 8751 8534 8759
refl 8797
law 8802
subst 8800 8796 8730 8801 8803
spec 8770 8729 8779
subst 8795 8797 8731 8804 8805
+ 8782 8782
+ 8785 8785
= 8808 1
+ 8729 8782
+ 8733 8785
= 8811 8769
= 8785 1
* 1988 8718
* 1988 8719
+ 8814 8815
* 344 8724
* 344 8725
+ 8817 8818
= 8819 1
+ 8532 8815
+ 8572 8818
= 8822 8604
= 8818 1
* 289 2227
* 263 2226
= 8826 1705
* 1 344
= 2884 8828
spec 66 1988 2556
spec 8829 263 8830
refl 8825
law 8832
subst 8827 2227 8533 8831 8833
* 8724 263
* 8529 1
* 263 2884
= 8836 8837
* 1082 1
* 270 59
= 8839 8840
all 8841
spec 86 289 2556
spec 8842 1988 8843
spec 8838 263 8844
* 2322 263
* 2241 270
* 1 270
= 8847 8848
spec 8829 289 8830
refl 8846
law 8851
subst 8849 2322 8724 8850 8852
= 1 8847
* 2241 1
* 344 1705
= 8855 8856
* 2497 1
* 330 59
= 8858 8859
all 8860
spec 86 1988 2556
spec 8861 289 8862
spec 8857 263 8863
subst 8854 8846 8815 8864 8852
subst 8824 8846 8835 8853 8865
subst 8824 8835 8825 8845 8866
subst 8824 8825 8534 8834 8867
refl 8821
law 8869
subst 8823 8815 8534 8868 8870
+ 1 8818
= 8819 8872
= 8817 1
* 282 2242
* 289 8484
* 289 1
= 8876 8877
spec 8829 270 8830
refl 8875
law 8880
subst 8878 2242 8531 8879 8881
* 282 1988
* 8883 270
* 289 344
* 8885 1
* 289 2884
= 8886 8887
* 1703 1
* 263 59
= 8889 8890
all 8891
spec 86 282 2556
spec 8892 1988 8893
spec 8888 270 8894
* 2310 270
* 2309 1988
* 1 1988
= 8897 8898
spec 8829 282 8830
refl 8896
law 8901
subst 8899 2310 8883 8900 8902
= 1 8897
* 2309 1
* 344 8877
= 8905 8906
spec 8861 282 8862
spec 8907 270 8908
subst 8904 8896 8814 8909 8902
subst 8874 8896 8884 8903 8910
subst 8874 8884 8875 8895 8911
subst 8874 8875 8532 8882 8912
refl 8816
law 8914
subst 8873 8814 8532 8913 8915
subst 8820 8821 8729 8871 8916
+ 8724 1
* 344 8918
+ 8817 2884
= 8919 8920
* 330 8
+ 2497 2499
= 8922 8923
all 8924
spec 74 1988 2556
spec 8925 8718 8926
spec 8921 8719 8927
subst 8813 8816 8729 8917 8928
refl 8810
law 8930
subst 8812 8782 8729 8929 8931
+ 1 8785
= 8808 8933
refl 8807
law 8935
subst 8934 8782 8729 8929 8936
subst 8809 8810 8793 8932 8937
* 8722 1
+ 2884 2884
= 8939 8940
+ 330 5
* 8942 1
+ 2499 59
= 8943 8944
all 8945
spec 80 1988 2556
spec 8946 1988 8947
spec 8941 8720 8948
subst 8792 8807 8793 8938 8949
subst 8792 8793 8731 8806 8950
refl 8789
law 8952
subst 8791 8783 8731 8951 8953
+ 1 8786
= 8787 8955
refl 8784
law 8957
subst 8956 8782 8729 8929 8958
subst 8788 8789 8732 8954 8959
* 8723 1
+ 2884 8939
= 8961 8962
spec 8946 8716 8947
spec 8963 8720 8964
subst 8728 8784 8732 8960 8965
subst 8728 8732 8562 8781 8966
* 8717 8509
* 8723 8550
= 8969 8961
= 8550 1
+ 8718 2000
+ 8724 8549
= 8973 8918
= 1084 8848
spec 66 263 2556
spec 8975 289 8976
refl 8972
law 8978
subst 8974 2000 8719 8977 8979
+ 1 8549
= 8550 8981
= 1991 8898
spec 66 270 2556
spec 8983 282 8984
refl 8509
law 8986
subst 8982 2001 8718 8985 8987
subst 8971 8972 8720 8980 8988
refl 8968
law 8990
subst 8970 8509 8720 8989 8991
* 1 8550
= 8551 8993
= 345 1
+ 51 51
+ 51 8996
* 8997 1988
* 8997 344
= 8999 1
* 51 1988
* 8996 1988
+ 9001 9002
* 51 344
* 8996 344
+ 9004 9005
= 9006 1
+ 1988 9002
+ 344 9005
= 9009 6464
= 9005 1
+ 9001 9001
+ 9004 9004
= 9013 1
+ 1988 9001
+ 344 9004
= 9016 6464
spec 56 1988 2556
refl 9015
law 9019
subst 9017 9001 1988 9018 9020
+ 1 9004
= 9013 9022
refl 9012
law 9024
subst 9023 9001 1988 9018 9025
subst 9014 9015 8716 9021 9026
* 8996 1
+ 55 55
= 9028 9029
+ 51 5
* 9031 1
+ 55 59
= 9032 9033
all 9034
spec 80 51 2556
spec 9035 51 9036
spec 9030 1988 9037
subst 9011 9012 8716 9027 9038
refl 9008
law 9040
subst 9010 9002 8716 9039 9041
+ 1 9005
= 9006 9043
refl 9003
law 9045
subst 9044 9001 1988 9018 9046
subst 9007 9008 8717 9042 9047
* 8997 1
+ 55 9028
= 9049 9050
spec 9035 8996 9036
spec 9051 1988 9052
subst 9000 9003 8717 9048 9053
= 345 8828
= 343 1
+ 8996 51
+ 8996 1
+ 51 238
= 9058 9059
+ 9031 1
+ 51 8
= 9061 9062
all 9063
spec 23 51 2556
spec 9064 51 9065
spec 9060 51 9066
s 8996
= 1 9057
= 9057 1
+ 8996 0
s 9071
= 9072 198
add0 8996
law 9074
refl 9072
law 9076
subst 9073 9071 8996 9075 9077
addS 8996 0
law 9079
subst 9070 9072 9068 9078 9080
refl 9057
law 9082
subst 9069 9057 9068 9081 9083
= 343 198
= 1 8996
= 8996 1
+ 51 0
s 9088
= 9089 198
add0 51
law 9091
refl 9089
law 9093
subst 9090 9088 51 9092 9094
addS 51 0
law 9096
subst 9087 9089 221 9095 9097
refl 8996
law 9099
subst 9086 8996 221 9098 9100
refl 343
law 9102
subst 9085 221 8996 9101 9103
subst 9056 9068 9057 9084 9104
subst 9056 9057 8997 9067 9105
refl 8426
law 9107
subst 9055 343 8997 9106 9108
subst 8995 8998 8717 9054 9109
refl 8510
law 9111
subst 8994 8426 8717 9110 9112
subst 8715 8968 8721 8992 9113
subst 8715 8721 8562 8967 9114
refl 8712
law 9116
subst 8714 8510 8562 9115 9117
+ 1 8551
= 8552 9119
= 8548 1
* 282 263
* 289 270
+ 9122 9123
+ 9122 9124
+ 9122 9125
* 344 9126
+ 9123 8533
+ 9123 9128
+ 9123 9129
* 330 9130
= 9131 1
* 344 9122
* 344 9125
+ 9133 9134
* 330 9123
* 330 9129
+ 9136 9137
= 9138 1
+ 8530 9134
+ 8565 9137
= 9141 8585
= 9137 1
* 344 9124
+ 9133 9144
* 330 9128
+ 9136 9146
= 9147 1
+ 8530 9144
+ 8565 9146
= 9150 8585
= 9146 1
* 344 9123
+ 9133 9153
* 330 8533
+ 9136 9155
= 9156 1
+ 8530 9153
+ 8565 9155
= 9159 8585
= 9155 1
* 289 2226
* 263 6678
= 9163 1705
* 1 330
= 2499 9165
spec 66 344 2556
spec 9166 270 9167
refl 9162
law 9169
subst 9164 2226 8535 9168 9170
* 8885 270
* 263 330
* 9173 1
* 263 2499
= 9174 9175
spec 8842 344 8843
spec 9176 270 9177
* 2309 270
* 6537 1988
= 9180 8898
spec 9166 289 9167
refl 9179
law 9183
subst 9181 2309 8885 9182 9184
= 1 9180
* 6537 1
* 330 1705
= 9187 9188
* 349 1
* 348 59
= 9190 9191
all 9192
spec 86 344 2556
spec 9193 289 9194
spec 9189 270 9195
subst 9186 9179 9153 9196 9184
subst 9161 9179 9172 9185 9197
subst 9161 9172 9162 9178 9198
subst 9161 9162 8536 9171 9199
refl 9158
law 9201
subst 9160 9153 8536 9200 9202
+ 1 9155
= 9156 9204
= 9136 1
* 282 2241
* 289 2269
= 9208 8877
spec 9166 263 9167
refl 9207
law 9211
subst 9209 2241 8529 9210 9212
* 282 344
* 9214 263
* 289 330
* 9216 1
* 289 2499
= 9217 9218
spec 8892 344 8893
spec 9219 263 9220
* 2321 263
* 8524 270
= 9223 8848
spec 9166 282 9167
refl 9222
law 9226
subst 9224 2321 9214 9225 9227
= 1 9223
* 8524 1
* 330 8877
= 9230 9231
spec 9193 282 9194
spec 9232 263 9233
subst 9229 9222 9133 9234 9227
subst 9206 9222 9215 9228 9235
subst 9206 9215 9207 9221 9236
subst 9206 9207 8530 9213 9237
refl 9154
law 9239
subst 9205 9133 8530 9238 9240
subst 9157 9158 8555 9203 9241
+ 9123 1
* 330 9243
+ 9136 2499
= 9244 9245
* 348 8
+ 349 351
= 9247 9248
all 9249
spec 74 344 2556
spec 9250 9122 9251
spec 9246 9123 9252
subst 9152 9154 8555 9242 9253
refl 9149
law 9255
subst 9151 9144 8555 9254 9256
+ 1 9146
= 9147 9258
refl 9145
law 9260
subst 9259 9133 8530 9238 9261
subst 9148 9149 8556 9257 9262
spec 9246 9124 9252
subst 9143 9145 8556 9263 9264
refl 9140
law 9266
subst 9142 9134 8556 9265 9267
+ 1 9137
= 9138 9269
refl 9135
law 9271
subst 9270 9133 8530 9238 9272
subst 9139 9140 8557 9268 9273
spec 9246 9125 9252
subst 9132 9135 8557 9274 9275
= 8548 2499
= 8547 1
+ 9122 9122
+ 9122 9279
+ 9123 9280
+ 9123 9123
+ 9123 9282
+ 8533 9283
= 9284 1
+ 9123 9279
+ 9122 9286
+ 8533 9282
+ 9123 9288
= 9289 9243
= 9288 1
+ 9123 9122
+ 9122 9292
+ 8533 9123
+ 9123 9294
= 9295 9243
+ 8533 1
+ 1 8533
= 9297 9298
spec 15 9123 2556
spec 9299 9122 9300
refl 9293
law 9302
subst 9296 9292 9124 9301 9303
+ 8533 9243
+ 9123 9297
= 9305 9306
+ 8535 8
+ 8535 1
+ 5 9309
= 9308 9310
all 9311
spec 34 9123 2556
spec 9312 9122 9313
spec 9307 9122 9314
subst 9291 9293 9125 9304 9315
refl 9287
law 9317
subst 9290 9286 9125 9316 9318
spec 9307 9279 9314
subst 9285 9287 9126 9319 9320
+ 9123 8506
+ 8533 8546
= 9323 9297
= 8546 1
* 8997 9122
* 8997 9123
= 9327 1
* 51 9122
* 8996 9122
+ 9329 9330
* 51 9123
* 8996 9123
+ 9332 9333
= 9334 1
+ 9122 9330
+ 9123 9333
= 9337 9243
= 9333 1
+ 9329 9329
+ 9332 9332
= 9341 1
+ 9122 9329
+ 9123 9332
= 9344 9243
spec 56 9122 2556
refl 9343
law 9347
subst 9345 9329 9122 9346 9348
+ 1 9332
= 9341 9350
refl 9340
law 9352
subst 9351 9329 9122 9346 9353
subst 9342 9343 9279 9349 9354
spec 9030 9122 9037
subst 9339 9340 9279 9355 9356
refl 9336
law 9358
subst 9338 9330 9279 9357 9359
+ 1 9333
= 9334 9361
refl 9331
law 9363
subst 9362 9329 9122 9346 9364
subst 9335 9336 9280 9360 9365
spec 9051 9122 9052
subst 9328 9331 9280 9366 9367
* 8997 2913
* 8997 1984
= 9370 9049
spec 8975 282 8976
refl 9369
law 9373
subst 9371 2913 9122 9372 9374
* 1 1984
= 8546 9376
refl 8506
law 9378
subst 9377 343 8997 9106 9379
subst 9325 9369 9326 9375 9380
subst 9325 9326 9280 9368 9381
refl 9322
law 9383
subst 9324 8506 9280 9382 9384
+ 1 8546
= 8547 9386
spec 8983 289 8984
refl 8507
law 9389
subst 9387 1984 9123 9388 9390
subst 9278 9322 9281 9385 9391
subst 9278 9281 9126 9321 9392
refl 8508
law 9394
subst 9277 8507 9126 9393 9395
subst 9121 9127 8557 9276 9396
refl 8511
law 9398
subst 9120 8508 8557 9397 9399
subst 8554 8712 8563 9118 9400
subst 8554 8563 8545 8711 9401
subst 8553 8511 8545 9402 9399
+ 8532 8536
+ 8532 9404
+ 8532 9405
+ 8530 8559
+ 8530 9407
+ 8530 9408
+ 9406 9409
+ 8572 8567
+ 8572 9411
+ 8572 9412
+ 8565 8575
+ 8565 9414
+ 8565 9415
+ 9413 9416
= 9417 1
+ 8530 8541
+ 8530 9419
+ 8530 9420
+ 8532 9421
+ 8573 8567
+ 8573 9423
+ 8573 9424
+ 8572 9425
+ 8572 9426
+ 8565 9427
+ 8565 9428
+ 8565 9429
+ 8572 9430
= 9431 1
+ 8532 9420
+ 8530 9433
+ 8572 9429
+ 8565 9435
= 9436 8585
= 9435 1
+ 8532 9419
+ 8530 9439
+ 8572 9428
+ 8565 9441
= 9442 8585
+ 8572 8585
+ 8565 8604
= 9444 9445
+ 8772 1
+ 5 9447
= 8775 9448
all 9449
spec 34 8532 2556
spec 9450 8530 9451
spec 9446 8541 9452
refl 9440
law 9454
subst 9443 9439 8543 9453 9455
spec 9446 9419 9452
subst 9438 9440 8544 9456 9457
refl 9434
law 9459
subst 9437 9433 8544 9458 9460
spec 9446 9420 9452
subst 9432 9434 8545 9461 9462
+ 9405 9409
+ 8532 9464
+ 9412 9416
+ 8572 9466
= 9467 8604
= 9466 1
+ 8530 8540
+ 8530 9470
+ 8530 9471
+ 8532 9472
+ 8565 9426
+ 8565 9474
+ 8565 9475
+ 8572 9476
= 9477 1
+ 8532 9471
+ 8530 9479
+ 8572 9475
+ 8565 9481
= 9482 8585
= 9481 1
+ 8532 9470
+ 8530 9485
+ 8572 9474
+ 8565 9487
= 9488 8585
spec 9446 8540 9452
refl 9486
law 9491
subst 9489 9485 9419 9490 9492
spec 9446 9470 9452
subst 9484 9486 9420 9493 9494
refl 9480
law 9496
subst 9483 9479 9420 9495 9497
spec 9446 9471 9452
subst 9478 9480 9421 9498 9499
+ 9404 9409
+ 8532 9501
+ 9411 9416
+ 8572 9503
= 9504 8604
= 9503 1
+ 8530 8539
+ 8530 9507
+ 8530 9508
+ 8532 9509
+ 8565 9425
+ 8565 9511
+ 8565 9512
+ 8572 9513
= 9514 1
+ 8532 9508
+ 8530 9516
+ 8572 9512
+ 8565 9518
= 9519 8585
= 9518 1
+ 8532 9507
+ 8530 9522
+ 8572 9511
+ 8565 9524
= 9525 8585
spec 9446 8539 9452
refl 9523
law 9528
subst 9526 9522 9470 9527 9529
spec 9446 9507 9452
subst 9521 9523 9471 9530 9531
refl 9517
law 9533
subst 9520 9516 9471 9532 9534
spec 9446 9508 9452
subst 9515 9517 9472 9535 9536
+ 8536 9409
+ 8532 9538
+ 8567 9416
+ 8572 9540
= 9541 8604
= 9540 1
+ 8536 9408
+ 8530 9544
+ 8567 9415
+ 8565 9546
= 9547 8585
= 9546 1
+ 8536 9407
+ 8530 9550
+ 8567 9414
+ 8565 9552
= 9553 8585
= 9552 1
+ 8530 8613
+ 8565 8615
= 9557 8585
refl 9556
law 9559
subst 9558 8613 8539 8657 9560
+ 8567 8585
= 9562 8681
spec 8648 8530 8649
spec 9563 8559 9564
subst 9555 9556 9507 9561 9565
refl 9551
law 9567
subst 9554 9550 9507 9566 9568
spec 9563 9407 9564
subst 9549 9551 9508 9569 9570
refl 9545
law 9572
subst 9548 9544 9508 9571 9573
spec 9563 9408 9564
subst 9543 9545 9509 9574 9575
refl 9539
law 9577
subst 9542 9538 9509 9576 9578
+ 9411 1
= 9580 8662
spec 8777 8536 8778
spec 9581 9409 9582
subst 9506 9539 9510 9579 9583
subst 9506 9510 9472 9537 9584
refl 9502
law 9586
subst 9505 9501 9472 9585 9587
+ 9412 1
+ 8572 9580
= 9589 9590
spec 8777 9404 8778
spec 9591 9409 9592
subst 9469 9502 9473 9588 9593
subst 9469 9473 9421 9500 9594
refl 9465
law 9596
subst 9468 9464 9421 9595 9597
+ 9413 1
+ 8572 9589
= 9599 9600
spec 8777 9405 8778
spec 9601 9409 9602
subst 9418 9465 9422 9598 9603
subst 9418 9422 8545 9463 9604
+ 9406 8518
+ 9413 8526
= 9607 9599
= 8526 1
+ 263 263
+ 263 9610
+ 9214 8724
* 9611 9612
+ 270 270
+ 270 9614
+ 9216 8529
* 9615 9616
= 9617 1
+ 8530 8534
+ 8530 8558
+ 8530 9620
+ 9619 9621
+ 8565 8573
+ 8565 8574
+ 8565 9624
+ 9623 9625
= 9626 1
+ 8534 9621
+ 8530 9628
+ 8573 9625
+ 8565 9630
= 9631 8585
= 9630 1
+ 8534 9620
+ 8530 9634
+ 8573 9624
+ 8565 9636
= 9637 8585
+ 8573 8585
+ 8565 8623
= 9639 9640
spec 8757 8530 8758
spec 9641 8558 9642
refl 9635
law 9644
subst 9638 9634 9407 9643 9645
spec 9641 9620 9642
subst 9633 9635 9408 9646 9647
refl 9629
law 9649
subst 9632 9628 9408 9648 9650
+ 9623 1
= 9652 9640
spec 8689 8534 8690
spec 9653 9621 9654
subst 9627 9629 9409 9651 9655
* 263 9612
* 9610 9612
+ 9657 9658
* 270 9616
* 9614 9616
+ 9660 9661
= 9662 1
+ 9619 9658
+ 9623 9661
= 9665 9652
= 9661 1
+ 9619 9619
+ 9623 9623
= 9669 1
+ 8534 9619
+ 8530 9671
+ 8573 9623
+ 8565 9673
= 9674 8585
spec 9641 8534 9642
refl 9672
law 9677
subst 9675 9671 9620 9676 9678
spec 9653 9619 9654
subst 9670 9672 9621 9679 9680
+ 9657 9657
+ 9660 9660
= 9683 1
+ 9619 9657
+ 9623 9660
= 9686 9652
= 9660 1
* 263 9214
* 263 8724
+ 9689 9690
* 270 9216
* 270 8529
+ 9692 9693
= 9694 1
+ 8530 9690
+ 8565 9693
= 9697 8585
= 9693 1
* 8719 1988
* 8725 1
* 263 1084
= 9701 9702
spec 8842 263 8843
spec 9703 1988 9704
* 2000 1988
* 8549 344
= 9707 8828
refl 9706
law 9709
subst 9708 2000 8719 8977 9710
= 1 9707
* 8549 1
* 270 1705
= 9713 9714
* 1989 1
* 1988 59
= 9716 9717
all 9718
spec 86 263 2556
spec 9719 289 9720
spec 9715 1988 9721
subst 9712 9706 9690 9722 9710
subst 9699 9706 9700 9711 9723
subst 9699 9700 8534 9705 9724
refl 9696
law 9726
subst 9698 9690 8534 9725 9727
+ 1 9693
= 9694 9729
= 9692 1
* 9122 344
* 9123 1
* 289 1084
= 9733 9734
spec 8892 263 8893
spec 9735 344 9736
* 2913 344
* 1984 330
= 9739 9165
refl 9738
law 9741
subst 9740 2913 9122 9372 9742
= 1 9739
* 1984 1
* 270 8877
= 9745 9746
spec 9719 282 9720
spec 9747 344 9748
subst 9744 9738 9689 9749 9742
subst 9731 9738 9732 9743 9750
subst 9731 9732 8530 9737 9751
refl 9691
law 9753
subst 9730 9689 8530 9752 9754
subst 9695 9696 9619 9728 9755
+ 9216 1
* 270 9757
+ 9692 1084
= 9758 9759
* 1988 8
+ 1989 1991
= 9761 9762
all 9763
spec 74 263 2556
spec 9764 9214 9765
spec 9760 8724 9766
subst 9688 9691 9619 9756 9767
refl 9685
law 9769
subst 9687 9657 9619 9768 9770
+ 1 9660
= 9683 9772
refl 9682
law 9774
subst 9773 9657 9619 9768 9775
subst 9684 9685 9668 9771 9776
* 9614 1
+ 1084 1084
= 9778 9779
+ 1988 5
* 9781 1
+ 1991 59
= 9782 9783
all 9784
spec 80 263 2556
spec 9785 263 9786
spec 9780 9612 9787
subst 9667 9682 9668 9777 9788
subst 9667 9668 9621 9681 9789
refl 9664
law 9791
subst 9666 9658 9621 9790 9792
+ 1 9661
= 9662 9794
refl 9659
law 9796
subst 9795 9657 9619 9768 9797
subst 9663 9664 9622 9793 9798
* 9615 1
+ 1084 9778
= 9800 9801
spec 9785 9610 9786
spec 9802 9612 9803
subst 9618 9659 9622 9799 9804
subst 9618 9622 9409 9656 9805
* 9611 8517
* 9615 8525
= 9808 9800
= 8525 1
+ 8724 9214
+ 8529 1
+ 1 8529
= 9812 9813
spec 15 8724 2556
spec 9814 9214 9815
+ 8724 2321
+ 8529 8524
= 9818 9812
refl 9817
law 9820
subst 9819 2321 9214 9225 9821
+ 1 8524
= 8525 9823
refl 8517
law 9825
subst 9824 2322 8724 8850 9826
subst 9810 9817 9811 9822 9827
subst 9810 9811 9612 9816 9828
refl 9807
law 9830
subst 9809 8517 9612 9829 9831
* 1 8525
= 8526 9833
= 8523 1
* 8997 263
* 8997 270
= 9837 1
* 51 263
* 8996 263
+ 9839 9840
* 51 270
* 8996 270
+ 9842 9843
= 9844 1
+ 263 9840
+ 270 9843
+ 270 1
= 9847 9848
= 9843 1
+ 9839 9839
+ 9842 9842
= 9852 1
+ 263 9839
+ 270 9842
= 9855 9848
spec 56 263 2556
refl 9854
law 9858
subst 9856 9839 263 9857 9859
+ 1 9842
= 9852 9861
refl 9851
law 9863
subst 9862 9839 263 9857 9864
subst 9853 9854 9610 9860 9865
spec 9030 263 9037
subst 9850 9851 9610 9866 9867
refl 9846
law 9869
subst 9849 9840 9610 9868 9870
+ 1 9843
= 9844 9872
refl 9841
law 9874
subst 9873 9839 263 9857 9875
subst 9845 9846 9611 9871 9876
spec 9051 263 9052
subst 9838 9841 9611 9877 9878
= 8523 8848
refl 1985
law 9881
subst 9880 343 8997 9106 9882
subst 9835 9836 9611 9879 9883
refl 8518
law 9885
subst 9834 1985 9611 9884 9886
subst 9609 9807 9613 9832 9887
subst 9609 9613 9409 9806 9888
refl 9606
law 9890
subst 9608 8518 9409 9889 9891
+ 1 8526
= 8527 9893
= 8522 1
+ 8883 8885
+ 8883 9896
+ 8883 9897
* 270 9898
+ 8885 9173
+ 8885 9900
+ 8885 9901
* 1988 9902
= 9903 1
* 270 8883
* 270 9897
+ 9905 9906
* 1988 8885
* 1988 9901
+ 9908 9909
= 9910 1
+ 8532 9906
+ 8572 9909
= 9913 8604
= 9909 1
* 270 9896
+ 9905 9916
* 1988 9900
+ 9908 9918
= 9919 1
+ 8532 9916
+ 8572 9918
= 9922 8604
= 9918 1
* 270 8885
+ 9905 9925
* 1988 9173
+ 9908 9927
= 9928 1
+ 8532 9925
+ 8572 9927
= 9931 8604
= 9927 1
* 9123 344
* 8533 1
* 263 1991
= 9935 9936
spec 8842 270 8843
spec 9937 344 9938
* 1984 344
* 2227 330
= 9941 9165
refl 9940
law 9943
subst 9942 1984 9123 9388 9944
= 1 9941
* 2227 1
* 1988 1705
= 9947 9948
* 2882 1
* 344 59
= 9950 9951
all 9952
spec 86 270 2556
spec 9953 289 9954
spec 9949 344 9955
subst 9946 9940 9925 9956 9944
subst 9933 9940 9934 9945 9957
subst 9933 9934 8536 9939 9958
refl 9930
law 9960
subst 9932 9925 8536 9959 9961
+ 1 9927
= 9928 9963
= 9908 1
* 8718 1988
* 8724 1
* 289 1991
= 9967 9968
spec 8892 270 8893
spec 9969 1988 9970
* 2001 1988
* 2322 344
= 9973 8828
refl 9972
law 9975
subst 9974 2001 8718 8985 9976
= 1 9973
* 2322 1
* 1988 8877
= 9979 9980
spec 9953 282 9954
spec 9981 1988 9982
subst 9978 9972 9905 9983 9976
subst 9965 9972 9966 9977 9984
subst 9965 9966 8532 9971 9985
refl 9926
law 9987
subst 9964 9905 8532 9986 9988
subst 9929 9930 9404 9962 9989
+ 8885 1
* 1988 9991
+ 9908 1991
= 9992 9993
* 344 8
+ 2882 2884
= 9995 9996
all 9997
spec 74 270 2556
spec 9998 8883 9999
spec 9994 8885 10000
subst 9924 9926 9404 9990 10001
refl 9921
law 10003
subst 9923 9916 9404 10002 10004
+ 1 9918
= 9919 10006
refl 9917
law 10008
subst 10007 9905 8532 9986 10009
subst 9920 9921 9405 10005 10010
spec 9994 9896 10000
subst 9915 9917 9405 10011 10012
refl 9912
law 10014
subst 9914 9906 9405 10013 10015
+ 1 9909
= 9910 10017
refl 9907
law 10019
subst 10018 9905 8532 9986 10020
subst 9911 9912 9406 10016 10021
spec 9994 9897 10000
subst 9904 9907 9406 10022 10023
= 8522 1991
= 8521 1
+ 8883 8883
+ 8883 10027
+ 8885 10028
+ 8885 8885
+ 8885 10030
+ 9173 10031
= 10032 1
+ 8885 10027
+ 8883 10034
+ 9173 10030
+ 8885 10036
= 10037 9991
= 10036 1
+ 8885 8883
+ 8883 10040
+ 9173 8885
+ 8885 10042
= 10043 9991
+ 9173 1
+ 1 9173
= 10045 10046
spec 15 8885 2556
spec 10047 8883 10048
refl 10041
law 10050
subst 10044 10040 9896 10049 10051
+ 9173 9991
+ 8885 10045
= 10053 10054
* 270 348
+ 10056 8
+ 10056 1
+ 5 10058
= 10057 10059
all 10060
spec 34 8885 2556
spec 10061 8883 10062
spec 10055 8883 10063
subst 10039 10041 9897 10052 10064
refl 10035
law 10066
subst 10038 10034 9897 10065 10067
spec 10055 10027 10063
subst 10033 10035 9898 10068 10069
+ 8885 8514
+ 9173 8520
= 10072 10045
= 8520 1
* 8717 282
* 8723 289
= 10076 1
* 8716 282
+ 2310 10078
* 8722 289
+ 2309 10080
= 10081 1
+ 8883 10078
+ 8885 10080
= 10084 9991
= 10080 1
+ 2310 2310
+ 2309 2309
= 10088 1
+ 8883 2310
+ 8885 2309
= 10091 9991
refl 10090
law 10093
subst 10092 2310 8883 8900 10094
+ 1 2309
= 10088 10096
refl 10087
law 10098
subst 10097 2310 8883 8900 10099
subst 10089 10090 10027 10095 10100
spec 8941 282 8948
subst 10086 10087 10027 10101 10102
refl 10083
law 10104
subst 10085 10078 10027 10103 10105
+ 1 10080
= 10081 10107
refl 10079
law 10109
subst 10108 2310 8883 8900 10110
subst 10082 10083 10028 10106 10111
spec 8963 282 8964
subst 10077 10079 10028 10112 10113
* 1 289
= 8520 10115
refl 8514
law 10117
subst 10116 8426 8717 9110 10118
subst 10074 10075 10028 10114 10119
refl 10071
law 10121
subst 10073 8514 10028 10120 10122
+ 1 8520
= 8521 10124
refl 8515
law 10126
subst 10125 2309 8885 9182 10127
subst 10026 10071 10029 10123 10128
subst 10026 10029 9898 10070 10129
refl 8516
law 10131
subst 10025 8515 9898 10130 10132
subst 9895 9899 9406 10024 10133
refl 8519
law 10135
subst 9894 8516 9406 10134 10136
subst 8528 9606 9410 9892 10137
subst 8528 9410 8545 9605 10138
subst 8528 8545 8511 9403 10139
+ 17 1203
* 1199 270
+ 6757 10142
* 330 10143
* 946 270
+ 6667 10145
* 345 10146
+ 10144 10147
+ 10148 1205
= 10141 10149
imp 10150 89
all 10151
imp 10152 89
imp 10153 89
all 10154
imp 10155 89
* 1985 132
+ 5263 10157
* 8523 254
+ 2310 10159
= 10160 1
* 132 263
* 254 270
+ 10162 10163
+ 10162 10164
+ 10162 10165
* 343 5263
+ 2310 10167
= 1 10168
= 10168 1
+ 10162 10162
+ 10162 10171
+ 10163 10172
+ 10163 10163
+ 10163 10174
+ 8883 10175
= 10176 1
+ 10163 10171
+ 10162 10178
+ 8883 10174
+ 10163 10180
+ 10163 1
= 10181 10182
= 10180 1
+ 10163 10162
+ 10162 10185
+ 8883 10163
+ 10163 10187
= 10188 10182
+ 8883 1
+ 1 8883
= 10190 10191
spec 15 10163 2556
spec 10192 10162 10193
refl 10186
law 10195
subst 10189 10185 10164 10194 10196
+ 8883 10182
+ 10163 10190
= 10198 10199
+ 8885 8
+ 5 9991
= 10201 10202
all 10203
spec 34 10163 2556
spec 10204 10162 10205
spec 10200 10162 10206
subst 10184 10186 10165 10197 10207
refl 10179
law 10209
subst 10183 10178 10165 10208 10210
spec 10200 10171 10206
subst 10177 10179 10166 10211 10212
+ 10163 8456
+ 8883 10167
= 10215 10190
= 10167 1
* 8997 10162
* 8997 10163
= 10219 1
* 51 10162
* 8996 10162
+ 10221 10222
* 51 10163
* 8996 10163
+ 10224 10225
= 10226 1
+ 10162 10222
+ 10163 10225
= 10229 10182
= 10225 1
+ 10221 10221
+ 10224 10224
= 10233 1
+ 10162 10221
+ 10163 10224
= 10236 10182
spec 56 10162 2556
refl 10235
law 10239
subst 10237 10221 10162 10238 10240
+ 1 10224
= 10233 10242
refl 10232
law 10244
subst 10243 10221 10162 10238 10245
subst 10234 10235 10171 10241 10246
spec 9030 10162 9037
subst 10231 10232 10171 10247 10248
refl 10228
law 10250
subst 10230 10222 10171 10249 10251
+ 1 10225
= 10226 10253
refl 10223
law 10255
subst 10254 10221 10162 10238 10256
subst 10227 10228 10172 10252 10257
spec 9051 10162 9052
subst 10220 10223 10172 10258 10259
* 8997 1094
* 8997 5263
= 10262 9049
spec 8975 132 8976
refl 10261
law 10265
subst 10263 1094 10162 10264 10266
* 1 5263
= 10167 10268
refl 8456
law 10270
subst 10269 343 8997 9106 10271
subst 10217 10261 10218 10267 10272
subst 10217 10218 10172 10260 10273
refl 10214
law 10275
subst 10216 8456 10172 10274 10276
+ 1 10167
= 10168 10278
spec 8983 254 8984
refl 8457
law 10281
subst 10279 5263 10163 10280 10282
subst 10170 10214 10173 10277 10283
subst 10170 10173 10166 10213 10284
subst 10169 8457 10166 10285 10282
+ 10163 10157
+ 8883 10159
= 10288 10190
= 10159 1
* 9611 132
* 9615 254
= 10292 1
* 9610 132
+ 1094 10294
* 9614 254
+ 5263 10296
= 10297 1
+ 10162 10294
+ 10163 10296
= 10300 10182
= 10296 1
+ 1094 1094
+ 5263 5263
= 10304 1
+ 10162 1094
+ 10163 5263
= 10307 10182
refl 10306
law 10309
subst 10308 1094 10162 10264 10310
+ 1 5263
= 10304 10312
refl 10303
law 10314
subst 10313 1094 10162 10264 10315
subst 10305 10306 10171 10311 10316
spec 9780 132 9787
subst 10302 10303 10171 10317 10318
refl 10299
law 10320
subst 10301 10294 10171 10319 10321
+ 1 10296
= 10297 10323
refl 10295
law 10325
subst 10324 1094 10162 10264 10326
subst 10298 10299 10172 10322 10327
spec 9802 132 9803
subst 10293 10295 10172 10328 10329
* 1 254
= 10159 10331
refl 10157
law 10333
subst 10332 1985 9611 9884 10334
subst 10290 10291 10172 10330 10335
refl 10287
law 10337
subst 10289 10157 10172 10336 10338
+ 1 10159
= 10160 10340
refl 10158
law 10342
subst 10341 5263 10163 10280 10343
subst 10161 10287 10173 10339 10344
subst 10161 10173 10166 10213 10345
subst 10161 10166 8457 10286 10346
+ 8514 2230
* 8426 2271
+ 10349 2232
= 10348 10350
imp 10351 89
all 10352
imp 10353 89
imp 10354 89
all 10355
imp 10356 89
+ 2309 2230
* 344 2259
+ 10359 2232
= 10358 10360
imp 10361 89
all 10362
imp 10363 89
imp 10364 89
all 10365
imp 10366 89
+ 6537 1203
+ 10144 1205
= 10368 10369
imp 10370 89
all 10371
imp 10372 89
imp 10373 89
all 10374
imp 10375 89
+ 8520 1203
= 10377 1218
imp 10378 89
all 10379
imp 10380 89
imp 10381 89
all 10382
imp 10383 89
+ 8521 1203
+ 10144 17
+ 10386 1205
= 10385 10387
imp 10388 89
all 10389
imp 10390 89
imp 10391 89
all 10392
imp 10393 89
imp 10384 10394
imp 10376 10395
+ 2256 1319
* 1316 1988
+ 6865 10398
* 348 10399
+ 10400 1321
= 10397 10401
imp 10402 89
all 10403
imp 10404 89
imp 10405 89
all 10406
imp 10407 89
+ 2256 117
+ 10409 1319
+ 10400 17
+ 10411 1321
= 10410 10412
imp 10413 89
all 10414
imp 10415 89
imp 10416 89
all 10417
imp 10418 89
imp 8414 10419
imp 10408 10420
all 10421
+ 6757 4872
= 10423 4886
imp 10424 89
all 10425
imp 10426 89
imp 10427 89
all 10428
imp 10429 89
+ 6757 117
+ 10431 4872
+ 138 4874
= 10432 10433
imp 10434 89
all 10435
imp 10436 89
imp 10437 89
all 10438
imp 10439 89
imp 8444 10440
imp 10430 10441
all 10442
all 10443
+ 254 969
= 10445 5047
imp 10446 89
all 10447
imp 10448 89
imp 10449 89
all 10450
imp 10451 89
+ 117 969
= 10453 984
imp 10454 89
all 10455
imp 10456 89
imp 10457 89
all 10458
imp 10459 89
+ 2162 969
+ 138 971
= 10461 10462
imp 10463 89
all 10464
imp 10465 89
imp 10466 89
all 10467
imp 10468 89
imp 10460 10469
imp 10452 10470
all 10471
all 10472
all 10473
spec 2177 330 2556
spec 10474 5263 10475
spec 10444 8516 10476
spec 10422 10157 10477
spec 10396 8518 10478
+ 289 2230
+ 2259 2232
= 10480 10481
imp 10482 89
all 10483
imp 10484 89
imp 10485 89
all 10486
imp 10487 89
+ 344 2230
+ 344 2232
= 10489 10490
imp 10491 89
all 10492
imp 10493 89
imp 10494 89
all 10495
imp 10496 89
+ 330 1203
+ 330 1205
= 10498 10499
imp 10500 89
all 10501
imp 10502 89
imp 10503 89
all 10504
imp 10505 89
+ 263 1203
= 10507 1218
imp 10508 89
all 10509
imp 10510 89
imp 10511 89
all 10512
imp 10513 89
* 330 17
+ 10515 1205
= 10368 10516
imp 10517 89
all 10518
imp 10519 89
imp 10520 89
all 10521
imp 10522 89
imp 10514 10523
imp 10506 10524
+ 348 1319
+ 348 1321
= 10526 10527
imp 10528 89
all 10529
imp 10530 89
imp 10531 89
all 10532
imp 10533 89
+ 4440 1319
+ 4452 1321
= 10535 10536
imp 10537 89
all 10538
imp 10539 89
imp 10540 89
all 10541
imp 10542 89
imp 8414 10543
imp 10534 10544
all 10545
+ 946 4872
= 10547 4886
imp 10548 89
all 10549
imp 10550 89
imp 10551 89
all 10552
imp 10553 89
+ 4593 4872
+ 151 4874
= 10555 10556
imp 10557 89
all 10558
imp 10559 89
imp 10560 89
all 10561
imp 10562 89
imp 8444 10563
imp 10554 10564
all 10565
all 10566
+ 2209 969
+ 151 971
= 10568 10569
imp 10570 89
all 10571
imp 10572 89
imp 10573 89
all 10574
imp 10575 89
imp 10460 10576
imp 10452 10577
all 10578
all 10579
all 10580
spec 2224 330 2556
spec 10581 270 10582
spec 10567 270 10583
spec 10546 254 10584
spec 10525 8515 10585
= 10141 1218
imp 10587 89
all 10588
imp 10589 89
imp 10590 89
all 10591
imp 10592 89
spec 2097 330 2556
spec 10593 270 10594
mp 10497 10586 10595
+ 10143 1203
= 10597 1218
imp 10598 89
all 10599
imp 10600 89
imp 10601 89
all 10602
imp 10603 89
+ 10143 1205
= 10141 10605
imp 10606 89
all 10607
imp 10608 89
imp 10609 89
all 10610
imp 10611 89
imp 10604 10612
+ 17 1319
= 10614 1322
imp 10615 89
all 10616
imp 10617 89
imp 10618 89
all 10619
imp 10620 89
imp 8414 10621
all 10622
spec 1593 330 2556
spec 10623 8515 10624
spec 10613 254 10625
mp 2268 2556 2556
intro 10627
intro 10628
mp 2282 2556 10629
intro 10630
dne 10631
mp 2268 10626 10632
mp 10488 10596 10633
mp 10367 10479 10634
+ 282 2230
+ 2271 2232
= 10636 10637
imp 10638 89
all 10639
imp 10640 89
imp 10641 89
all 10642
imp 10643 89
+ 8426 2230
+ 8426 2232
= 10645 10646
imp 10647 89
all 10648
imp 10649 89
imp 10650 89
all 10651
imp 10652 89
+ 345 1203
+ 345 1205
= 10654 10655
imp 10656 89
all 10657
imp 10658 89
imp 10659 89
all 10660
imp 10661 89
+ 289 1203
= 10663 1218
imp 10664 89
all 10665
imp 10666 89
imp 10667 89
all 10668
imp 10669 89
* 345 17
+ 10671 1205
= 10377 10672
imp 10673 89
all 10674
imp 10675 89
imp 10676 89
all 10677
imp 10678 89
imp 10670 10679
imp 10662 10680
+ 2257 1319
+ 2257 1321
= 10682 10683
imp 10684 89
all 10685
imp 10686 89
imp 10687 89
all 10688
imp 10689 89
* 2257 117
+ 10691 1319
+ 4441 1321
= 10692 10693
imp 10694 89
all 10695
imp 10696 89
imp 10697 89
all 10698
imp 10699 89
imp 8414 10700
imp 10690 10701
all 10702
+ 1199 4872
= 10704 4886
imp 10705 89
all 10706
imp 10707 89
imp 10708 89
all 10709
imp 10710 89
* 1199 117
+ 10712 4872
= 10713 10556
imp 10714 89
all 10715
imp 10716 89
imp 10717 89
all 10718
imp 10719 89
imp 8444 10720
imp 10711 10721
all 10722
all 10723
spec 10581 1985 10582
spec 10724 1985 10725
spec 10703 132 10726
spec 10681 8517 10727
spec 10593 1985 10594
mp 10653 10728 10729
+ 10146 1203
= 10731 1218
imp 10732 89
all 10733
imp 10734 89
imp 10735 89
all 10736
imp 10737 89
+ 10146 1205
= 10141 10739
imp 10740 89
all 10741
imp 10742 89
imp 10743 89
all 10744
imp 10745 89
imp 10738 10746
spec 10623 8517 10624
spec 10747 132 10748
mp 2280 2556 2556
intro 10750
intro 10751
mp 2282 2556 10752
intro 10753
dne 10754
mp 2280 10749 10755
mp 10644 10730 10756
mp 10357 10635 10757
subst 10156 10158 8457 10347 10758
subst 8394 8519 8511 10140 10759
mp 8480 8513 10760
+ 8463 2230
+ 2284 2232
= 10762 10763
imp 10764 89
all 10765
imp 10766 89
imp 10767 89
all 10768
imp 10769 89
+ 8462 2230
+ 1214 2232
= 10771 10772
imp 10773 89
all 10774
imp 10775 89
imp 10776 89
all 10777
imp 10778 89
+ 8483 1203
+ 6705 1205
= 10780 10781
imp 10782 89
all 10783
imp 10784 89
imp 10785 89
all 10786
imp 10787 89
+ 8486 1203
= 10789 1218
imp 10790 89
all 10791
imp 10792 89
imp 10793 89
all 10794
imp 10795 89
+ 6705 17
+ 10797 1205
= 8496 10798
imp 10799 89
all 10800
imp 10801 89
imp 10802 89
all 10803
imp 10804 89
imp 10796 10805
imp 10788 10806
* 343 6678
+ 6758 10808
* 1202 10809
+ 10810 1319
+ 6787 1321
= 10811 10812
imp 10813 89
all 10814
imp 10815 89
imp 10816 89
all 10817
imp 10818 89
+ 10810 117
+ 10820 1319
+ 6787 17
+ 10822 1321
= 10821 10823
imp 10824 89
all 10825
imp 10826 89
imp 10827 89
all 10828
imp 10829 89
imp 8414 10830
imp 10819 10831
all 10832
* 343 6758
+ 6866 10834
* 964 10835
+ 10836 4872
= 10837 4886
imp 10838 89
all 10839
imp 10840 89
imp 10841 89
all 10842
imp 10843 89
+ 10836 117
+ 10845 4872
= 10846 10433
imp 10847 89
all 10848
imp 10849 89
imp 10850 89
all 10851
imp 10852 89
imp 8444 10853
imp 10844 10854
all 10855
all 10856
spec 10474 8508 10475
spec 10857 8425 10858
spec 10833 8510 10859
spec 10807 8427 10860
+ 348 2230
+ 348 2232
= 10862 10863
imp 10864 89
all 10865
imp 10866 89
imp 10867 89
all 10868
imp 10869 89
+ 946 1203
+ 946 1205
= 10871 10872
imp 10873 89
all 10874
imp 10875 89
imp 10876 89
all 10877
imp 10878 89
+ 8482 1203
= 10880 1218
imp 10881 89
all 10882
imp 10883 89
imp 10884 89
all 10885
imp 10886 89
+ 4605 1205
= 10780 10888
imp 10889 89
all 10890
imp 10891 89
imp 10892 89
all 10893
imp 10894 89
imp 10887 10895
imp 10879 10896
+ 1202 1319
+ 1202 1321
= 10898 10899
imp 10900 89
all 10901
imp 10902 89
imp 10903 89
all 10904
imp 10905 89
+ 4735 1319
+ 4747 1321
= 10907 10908
imp 10909 89
all 10910
imp 10911 89
imp 10912 89
all 10913
imp 10914 89
imp 8414 10915
imp 10906 10916
all 10917
+ 964 4872
= 10919 4886
imp 10920 89
all 10921
imp 10922 89
imp 10923 89
all 10924
imp 10925 89
+ 4868 4872
= 10927 10556
imp 10928 89
all 10929
imp 10930 89
imp 10931 89
all 10932
imp 10933 89
imp 8444 10934
imp 10926 10935
all 10936
all 10937
spec 10581 344 10582
spec 10938 344 10939
spec 10918 8507 10940
spec 10897 117 10941
spec 10593 344 10594
mp 10870 10942 10943
mp 2240 2556 2556
intro 10945
intro 10946
mp 2254 2556 10947
intro 10948
dne 10949
mp 2240 10944 10950
mp 10779 10861 10951
+ 2257 2230
+ 2257 2232
= 10953 10954
imp 10955 89
all 10956
imp 10957 89
imp 10958 89
all 10959
imp 10960 89
+ 1199 1203
+ 1199 1205
= 10962 10963
imp 10964 89
all 10965
imp 10966 89
imp 10967 89
all 10968
imp 10969 89
+ 8485 1203
= 10971 1218
imp 10972 89
all 10973
imp 10974 89
imp 10975 89
all 10976
imp 10977 89
+ 4594 1205
= 10789 10979
imp 10980 89
all 10981
imp 10982 89
imp 10983 89
all 10984
imp 10985 89
imp 10978 10986
imp 10970 10987
+ 1316 1319
+ 1316 1321
= 10989 10990
imp 10991 89
all 10992
imp 10993 89
imp 10994 89
all 10995
imp 10996 89
* 1316 117
+ 10998 1319
+ 4736 1321
= 10999 11000
imp 11001 89
all 11002
imp 11003 89
imp 11004 89
all 11005
imp 11006 89
imp 8414 11007
imp 10997 11008
all 11009
+ 4869 4872
= 11011 4886
imp 11012 89
all 11013
imp 11014 89
imp 11015 89
all 11016
imp 11017 89
+ 6644 4872
= 11019 10556
imp 11020 89
all 11021
imp 11022 89
imp 11023 89
all 11024
imp 11025 89
imp 8444 11026
imp 11018 11027
all 11028
all 11029
spec 10581 8426 10582
spec 11030 8426 11031
spec 11010 8509 11032
spec 10988 17 11033
spec 10593 8426 10594
mp 10961 11034 11035
mp 2252 2556 2556
intro 11037
intro 11038
mp 2254 2556 11039
intro 11040
dne 11041
mp 2252 11036 11042
mp 10770 10952 11043
mp 8472 10761 11044
mp 8366 8461 11045
mp 2294 2556 2556
intro 11047
intro 11048
mp 2307 2556 11049
intro 11050
dne 11051
mp 2294 11046 11052
mp 2320 2556 11053
+ 2296 2232
= 2324 11055
imp 11056 89
all 11057
imp 11058 89
imp 11059 89
all 11060
imp 11061 89
+ 8524 2241
+ 11063 1203
+ 6592 1198
+ 11065 1205
= 11064 11066
imp 11067 89
all 11068
imp 11069 89
imp 11070 89
all 11071
imp 11072 89
+ 11065 1203
= 11074 1218
imp 11075 89
all 11076
imp 11077 89
imp 11078 89
all 11079
imp 11080 89
= 11064 1218
imp 11082 89
all 11083
imp 11084 89
imp 11085 89
all 11086
imp 11087 89
imp 11081 11088
imp 11073 11089
+ 2270 2269
+ 11091 1319
= 11092 1322
imp 11093 89
all 11094
imp 11095 89
imp 11096 89
all 11097
imp 11098 89
= 11092 1333
imp 11100 89
all 11101
imp 11102 89
imp 11103 89
all 11104
imp 11105 89
imp 8414 11106
imp 11099 11107
all 11108
* 1988 117
* 344 17
+ 11110 11111
* 270 132
+ 11113 1078
spec 8455 11114 8458
spec 11109 11112 11115
spec 11090 1 11116
* 330 2229
* 348 2243
+ 11118 11119
+ 11120 2230
= 11121 11055
imp 11122 89
all 11123
imp 11124 89
imp 11125 89
all 11126
imp 11127 89
+ 11120 2232
= 2324 11129
imp 11130 89
all 11131
imp 11132 89
imp 11133 89
all 11134
imp 11135 89
* 348 8482
* 946 8485
+ 11137 11138
+ 11139 1205
= 11064 11140
imp 11141 89
all 11142
imp 11143 89
imp 11144 89
all 11145
imp 11146 89
+ 11139 1203
= 11148 1218
imp 11149 89
all 11150
imp 11151 89
imp 11152 89
all 11153
imp 11154 89
imp 11155 11088
imp 11147 11156
* 1988 8507
* 344 8509
+ 11158 11159
spec 11109 11160 11115
spec 11157 11112 11161
* 270 8517
* 263 8515
+ 11163 11164
* 1988 8525
* 270 8521
+ 11166 11167
= 11168 1
* 282 8533
* 282 8535
* 289 8529
* 289 8531
+ 11172 11173
+ 11171 11174
+ 11170 11175
+ 11170 11176
+ 11170 11177
* 344 8547
* 330 8550
+ 11179 11180
= 1 11181
= 11181 1
+ 11170 11173
+ 11170 11184
+ 11170 11185
+ 11171 11172
+ 11186 11187
* 263 8571
+ 8536 11189
+ 8536 11190
+ 8536 11191
* 289 8566
* 263 8564
+ 11193 11194
+ 11192 11195
= 11196 1
+ 11185 11187
+ 11170 11198
+ 11191 11195
+ 8536 11200
+ 8536 1
= 11201 11202
= 11200 1
+ 11184 11187
+ 11170 11205
+ 11190 11195
+ 8536 11207
= 11208 11202
= 11207 1
+ 11173 11187
+ 11170 11211
+ 11189 11195
+ 8536 11213
= 11214 11202
= 11213 1
+ 11173 11172
+ 11171 11217
+ 11189 11194
+ 11193 11219
+ 11193 1
= 11220 11221
+ 11189 1
+ 1 11189
= 11223 11224
spec 15 11173 2556
spec 11225 11172 11226
refl 11218
law 11228
subst 11222 11217 11174 11227 11229
+ 11189 11221
+ 11193 11223
= 11231 11232
* 270 8771
+ 11234 8
+ 11234 1
+ 5 11236
= 11235 11237
all 11238
spec 34 11173 2556
spec 11239 11171 11240
spec 11233 11172 11241
subst 11216 11218 11175 11230 11242
refl 11212
law 11244
subst 11215 11211 11175 11243 11245
+ 11190 1
+ 8536 11223
= 11247 11248
+ 8567 5
+ 11250 1
+ 8567 8
= 11251 11252
all 11253
spec 23 11170 2556
spec 11254 11173 11255
spec 11249 11187 11256
subst 11210 11212 11176 11246 11257
refl 11206
law 11259
subst 11209 11205 11176 11258 11260
+ 11191 1
+ 8536 11247
= 11262 11263
spec 11254 11184 11255
spec 11264 11187 11265
subst 11204 11206 11177 11261 11266
refl 11199
law 11268
subst 11203 11198 11177 11267 11269
+ 11192 1
+ 8536 11262
= 11271 11272
spec 11254 11185 11255
spec 11273 11187 11274
subst 11197 11199 11178 11270 11275
+ 11186 11159
+ 11192 11180
= 11278 11271
= 11180 1
* 344 8720
* 330 8726
= 11282 1
* 344 8718
* 344 8719
+ 11284 11285
* 330 8724
* 330 8725
+ 11287 11288
= 11289 1
+ 11171 11285
+ 11193 11288
= 11292 11221
= 11288 1
* 289 2241
* 263 2269
= 11296 1705
refl 11295
law 11298
subst 11297 2241 8529 9210 11299
* 8885 263
spec 9176 263 9177
* 2309 263
* 6537 270
= 11304 8848
refl 11303
law 11306
subst 11305 2309 8885 9182 11307
= 1 11304
spec 9189 263 9195
subst 11309 11303 11285 11310 11307
subst 11294 11303 11301 11308 11311
subst 11294 11301 11295 11302 11312
subst 11294 11295 11172 11300 11313
refl 11291
law 11315
subst 11293 11285 11172 11314 11316
+ 1 11288
= 11289 11318
= 11287 1
* 282 2226
* 289 6678
= 11322 8877
refl 11321
law 11324
subst 11323 2226 8535 9168 11325
* 9214 270
spec 9219 270 9220
* 2321 270
* 8524 1988
= 11330 8898
refl 11329
law 11332
subst 11331 2321 9214 9225 11333
= 1 11330
spec 9232 270 9233
subst 11335 11329 11284 11336 11333
subst 11320 11329 11327 11334 11337
subst 11320 11327 11321 11328 11338
subst 11320 11321 11171 11326 11339
refl 11286
law 11341
subst 11319 11284 11171 11340 11342
subst 11290 11291 11187 11317 11343
* 330 8918
+ 11287 2499
= 11345 11346
spec 9250 8718 9251
spec 11347 8719 11348
subst 11283 11286 11187 11344 11349
= 11180 2499
refl 11159
law 11352
subst 11351 8509 8720 8989 11353
subst 11280 11281 11187 11350 11354
refl 11277
law 11356
subst 11279 11159 11187 11355 11357
+ 1 11180
= 11181 11359
= 11179 1
* 1988 9126
* 344 9130
= 11363 1
* 1988 9122
* 1988 9125
+ 11365 11366
* 344 9129
+ 9153 11368
= 11369 1
+ 11170 11366
+ 8536 11368
= 11372 11202
= 11368 1
* 1988 9124
+ 11365 11375
* 344 9128
+ 9153 11377
= 11378 1
+ 11170 11375
+ 8536 11377
= 11381 11202
= 11377 1
* 1988 9123
+ 11365 11384
* 344 8533
+ 9153 11386
= 11387 1
+ 11170 11384
+ 8536 11386
= 11390 11202
= 11386 1
* 289 2242
* 263 8484
= 11394 1705
refl 11393
law 11396
subst 11395 2242 8531 8879 11397
* 8724 270
spec 8838 270 8844
* 2322 270
* 2241 1988
= 11402 8898
refl 11401
law 11404
subst 11403 2322 8724 8850 11405
= 1 11402
spec 8857 270 8863
subst 11407 11401 11384 11408 11405
subst 11392 11401 11399 11406 11409
subst 11392 11399 11393 11400 11410
subst 11392 11393 11173 11398 11411
refl 11389
law 11413
subst 11391 11384 11173 11412 11414
+ 1 11386
= 11387 11416
= 9153 1
* 282 2227
= 9162 8877
refl 11419
law 11421
subst 11420 2227 8533 8831 11422
* 8883 263
spec 8888 263 8894
* 2310 263
= 9179 8848
refl 11426
law 11428
subst 11427 2310 8883 8900 11429
= 1 9179
spec 8907 263 8908
subst 11431 11426 11365 11432 11429
subst 11418 11426 11424 11430 11433
subst 11418 11424 11419 11425 11434
subst 11418 11419 11170 11423 11435
refl 11385
law 11437
subst 11417 11365 11170 11436 11438
subst 11388 11389 11184 11415 11439
* 344 9243
+ 9153 2884
= 11441 11442
spec 8925 9122 8926
spec 11443 9123 11444
subst 11383 11385 11184 11440 11445
refl 11380
law 11447
subst 11382 11375 11184 11446 11448
+ 1 11377
= 11378 11450
refl 11376
law 11452
subst 11451 11365 11170 11436 11453
subst 11379 11380 11185 11449 11454
spec 11443 9124 11444
subst 11374 11376 11185 11455 11456
refl 11371
law 11458
subst 11373 11366 11185 11457 11459
+ 1 11368
= 11369 11461
refl 11367
law 11463
subst 11462 11365 11170 11436 11464
subst 11370 11371 11186 11460 11465
spec 11443 9125 11444
subst 11364 11367 11186 11466 11467
= 11179 2884
refl 11158
law 11470
subst 11469 8507 9126 9393 11471
subst 11361 11362 11186 11468 11472
refl 11160
law 11474
subst 11360 11158 11186 11473 11475
subst 11183 11277 11188 11358 11476
subst 11183 11188 11178 11276 11477
subst 11182 11160 11178 11478 11475
+ 11171 11173
+ 11170 11172
+ 11170 11481
+ 11170 11482
+ 11480 11483
+ 11193 11189
+ 8536 11194
+ 8536 11486
+ 8536 11487
+ 11485 11488
= 11489 1
+ 11170 11174
+ 11170 11491
+ 11170 11492
+ 11171 11493
+ 11194 11189
+ 8536 11495
+ 8536 11496
+ 8536 11497
+ 11193 11498
= 11499 1
+ 11171 11492
+ 11170 11501
+ 11193 11497
+ 8536 11503
= 11504 11202
= 11503 1
+ 11171 11491
+ 11170 11507
+ 11193 11496
+ 8536 11509
= 11510 11202
+ 11193 11202
+ 8536 11221
= 11512 11513
* 263 8642
+ 11515 8
+ 11515 1
+ 5 11517
= 11516 11518
all 11519
spec 34 11171 2556
spec 11520 11170 11521
spec 11514 11174 11522
refl 11508
law 11524
subst 11511 11507 11176 11523 11525
spec 11514 11491 11522
subst 11506 11508 11177 11526 11527
refl 11502
law 11529
subst 11505 11501 11177 11528 11530
spec 11514 11492 11522
subst 11500 11502 11178 11531 11532
+ 11173 11483
+ 11171 11534
+ 11189 11488
+ 11193 11536
= 11537 11221
= 11536 1
+ 11173 11482
+ 11170 11540
+ 11189 11487
+ 8536 11542
= 11543 11202
= 11542 1
+ 11173 11481
+ 11170 11546
+ 11189 11486
+ 8536 11548
= 11549 11202
= 11548 1
+ 11170 11217
+ 8536 11219
= 11553 11202
refl 11552
law 11555
subst 11554 11217 11174 11227 11556
+ 11189 11202
= 11558 11248
spec 11239 11170 11240
spec 11559 11172 11560
subst 11551 11552 11491 11557 11561
refl 11547
law 11563
subst 11550 11546 11491 11562 11564
spec 11559 11481 11560
subst 11545 11547 11492 11565 11566
refl 11541
law 11568
subst 11544 11540 11492 11567 11569
spec 11559 11482 11560
subst 11539 11541 11493 11570 11571
refl 11535
law 11573
subst 11538 11534 11493 11572 11574
+ 11485 1
= 11576 11232
+ 11515 5
+ 11578 1
= 11579 11516
all 11580
spec 23 11171 2556
spec 11581 11173 11582
spec 11577 11483 11583
subst 11490 11535 11494 11575 11584
subst 11490 11494 11178 11533 11585
+ 11480 11164
+ 11485 11167
= 11588 11576
= 11167 1
* 263 9898
* 270 9902
= 11592 1
* 263 8883
* 263 9897
+ 11594 11595
* 270 9901
+ 9925 11597
= 11598 1
+ 11170 11595
+ 8536 11597
= 11601 11202
= 11597 1
* 263 9896
+ 11594 11604
* 270 9900
+ 9925 11606
= 11607 1
+ 11170 11604
+ 8536 11606
= 11610 11202
= 11606 1
* 263 8885
+ 11594 11613
* 270 9173
+ 9925 11615
= 11616 1
+ 11170 11613
+ 8536 11615
= 11619 11202
= 11615 1
* 8719 344
spec 9703 344 9704
* 2000 344
* 8549 330
= 11625 9165
refl 11624
law 11627
subst 11626 2000 8719 8977 11628
= 1 11625
spec 9715 344 9721
subst 11630 11624 11613 11631 11628
subst 11621 11624 11622 11629 11632
subst 11621 11622 11172 11623 11633
refl 11618
law 11635
subst 11620 11613 11172 11634 11636
+ 1 11615
= 11616 11638
= 9925 1
* 9122 1988
spec 9735 1988 9736
* 2913 1988
= 9940 8828
refl 11643
law 11645
subst 11644 2913 9122 9372 11646
= 1 9940
spec 9747 1988 9748
subst 11648 11643 11594 11649 11646
subst 11640 11643 11641 11647 11650
subst 11640 11641 11170 11642 11651
refl 11614
law 11653
subst 11639 11594 11170 11652 11654
subst 11617 11618 11481 11637 11655
* 270 9991
+ 9925 1084
= 11657 11658
spec 9764 8883 9765
spec 11659 8885 11660
subst 11612 11614 11481 11656 11661
refl 11609
law 11663
subst 11611 11604 11481 11662 11664
+ 1 11606
= 11607 11666
refl 11605
law 11668
subst 11667 11594 11170 11652 11669
subst 11608 11609 11482 11665 11670
spec 11659 9896 11660
subst 11603 11605 11482 11671 11672
refl 11600
law 11674
subst 11602 11595 11482 11673 11675
+ 1 11597
= 11598 11677
refl 11596
law 11679
subst 11678 11594 11170 11652 11680
subst 11599 11600 11483 11676 11681
spec 11659 9897 11660
subst 11593 11596 11483 11682 11683
= 11167 1084
refl 11164
law 11686
subst 11685 8515 9898 10130 11687
subst 11590 11591 11483 11684 11688
refl 11587
law 11690
subst 11589 11164 11483 11689 11691
+ 1 11167
= 11168 11693
= 11166 1
* 270 9612
* 1988 9616
= 11697 1
* 270 9214
* 270 8724
+ 11699 11700
* 1988 9216
* 1988 8529
+ 11702 11703
= 11704 1
+ 11171 11700
+ 11193 11703
= 11707 11221
= 11703 1
* 9123 1988
spec 9937 1988 9938
* 1984 1988
* 2227 344
= 11713 8828
refl 11712
law 11715
subst 11714 1984 9123 9388 11716
= 1 11713
spec 9949 1988 9955
subst 11718 11712 11700 11719 11716
subst 11709 11712 11710 11717 11720
subst 11709 11710 11173 11711 11721
refl 11706
law 11723
subst 11708 11700 11173 11722 11724
+ 1 11703
= 11704 11726
= 11702 1
* 8718 344
spec 9969 344 9970
* 2001 344
* 2322 330
= 11732 9165
refl 11731
law 11734
subst 11733 2001 8718 8985 11735
= 1 11732
spec 9981 344 9982
subst 11737 11731 11699 11738 11735
subst 11728 11731 11729 11736 11739
subst 11728 11729 11171 11730 11740
refl 11701
law 11742
subst 11727 11699 11171 11741 11743
subst 11705 11706 11480 11725 11744
* 1988 9757
+ 11702 1991
= 11746 11747
spec 9998 9214 9999
spec 11748 8724 11749
subst 11698 11701 11480 11745 11750
= 11166 1991
refl 11163
law 11753
subst 11752 8517 9612 9829 11754
subst 11695 11696 11480 11751 11755
refl 11165
law 11757
subst 11694 11163 11480 11756 11758
subst 11169 11587 11484 11692 11759
subst 11169 11484 11178 11586 11760
subst 11169 11178 11160 11479 11761
* 330 10146
* 344 10143
+ 11763 11764
+ 11765 1205
= 10141 11766
imp 11767 89
all 11768
imp 11769 89
imp 11770 89
all 11771
imp 11772 89
refl 11114
law 11774
+ 2322 2230
* 1988 2259
+ 11777 2232
= 11776 11778
imp 11779 89
all 11780
imp 11781 89
imp 11782 89
all 11783
imp 11784 89
+ 2321 2230
* 344 2271
+ 11787 2232
= 11786 11788
imp 11789 89
all 11790
imp 11791 89
imp 11792 89
all 11793
imp 11794 89
+ 8524 1203
+ 11763 1205
= 11796 11797
imp 11798 89
all 11799
imp 11800 89
imp 11801 89
all 11802
imp 11803 89
+ 2241 1203
= 11805 1218
imp 11806 89
all 11807
imp 11808 89
imp 11809 89
all 11810
imp 11811 89
+ 11763 17
+ 11813 1205
= 11064 11814
imp 11815 89
all 11816
imp 11817 89
imp 11818 89
all 11819
imp 11820 89
imp 11812 11821
imp 11804 11822
+ 2270 1319
* 1202 1988
+ 6746 11825
* 348 11826
+ 11827 1321
= 11824 11828
imp 11829 89
all 11830
imp 11831 89
imp 11832 89
all 11833
imp 11834 89
+ 2270 117
+ 11836 1319
+ 11827 17
+ 11838 1321
= 11837 11839
imp 11840 89
all 11841
imp 11842 89
imp 11843 89
all 11844
imp 11845 89
imp 8414 11846
imp 11835 11847
all 11848
+ 10145 4872
= 11850 4886
imp 11851 89
all 11852
imp 11853 89
imp 11854 89
all 11855
imp 11856 89
+ 10145 117
+ 11858 4872
= 11859 10433
imp 11860 89
all 11861
imp 11862 89
imp 11863 89
all 11864
imp 11865 89
imp 8444 11866
imp 11857 11867
all 11868
all 11869
spec 10474 11113 10475
spec 11870 11163 11871
spec 11849 1078 11872
spec 11823 11164 11873
= 11796 10516
imp 11875 89
all 11876
imp 11877 89
imp 11878 89
all 11879
imp 11880 89
imp 10670 11881
imp 10506 11882
spec 10546 132 10584
spec 11883 8517 11884
mp 10497 11885 10595
mp 10644 11886 10756
mp 11795 11874 11887
+ 1988 2230
+ 1988 2232
= 11889 11890
imp 11891 89
all 11892
imp 11893 89
imp 11894 89
all 11895
imp 11896 89
+ 344 1203
+ 344 1205
= 11898 11899
imp 11900 89
all 11901
imp 11902 89
imp 11903 89
all 11904
imp 11905 89
+ 11111 1205
= 11805 11907
imp 11908 89
all 11909
imp 11910 89
imp 11911 89
all 11912
imp 11913 89
imp 10514 11914
imp 11906 11915
+ 330 1319
+ 330 1321
= 11917 11918
imp 11919 89
all 11920
imp 11921 89
imp 11922 89
all 11923
imp 11924 89
+ 4451 1319
+ 10515 1321
= 11926 11927
imp 11928 89
all 11929
imp 11930 89
imp 11931 89
all 11932
imp 11933 89
imp 8414 11934
imp 11925 11935
all 11936
+ 348 4872
= 11938 4886
imp 11939 89
all 11940
imp 11941 89
imp 11942 89
all 11943
imp 11944 89
+ 4440 4872
= 11946 10556
imp 11947 89
all 11948
imp 11949 89
imp 11950 89
all 11951
imp 11952 89
imp 8444 11953
imp 11945 11954
all 11955
all 11956
spec 10581 263 10582
spec 11957 263 11958
spec 11937 254 11959
spec 11916 8515 11960
spec 10593 263 10594
mp 11897 11961 11962
mp 10488 11963 10633
mp 11785 11888 11964
subst 11773 11114 11114 11775 11965
subst 11088 11165 11160 11762 11966
mp 11136 11162 11967
+ 11119 2230
+ 2295 2232
= 11969 11970
imp 11971 89
all 11972
imp 11973 89
imp 11974 89
all 11975
imp 11976 89
+ 11118 2230
+ 342 2232
= 11978 11979
imp 11980 89
all 11981
imp 11982 89
imp 11983 89
all 11984
imp 11985 89
+ 11137 1203
+ 6592 1205
= 11987 11988
imp 11989 89
all 11990
imp 11991 89
imp 11992 89
all 11993
imp 11994 89
+ 11138 1203
= 11996 1218
imp 11997 89
all 11998
imp 11999 89
imp 12000 89
all 12001
imp 12002 89
+ 6592 17
+ 12004 1205
= 11148 12005
imp 12006 89
all 12007
imp 12008 89
imp 12009 89
all 12010
imp 12011 89
imp 12003 12012
imp 11995 12013
* 946 10809
+ 12015 1319
+ 6694 1321
= 12016 12017
imp 12018 89
all 12019
imp 12020 89
imp 12021 89
all 12022
imp 12023 89
+ 12015 117
+ 12025 1319
+ 6694 17
+ 12027 1321
= 12026 12028
imp 12029 89
all 12030
imp 12031 89
imp 12032 89
all 12033
imp 12034 89
imp 8414 12035
imp 12024 12036
all 12037
* 1202 10835
+ 12039 4872
= 12040 4886
imp 12041 89
all 12042
imp 12043 89
imp 12044 89
all 12045
imp 12046 89
+ 12039 117
+ 12048 4872
= 12049 10433
imp 12050 89
all 12051
imp 12052 89
imp 12053 89
all 12054
imp 12055 89
imp 8444 12056
imp 12047 12057
all 12058
all 12059
spec 10474 11158 10475
spec 12060 11110 12061
spec 12038 11159 12062
spec 12014 11111 12063
+ 330 2230
+ 330 2232
= 12065 12066
imp 12067 89
all 12068
imp 12069 89
imp 12070 89
all 12071
imp 12072 89
+ 348 1203
+ 348 1205
= 12074 12075
imp 12076 89
all 12077
imp 12078 89
imp 12079 89
all 12080
imp 12081 89
+ 4452 1205
= 11987 12083
imp 12084 89
all 12085
imp 12086 89
imp 12087 89
all 12088
imp 12089 89
imp 10887 12090
imp 12082 12091
+ 946 1319
+ 946 1321
= 12093 12094
imp 12095 89
all 12096
imp 12097 89
imp 12098 89
all 12099
imp 12100 89
+ 4593 1319
+ 4605 1321
= 12102 12103
imp 12104 89
all 12105
imp 12106 89
imp 12107 89
all 12108
imp 12109 89
imp 8414 12110
imp 12101 12111
all 12112
+ 1202 4872
= 12114 4886
imp 12115 89
all 12116
imp 12117 89
imp 12118 89
all 12119
imp 12120 89
+ 4735 4872
= 12122 10556
imp 12123 89
all 12124
imp 12125 89
imp 12126 89
all 12127
imp 12128 89
imp 8444 12129
imp 12121 12130
all 12131
all 12132
spec 10581 1988 10582
spec 12133 1988 12134
spec 12113 8507 12135
spec 12092 117 12136
spec 10593 1988 10594
mp 12073 12137 12138
mp 2240 12139 10950
mp 11986 12064 12140
= 11996 10888
imp 12142 89
all 12143
imp 12144 89
imp 12145 89
all 12146
imp 12147 89
imp 10978 12148
imp 10879 12149
spec 10918 8509 10940
spec 12150 17 12151
mp 10870 12152 10943
mp 2252 12153 11042
mp 11977 12141 12154
mp 11128 11968 12155
mp 11062 11117 12156
mp 2305 2556 2556
intro 12158
intro 12159
mp 2307 2556 12160
intro 12161
dne 12162
mp 2305 12157 12163
mp 2331 11054 12164
intro 12165
intro 12166
intro 12167
intro 12168
gen 12169
gen 12170
gen 12171
gen 12172
gen 12173
gen 12174
gen 12175
gen 12176
gen 12177
gen 12178
gen 12179
gen 12180
gen 12181
mp 2350 8358 12182
intro 12183
+ 1631 2142
= 12185 2211
imp 12186 89
all 12187
imp 12188 89
imp 12189 89
all 12190
imp 12191 89
+ 1631 2144
= 2210 12193
imp 12194 89
all 12195
imp 12196 89
imp 12197 89
all 12198
imp 12199 89
* 289 5
+ 2879 12201
* 254 132
+ 12203 8877
= 12202 12204
imp 12205 89
all 12206
imp 12207 89
imp 12208 89
all 12209
imp 12210 89
+ 12203 12201
+ 17 8877
= 12212 12213
imp 12214 89
all 12215
imp 12216 89
imp 12217 89
all 12218
imp 12219 89
= 12202 12213
imp 12221 89
all 12222
imp 12223 89
imp 12224 89
all 12225
imp 12226 89
imp 12220 12227
imp 12211 12228
+ 1093 1703
= 12230 1706
imp 12231 89
all 12232
imp 12233 89
imp 12234 89
all 12235
imp 12236 89
+ 117 1703
= 12238 1718
imp 12239 89
all 12240
imp 12241 89
imp 12242 89
all 12243
imp 12244 89
= 12230 1718
imp 12246 89
all 12247
imp 12248 89
imp 12249 89
all 12250
imp 12251 89
imp 12245 12252
imp 12237 12253
all 12254
+ 132 1082
= 12256 1085
imp 12257 89
all 12258
imp 12259 89
imp 12260 89
all 12261
imp 12262 89
+ 117 1082
= 12264 1097
imp 12265 89
all 12266
imp 12267 89
imp 12268 89
all 12269
imp 12270 89
= 12256 1097
imp 12272 89
all 12273
imp 12274 89
imp 12275 89
all 12276
imp 12277 89
imp 12271 12278
imp 12263 12279
all 12280
all 12281
spec 1960 132 2556
spec 12282 153 12283
spec 12255 69 12284
spec 12229 70 12285
+ 282 12201
+ 254 8877
= 12287 12288
imp 12289 89
all 12290
imp 12291 89
imp 12292 89
all 12293
imp 12294 89
* 282 17
+ 12296 12201
* 254 17
+ 12298 8877
= 12297 12299
imp 12300 89
all 12301
imp 12302 89
imp 12303 89
all 12304
imp 12305 89
imp 12295 12306
+ 289 1703
= 12308 1706
imp 12309 89
all 12310
imp 12311 89
imp 12312 89
all 12313
imp 12314 89
+ 2914 1703
+ 545 1705
= 12316 12317
imp 12318 89
all 12319
imp 12320 89
imp 12321 89
all 12322
imp 12323 89
imp 12315 12324
all 12325
+ 151 1082
+ 545 1084
= 12327 12328
imp 12329 89
all 12330
imp 12331 89
imp 12332 89
all 12333
imp 12334 89
imp 12263 12335
all 12336
all 12337
spec 2191 132 2556
spec 12338 117 12339
spec 12326 17 12340
spec 12307 5 12341
mp 2152 12342 2556
mp 12200 12286 12343
+ 132 12201
+ 117 8877
= 12345 12346
imp 12347 89
all 12348
imp 12349 89
imp 12350 89
all 12351
imp 12352 89
+ 2193 12201
+ 2195 8877
= 12354 12355
imp 12356 89
all 12357
imp 12358 89
imp 12359 89
all 12360
imp 12361 89
imp 12353 12362
+ 254 1703
= 12364 1706
imp 12365 89
all 12366
imp 12367 89
imp 12368 89
all 12369
imp 12370 89
* 17 254
+ 12372 1703
+ 2195 1705
= 12373 12374
imp 12375 89
all 12376
imp 12377 89
imp 12378 89
all 12379
imp 12380 89
imp 12371 12381
all 12382
+ 2193 1082
+ 2195 1084
= 12384 12385
imp 12386 89
all 12387
imp 12388 89
imp 12389 89
all 12390
imp 12391 89
imp 12263 12392
all 12393
all 12394
spec 2207 132 2556
spec 12395 5 12396
spec 12383 1 12397
spec 12363 17 12398
mp 2161 12399 2556
mp 12192 12344 12400
intro 12401
intro 12402
gen 12403
gen 12404
gen 12405
gen 12406
gen 12407
mp 2225 12184 12408
intro 12409
* 117 254
+ 12411 2142
* 117 132
+ 12413 2144
= 12412 12414
imp 12415 89
all 12416
imp 12417 89
imp 12418 89
all 12419
imp 12420 89
* 132 282
+ 12422 12201
* 132 254
+ 12424 8877
= 12423 12425
imp 12426 89
all 12427
imp 12428 89
imp 12429 89
all 12430
imp 12431 89
* 282 545
+ 12411 12433
= 12434 12414
imp 12435 89
all 12436
imp 12437 89
spec 12430 69 2556
* 254 69
+ 2193 12440
* 254 70
+ 2195 12442
= 12441 12443
spec 12436 70 2556
= 12434 1
* 17 1875
+ 254 12296
* 117 12448
= 12449 1
* 17 1876
+ 132 2142
* 117 12452
= 12453 1
* 1 12372
+ 12455 2195
* 282 153
+ 12413 12457
= 1 12458
= 12458 1
+ 2195 12455
+ 12413 1
+ 1 12413
= 12462 12463
spec 15 2195 2556
spec 12464 12455 12465
= 12458 12462
= 12457 1
* 1 17
* 254 12469
* 5 117
* 282 12471
= 12472 1
* 1 12298
* 282 117
* 5 12475
= 12476 59
* 1 282
= 2144 12478
spec 66 254 2556
spec 12479 17 12480
refl 12474
law 12482
subst 12477 12298 12372 12481 12483
* 10331 17
* 5 282
* 12486 1
* 5 2144
= 12487 12488
spec 86 1 2556
spec 85 254 12490
spec 12489 17 12491
* 1866 17
* 2142 117
* 1 117
= 12494 12495
spec 12479 1 12480
refl 12493
law 12498
subst 12496 1866 10331 12497 12499
= 1 12494
* 2142 1
* 282 59
= 12502 12503
* 12201 1
* 289 59
= 12505 12506
all 12507
spec 86 254 2556
spec 12508 1 12509
spec 12504 17 12510
subst 12501 12493 12470 12511 12499
subst 12473 12493 12485 12500 12512
subst 12473 12485 12474 12492 12513
subst 12473 12474 12455 12484 12514
= 12457 2144
= 436 12495
spec 66 17 2556
spec 12517 1 12518
refl 12442
law 12520
subst 12516 70 12469 12519 12521
subst 12468 12470 12455 12515 12522
refl 12443
law 12524
subst 12467 12442 12455 12523 12525
subst 12460 12461 12456 12466 12526
subst 12459 12443 12456 12527 12525
+ 10331 117
* 17 12529
+ 12486 132
* 117 12531
= 12532 1
* 17 10331
+ 12534 2195
* 117 12486
+ 12536 12413
= 12537 12463
= 12536 1
* 12469 254
* 12471 1
* 5 436
= 12541 12542
spec 85 17 12490
spec 12543 254 12544
* 70 254
* 153 282
= 12547 12478
refl 12546
law 12549
subst 12548 70 12469 12519 12550
= 1 12547
* 153 1
* 117 59
= 12553 12554
* 1571 1
* 132 59
= 12556 12557
all 12558
spec 86 17 2556
spec 12559 1 12560
spec 12555 254 12561
subst 12552 12546 12534 12562 12550
subst 12539 12546 12540 12551 12563
subst 12539 12540 12455 12545 12564
refl 12535
law 12566
subst 12538 12534 12455 12565 12567
+ 12486 1
* 117 12569
+ 12536 436
= 12570 12571
* 132 8
+ 1571 1573
= 12573 12574
all 12575
spec 74 17 2556
spec 12576 10331 12577
spec 12572 117 12578
subst 12533 12535 12456 12568 12579
= 12453 436
= 12452 1
+ 117 10331
+ 1 132
= 133 12584
spec 15 117 2556
spec 12585 10331 12586
= 12452 133
refl 1876
law 12589
subst 12588 1866 10331 12497 12590
subst 12582 12583 12529 12587 12591
refl 12451
law 12593
subst 12581 1876 12529 12592 12594
subst 12454 12530 12456 12580 12595
subst 12454 12456 12443 12528 12596
= 12449 436
refl 12447
law 12599
subst 12598 1875 1876 2556 12600
subst 12450 12451 12443 12597 12601
* 5 12372
+ 12603 2193
= 1 12449
* 5 254
+ 12606 132
* 17 12607
* 17 282
+ 12609 254
* 117 12610
= 12611 1
* 17 12606
+ 12613 2193
* 117 12609
+ 12615 12411
+ 1 12411
= 12616 12617
= 12615 1
* 5 17
* 12620 254
* 2195 1
* 17 436
= 12622 12623
all 12555
spec 86 5 2556
spec 12625 17 12626
spec 12624 254 12627
* 69 254
* 545 282
= 12630 12478
spec 12517 5 12518
refl 12629
law 12633
subst 12631 69 12620 12632 12634
= 1 12630
* 545 1
* 117 70
= 12637 12638
spec 12559 5 12560
spec 12639 254 12640
subst 12636 12629 12613 12641 12634
subst 12619 12629 12621 12635 12642
subst 12619 12621 12603 12628 12643
refl 12614
law 12645
subst 12618 12613 12603 12644 12646
+ 12609 1
* 117 12648
+ 12615 436
= 12649 12650
spec 12576 12606 12577
spec 12651 132 12652
subst 12612 12614 12604 12647 12653
= 12448 1
+ 132 12606
+ 254 1
+ 1 254
= 12657 12658
spec 15 132 2556
spec 12659 12606 12660
= 12448 12657
spec 12479 5 12480
refl 1875
law 12664
subst 12662 1863 12606 12663 12665
subst 12655 12656 12607 12661 12666
subst 12598 1875 12607 12667 12600
subst 12450 12608 12604 12654 12668
subst 12605 12447 12604 12669 12600
+ 2193 12603
+ 12411 1
= 12672 12617
spec 15 2193 2556
spec 12673 12603 12674
= 12434 12672
= 12433 1
* 254 12620
* 282 2195
= 12679 1
* 5 12298
* 17 12475
= 12682 70
refl 12681
law 12684
subst 12683 12298 12372 12481 12685
* 12606 17
* 12609 1
* 17 2144
= 12688 12689
spec 12625 254 12626
spec 12690 17 12691
* 1863 17
* 12296 117
= 12694 12495
refl 12693
law 12696
subst 12695 1863 12606 12663 12697
= 1 12694
* 12296 1
* 282 70
= 12700 12701
spec 12508 5 12509
spec 12702 17 12703
subst 12699 12693 12678 12704 12697
subst 12680 12693 12687 12698 12705
subst 12680 12687 12681 12692 12706
subst 12680 12681 12603 12686 12707
= 12433 2144
refl 12440
law 12710
subst 12709 69 12620 12632 12711
subst 12677 12678 12603 12708 12712
refl 12441
law 12714
subst 12676 12440 12603 12713 12715
subst 12446 12671 12604 12675 12716
subst 12446 12604 12447 12670 12717
subst 12446 12447 12443 12602 12718
mp 12444 12445 12719
intro 12720
mp 12438 12439 12721
intro 12722
mp 12432 2556 12723
intro 12724
gen 12725
mp 1879 2556 12726
intro 12727
dne 12728
mp 12421 2556 12729
intro 12730
gen 12731
mp 1882 2556 12732
intro 12733
dne 12734
intro 12735
gen 12736
gen 12737
gen 12738
gen 12739
mp 2208 12410 12740
intro 12741
+ 2209 12433
= 12743 12193
imp 12744 89
all 12745
imp 12746 89
spec 12209 69 2556
+ 151 12440
+ 545 12442
= 12749 12750
spec 12745 70 2556
= 12743 1
* 1875 17
* 12448 117
= 12755 1
* 1876 17
* 12452 117
= 12758 1
+ 1631 12457
= 1 12760
= 12760 1
+ 1 12457
= 12760 12763
* 1 132
= 1573 12765
spec 66 117 2556
spec 12766 17 12767
refl 12750
law 12769
subst 12764 545 2195 12768 12770
subst 12762 12443 12461 12526 12771
subst 12762 12461 12456 12466 12772
subst 12761 12750 12456 12773 12770
* 12529 17
* 12531 117
= 12776 1
+ 12485 545
* 12486 117
+ 12779 1631
= 12780 1
+ 12455 545
* 117 282
* 5 12783
+ 12784 1631
+ 12784 1
= 12785 12786
refl 12782
law 12788
subst 12787 545 2195 12768 12789
+ 1 1631
= 12780 12791
= 12779 1
subst 12793 12474 12455 12484 12492
refl 12778
law 12795
subst 12792 12485 12455 12794 12796
subst 12781 12782 12456 12790 12797
* 12531 1
+ 12487 1573
= 12799 12800
* 17 289
+ 12802 5
* 12803 1
* 12802 1
+ 12805 59
= 12804 12806
all 12807
spec 80 10331 2556
spec 12808 117 12809
spec 12801 17 12810
subst 12777 12778 12456 12798 12811
= 12758 12495
refl 12757
law 12814
subst 12813 1876 12529 12592 12815
subst 12759 12775 12456 12812 12816
subst 12759 12456 12750 12774 12817
= 12755 12495
refl 12754
law 12820
subst 12819 1875 1876 2556 12821
subst 12756 12757 12750 12818 12822
= 1 12755
* 12607 17
* 12610 117
= 12826 1
+ 12687 151
* 12609 117
+ 12829 2209
= 12830 1
+ 12603 151
* 17 12783
+ 12833 2209
+ 12833 1
= 12834 12835
= 1866 10331
spec 66 132 2556
spec 12837 17 12838
refl 12832
law 12840
subst 12836 151 2193 12839 12841
+ 1 2209
= 12830 12843
= 12829 1
subst 12845 12681 12603 12686 12692
refl 12828
law 12847
subst 12844 12687 12603 12846 12848
subst 12831 12832 12604 12842 12849
* 12610 1
+ 12688 1866
= 12851 12852
* 117 289
+ 12854 5
* 12855 1
* 12854 1
+ 12857 59
= 12856 12858
all 12859
spec 80 12606 2556
spec 12860 132 12861
spec 12853 17 12862
subst 12827 12828 12604 12850 12863
subst 12819 1875 12607 12667 12821
subst 12756 12825 12604 12864 12865
subst 12824 12754 12604 12866 12821
+ 1 12433
= 12743 12868
refl 12749
law 12870
subst 12869 151 2193 12839 12871
subst 12753 12441 12671 12716 12872
subst 12753 12671 12604 12675 12873
subst 12753 12604 12754 12867 12874
subst 12753 12754 12750 12823 12875
mp 12751 12752 12876
intro 12877
mp 12747 12748 12878
intro 12879
mp 12211 2556 12880
intro 12881
gen 12882
mp 1879 2556 12883
intro 12884
dne 12885
mp 12200 2556 12886
intro 12887
gen 12888
mp 1882 2556 12889
intro 12890
dne 12891
intro 12892
gen 12893
gen 12894
gen 12895
gen 12896
mp 2192 12742 12897
intro 12898
+ 132 117
+ 12900 2142
= 12901 2164
imp 12902 89
all 12903
imp 12904 89
imp 12905 89
all 12906
imp 12907 89
+ 12900 2144
= 2163 12909
imp 12910 89
all 12911
imp 12912 89
imp 12913 89
all 12914
imp 12915 89
+ 282 132
+ 12917 12201
+ 254 132
+ 12919 8877
= 12918 12920
imp 12921 89
all 12922
imp 12923 89
imp 12924 89
all 12925
imp 12926 89
+ 12919 12201
= 12928 12213
imp 12929 89
all 12930
imp 12931 89
imp 12932 89
all 12933
imp 12934 89
= 12918 12213
imp 12936 89
all 12937
imp 12938 89
imp 12939 89
all 12940
imp 12941 89
imp 12935 12942
imp 12927 12943
+ 289 254
+ 12945 1703
= 12946 1706
imp 12947 89
all 12948
imp 12949 89
imp 12950 89
all 12951
imp 12952 89
= 12946 1718
imp 12954 89
all 12955
imp 12956 89
imp 12957 89
all 12958
imp 12959 89
imp 12245 12960
imp 12953 12961
all 12962
spec 12282 140 12283
spec 12963 18 12964
spec 12944 25 12965
+ 282 17
+ 12967 12201
+ 254 17
+ 12969 8877
= 12968 12970
imp 12971 89
all 12972
imp 12973 89
imp 12974 89
all 12975
imp 12976 89
imp 12295 12977
+ 289 17
+ 12979 1703
+ 1897 1705
= 12980 12981
imp 12982 89
all 12983
imp 12984 89
imp 12985 89
all 12986
imp 12987 89
imp 12315 12988
all 12989
+ 138 1082
+ 1897 1084
= 12991 12992
imp 12993 89
all 12994
imp 12995 89
imp 12996 89
all 12997
imp 12998 89
imp 12263 12999
all 13000
all 13001
spec 2140 132 2556
spec 13002 117 13003
spec 12990 17 13004
spec 12978 5 13005
mp 2152 13006 2556
mp 12916 12966 13007
+ 1862 12201
+ 1865 8877
= 13009 13010
imp 13011 89
all 13012
imp 13013 89
imp 13014 89
all 13015
imp 13016 89
imp 12353 13017
+ 17 254
+ 13019 1703
+ 1865 1705
= 13020 13021
imp 13022 89
all 13023
imp 13024 89
imp 13025 89
all 13026
imp 13027 89
imp 12371 13028
all 13029
+ 1862 1082
+ 1865 1084
= 13031 13032
imp 13033 89
all 13034
imp 13035 89
imp 13036 89
all 13037
imp 13038 89
imp 12263 13039
all 13040
all 13041
spec 1892 132 2556
spec 13042 5 13043
spec 13030 1 13044
spec 13018 17 13045
mp 2161 13046 2556
mp 12908 13008 13047
intro 13048
intro 13049
gen 13050
gen 13051
gen 13052
gen 13053
gen 13054
mp 2178 12899 13055
intro 13056
+ 2162 12296
= 13058 12909
imp 13059 89
all 13060
imp 13061 89
spec 12925 5 2556
spec 13060 1 2556
= 13058 1
+ 1875 17
+ 12448 117
= 13067 1
+ 1876 17
+ 12452 117
= 13070 1
+ 10331 1865
= 1 12901
= 12901 1
+ 1865 10331
+ 117 132
+ 13076 12486
= 13077 1
+ 17 12529
+ 117 12569
+ 12486 118
= 13080 13081
+ 132 8
+ 5 133
= 13083 13084
all 13085
spec 34 17 2556
spec 13086 10331 13087
spec 13082 117 13088
+ 17 12583
+ 132 12486
+ 117 13091
= 13092 118
refl 13090
law 13094
subst 13093 12583 12529 12587 13095
+ 13076 1
+ 117 133
= 13097 13098
+ 132 5
+ 13100 1
= 13101 13083
all 13102
spec 23 17 2556
spec 13103 117 13104
spec 13099 10331 13105
subst 13078 13090 13079 13096 13106
subst 13078 13079 13072 13089 13107
+ 13076 2142
= 13109 13097
refl 1867
law 13111
subst 13110 1866 10331 12497 13112
+ 1 2142
= 12901 13114
spec 12585 17 12586
refl 2129
law 13117
subst 13115 1897 1865 13116 13118
subst 13074 1867 13075 13113 13119
subst 13074 13075 13072 13108 13120
subst 13073 2129 13072 13121 13118
+ 12529 17
+ 12531 117
= 13124 1
+ 10331 1897
+ 12486 12900
= 13127 12569
refl 13126
law 13129
subst 13128 1897 1865 13116 13130
+ 12531 1
+ 12486 133
= 13132 13133
+ 12803 1
+ 12802 8
= 13135 13136
all 13137
spec 23 10331 2556
spec 13138 117 13139
spec 13134 17 13140
subst 13125 13126 13072 13131 13141
+ 1 117
= 13070 13143
refl 13069
law 13145
subst 13144 1876 12529 12592 13146
subst 13071 13123 13072 13142 13147
subst 13071 13072 2129 13122 13148
= 13067 13143
refl 13066
law 13151
subst 13150 1875 1876 2556 13152
subst 13068 13069 2129 13149 13153
+ 12606 1862
= 1 13067
+ 12607 17
+ 12610 117
= 13158 1
+ 12606 138
+ 12609 2162
= 13161 12648
spec 12659 17 12660
refl 13160
law 13164
subst 13162 138 1862 13163 13165
+ 12610 1
+ 12609 12657
= 13167 13168
+ 12855 1
+ 12854 8
= 13170 13171
all 13172
spec 23 12606 2556
spec 13173 132 13174
spec 13169 17 13175
subst 13159 13160 13155 13166 13176
subst 13150 1875 12607 12667 13152
subst 13068 13157 13155 13177 13178
subst 13156 13066 13155 13179 13152
+ 1862 12606
+ 117 254
+ 13182 12609
= 13183 1
+ 17 12607
+ 117 12648
+ 12609 118
= 13186 13187
spec 13086 12606 13087
spec 13188 132 13189
+ 17 12656
+ 254 12609
+ 117 13192
= 13193 118
refl 13191
law 13195
subst 13194 12656 12607 12661 13196
+ 13182 1
+ 117 12657
= 13198 13199
spec 13103 132 13104
spec 13200 12606 13201
subst 13184 13191 13185 13197 13202
subst 13184 13185 13155 13190 13203
+ 13182 12296
= 13205 13198
refl 1864
law 13207
subst 13206 1863 12606 12663 13208
+ 1 12296
= 13058 13210
refl 2128
law 13212
subst 13211 138 1862 13163 13213
subst 13065 1864 13181 13209 13214
subst 13065 13181 13155 13204 13215
subst 13065 13155 13066 13180 13216
subst 13065 13066 2129 13154 13217
mp 2130 13064 13218
intro 13219
mp 13062 13063 13220
intro 13221
mp 12927 2556 13222
intro 13223
gen 13224
mp 1879 2556 13225
intro 13226
dne 13227
mp 12916 2556 13228
intro 13229
gen 13230
mp 1882 2556 13231
intro 13232
dne 13233
intro 13234
gen 13235
gen 13236
gen 13237
gen 13238
mp 2141 13057 13239
intro 13240
* 132 51
* 343 2111
+ 13242 13243
+ 13244 1863
= 13245 1941
imp 13246 89
all 13247
imp 13248 89
imp 13249 89
all 13250
imp 13251 89
* 5 51
* 1 0
* 343 13254
+ 13253 13255
* 5 0
* 343 13257
+ 2112 13258
= 13259 1
+ 5 0
add0 5
law 13262
+ 5 13255
+ 17 13258
= 13265 25
= 13258 1
* 8997 0
mul0 8997
law 13269
* 8997 13254
* 8997 13257
= 13272 9049
mul0 1
law 13274
refl 13271
law 13276
subst 13273 13254 0 13275 13277
* 1 13257
= 13258 13279
refl 13255
law 13281
subst 13280 343 8997 9106 13282
subst 13267 13271 13268 13278 13283
subst 13267 13268 0 13270 13284
refl 13264
law 13286
subst 13266 13255 0 13285 13287
+ 1 13258
= 13259 13289
spec 53 5 2556
refl 13256
law 13292
subst 13290 13253 5 13291 13293
subst 13260 13264 13261 13288 13294
subst 13260 13261 5 13263 13295
+ 17 1863
+ 13244 1866
= 13297 13298
imp 13299 89
all 13300
imp 13301 89
imp 13302 89
all 13303
imp 13304 89
= 13297 1941
imp 13306 89
all 13307
imp 13308 89
imp 13309 89
all 13310
imp 13311 89
spec 2097 17 2556
spec 13312 13256 13313
subst 13305 13256 13256 13293 13314
subst 13252 13256 5 13296 13315
mp 2110 2556 13316
* 132 0
+ 13318 2099
+ 13319 1863
= 13320 1941
imp 13321 89
all 13322
imp 13323 89
imp 13324 89
all 13325
imp 13326 89
+ 13257 52
+ 2100 13253
= 13329 1
spec 3 1 2556
+ 0 52
+ 0 13253
= 13333 2
spec 53 1 2556
refl 13332
law 13336
subst 13334 52 1 13335 13337
+ 1 13253
= 13329 13339
mul0 5
law 13341
refl 13328
law 13343
subst 13340 13257 0 13342 13344
subst 13330 13332 2 13338 13345
subst 13330 2 1 13331 13346
+ 13319 1866
= 13297 13348
imp 13349 89
all 13350
imp 13351 89
imp 13352 89
all 13353
imp 13354 89
spec 13312 13328 13313
subst 13355 13328 13328 13344 13356
subst 13327 13328 1 13347 13357
mp 2121 13317 13358
intro 13359
gen 13360
gen 13361
gen 13362
mp 2127 13241 13363
intro 13364
+ 5 2100
+ 5 70
= 13366 13367
imp 13368 89
all 13369
imp 13370 89
spec 2094 0 2556
+ 1 13257
= 13373 13373
spec 13369 0 2556
refl 13373
law 13376
mp 13374 13375 13377
intro 13378
mp 13371 13372 13379
intro 13380
gen 13381
gen 13382
mp 2098 13365 13383
intro 13384
= 117 198
imp 13386 89
all 13387
spec 534 17 2556
= 0 17
imp 13390 89
= 2 117
imp 13392 89
all 13393
imp 13394 89
= 0 1
imp 13396 89
imp 13397 427
imp 102 13398
spec 215 0 2556
spec 13399 17 13400
spec 102 17 2556
mp 13395 13401 13402
refl 0
law 13404
subst 196 0 17 2556 13405
mp 1531 2556 13406
intro 13407
mp 13391 13403 13408
mp 689 13389 13409
= 281 289
imp 13411 89
all 13412
imp 13413 89
imp 1692 89
imp 13414 13415
imp 13416 89
= 174 968
imp 13418 89
all 13419
imp 13420 89
= 7 968
imp 13422 89
all 13423
imp 13424 89
imp 13425 89
imp 13421 13426
imp 13427 89
+ 2736 6829
+ 13429 5205
= 13430 6832
imp 13431 89
all 13432
imp 13433 89
imp 13434 89
all 13435
imp 13436 89
+ 963 6840
+ 13438 5205
= 13439 6843
imp 13440 89
all 13441
imp 13442 89
imp 13443 89
all 13444
imp 13445 89
imp 13446 89
imp 13437 13447
imp 13448 89
imp 13449 89
imp 13428 13450
imp 13451 89
imp 329 13452
imp 314 13453
imp 298 13454
imp 279 13455
imp 1747 13456
all 13457
all 13458
all 13459
all 13460
all 13461
imp 13462 1787
imp 13463 89
imp 13464 89
imp 253 13465
imp 13466 89
imp 13467 89
imp 237 13468
imp 13469 89
imp 13470 89
all 13471
imp 13472 89
imp 13473 89
all 13474
imp 13475 89
imp 13476 89
all 13477
imp 13478 89
imp 13479 89
all 13480
imp 13481 89
= 256 270
imp 13483 89
all 13484
imp 13485 89
imp 1965 89
imp 13486 13487
imp 13488 89
* 270 117
* 1985 17
+ 13490 13491
+ 13492 1989
+ 282 1991
= 13493 13494
imp 13495 89
all 13496
imp 13497 89
imp 13498 89
all 13499
imp 13500 89
* 270 17
+ 1471 13502
+ 13503 1989
= 13504 1992
imp 13505 89
all 13506
imp 13507 89
imp 13508 89
all 13509
imp 13510 89
imp 13511 89
imp 13501 13512
imp 13513 89
imp 13514 89
imp 13489 13515
imp 13516 89
imp 13517 89
imp 13482 13518
imp 13519 89
imp 13520 89
all 13521
imp 13522 89
imp 13523 89
all 13524
= 256 3352
imp 13526 89
all 13527
imp 13528 89
= 174 964
imp 13530 89
all 13531
imp 13532 89
= 7 964
imp 13534 89
all 13535
imp 13536 89
imp 13537 89
imp 13533 13538
imp 13539 89
* 4869 132
+ 980 13541
+ 13542 4872
= 13543 6606
imp 13544 89
all 13545
imp 13546 89
imp 13547 89
all 13548
imp 13549 89
+ 1315 6643
+ 13551 4872
= 13552 6656
imp 13553 89
all 13554
imp 13555 89
imp 13556 89
all 13557
imp 13558 89
imp 13559 89
imp 13550 13560
imp 13561 89
imp 13562 89
imp 13540 13563
imp 13564 89
imp 329 13565
imp 314 13566
imp 298 13567
imp 279 13568
imp 13529 13569
all 13570
all 13571
all 13572
all 13573
all 13574
* 299 117
s 13576
= 1027 13577
imp 13578 89
all 13579
imp 13580 89
* 1 13577
+ 13582 289
= 132 13583
imp 13584 89
all 13585
imp 13586 89
imp 13587 89
imp 13581 13588
imp 13589 89
* 299 5
s 13591
= 1120 13592
imp 13593 89
all 13594
imp 13595 89
* 1 13592
+ 13597 282
= 17 13598
imp 13599 89
all 13600
imp 13601 89
imp 13602 89
imp 13596 13603
imp 13604 89
imp 13605 89
imp 13590 13606
imp 13607 89
imp 13608 89
imp 13575 13609
imp 13610 89
imp 13611 89
imp 253 13612
imp 13613 89
imp 13614 89
imp 237 13615
imp 13616 89
imp 13617 89
all 13618
imp 13619 89
imp 13620 89
all 13621
imp 13622 89
imp 13623 89
all 13624
imp 13625 89
imp 13626 89
all 13627
imp 13628 89
= 256 3297
imp 13630 89
all 13631
imp 13632 89
imp 13633 1001
all 13634
all 13635
all 13636
all 13637
all 13638
s 1119
* 13640 117
s 13641
= 1009 13642
imp 13643 89
all 13644
imp 13645 89
* 1 13642
+ 13647 263
= 132 13648
imp 13649 89
all 13650
imp 13651 89
imp 13652 89
imp 13646 13653
imp 13654 89
* 13640 5
s 13656
= 256 13657
imp 13658 89
all 13659
imp 13660 89
* 1 13657
+ 13662 254
= 17 13663
imp 13664 89
all 13665
imp 13666 89
imp 13667 89
imp 13661 13668
imp 13669 89
imp 13670 89
imp 13655 13671
imp 13672 89
imp 13673 89
imp 13639 13674
imp 13675 89
imp 13676 89
imp 253 13677
imp 13678 89
imp 13679 89
imp 237 13680
imp 13681 89
imp 13682 89
all 13683
imp 13684 89
imp 13685 89
all 13686
imp 13687 89
imp 13688 89
all 13689
imp 13690 89
imp 13691 89
all 13692
imp 13693 89
imp 4436 2757
all 13695
all 13696
all 13697
all 13698
all 13699
* 1008 117
s 13701
= 1120 13702
imp 13703 89
all 13704
imp 13705 89
* 1 13702
+ 13707 282
= 132 13708
imp 13709 89
all 13710
imp 13711 89
imp 13712 89
imp 13706 13713
imp 13714 89
* 1008 5
s 13716
= 256 13717
imp 13718 89
all 13719
imp 13720 89
* 1 13717
+ 13722 254
= 17 13723
imp 13724 89
all 13725
imp 13726 89
imp 13727 89
imp 13721 13728
imp 13729 89
imp 13730 89
imp 13715 13731
imp 13732 89
imp 13733 89
imp 13700 13734
imp 13735 89
imp 13736 89
imp 253 13737
imp 13738 89
imp 13739 89
imp 237 13740
imp 13741 89
imp 13742 89
all 13743
imp 13744 89
imp 13745 89
all 13746
imp 13747 89
imp 13748 89
all 13749
imp 13750 89
imp 13751 89
all 13752
imp 13753 89
= 1120 1988
imp 13755 89
all 13756
imp 13757 89
= 281 1988
imp 13759 89
all 13760
imp 13761 89
imp 13762 89
imp 13758 13763
imp 13764 89
* 8523 17
+ 11110 13766
+ 13767 2882
+ 289 2884
= 13768 13769
imp 13770 89
all 13771
imp 13772 89
imp 13773 89
all 13774
imp 13775 89
* 1988 17
+ 13490 13777
+ 13778 2882
+ 132 2884
= 13779 13780
imp 13781 89
all 13782
imp 13783 89
imp 13784 89
all 13785
imp 13786 89
imp 13787 89
imp 13776 13788
imp 13789 89
imp 13790 89
imp 13765 13791
imp 13792 89
imp 13793 89
imp 13754 13794
imp 13795 89
imp 13796 89
all 13797
imp 13798 89
imp 13799 89
all 13800
imp 13801 89
imp 13694 13802
imp 1303 13456
all 13804
all 13805
all 13806
all 13807
all 13808
imp 13809 1391
imp 13810 89
imp 13811 89
imp 253 13812
imp 13813 89
imp 13814 89
imp 237 13815
imp 13816 89
imp 13817 89
all 13818
imp 13819 89
imp 13820 89
all 13821
imp 13822 89
imp 13823 89
all 13824
imp 13825 89
imp 13826 89
all 13827
imp 13828 89
imp 2407 1439
imp 13830 89
imp 13831 89
imp 253 13832
imp 13833 89
imp 13834 89
imp 237 13835
imp 13836 89
imp 13837 89
all 13838
imp 13839 89
imp 13840 89
all 13841
imp 13842 89
imp 13843 89
all 13844
imp 13845 89
imp 13846 89
all 13847
imp 13848 89
= 262 344
imp 13850 89
all 13851
imp 13852 89
= 281 344
imp 13854 89
all 13855
imp 13856 89
imp 13857 89
imp 13853 13858
imp 13859 89
+ 8428 2497
+ 254 2499
= 13861 13862
imp 13863 89
all 13864
imp 13865 89
imp 13866 89
all 13867
imp 13868 89
+ 11112 2497
= 13870 2918
imp 13871 89
all 13872
imp 13873 89
imp 13874 89
all 13875
imp 13876 89
imp 13877 89
imp 13869 13878
imp 13879 89
imp 13880 89
imp 13860 13881
imp 13882 89
imp 13883 89
imp 13849 13884
imp 13885 89
imp 13886 89
all 13887
imp 13888 89
imp 13889 89
all 13890
imp 13891 89
imp 13829 13892
all 13893
imp 1303 2757
all 13895
all 13896
all 13897
all 13898
all 13899
imp 13900 1391
imp 13901 89
imp 13902 89
imp 253 13903
imp 13904 89
imp 13905 89
imp 237 13906
imp 13907 89
imp 13908 89
all 13909
imp 13910 89
imp 13911 89
all 13912
imp 13913 89
imp 13914 89
all 13915
imp 13916 89
imp 13917 89
all 13918
imp 13919 89
imp 950 3035
all 13921
all 13922
all 13923
all 13924
all 13925
imp 13926 1439
imp 13927 89
imp 13928 89
imp 253 13929
imp 13930 89
imp 13931 89
imp 237 13932
imp 13933 89
imp 13934 89
all 13935
imp 13936 89
imp 13937 89
all 13938
imp 13939 89
imp 13940 89
all 13941
imp 13942 89
imp 13943 89
all 13944
imp 13945 89
= 262 330
imp 13947 89
all 13948
imp 13949 89
= 281 330
imp 13951 89
all 13952
imp 13953 89
imp 13954 89
imp 13950 13955
imp 13956 89
+ 4451 10671
+ 13958 349
+ 254 351
= 13959 13960
imp 13961 89
all 13962
imp 13963 89
imp 13964 89
all 13965
imp 13966 89
+ 8425 10515
+ 13968 349
= 13969 5255
imp 13970 89
all 13971
imp 13972 89
imp 13973 89
all 13974
imp 13975 89
imp 13976 89
imp 13967 13977
imp 13978 89
imp 13979 89
imp 13957 13980
imp 13981 89
imp 13982 89
imp 13946 13983
imp 13984 89
imp 13985 89
all 13986
imp 13987 89
imp 13988 89
all 13989
imp 13990 89
imp 13920 13991
all 13992
all 13993
+ 2363 1317
+ 13995 2369
= 13996 2372
imp 13997 89
all 13998
imp 13999 89
imp 14000 89
all 14001
imp 14002 89
+ 1198 2381
+ 14004 2369
= 14005 2384
imp 14006 89
all 14007
imp 14008 89
imp 14009 89
all 14010
imp 14011 89
imp 14012 89
imp 14003 14013
imp 14014 89
imp 14015 89
imp 2362 14016
imp 14017 89
imp 329 14018
imp 314 14019
imp 298 14020
imp 279 14021
imp 1303 14022
all 14023
all 14024
all 14025
all 14026
all 14027
imp 14028 1391
imp 14029 89
imp 14030 89
imp 253 14031
imp 14032 89
imp 14033 89
imp 237 14034
imp 14035 89
imp 14036 89
all 14037
imp 14038 89
imp 14039 89
all 14040
imp 14041 89
imp 14042 89
all 14043
imp 14044 89
imp 14045 89
all 14046
imp 14047 89
+ 3075 966
+ 14049 3078
= 14050 3081
imp 14051 89
all 14052
imp 14053 89
imp 14054 89
all 14055
imp 14056 89
+ 980 3089
+ 14058 3078
= 14059 3092
imp 14060 89
all 14061
imp 14062 89
imp 14063 89
all 14064
imp 14065 89
imp 14066 89
imp 14057 14067
imp 14068 89
imp 14069 89
imp 3074 14070
imp 14071 89
imp 329 14072
imp 314 14073
imp 298 14074
imp 279 14075
imp 950 14076
all 14077
all 14078
all 14079
all 14080
all 14081
imp 14082 1439
imp 14083 89
imp 14084 89
imp 253 14085
imp 14086 89
imp 14087 89
imp 237 14088
imp 14089 89
imp 14090 89
all 14091
imp 14092 89
imp 14093 89
all 14094
imp 14095 89
imp 14096 89
all 14097
imp 14098 89
imp 14099 89
all 14100
imp 14101 89
= 262 348
imp 14103 89
all 14104
imp 14105 89
= 281 348
imp 14107 89
all 14108
imp 14109 89
imp 14110 89
imp 14106 14111
imp 14112 89
+ 4440 1472
+ 14114 2230
= 14115 2233
imp 14116 89
all 14117
imp 14118 89
imp 14119 89
all 14120
imp 14121 89
+ 1483 4452
+ 14123 2230
= 14124 2245
imp 14125 89
all 14126
imp 14127 89
imp 14128 89
all 14129
imp 14130 89
imp 14131 89
imp 14122 14132
imp 14133 89
imp 14134 89
imp 14113 14135
imp 14136 89
imp 14137 89
imp 14102 14138
imp 14139 89
imp 14140 89
all 14141
imp 14142 89
imp 14143 89
all 14144
imp 14145 89
imp 14048 14146
all 14147
all 14148
all 14149
+ 1318 3004
= 14151 3007
imp 14152 89
all 14153
imp 14154 89
imp 14155 89
all 14156
imp 14157 89
+ 1331 3004
= 14159 3018
imp 14160 89
all 14161
imp 14162 89
imp 14163 89
all 14164
imp 14165 89
imp 14166 89
imp 14158 14167
imp 14168 89
imp 14169 89
imp 2998 14170
imp 14171 89
imp 329 14172
imp 314 14173
imp 298 14174
imp 279 14175
imp 1303 14176
all 14177
all 14178
all 14179
all 14180
all 14181
imp 14182 1391
imp 14183 89
imp 14184 89
imp 253 14185
imp 14186 89
imp 14187 89
imp 237 14188
imp 14189 89
imp 14190 89
all 14191
imp 14192 89
imp 14193 89
all 14194
imp 14195 89
imp 14196 89
all 14197
imp 14198 89
imp 14199 89
all 14200
imp 14201 89
+ 967 3151
= 14203 3154
imp 14204 89
all 14205
imp 14206 89
imp 14207 89
all 14208
imp 14209 89
+ 982 3151
= 14211 3163
imp 14212 89
all 14213
imp 14214 89
imp 14215 89
all 14216
imp 14217 89
imp 14218 89
imp 14210 14219
imp 14220 89
imp 14221 89
imp 3149 14222
imp 14223 89
imp 329 14224
imp 314 14225
imp 298 14226
imp 279 14227
imp 950 14228
all 14229
all 14230
all 14231
all 14232
all 14233
imp 14234 1439
imp 14235 89
imp 14236 89
imp 253 14237
imp 14238 89
imp 14239 89
imp 237 14240
imp 14241 89
imp 14242 89
all 14243
imp 14244 89
imp 14245 89
all 14246
imp 14247 89
imp 14248 89
all 14249
imp 14250 89
imp 14251 89
all 14252
imp 14253 89
= 262 946
imp 14255 89
all 14256
imp 14257 89
imp 14258 4590
imp 14259 89
+ 1473 1203
= 14261 6516
imp 14262 89
all 14263
imp 14264 89
imp 14265 89
all 14266
imp 14267 89
+ 1485 1203
= 14269 4608
imp 14270 89
all 14271
imp 14272 89
imp 14273 89
all 14274
imp 14275 89
imp 14276 89
imp 14268 14277
imp 14278 89
imp 14279 89
imp 14260 14280
imp 14281 89
imp 14282 89
imp 14254 14283
imp 14284 89
imp 14285 89
all 14286
imp 14287 89
imp 14288 89
all 14289
imp 14290 89
imp 14202 14291
all 14292
all 14293
all 14294
all 14295
spec 1515 282 2556
spec 14296 254 14297
spec 14150 132 14298
spec 13994 1 14299
spec 13894 17 14300
spec 13803 5 14301
imp 4251 1001
all 14303
all 14304
all 14305
all 14306
all 14307
= 1009 4259
imp 14309 89
all 14310
imp 14311 89
+ 4264 263
= 132 14313
imp 14314 89
all 14315
imp 14316 89
imp 14317 89
imp 14312 14318
imp 14319 89
= 1027 4274
imp 14321 89
all 14322
imp 14323 89
+ 4279 289
= 17 14325
imp 14326 89
all 14327
imp 14328 89
imp 14329 89
imp 14324 14330
imp 14331 89
imp 14332 89
imp 14320 14333
imp 14334 89
imp 14335 89
imp 14308 14336
imp 14337 89
imp 14338 89
imp 253 14339
imp 14340 89
imp 14341 89
imp 237 14342
imp 14343 89
imp 14344 89
all 14345
imp 14346 89
imp 14347 89
all 14348
imp 14349 89
imp 14350 89
all 14351
imp 14352 89
imp 14353 89
all 14354
imp 14355 89
subst 14356 117 198 2556 2556
mp 13629 14302 14357
mp 13517 2556 2556
intro 14359
intro 14360
mp 13519 2556 14361
intro 14362
dne 14363
mp 13489 2556 2556
intro 14365
intro 14366
mp 13516 14364 14367
intro 14368
dne 14369
mp 13489 2556 14370
intro 14371
gen 14372
mp 13522 2556 14373
intro 14374
dne 14375
mp 1470 2556 14376
intro 14377
gen 14378
mp 13525 14358 14379
intro 14380
dne 14381
mp 13417 2556 14382
intro 14383
gen 14384
mp 13388 13410 14385
intro 14386
dne 14387
mp 2080 2556 14388
intro 14389
imp 13414 1697
imp 14391 89
= 1 5
imp 260 1350
all 14394
all 14395
all 14396
all 14397
all 14398
imp 14399 1269
imp 14400 89
imp 14401 89
imp 253 14402
imp 14403 89
imp 14404 89
imp 237 14405
imp 14406 89
imp 14407 89
all 14408
imp 14409 89
imp 14410 89
all 14411
imp 14412 89
imp 14413 89
all 14414
imp 14415 89
imp 14416 89
all 14417
imp 14418 89
imp 260 13569
all 14420
all 14421
all 14422
all 14423
all 14424
= 1027 224
imp 14426 89
all 14427
imp 14428 89
+ 229 289
= 132 14430
imp 14431 89
all 14432
imp 14433 89
imp 14434 89
imp 14429 14435
imp 14436 89
imp 14437 1266
imp 14438 89
imp 14439 89
imp 14425 14440
imp 14441 89
imp 14442 89
imp 253 14443
imp 14444 89
imp 14445 89
imp 237 14446
imp 14447 89
imp 14448 89
all 14449
imp 14450 89
imp 14451 89
all 14452
imp 14453 89
imp 14454 89
all 14455
imp 14456 89
imp 14457 89
all 14458
imp 14459 89
= 17 51
imp 14461 197
imp 14462 89
imp 14460 14463
imp 260 1001
all 14465
all 14466
all 14467
all 14468
all 14469
imp 14470 1269
imp 14471 89
imp 14472 89
imp 253 14473
imp 14474 89
imp 14475 89
imp 237 14476
imp 14477 89
imp 14478 89
all 14479
imp 14480 89
imp 14481 89
all 14482
imp 14483 89
imp 14484 89
all 14485
imp 14486 89
imp 14487 89
all 14488
imp 14489 89
imp 14490 1292
all 14491
+ 2736 1200
+ 14493 5205
= 14494 6832
imp 14495 89
all 14496
imp 14497 89
imp 14498 89
all 14499
imp 14500 89
+ 1214 6840
+ 14502 5205
= 14503 6843
imp 14504 89
all 14505
imp 14506 89
imp 14507 89
all 14508
imp 14509 89
imp 14510 89
imp 14501 14511
imp 14512 89
imp 14513 89
imp 13428 14514
imp 14515 89
imp 329 14516
imp 314 14517
imp 298 14518
imp 279 14519
imp 260 14520
all 14521
all 14522
all 14523
all 14524
all 14525
imp 14526 1269
imp 14527 89
imp 14528 89
imp 253 14529
imp 14530 89
imp 14531 89
imp 237 14532
imp 14533 89
imp 14534 89
all 14535
imp 14536 89
imp 14537 89
all 14538
imp 14539 89
imp 14540 89
all 14541
imp 14542 89
imp 14543 89
all 14544
imp 14545 89
imp 14546 1292
all 14547
all 14548
+ 1201 2725
= 14550 2728
imp 14551 89
all 14552
imp 14553 89
imp 14554 89
all 14555
imp 14556 89
+ 1216 2725
= 14558 2740
imp 14559 89
all 14560
imp 14561 89
imp 14562 89
all 14563
imp 14564 89
imp 14565 89
imp 14557 14566
imp 14567 89
imp 14568 89
imp 2721 14569
imp 14570 89
imp 329 14571
imp 314 14572
imp 298 14573
imp 279 14574
imp 260 14575
all 14576
all 14577
all 14578
all 14579
all 14580
imp 14581 1269
imp 14582 89
imp 14583 89
imp 253 14584
imp 14585 89
imp 14586 89
imp 237 14587
imp 14588 89
imp 14589 89
all 14590
imp 14591 89
imp 14592 89
all 14593
imp 14594 89
imp 14595 89
all 14596
imp 14597 89
imp 14598 89
all 14599
imp 14600 89
imp 14601 1292
all 14602
all 14603
all 14604
spec 1297 254 2556
spec 14605 132 14606
spec 14549 117 14607
spec 14492 5 14608
spec 14464 1 14609
imp 4251 13569
all 14611
all 14612
all 14613
all 14614
all 14615
imp 14616 4291
imp 14617 89
imp 14618 89
imp 253 14619
imp 14620 89
imp 14621 89
imp 237 14622
imp 14623 89
imp 14624 89
all 14625
imp 14626 89
imp 14627 89
all 14628
imp 14629 89
imp 14630 89
all 14631
imp 14632 89
imp 14633 89
all 14634
imp 14635 89
subst 14636 17 0 2556 2556
mp 14419 14610 14637
mp 196 2556 2556
intro 14639
intro 14640
mp 1291 14638 14641
intro 14642
dne 14643
refl 1
law 14645
subst 14393 1 0 14644 14646
= 238 289
imp 14648 89
all 14649
imp 14650 89
imp 14651 89
imp 1696 14652
imp 14653 89
mp 1290 2556 2556
intro 14655
intro 14656
mp 1291 14638 14657
intro 14658
dne 14659
refl 5
law 14661
subst 1552 5 51 14660 14662
= 238 282
imp 14664 89
all 14665
imp 14666 89
mp 2073 2556 2556
= 238 221
imp 14669 89
all 14670
imp 14671 89
= 222 5
imp 14673 89
all 14674
imp 14675 89
imp 14676 427
imp 14672 14677
imp 113 427
imp 423 14679
all 14680
spec 130 51 2556
spec 14681 221 14682
spec 14678 254 14683
spec 107 51 2556
mp 14672 14684 14685
mp 2073 14686 2556
mp 14667 14668 14687
intro 14688
subst 14654 51 5 14663 14689
subst 14392 0 1 14647 14690
mp 2080 2556 14691
intro 14692
mp 2940 14390 14693
intro 14694
dne 14695
intro 14696
intro 14697
gen 14698
gen 14699
gen 14700
gen 14701
gen 14702
gen 14703
mp 2088 13385 14704
intro 14705
= 262 1988
imp 14707 89
all 14708
imp 14709 89
imp 14710 13763
imp 14711 89
+ 254 2884
= 13768 14713
imp 14714 89
all 14715
imp 14716 89
imp 14717 89
all 14718
imp 14719 89
imp 14720 13788
imp 14721 89
imp 14722 89
imp 14712 14723
imp 14724 89
imp 14725 89
imp 3351 14726
imp 14727 89
imp 14728 89
all 14729
imp 14730 89
imp 14731 89
all 14732
imp 4479 13456
all 14734
all 14735
all 14736
all 14737
all 14738
= 1027 4488
imp 14740 89
all 14741
imp 14742 89
+ 4493 289
= 132 14744
imp 14745 89
all 14746
imp 14747 89
imp 14748 89
imp 14743 14749
imp 14750 89
imp 14751 4517
imp 14752 89
imp 14753 89
imp 14739 14754
imp 14755 89
imp 14756 89
imp 253 14757
imp 14758 89
imp 14759 89
imp 237 14760
imp 14761 89
imp 14762 89
all 14763
imp 14764 89
imp 14765 89
all 14766
imp 14767 89
imp 14768 89
all 14769
imp 14770 89
imp 14771 89
all 14772
imp 14773 89
imp 3411 4561
imp 14775 89
imp 14776 89
imp 253 14777
imp 14778 89
imp 14779 89
imp 237 14780
imp 14781 89
imp 14782 89
all 14783
imp 14784 89
imp 14785 89
all 14786
imp 14787 89
imp 14788 89
all 14789
imp 14790 89
imp 14791 89
all 14792
imp 14793 89
= 256 344
imp 14795 89
all 14796
imp 14797 89
imp 14798 13858
imp 14799 89
+ 282 2499
= 13861 14801
imp 14802 89
all 14803
imp 14804 89
imp 14805 89
all 14806
imp 14807 89
imp 14808 13878
imp 14809 89
imp 14810 89
imp 14800 14811
imp 14812 89
imp 14813 89
imp 14794 14814
imp 14815 89
imp 14816 89
all 14817
imp 14818 89
imp 14819 89
all 14820
imp 14821 89
imp 14774 14822
imp 4636 2757
all 14824
all 14825
all 14826
all 14827
all 14828
imp 14829 4677
imp 14830 89
imp 14831 89
imp 253 14832
imp 14833 89
imp 14834 89
imp 237 14835
imp 14836 89
imp 14837 89
all 14838
imp 14839 89
imp 14840 89
all 14841
imp 14842 89
imp 14843 89
all 14844
imp 14845 89
imp 14846 89
all 14847
imp 14848 89
imp 3635 13983
imp 14850 89
imp 14851 89
all 14852
imp 14853 89
imp 14854 89
all 14855
imp 14856 89
imp 14849 14857
all 14858
imp 1303 2401
all 14860
all 14861
all 14862
all 14863
all 14864
imp 14865 1391
imp 14866 89
imp 14867 89
imp 253 14868
imp 14869 89
imp 14870 89
imp 237 14871
imp 14872 89
imp 14873 89
all 14874
imp 14875 89
imp 14876 89
all 14877
imp 14878 89
imp 14879 89
all 14880
imp 14881 89
imp 14882 89
all 14883
imp 14884 89
imp 950 3677
all 14886
all 14887
all 14888
all 14889
all 14890
imp 14891 1439
imp 14892 89
imp 14893 89
imp 253 14894
imp 14895 89
imp 14896 89
imp 237 14897
imp 14898 89
imp 14899 89
all 14900
imp 14901 89
imp 14902 89
all 14903
imp 14904 89
imp 14905 89
all 14906
imp 14907 89
imp 14908 89
all 14909
imp 14910 89
= 4443 2233
imp 14912 89
all 14913
imp 14914 89
imp 14915 89
all 14916
imp 14917 89
= 4454 2245
imp 14919 89
all 14920
imp 14921 89
imp 14922 89
all 14923
imp 14924 89
imp 14925 89
imp 14918 14926
imp 14927 89
imp 14928 89
imp 14113 14929
imp 14930 89
imp 14931 89
imp 14911 14932
imp 14933 89
imp 14934 89
all 14935
imp 14936 89
imp 14937 89
all 14938
imp 14939 89
imp 14885 14940
all 14941
all 14942
+ 2999 1317
+ 14944 3004
= 14945 3007
imp 14946 89
all 14947
imp 14948 89
imp 14949 89
all 14950
imp 14951 89
+ 1198 3015
+ 14953 3004
= 14954 3018
imp 14955 89
all 14956
imp 14957 89
imp 14958 89
all 14959
imp 14960 89
imp 14961 89
imp 14952 14962
imp 14963 89
imp 14964 89
imp 2998 14965
imp 14966 89
imp 329 14967
imp 314 14968
imp 298 14969
imp 279 14970
imp 1303 14971
all 14972
all 14973
all 14974
all 14975
all 14976
imp 14977 1391
imp 14978 89
imp 14979 89
imp 253 14980
imp 14981 89
imp 14982 89
imp 237 14983
imp 14984 89
imp 14985 89
all 14986
imp 14987 89
imp 14988 89
all 14989
imp 14990 89
imp 14991 89
all 14992
imp 14993 89
imp 14994 89
all 14995
imp 14996 89
+ 3798 966
+ 14998 3151
= 14999 3154
imp 15000 89
all 15001
imp 15002 89
imp 15003 89
all 15004
imp 15005 89
+ 980 3810
+ 15007 3151
= 15008 3163
imp 15009 89
all 15010
imp 15011 89
imp 15012 89
all 15013
imp 15014 89
imp 15015 89
imp 15006 15016
imp 15017 89
imp 15018 89
imp 3149 15019
imp 15020 89
imp 329 15021
imp 314 15022
imp 298 15023
imp 279 15024
imp 950 15025
all 15026
all 15027
all 15028
all 15029
all 15030
imp 15031 1439
imp 15032 89
imp 15033 89
imp 253 15034
imp 15035 89
imp 15036 89
imp 237 15037
imp 15038 89
imp 15039 89
all 15040
imp 15041 89
imp 15042 89
all 15043
imp 15044 89
imp 15045 89
all 15046
imp 15047 89
imp 15048 89
all 15049
imp 15050 89
+ 4593 1472
+ 15052 1203
= 15053 6516
imp 15054 89
all 15055
imp 15056 89
imp 15057 89
all 15058
imp 15059 89
+ 1483 4605
+ 15061 1203
= 15062 4608
imp 15063 89
all 15064
imp 15065 89
imp 15066 89
all 15067
imp 15068 89
imp 15069 89
imp 15060 15070
imp 15071 89
imp 15072 89
imp 14260 15073
imp 15074 89
imp 15075 89
imp 15051 15076
imp 15077 89
imp 15078 89
all 15079
imp 15080 89
imp 15081 89
all 15082
imp 15083 89
imp 14997 15084
all 15085
all 15086
all 15087
+ 1318 3078
= 15089 3081
imp 15090 89
all 15091
imp 15092 89
imp 15093 89
all 15094
imp 15095 89
+ 1331 3078
= 15097 3092
imp 15098 89
all 15099
imp 15100 89
imp 15101 89
all 15102
imp 15103 89
imp 15104 89
imp 15096 15105
imp 15106 89
imp 15107 89
imp 3074 15108
imp 15109 89
imp 329 15110
imp 314 15111
imp 298 15112
imp 279 15113
imp 1303 15114
all 15115
all 15116
all 15117
all 15118
all 15119
imp 15120 1391
imp 15121 89
imp 15122 89
imp 253 15123
imp 15124 89
imp 15125 89
imp 237 15126
imp 15127 89
imp 15128 89
all 15129
imp 15130 89
imp 15131 89
all 15132
imp 15133 89
imp 15134 89
all 15135
imp 15136 89
imp 15137 89
all 15138
imp 15139 89
+ 967 3960
= 15141 3963
imp 15142 89
all 15143
imp 15144 89
imp 15145 89
all 15146
imp 15147 89
+ 982 3960
= 15149 3974
imp 15150 89
all 15151
imp 15152 89
imp 15153 89
all 15154
imp 15155 89
imp 15156 89
imp 15148 15157
imp 15158 89
imp 15159 89
imp 3954 15160
imp 15161 89
imp 329 15162
imp 314 15163
imp 298 15164
imp 279 15165
imp 950 15166
all 15167
all 15168
all 15169
all 15170
all 15171
imp 15172 1439
imp 15173 89
imp 15174 89
imp 253 15175
imp 15176 89
imp 15177 89
imp 237 15178
imp 15179 89
imp 15180 89
all 15181
imp 15182 89
imp 15183 89
all 15184
imp 15185 89
imp 15186 89
all 15187
imp 15188 89
imp 15189 89
all 15190
imp 15191 89
+ 1473 1319
= 15193 4739
imp 15194 89
all 15195
imp 15196 89
imp 15197 89
all 15198
imp 15199 89
+ 1485 1319
= 15201 4750
imp 15202 89
all 15203
imp 15204 89
imp 15205 89
all 15206
imp 15207 89
imp 15208 89
imp 15200 15209
imp 15210 89
imp 15211 89
imp 4734 15212
imp 15213 89
imp 15214 89
imp 15192 15215
imp 15216 89
imp 15217 89
all 15218
imp 15219 89
imp 15220 89
all 15221
imp 15222 89
imp 15140 15223
all 15224
all 15225
all 15226
all 15227
spec 1515 289 2556
spec 15228 282 15229
spec 15088 254 15230
spec 14943 132 15231
spec 14859 5 15232
spec 14823 1 15233
mp 1175 15234 2556
imp 1976 89
imp 1969 15236
imp 15237 89
* 1985 254
+ 2001 15239
+ 15240 1989
= 15241 2004
imp 15242 89
all 15243
imp 15244 89
imp 15245 89
all 15246
imp 15247 89
+ 2913 5263
+ 15249 1989
= 15250 2015
imp 15251 89
all 15252
imp 15253 89
imp 15254 89
all 15255
imp 15256 89
imp 15257 89
imp 15248 15258
imp 15259 89
imp 15260 89
imp 15238 15261
imp 15262 89
* 8523 282
+ 2322 15264
+ 15265 2882
= 15266 14713
imp 15267 89
all 15268
imp 15269 89
imp 15270 89
all 15271
imp 15272 89
+ 1984 2310
+ 15274 2882
= 15275 13780
imp 15276 89
all 15277
imp 15278 89
imp 15279 89
all 15280
imp 15281 89
imp 15282 89
imp 15273 15283
imp 15284 89
imp 15285 89
imp 14712 15286
imp 15287 89
mp 14712 2556 2556
* 8426 289
+ 11111 15290
+ 15291 2497
= 15292 14801
imp 15293 89
all 15294
imp 15295 89
imp 15296 89
all 15297
imp 15298 89
+ 13777 2309
+ 15300 2497
= 15301 13862
imp 15302 89
all 15303
imp 15304 89
imp 15305 89
all 15306
imp 15307 89
imp 15308 89
imp 15299 15309
imp 15310 89
= 1 282
mp 3351 4247 2556
mp 3286 15313 4343
intro 15314
dne 15315
refl 254
law 15317
subst 15312 254 5 15316 15318
+ 6569 8427
+ 15320 2497
= 15321 14801
imp 15322 89
all 15323
imp 15324 89
imp 15325 89
all 15326
imp 15327 89
* 1988 132
+ 15329 11111
+ 15330 2497
= 15331 13862
imp 15332 89
all 15333
imp 15334 89
imp 15335 89
all 15336
imp 15337 89
imp 15338 89
imp 15328 15339
imp 15340 89
= 1 254
mp 3286 15313 4319
intro 15343
dne 15344
refl 132
law 15346
subst 15342 132 1 15345 15347
subst 15341 1 132 15348 2556
subst 15311 5 254 15319 15349
mp 15285 15289 15350
intro 15351
intro 15352
mp 14722 2556 2556
intro 15354
intro 15355
mp 14724 2556 15356
intro 15357
dne 15358
mp 14722 15353 15359
intro 15360
intro 15289
intro 15362
mp 14724 2556 15363
intro 15364
dne 15365
mp 14712 15361 15366
intro 15367
mp 14725 2556 2556
intro 15369
intro 15370
mp 14727 2556 15371
intro 15372
dne 15373
mp 14725 15368 15374
intro 15375
mp 3351 2556 2556
intro 15377
intro 15378
mp 14727 2556 15379
intro 15380
dne 15381
mp 3351 15376 15382
intro 15383
mp 14728 15384 2556
mp 15288 2556 15385
intro 15386
gen 15387
mp 14730 2556 15388
intro 15389
dne 15390
mp 15263 2556 15391
intro 15392
gen 15393
mp 14733 15235 15394
intro 15395
dne 15396
intro 15397
intro 15398
gen 15399
gen 15400
gen 15401
gen 15402
gen 15403
gen 15404
gen 15405
gen 15406
mp 2069 14706 15407
intro 15408
imp 1118 2615
imp 15410 89
imp 15411 89
imp 253 15412
imp 15413 89
imp 15414 89
imp 237 15415
imp 15416 89
imp 15417 89
all 15418
imp 15419 89
imp 15420 89
all 15421
imp 15422 89
imp 15423 89
all 15424
imp 15425 89
imp 15426 89
all 15427
imp 15428 89
imp 1175 1650
imp 15429 15430
all 15431
all 15432
all 15433
all 15434
imp 2052 15435
all 15436
imp 14425 2791
imp 15438 89
imp 15439 89
imp 253 15440
imp 15441 89
imp 15442 89
imp 237 15443
imp 15444 89
imp 15445 89
all 15446
imp 15447 89
imp 15448 89
all 15449
imp 15450 89
imp 15451 89
all 15452
imp 15453 89
imp 15454 89
all 15455
imp 15456 89
imp 14425 1269
imp 15458 89
imp 15459 89
imp 253 15460
imp 15461 89
imp 15462 89
imp 237 15463
imp 15464 89
imp 15465 89
all 15466
imp 15467 89
imp 15468 89
all 15469
imp 15470 89
imp 15471 89
all 15472
imp 15473 89
imp 15474 89
all 15475
imp 15476 89
imp 15477 1650
imp 15457 15478
all 15479
all 15480
all 15481
all 15482
ind 2052
imp 14470 14440
imp 15485 89
imp 15486 89
imp 253 15487
imp 15488 89
imp 15489 89
imp 237 15490
imp 15491 89
imp 15492 89
all 15493
imp 15494 89
imp 15495 89
all 15496
imp 15497 89
imp 15498 89
all 15499
imp 15500 89
imp 15501 89
all 15502
imp 15503 89
imp 15504 14463
imp 260 13456
all 15506
all 15507
all 15508
all 15509
all 15510
imp 15511 1269
imp 15512 89
imp 15513 89
imp 253 15514
imp 15515 89
imp 15516 89
imp 237 15517
imp 15518 89
imp 15519 89
all 15520
imp 15521 89
imp 15522 89
all 15523
imp 15524 89
imp 15525 89
all 15526
imp 15527 89
imp 15528 89
all 15529
imp 15530 89
imp 15531 1292
all 15532
+ 2380 1200
+ 15534 2725
= 15535 2728
imp 15536 89
all 15537
imp 15538 89
imp 15539 89
all 15540
imp 15541 89
+ 1214 2737
+ 15543 2725
= 15544 2740
imp 15545 89
all 15546
imp 15547 89
imp 15548 89
all 15549
imp 15550 89
imp 15551 89
imp 15542 15552
imp 15553 89
imp 15554 89
imp 2721 15555
imp 15556 89
imp 329 15557
imp 314 15558
imp 298 15559
imp 279 15560
imp 260 15561
all 15562
all 15563
all 15564
all 15565
all 15566
imp 15567 1269
imp 15568 89
imp 15569 89
imp 253 15570
imp 15571 89
imp 15572 89
imp 237 15573
imp 15574 89
imp 15575 89
all 15576
imp 15577 89
imp 15578 89
all 15579
imp 15580 89
imp 15581 89
all 15582
imp 15583 89
imp 15584 89
all 15585
imp 15586 89
imp 15587 1292
all 15588
all 15589
+ 1201 2369
= 15591 2372
imp 15592 89
all 15593
imp 15594 89
imp 15595 89
all 15596
imp 15597 89
+ 1216 2369
= 15599 2384
imp 15600 89
all 15601
imp 15602 89
imp 15603 89
all 15604
imp 15605 89
imp 15606 89
imp 15598 15607
imp 15608 89
imp 15609 89
imp 2362 15610
imp 15611 89
imp 329 15612
imp 314 15613
imp 298 15614
imp 279 15615
imp 260 15616
all 15617
all 15618
all 15619
all 15620
all 15621
imp 15622 1269
imp 15623 89
imp 15624 89
imp 253 15625
imp 15626 89
imp 15627 89
imp 237 15628
imp 15629 89
imp 15630 89
all 15631
imp 15632 89
imp 15633 89
all 15634
imp 15635 89
imp 15636 89
all 15637
imp 15638 89
imp 15639 89
all 15640
imp 15641 89
imp 15642 1292
all 15643
all 15644
all 15645
spec 1297 282 2556
spec 15646 254 15647
spec 15590 132 15648
spec 15533 5 15649
spec 15505 1 15650
mp 15477 15651 2556
mp 1291 15652 14657
intro 15653
dne 15654
subst 1552 5 51 15655 14662
imp 14470 2963
imp 15657 89
imp 15658 89
imp 253 15659
imp 15660 89
imp 15661 89
imp 237 15662
imp 15663 89
imp 15664 89
all 15665
imp 15666 89
imp 15667 89
all 15668
imp 15669 89
imp 15670 89
all 15671
imp 15672 89
imp 15673 89
all 15674
imp 15675 89
imp 15676 2986
spec 15533 117 15649
spec 15677 17 15678
mp 15457 15679 2556
mp 2941 15680 3253
intro 15681
dne 15682
subst 3284 51 5 15656 15683
mp 1646 2556 15684
= 117 1
mp 1291 15652 14641
intro 15687
dne 15688
subst 14393 1 0 15689 14646
mp 2941 15680 3219
intro 15691
dne 15692
subst 15686 0 1 15690 15693
mp 1647 15685 15694
intro 15695
intro 15696
intro 15697
gen 15698
gen 15699
gen 15700
gen 15701
mp 15483 15484 15702
imp 4251 89
imp 13758 15704
imp 15705 89
+ 282 2884
= 13779 15707
imp 15708 89
all 15709
imp 15710 89
imp 15711 89
all 15712
imp 15713 89
imp 15714 89
imp 13776 15715
imp 15716 89
imp 15717 89
imp 15706 15718
imp 15719 89
imp 15720 89
imp 3351 15721
imp 15722 89
imp 15723 89
all 15724
imp 15725 89
imp 15726 89
all 15727
imp 14739 4520
imp 15729 89
imp 15730 89
imp 253 15731
imp 15732 89
imp 15733 89
imp 237 15734
imp 15735 89
imp 15736 89
all 15737
imp 15738 89
imp 15739 89
all 15740
imp 15741 89
imp 15742 89
all 15743
imp 15744 89
imp 15745 89
all 15746
imp 15747 89
= 1027 344
imp 15749 89
all 15750
imp 15751 89
imp 15752 13858
imp 15753 89
= 13861 4349
imp 15755 89
all 15756
imp 15757 89
imp 15758 89
all 15759
imp 15760 89
imp 15761 13878
imp 15762 89
imp 15763 89
imp 15754 15764
imp 15765 89
imp 15766 89
imp 14794 15767
imp 15768 89
imp 15769 89
all 15770
imp 15771 89
imp 15772 89
all 15773
imp 15774 89
imp 15748 15775
spec 14859 117 15232
spec 15776 17 15777
mp 15429 15778 2556
= 132 17
imp 1646 89
imp 15780 15781
imp 15782 89
= 254 117
imp 15780 89
imp 15784 15785
imp 15786 89
= 1120 330
imp 15788 89
all 15789
imp 15790 89
imp 1747 89
imp 15791 15792
imp 15793 89
+ 289 351
= 13959 15795
imp 15796 89
all 15797
imp 15798 89
imp 15799 89
all 15800
imp 15801 89
+ 282 351
= 13969 15803
imp 15804 89
all 15805
imp 15806 89
imp 15807 89
all 15808
imp 15809 89
imp 15810 89
imp 15802 15811
imp 15812 89
imp 15813 89
imp 15794 15814
imp 15815 89
imp 15816 89
imp 3635 15817
imp 15818 89
imp 15819 89
all 15820
imp 15821 89
imp 15822 89
all 15823
= 1009 4645
imp 15825 89
all 15826
imp 15827 89
+ 4650 263
= 132 15829
imp 15830 89
all 15831
imp 15832 89
imp 15833 89
imp 15828 15834
imp 15835 89
= 1027 4660
imp 15837 89
all 15838
imp 15839 89
+ 4665 289
= 17 15841
imp 15842 89
all 15843
imp 15844 89
imp 15845 89
imp 15840 15846
imp 15847 89
imp 15848 89
imp 15836 15849
imp 15850 89
imp 15851 89
imp 14829 15852
imp 15853 89
imp 15854 89
imp 253 15855
imp 15856 89
imp 15857 89
imp 237 15858
imp 15859 89
imp 15860 89
all 15861
imp 15862 89
imp 15863 89
all 15864
imp 15865 89
imp 15866 89
all 15867
imp 15868 89
imp 15869 89
all 15870
imp 15871 89
= 256 8093
imp 15873 89
all 15874
imp 15875 89
imp 15876 2401
all 15877
all 15878
all 15879
all 15880
all 15881
s 1299
* 15883 117
s 15884
= 2948 15885
imp 15886 89
all 15887
imp 15888 89
* 1 15885
+ 15890 270
= 132 15891
imp 15892 89
all 15893
imp 15894 89
imp 15895 89
imp 15889 15896
imp 15897 89
* 15883 5
s 15899
= 256 15900
imp 15901 89
all 15902
imp 15903 89
* 1 15900
+ 15905 254
= 17 15906
imp 15907 89
all 15908
imp 15909 89
imp 15910 89
imp 15904 15911
imp 15912 89
imp 15913 89
imp 15898 15914
imp 15915 89
imp 15916 89
imp 15882 15917
imp 15918 89
imp 15919 89
imp 253 15920
imp 15921 89
imp 15922 89
imp 237 15923
imp 15924 89
imp 15925 89
all 15926
imp 15927 89
imp 15928 89
all 15929
imp 15930 89
imp 15931 89
all 15932
imp 15933 89
imp 15934 89
all 15935
imp 15936 89
= 1027 348
imp 15938 89
all 15939
imp 15940 89
imp 15941 14111
imp 15942 89
+ 263 2232
= 4443 15944
imp 15945 89
all 15946
imp 15947 89
imp 15948 89
all 15949
imp 15950 89
imp 15951 14926
imp 15952 89
imp 15953 89
imp 15943 15954
imp 15955 89
imp 15956 89
imp 3786 15957
imp 15958 89
imp 15959 89
all 15960
imp 15961 89
imp 15962 89
all 15963
imp 15964 89
imp 15937 15965
s 968
= 256 15967
imp 15968 89
all 15969
imp 15970 89
imp 15971 3035
all 15972
all 15973
all 15974
all 15975
all 15976
s 3533
* 15978 117
s 15979
= 1120 15980
imp 15981 89
all 15982
imp 15983 89
* 1 15980
+ 15985 282
= 132 15986
imp 15987 89
all 15988
imp 15989 89
imp 15990 89
imp 15984 15991
imp 15992 89
* 15978 5
s 15994
= 256 15995
imp 15996 89
all 15997
imp 15998 89
* 1 15995
+ 16000 254
= 17 16001
imp 16002 89
all 16003
imp 16004 89
imp 16005 89
imp 15999 16006
imp 16007 89
imp 16008 89
imp 15993 16009
imp 16010 89
imp 16011 89
imp 15977 16012
imp 16013 89
imp 16014 89
imp 253 16015
imp 16016 89
imp 16017 89
imp 237 16018
imp 16019 89
imp 16020 89
all 16021
imp 16022 89
imp 16023 89
all 16024
imp 16025 89
imp 16026 89
all 16027
imp 16028 89
imp 16029 89
all 16030
imp 16031 89
= 4596 6516
imp 16033 89
all 16034
imp 16035 89
imp 16036 89
all 16037
imp 16038 89
imp 16039 4616
imp 16040 89
imp 16041 89
imp 14260 16042
imp 16043 89
imp 16044 89
imp 3938 16045
imp 16046 89
imp 16047 89
all 16048
imp 16049 89
imp 16050 89
all 16051
imp 16052 89
imp 16032 16053
all 16054
imp 1303 3677
all 16056
all 16057
all 16058
all 16059
all 16060
imp 16061 1391
imp 16062 89
imp 16063 89
imp 253 16064
imp 16065 89
imp 16066 89
imp 237 16067
imp 16068 89
imp 16069 89
all 16070
imp 16071 89
imp 16072 89
all 16073
imp 16074 89
imp 16075 89
all 16076
imp 16077 89
imp 16078 89
all 16079
imp 16080 89
imp 4037 4764
imp 16082 89
imp 16083 89
all 16084
imp 16085 89
imp 16086 89
all 16087
imp 16088 89
imp 16081 16089
all 16090
all 16091
+ 3798 1317
+ 16093 3151
= 16094 3154
imp 16095 89
all 16096
imp 16097 89
imp 16098 89
all 16099
imp 16100 89
+ 1198 3810
+ 16102 3151
= 16103 3163
imp 16104 89
all 16105
imp 16106 89
imp 16107 89
all 16108
imp 16109 89
imp 16110 89
imp 16101 16111
imp 16112 89
imp 16113 89
imp 3149 16114
imp 16115 89
imp 329 16116
imp 314 16117
imp 298 16118
imp 279 16119
imp 1303 16120
all 16121
all 16122
all 16123
all 16124
all 16125
imp 16126 1391
imp 16127 89
imp 16128 89
imp 253 16129
imp 16130 89
imp 16131 89
imp 237 16132
imp 16133 89
imp 16134 89
all 16135
imp 16136 89
imp 16137 89
all 16138
imp 16139 89
imp 16140 89
all 16141
imp 16142 89
imp 16143 89
all 16144
imp 16145 89
+ 4868 1472
+ 16147 4872
= 16148 4875
imp 16149 89
all 16150
imp 16151 89
imp 16152 89
all 16153
imp 16154 89
+ 1483 4883
+ 16156 4872
= 16157 4886
imp 16158 89
all 16159
imp 16160 89
imp 16161 89
all 16162
imp 16163 89
imp 16164 89
imp 16155 16165
imp 16166 89
imp 16167 89
imp 4867 16168
imp 16169 89
imp 16170 89
imp 4135 16171
imp 16172 89
imp 16173 89
all 16174
imp 16175 89
imp 16176 89
all 16177
imp 16178 89
imp 16146 16179
all 16180
all 16181
all 16182
+ 1318 3960
= 16184 3963
imp 16185 89
all 16186
imp 16187 89
imp 16188 89
all 16189
imp 16190 89
+ 1331 3960
= 16192 3974
imp 16193 89
all 16194
imp 16195 89
imp 16196 89
all 16197
imp 16198 89
imp 16199 89
imp 16191 16200
imp 16201 89
imp 16202 89
imp 3954 16203
imp 16204 89
imp 329 16205
imp 314 16206
imp 298 16207
imp 279 16208
imp 1303 16209
all 16210
all 16211
all 16212
all 16213
all 16214
imp 16215 1391
imp 16216 89
imp 16217 89
imp 253 16218
imp 16219 89
imp 16220 89
imp 237 16221
imp 16222 89
imp 16223 89
all 16224
imp 16225 89
imp 16226 89
all 16227
imp 16228 89
imp 16229 89
all 16230
imp 16231 89
imp 16232 89
all 16233
imp 16234 89
+ 1473 969
= 16236 5036
imp 16237 89
all 16238
imp 16239 89
imp 16240 89
all 16241
imp 16242 89
+ 1485 969
= 16244 5047
imp 16245 89
all 16246
imp 16247 89
imp 16248 89
all 16249
imp 16250 89
imp 16251 89
imp 16243 16252
imp 16253 89
imp 16254 89
imp 5032 16255
imp 16256 89
imp 16257 89
imp 4230 16258
imp 16259 89
imp 16260 89
all 16261
imp 16262 89
imp 16263 89
all 16264
imp 16265 89
imp 16235 16266
all 16267
all 16268
all 16269
all 16270
spec 1515 270 2556
spec 16271 263 16272
spec 16183 289 16273
spec 16092 282 16274
spec 16055 117 16275
spec 15966 17 16276
mp 15872 16277 2556
= 282 132
imp 15784 89
imp 16279 16280
imp 16281 89
= 289 254
imp 16279 89
imp 16283 16284
imp 16285 89
= 350 15795
imp 16287 89
all 16288
imp 16289 89
imp 16290 89
all 16291
imp 16292 89
= 363 15803
imp 16294 89
all 16295
imp 16296 89
imp 16297 89
all 16298
imp 16299 89
imp 16300 89
imp 16293 16301
imp 16302 89
+ 270 351
= 350 16304
imp 16305 89
all 16306
imp 16307 89
imp 16308 89
all 16309
imp 16310 89
+ 263 351
= 363 16312
imp 16313 89
all 16314
imp 16315 89
imp 16316 89
all 16317
imp 16318 89
imp 16319 89
imp 16311 16320
imp 16321 89
= 1009 330
imp 16323 89
all 16324
imp 16325 89
= 1027 330
imp 16327 89
all 16328
imp 16329 89
imp 16330 89
imp 16326 16331
imp 16332 89
= 2948 348
imp 16334 89
all 16335
imp 16336 89
= 1009 348
imp 16338 89
all 16339
imp 16340 89
imp 16341 89
imp 16337 16342
imp 16343 89
= 7 348
imp 16345 89
all 16346
imp 16347 89
imp 16348 89
imp 15941 16349
imp 16350 89
* 2257 254
+ 6592 16352
+ 16353 2230
= 16354 11890
imp 16355 89
all 16356
imp 16357 89
imp 16358 89
all 16359
imp 16360 89
+ 6603 1214
+ 16362 2230
+ 270 2232
= 16363 16364
imp 16365 89
all 16366
imp 16367 89
imp 16368 89
all 16369
imp 16370 89
imp 16371 89
imp 16361 16372
imp 16373 89
= 16354 15944
imp 16375 89
all 16376
imp 16377 89
imp 16378 89
all 16379
imp 16380 89
= 16363 2298
imp 16382 89
all 16383
imp 16384 89
imp 16385 89
all 16386
imp 16387 89
imp 16388 89
imp 16381 16389
imp 16390 89
= 263 282
= 289 1
imp 16393 89
imp 16392 16394
imp 16395 89
imp 16391 16396
imp 16374 16397
imp 16351 16398
imp 16344 16399
= 3353 946
imp 16401 89
all 16402
imp 16403 89
= 2948 946
imp 16405 89
all 16406
imp 16407 89
imp 16408 89
imp 16404 16409
imp 16410 89
* 1199 282
+ 6694 16412
+ 16413 1203
= 16414 11899
imp 16415 89
all 16416
imp 16417 89
imp 16418 89
all 16419
imp 16420 89
+ 6706 6705
+ 16422 1203
+ 1988 1205
= 16423 16424
imp 16425 89
all 16426
imp 16427 89
imp 16428 89
all 16429
imp 16430 89
imp 16431 89
imp 16421 16432
imp 16433 89
= 16414 1206
imp 16435 89
all 16436
imp 16437 89
imp 16438 89
all 16439
imp 16440 89
= 16423 1218
imp 16442 89
all 16443
imp 16444 89
imp 16445 89
all 16446
imp 16447 89
imp 16448 89
imp 16441 16449
imp 16450 89
= 270 5
= 263 1
imp 16453 89
imp 16452 16454
imp 16455 89
imp 16451 16456
imp 16434 16457
imp 1197 16458
imp 16411 16459
all 16460
= 3412 1202
imp 16462 89
all 16463
imp 16464 89
imp 16465 4732
imp 16466 89
* 1316 289
+ 6775 16468
+ 16469 1319
= 16470 11918
imp 16471 89
all 16472
imp 16473 89
imp 16474 89
all 16475
imp 16476 89
+ 6788 6787
+ 16478 1319
= 16479 4750
imp 16480 89
all 16481
imp 16482 89
imp 16483 89
all 16484
imp 16485 89
imp 16486 89
imp 16477 16487
imp 16488 89
= 16470 1322
imp 16490 89
all 16491
imp 16492 89
imp 16493 89
all 16494
imp 16495 89
= 16479 1333
imp 16497 89
all 16498
imp 16499 89
imp 16500 89
all 16501
imp 16502 89
imp 16503 89
imp 16496 16504
imp 16505 89
= 1988 5
imp 16507 1648
imp 16508 89
imp 16506 16509
imp 16489 16510
imp 1314 16511
imp 16467 16512
all 16513
all 16514
* 4869 263
+ 6884 16516
+ 16517 4872
= 16518 4875
imp 16519 89
all 16520
imp 16521 89
imp 16522 89
all 16523
imp 16524 89
+ 6896 6895
+ 16526 4872
= 16527 4886
imp 16528 89
all 16529
imp 16530 89
imp 16531 89
all 16532
imp 16533 89
imp 16534 89
imp 16525 16535
imp 16536 89
= 16518 6606
imp 16538 89
all 16539
imp 16540 89
imp 16541 89
all 16542
imp 16543 89
= 16527 6656
imp 16545 89
all 16546
imp 16547 89
imp 16548 89
all 16549
imp 16550 89
imp 16551 89
imp 16544 16552
imp 16553 89
imp 16554 1650
imp 16537 16555
imp 13540 16556
imp 4867 16557
all 16558
all 16559
all 16560
+ 6967 6720
+ 16562 969
= 16563 5036
imp 16564 89
all 16565
imp 16566 89
imp 16567 89
all 16568
imp 16569 89
+ 6979 6732
+ 16571 969
= 16572 5047
imp 16573 89
all 16574
imp 16575 89
imp 16576 89
all 16577
imp 16578 89
imp 16579 89
imp 16570 16580
imp 16581 89
= 16563 972
imp 16583 89
all 16584
imp 16585 89
imp 16586 89
all 16587
imp 16588 89
= 16572 984
imp 16590 89
all 16591
imp 16592 89
imp 16593 89
all 16594
imp 16595 89
imp 16596 89
imp 16589 16597
imp 16598 89
imp 16599 1650
imp 16582 16600
imp 962 16601
imp 5032 16602
all 16603
all 16604
all 16605
all 16606
* 5923 282
+ 6814 16608
+ 16609 5205
= 16610 5208
imp 16611 89
all 16612
imp 16613 89
imp 16614 89
all 16615
imp 16616 89
+ 6719 6828
+ 16618 5205
= 16619 5217
imp 16620 89
all 16621
imp 16622 89
imp 16623 89
all 16624
imp 16625 89
imp 16626 89
imp 16617 16627
imp 16628 89
= 16610 6832
imp 16630 89
all 16631
imp 16632 89
imp 16633 89
all 16634
imp 16635 89
= 16619 6843
imp 16637 89
all 16638
imp 16639 89
imp 16640 89
all 16641
imp 16642 89
imp 16643 89
imp 16636 16644
imp 16645 89
imp 16646 1650
imp 16629 16647
imp 13428 16648
imp 5204 16649
all 16650
all 16651
all 16652
all 16653
all 16654
+ 7187 1986
+ 16656 2725
= 16657 6103
imp 16658 89
all 16659
imp 16660 89
imp 16661 89
all 16662
imp 16663 89
+ 2000 7198
+ 16665 2725
= 16666 6114
imp 16667 89
all 16668
imp 16669 89
imp 16670 89
all 16671
imp 16672 89
imp 16673 89
imp 16664 16674
imp 16675 89
= 16657 2728
imp 16677 89
all 16678
imp 16679 89
imp 16680 89
all 16681
imp 16682 89
= 16666 2740
imp 16684 89
all 16685
imp 16686 89
imp 16687 89
all 16688
imp 16689 89
imp 16690 89
imp 16683 16691
imp 16692 89
imp 16693 1650
imp 16676 16694
imp 2721 16695
imp 6099 16696
all 16697
all 16698
all 16699
all 16700
all 16701
all 16702
+ 1987 2369
= 16704 6273
imp 16705 89
all 16706
imp 16707 89
imp 16708 89
all 16709
imp 16710 89
+ 2002 2369
= 16712 6282
imp 16713 89
all 16714
imp 16715 89
imp 16716 89
all 16717
imp 16718 89
imp 16719 89
imp 16711 16720
imp 16721 89
= 16704 2372
imp 16723 89
all 16724
imp 16725 89
imp 16726 89
all 16727
imp 16728 89
= 16712 2384
imp 16730 89
all 16731
imp 16732 89
imp 16733 89
all 16734
imp 16735 89
imp 16736 89
imp 16729 16737
imp 16738 89
imp 16739 1650
imp 16722 16740
imp 2362 16741
imp 6271 16742
all 16743
all 16744
all 16745
all 16746
all 16747
all 16748
all 16749
spec 2045 344 2556
spec 16750 1988 16751
spec 16703 270 16752
spec 16655 117 16753
spec 16607 17 16754
spec 16561 289 16755
spec 16515 282 16756
spec 16461 254 16757
spec 16400 132 16758
mp 16333 16759 2556
mp 15794 16760 2556
mp 16322 16761 2556
+ 4452 16352
+ 16763 2230
= 16764 15944
imp 16765 89
all 16766
imp 16767 89
imp 16768 89
all 16769
imp 16770 89
+ 10515 1214
+ 16772 2230
= 16773 2261
imp 16774 89
all 16775
imp 16776 89
imp 16777 89
all 16778
imp 16779 89
imp 16780 89
imp 16771 16781
imp 16782 89
imp 3531 7702
imp 16784 89
imp 16785 89
imp 253 16786
imp 16787 89
imp 16788 89
imp 237 16789
imp 16790 89
imp 16791 89
all 16792
imp 16793 89
imp 16794 89
all 16795
imp 16796 89
imp 16797 89
all 16798
imp 16799 89
imp 16800 89
all 16801
imp 16802 89
imp 3683 7756
imp 16804 89
imp 16805 89
imp 253 16806
imp 16807 89
imp 16808 89
imp 237 16809
imp 16810 89
imp 16811 89
all 16812
imp 16813 89
imp 16814 89
all 16815
imp 16816 89
imp 16817 89
all 16818
imp 16819 89
imp 16820 89
all 16821
imp 16822 89
= 1027 3686
imp 16824 89
all 16825
imp 16826 89
+ 3691 289
= 132 16828
imp 16829 89
all 16830
imp 16831 89
imp 16832 89
imp 16827 16833
imp 16834 89
imp 16835 3763
imp 16836 89
imp 16837 89
imp 3683 16838
imp 16839 89
imp 16840 89
imp 253 16841
imp 16842 89
imp 16843 89
imp 237 16844
imp 16845 89
imp 16846 89
all 16847
imp 16848 89
imp 16849 89
all 16850
imp 16851 89
imp 16852 89
all 16853
imp 16854 89
imp 16855 89
all 16856
imp 16857 89
imp 15686 89
imp 15780 16859
imp 16860 89
imp 16858 16861
imp 16823 16862
imp 3835 7857
imp 16864 89
imp 16865 89
imp 253 16866
imp 16867 89
imp 16868 89
imp 237 16869
imp 16870 89
imp 16871 89
all 16872
imp 16873 89
imp 16874 89
all 16875
imp 16876 89
imp 16877 89
all 16878
imp 16879 89
imp 16880 89
all 16881
imp 16882 89
imp 3286 89
imp 3938 16884
imp 16883 16885
all 16886
imp 7901 3991
all 16888
all 16889
all 16890
all 16891
all 16892
imp 16893 7941
imp 16894 89
imp 16895 89
imp 253 16896
imp 16897 89
imp 16898 89
imp 237 16899
imp 16900 89
imp 16901 89
all 16902
imp 16903 89
imp 16904 89
all 16905
imp 16906 89
imp 16907 89
all 16908
imp 16909 89
imp 16910 89
all 16911
imp 16912 89
= 1120 7909
imp 16914 89
all 16915
imp 16916 89
+ 7914 282
= 132 16918
imp 16919 89
all 16920
imp 16921 89
imp 16922 89
imp 16917 16923
imp 16924 89
= 256 7924
imp 16926 89
all 16927
imp 16928 89
+ 7929 254
= 17 16930
imp 16931 89
all 16932
imp 16933 89
imp 16934 89
imp 16929 16935
imp 16936 89
imp 16937 89
imp 16925 16938
imp 16939 89
imp 16940 89
imp 16893 16941
imp 16942 89
imp 16943 89
imp 253 16944
imp 16945 89
imp 16946 89
imp 237 16947
imp 16948 89
imp 16949 89
all 16950
imp 16951 89
imp 16952 89
all 16953
imp 16954 89
imp 16955 89
all 16956
imp 16957 89
imp 16958 89
all 16959
imp 16960 89
= 282 5
imp 16962 1648
imp 16963 89
imp 16961 16964
imp 16913 16965
all 16966
all 16967
imp 8056 4830
all 16969
all 16970
all 16971
all 16972
all 16973
imp 16974 8127
imp 16975 89
imp 16976 89
imp 253 16977
imp 16978 89
imp 16979 89
imp 237 16980
imp 16981 89
imp 16982 89
all 16983
imp 16984 89
imp 16985 89
all 16986
imp 16987 89
imp 16988 89
all 16989
imp 16990 89
imp 16991 89
all 16992
imp 16993 89
= 1120 8095
imp 16995 89
all 16996
imp 16997 89
+ 8100 282
= 132 16999
imp 17000 89
all 17001
imp 17002 89
imp 17003 89
imp 16998 17004
imp 17005 89
= 256 8110
imp 17007 89
all 17008
imp 17009 89
+ 8115 254
= 17 17011
imp 17012 89
all 17013
imp 17014 89
imp 17015 89
imp 17010 17016
imp 17017 89
imp 17018 89
imp 17006 17019
imp 17020 89
imp 17021 89
imp 16974 17022
imp 17023 89
imp 17024 89
imp 253 17025
imp 17026 89
imp 17027 89
imp 237 17028
imp 17029 89
imp 17030 89
all 17031
imp 17032 89
imp 17033 89
all 17034
imp 17035 89
imp 17036 89
all 17037
imp 17038 89
imp 17039 89
all 17040
imp 17041 89
imp 17042 1650
imp 16994 17043
all 17044
all 17045
all 17046
spec 17047 117 2556
spec 16968 17 17048
spec 16887 5 17049
spec 16863 1 17050
mp 16803 17051 2556
mp 3635 17052 2556
mp 1646 2556 2556
intro 17054
intro 17055
mp 1649 17053 17056
intro 17057
dne 17058
subst 3250 117 5 17059 3258
+ 2295 4441
+ 17061 2230
= 17062 15944
imp 17063 89
all 17064
imp 17065 89
imp 17066 89
all 17067
imp 17068 89
+ 361 4452
+ 17070 2230
= 17071 2261
imp 17072 89
all 17073
imp 17074 89
imp 17075 89
all 17076
imp 17077 89
imp 17078 89
imp 17069 17079
imp 17080 89
mp 1647 2556 2556
intro 17082
intro 17083
mp 1649 17053 17084
intro 17085
dne 17086
subst 1532 17 1 17087 3224
subst 17081 1 17 17088 2556
subst 16783 5 117 17060 17089
mp 16303 16762 17090
intro 17091
mp 15813 2556 2556
intro 17093
intro 17094
mp 15815 2556 17095
intro 17096
dne 17097
mp 15813 17092 17098
intro 17099
mp 15794 2556 2556
intro 17101
intro 17102
mp 15815 2556 17103
intro 17104
dne 17105
mp 15794 17100 17106
intro 17107
mp 15816 2556 2556
intro 17109
intro 17110
mp 15818 2556 17111
intro 17112
dne 17113
mp 15816 17108 17114
intro 17115
mp 3635 2556 2556
intro 17117
intro 17118
mp 15818 2556 17119
intro 17120
dne 17121
mp 3635 17116 17122
intro 17123
mp 15819 17124 2556
mp 16286 2556 17125
intro 17126
gen 17127
mp 15821 2556 17128
intro 17129
dne 17130
mp 16282 2556 17131
intro 17132
gen 17133
mp 15824 16278 17134
intro 17135
dne 17136
intro 17137
mp 15717 2556 2556
intro 17139
intro 17140
mp 15719 2556 17141
intro 17142
dne 17143
mp 15717 17138 17144
intro 17145
mp 15706 2556 2556
intro 17147
intro 17148
mp 15719 2556 17149
intro 17150
dne 17151
mp 15706 17146 17152
intro 17153
mp 15720 2556 2556
intro 17155
intro 17156
mp 15722 2556 17157
intro 17158
dne 17159
mp 15720 17154 17160
intro 17161
mp 15722 2556 15379
intro 17163
dne 17164
mp 3351 17162 17165
intro 17166
mp 15723 17167 2556
mp 15787 2556 17168
intro 17169
gen 17170
mp 15725 2556 17171
intro 17172
dne 17173
mp 15783 2556 17174
intro 17175
gen 17176
mp 15728 15779 17177
intro 17178
dne 17179
intro 17180
intro 17181
gen 17182
gen 17183
gen 17184
gen 17185
intro 17186
gen 17187
mp 15437 15703 17188
gen 17189
gen 17190
gen 17191
mp 2056 15409 17192
intro 17193
+ 254 1989
= 17195 2015
imp 17196 89
all 17197
imp 17198 89
imp 17199 89
all 17200
imp 17201 89
+ 282 2882
= 17203 2895
imp 17204 89
all 17205
imp 17206 89
imp 17207 89
all 17208
imp 17209 89
= 7 1988
imp 17211 89
all 17212
imp 17213 89
imp 17214 3284
imp 4251 17215
imp 17210 17216
+ 117 2497
= 17218 2510
imp 17219 89
all 17220
imp 17221 89
imp 17222 89
all 17223
imp 17224 89
= 174 344
imp 17226 89
all 17227
imp 17228 89
= 7 344
imp 17230 89
all 17231
imp 17232 89
imp 17233 109
imp 17229 17234
imp 17225 17235
all 17236
spec 1938 263 2556
spec 17237 117 17238
spec 17217 5 17239
+ 1987 1991
= 17195 17241
imp 17242 89
all 17243
imp 17244 89
imp 17245 89
all 17246
imp 17247 89
* 8523 289
+ 2227 17249
+ 17250 2884
= 17203 17251
imp 17252 89
all 17253
imp 17254 89
imp 17255 89
all 17256
imp 17257 89
+ 17250 2882
= 17259 2895
imp 17260 89
all 17261
imp 17262 89
imp 17263 89
all 17264
imp 17265 89
imp 17266 17210
imp 17258 17267
+ 289 2497
= 17269 2500
imp 17270 89
all 17271
imp 17272 89
imp 17273 89
all 17274
imp 17275 89
= 17269 2510
imp 17277 89
all 17278
imp 17279 89
imp 17280 89
all 17281
imp 17282 89
imp 17225 17283
imp 17276 17284
all 17285
+ 132 349
= 17287 352
imp 17288 89
all 17289
imp 17290 89
imp 17291 89
all 17292
imp 17293 89
+ 117 349
= 17295 364
imp 17296 89
all 17297
imp 17298 89
imp 17299 89
all 17300
imp 17301 89
= 17287 364
imp 17303 89
all 17304
imp 17305 89
imp 17306 89
all 17307
imp 17308 89
imp 17302 17309
imp 17294 17310
all 17311
all 17312
spec 1960 263 2556
spec 17313 117 17314
spec 17286 1702 17315
spec 17268 5 17316
+ 17 2882
= 17318 17251
imp 17319 89
all 17320
imp 17321 89
imp 17322 89
all 17323
imp 17324 89
imp 17266 17325
+ 17 2497
= 17327 2500
imp 17328 89
all 17329
imp 17330 89
imp 17331 89
all 17332
imp 17333 89
imp 17225 17334
all 17335
spec 1593 263 2556
spec 17336 1702 17337
spec 17326 117 17338
mp 1999 2556 2556
intro 17340
intro 17341
mp 2013 2556 17342
intro 17343
dne 17344
mp 1999 17339 17345
mp 17248 17317 17346
mp 2022 2556 2556
intro 17348
intro 17349
mp 2032 2556 17350
intro 17351
dne 17352
mp 2022 17347 17353
mp 17202 17240 17354
mp 1965 2556 2556
intro 17356
intro 17357
mp 1971 2556 17358
intro 17359
dne 17360
mp 1965 17355 17361
mp 1976 2556 2556
intro 17363
intro 17364
mp 1982 2556 17365
intro 17366
dne 17367
mp 1976 17362 17368
mp 1646 2556 17369
+ 132 1989
= 17371 2023
imp 17372 89
all 17373
imp 17374 89
imp 17375 89
all 17376
imp 17377 89
+ 254 2882
= 17379 2895
imp 17380 89
all 17381
imp 17382 89
imp 17383 89
all 17384
imp 17385 89
imp 17214 15686
imp 14710 17387
imp 17386 17388
spec 17237 17 17238
spec 17389 1 17390
+ 2002 1991
= 17371 17392
imp 17393 89
all 17394
imp 17395 89
imp 17396 89
all 17397
imp 17398 89
+ 8549 2322
+ 17400 2884
= 17379 17401
imp 17402 89
all 17403
imp 17404 89
imp 17405 89
all 17406
imp 17407 89
+ 17400 2882
= 17409 2895
imp 17410 89
all 17411
imp 17412 89
imp 17413 89
all 17414
imp 17415 89
imp 17416 17386
imp 17408 17417
+ 282 2497
= 17419 2500
imp 17420 89
all 17421
imp 17422 89
imp 17423 89
all 17424
imp 17425 89
= 17419 2510
imp 17427 89
all 17428
imp 17429 89
imp 17430 89
all 17431
imp 17432 89
imp 17225 17433
imp 17426 17434
all 17435
spec 17313 17 17314
spec 17436 1716 17437
spec 17418 1 17438
= 17318 17401
imp 17440 89
all 17441
imp 17442 89
imp 17443 89
all 17444
imp 17445 89
imp 17416 17446
spec 17336 1716 17337
spec 17447 17 17448
mp 2011 2556 2556
intro 17450
intro 17451
mp 2013 2556 17452
intro 17453
dne 17454
mp 2011 17449 17455
mp 17399 17439 17456
mp 2030 2556 2556
intro 17458
intro 17459
mp 2032 2556 17460
intro 17461
dne 17462
mp 2030 17457 17463
mp 17378 17391 17464
mp 1969 2556 2556
intro 17466
intro 17467
mp 1971 2556 17468
intro 17469
dne 17470
mp 1969 17465 17471
mp 1980 2556 2556
intro 17473
intro 17474
mp 1982 2556 17475
intro 17476
dne 17477
mp 1980 17472 17478
mp 1647 17370 17479
intro 17480
intro 17481
intro 17482
intro 17483
intro 17484
gen 17485
gen 17486
gen 17487
gen 17488
gen 17489
gen 17490
gen 17491
gen 17492
gen 17493
mp 2046 17194 17494
intro 17495
+ 117 2144
= 2143 17497
imp 17498 89
all 17499
imp 17500 89
imp 17501 89
all 17502
imp 17503 89
+ 132 8877
= 12287 17505
imp 17506 89
all 17507
imp 17508 89
imp 17509 89
all 17510
imp 17511 89
+ 254 12201
= 17513 17505
imp 17514 89
all 17515
imp 17516 89
imp 17517 89
all 17518
+ 254 1705
= 12308 17520
imp 17521 89
all 17522
imp 17523 89
imp 17524 89
all 17525
imp 17526 89
+ 263 1082
+ 282 1084
= 17528 17529
imp 17530 89
all 17531
imp 17532 89
imp 17533 89
all 17534
imp 17535 89
* 263 138
+ 289 17537
= 17538 17520
imp 17539 89
all 17540
imp 17541 89
spec 17534 140 2556
* 289 140
+ 282 17544
* 289 25
+ 132 17546
= 17545 17547
spec 17540 25 2556
= 17538 1
+ 282 1483
+ 17551 12201
+ 289 1094
+ 17553 1484
= 17554 1
+ 254 2914
+ 17556 12201
+ 282 1471
+ 17558 1484
= 17559 1
+ 17513 2914
+ 282 1484
+ 17562 1471
= 17563 1
+ 17505 2914
+ 12364 1471
= 17566 1
+ 12802 132
+ 10115 17568
* 263 140
+ 254 17570
= 1 17571
= 17571 1
+ 10115 12802
+ 132 17574
* 5 263
* 117 263
+ 17576 17577
+ 254 17578
= 17579 1
+ 132 12802
+ 10115 17581
+ 254 17577
+ 17576 17583
+ 17576 1
= 17584 17585
spec 12659 12802 12660
refl 17582
law 17588
subst 17586 17581 17568 17587 17589
+ 254 17585
+ 17576 12657
= 17591 17592
+ 282 8
+ 282 1
+ 5 17595
= 17594 17596
all 17597
spec 34 132 2556
spec 17598 10115 17599
spec 17593 12802 17600
subst 17580 17582 17569 17590 17601
= 17571 12657
= 17570 1
* 289 42
* 263 1924
= 17606 1
+ 8877 2914
+ 1703 1471
= 17609 1
+ 10115 2914
+ 17576 1471
= 17612 17585
* 1 263
= 1705 17614
spec 66 289 2556
spec 17615 17 17616
refl 17611
law 17618
subst 17613 2914 12802 17617 17619
+ 1 1471
= 17609 17621
spec 17615 1 17616
refl 17608
law 17624
subst 17622 8877 10115 17623 17625
subst 17610 17611 17574 17620 17626
* 263 8
+ 1703 1705
= 17628 17629
* 270 8
+ 1082 1084
= 17631 17632
all 17633
spec 74 289 2556
spec 17634 1 17635
spec 17630 17 17636
subst 17607 17608 17574 17627 17637
= 17570 1705
= 118 13143
spec 15 17 2556
spec 17640 1 17641
refl 17546
law 17643
subst 17639 25 42 17642 17644
subst 17604 17605 17574 17638 17645
refl 17547
law 17647
subst 17603 17546 17574 17646 17648
subst 17573 17575 17569 17602 17649
subst 17572 17547 17569 17650 17648
+ 10115 132
+ 17652 12802
+ 17576 254
+ 17654 17577
= 17655 1
+ 17654 1
= 17657 17592
* 17 270
+ 17659 5
+ 17660 1
+ 17659 8
= 17661 17662
all 17663
spec 23 10115 2556
spec 17664 132 17665
spec 17658 12802 17666
subst 17656 17582 17569 17590 17667
+ 17652 2914
+ 17654 1471
= 17670 17657
refl 17669
law 17672
subst 17671 2914 12802 17617 17673
= 17566 17621
= 12364 1
+ 132 10115
spec 12659 10115 12660
= 12364 12657
refl 17505
law 17680
subst 17679 8877 10115 17623 17681
subst 17676 17677 17652 17678 17682
refl 17565
law 17684
subst 17675 17505 17652 17683 17685
subst 17567 17669 17653 17674 17686
subst 17567 17653 17569 17668 17687
subst 17567 17569 17547 17651 17688
= 17563 17621
refl 17561
law 17691
subst 17690 17513 17505 2556 17692
subst 17564 17565 17547 17689 17693
* 5 289
+ 12802 254
+ 17695 17696
= 1 17563
+ 17695 254
+ 17699 12802
* 17 263
+ 17701 282
+ 17702 17577
= 17703 1
+ 254 12802
+ 17695 17705
+ 282 17577
+ 17701 17707
+ 17701 1
= 17708 17709
+ 1 282
= 17595 17711
spec 15 254 2556
spec 17712 12802 17713
refl 17706
law 17715
subst 17710 17705 17696 17714 17716
+ 17702 1
+ 17701 17595
= 17718 17719
* 117 270
+ 17721 5
+ 17722 1
+ 17721 8
= 17723 17724
all 17725
spec 23 17695 2556
spec 17726 254 17727
spec 17720 12802 17728
subst 17704 17706 17697 17717 17729
+ 17699 2914
+ 17702 1471
= 17732 17718
refl 17731
law 17734
subst 17733 2914 12802 17617 17735
= 17562 1
+ 254 17695
spec 17712 17695 17713
= 17562 17595
spec 17615 5 17616
refl 17513
law 17742
subst 17740 12201 17695 17741 17743
subst 17737 17738 17699 17739 17744
subst 17690 17513 17699 17745 17692
subst 17564 17731 17700 17736 17746
subst 17564 17700 17697 17730 17747
subst 17698 17561 17697 17748 17692
+ 17696 17695
+ 17577 282
+ 17751 17701
= 17752 1
+ 12802 17699
+ 17577 17709
+ 17577 1
+ 17701 17756
= 17755 17757
* 132 270
+ 17759 8
+ 17759 1
+ 5 17761
= 17760 17762
all 17763
spec 34 12802 2556
spec 17764 17695 17765
spec 17758 254 17766
+ 12802 17738
+ 282 17701
+ 17577 17769
= 17770 17756
refl 17768
law 17772
subst 17771 17738 17699 17739 17773
+ 17751 1
+ 17577 17595
= 17775 17776
+ 17759 5
+ 17778 1
= 17779 17760
all 17780
spec 23 12802 2556
spec 17781 254 17782
spec 17777 17695 17783
subst 17753 17768 17754 17774 17784
subst 17753 17754 17697 17767 17785
+ 17696 12201
+ 17751 1484
= 17788 17775
refl 17787
law 17790
subst 17789 12201 17695 17741 17791
+ 1 1484
= 17559 17793
= 17558 1
= 17558 17595
refl 17556
law 17797
subst 17796 2914 12802 17617 17798
subst 17795 17705 17696 17714 17799
refl 17557
law 17801
subst 17794 17556 17696 17800 17802
subst 17560 17787 17750 17792 17803
subst 17560 17750 17697 17786 17804
subst 17560 17697 17561 17749 17805
subst 17560 17561 17547 17694 17806
= 17554 17793
refl 17552
law 17809
subst 17808 17551 17556 2556 17810
subst 17555 17557 17547 17807 17811
+ 12854 282
+ 17695 17813
= 1 17554
+ 17813 17695
+ 10162 289
+ 17817 17701
= 17818 1
+ 17695 282
+ 12854 17820
+ 10162 17709
+ 10162 1
+ 17701 17823
= 17822 17824
+ 10163 8
+ 5 10182
= 17826 17827
all 17828
spec 34 12854 2556
spec 17829 17695 17830
spec 17825 282 17831
+ 282 17695
+ 12854 17833
+ 289 17701
+ 10162 17835
= 17836 17823
spec 6476 17695 6477
refl 17834
law 17839
subst 17837 17833 17820 17838 17840
+ 17817 1
+ 10162 6387
= 17842 17843
+ 10163 5
+ 17845 1
= 17846 17826
all 17847
spec 23 12854 2556
spec 17848 282 17849
spec 17844 17695 17850
subst 17819 17834 17821 17841 17851
subst 17819 17821 17814 17832 17852
+ 17813 12201
+ 17817 1484
= 17855 17842
refl 17854
law 17857
subst 17856 12201 17695 17741 17858
= 17553 1
+ 282 12854
spec 6476 12854 6477
= 17553 6387
spec 17615 117 17616
refl 17551
law 17865
subst 17863 1483 12854 17864 17866
subst 17860 17861 17813 17862 17867
subst 17808 17551 17813 17868 17810
subst 17555 17854 17816 17859 17869
subst 17555 17816 17814 17853 17870
subst 17815 17552 17814 17871 17810
+ 17695 12854
+ 282 17873
+ 17701 10162
+ 289 17875
= 17876 1
+ 17695 17861
+ 289 10162
+ 17701 17879
= 17880 17709
refl 17878
law 17882
subst 17881 17861 17813 17862 17883
+ 289 17709
+ 17701 6387
= 17885 17886
spec 6394 17695 6395
spec 17887 12854 17888
subst 17877 17878 17814 17884 17889
= 17538 6387
= 17537 1
* 289 1924
* 263 1862
= 17894 1
+ 12201 1483
+ 1484 1094
= 17897 1
+ 17695 1483
+ 17701 1094
= 17900 17709
refl 17899
law 17902
subst 17901 1483 12854 17864 17903
+ 1 1094
= 17897 17905
refl 17896
law 17907
subst 17906 12201 17695 17741 17908
subst 17898 17899 17873 17904 17909
* 263 25
+ 1484 1705
= 17911 17912
spec 17634 5 17635
spec 17913 117 17914
subst 17895 17896 17873 17910 17915
= 17537 1705
spec 12585 5 12586
refl 17544
law 17919
subst 17917 140 1924 17918 17920
subst 17892 17893 17873 17916 17921
refl 17545
law 17923
subst 17891 17544 17873 17922 17924
subst 17550 17874 17814 17890 17925
subst 17550 17814 17552 17872 17926
subst 17550 17552 17547 17812 17927
mp 17548 17549 17928
intro 17929
mp 17542 17543 17930
intro 17931
mp 17536 2556 17932
intro 17933
gen 17934
mp 17516 2556 17935
intro 17936
dne 17937
mp 17527 2556 17938
intro 17939
gen 17940
mp 17519 2556 17941
intro 17942
dne 17943
mp 17512 2556 17944
intro 17945
gen 17946
mp 1879 2556 17947
intro 17948
dne 17949
mp 17504 2556 17950
intro 17951
gen 17952
mp 1882 2556 17953
intro 17954
dne 17955
intro 17956
intro 17957
gen 17958
gen 17959
gen 17960
gen 17961
mp 1961 17496 17962
intro 17963
imp 462 1647
imp 126 17965
spec 219 5 2556
spec 17966 1 17967
+ 5 132
= 281 17969
imp 17970 89
all 17971
imp 17972 89
imp 17973 126
imp 1955 17974
+ 5 254
= 174 17976
imp 17977 89
all 17978
imp 17979 89
imp 17980 113
imp 2161 17981
all 17982
spec 1932 17 2556
spec 17983 5 17984
spec 17975 1 17985
mp 1581 17986 2556
= 118 1924
imp 17988 89
all 17989
imp 17990 89
= 281 132
imp 17992 89
all 17993
imp 17994 89
= 281 5
imp 17996 89
all 17997
imp 17998 89
imp 826 17999
imp 17995 18000
= 262 17
imp 18002 89
all 18003
imp 18004 89
= 262 5
imp 18006 89
all 18007
imp 18008 89
imp 113 18009
imp 18005 18010
all 18011
spec 130 6 2556
spec 18012 17 18013
spec 18001 42 18014
mp 928 18015 2556
= 25 42
spec 17989 1 2556
mp 18017 18018 17642
intro 18019
mp 17991 18016 18020
mp 1928 17987 18021
mp 113 17968 18022
= 7 1865
imp 18024 89
all 18025
imp 18026 89
= 174 17969
imp 18028 89
all 18029
imp 18030 89
imp 18031 113
imp 1948 18032
spec 17983 1 17984
spec 18033 5 18034
+ 132 1866
= 13297 18036
imp 18037 89
all 18038
imp 18039 89
imp 18040 89
all 18041
imp 18042 89
imp 1955 18043
+ 17 2142
= 18045 17497
imp 18046 89
all 18047
imp 18048 89
imp 18049 89
all 18050
imp 18051 89
imp 2161 18052
all 18053
spec 1593 17 2556
spec 18054 5 18055
spec 18044 1 18056
mp 1581 18057 2556
mp 1590 18035 18058
= 118 1865
imp 18060 89
all 18061
imp 18062 89
= 174 132
imp 18064 89
all 18065
imp 18066 89
imp 826 191
imp 18067 18068
+ 5 17
= 281 17
imp 18071 89
all 18072
imp 18073 89
imp 113 17999
imp 18074 18075
all 18076
spec 130 198 2556
spec 18077 17 18078
spec 18069 18070 18079
mp 619 18080 2556
= 18 18070
spec 18061 5 2556
spec 17640 5 17641
mp 18082 18083 18084
intro 18085
mp 18063 18081 18086
mp 18027 18059 18087
mp 209 18023 18088
intro 18089
intro 18090
intro 18091
gen 18092
gen 18093
gen 18094
mp 1939 17964 18095
intro 18096
= 174 17
imp 18098 89
all 18099
imp 18100 89
spec 186 5 2556
+ 1924 1
= 18103 17
imp 18104 89
all 18105
imp 18106 89
= 281 1862
imp 18108 89
all 18109
imp 18110 89
+ 1862 1
= 18112 5
imp 18113 89
all 18114
imp 18115 89
imp 18116 17999
imp 18111 18117
spec 18012 42 18013
spec 18118 5 18119
mp 1928 18120 2556
imp 191 18116
imp 1948 18122
+ 13019 1
= 18124 5
imp 18125 89
all 18126
imp 18127 89
imp 191 18128
imp 2161 18129
all 18130
spec 1922 17 2556
spec 18131 1 18132
spec 18123 5 18133
mp 1590 18134 18058
imp 470 619
spec 753 5 2556
spec 18136 1 18137
mp 205 18138 2556
mp 575 18135 18139
mp 18107 18121 18140
mp 18101 18102 18141
intro 18142
dne 18143
intro 18144
intro 18145
gen 18146
gen 18147
gen 18148
mp 1933 18097 18149
intro 18150
= 25 173
imp 18152 89
all 18153
imp 18154 89
= 118 280
imp 18156 89
all 18157
imp 18158 89
imp 17999 126
imp 18159 18160
= 133 17
imp 18162 89
all 18163
imp 18164 89
imp 113 826
imp 18165 18166
all 18167
spec 130 5 2556
spec 18168 6 18169
spec 18161 1 18170
spec 107 5 2556
mp 18155 18171 18172
mp 191 18173 2556
= 13097 17
imp 18175 89
all 18176
imp 18177 89
= 164 17
imp 18179 89
all 18180
imp 18181 89
= 13097 140
imp 18183 89
all 18184
imp 18185 89
+ 132 254
+ 18187 1
= 18188 138
imp 18189 89
all 18190
imp 18191 89
= 139 5
imp 18193 89
all 18194
imp 18195 89
= 18188 5
imp 18197 89
all 18198
imp 18199 89
imp 18196 18200
imp 18192 18201
+ 254 282
+ 18203 1
= 18204 17
imp 18205 89
all 18206
imp 18207 89
= 18204 5
imp 18209 89
all 18210
imp 18211 89
imp 113 18212
imp 18208 18213
all 18214
spec 130 1865 2556
spec 18215 25 18216
spec 18202 5 18217
= 118 117
imp 18219 89
all 18220
imp 18221 89
= 133 132
imp 18223 89
all 18224
imp 18225 89
= 12657 5
imp 18227 89
all 18228
imp 18229 89
= 18188 13100
imp 18231 89
all 18232
imp 18233 89
imp 18230 18234
imp 18226 18235
= 12657 254
imp 18237 89
all 18238
imp 18239 89
+ 12969 1
= 18241 671
imp 18242 89
all 18243
imp 18244 89
imp 113 18245
imp 18240 18246
all 18247
= 17595 117
imp 18249 89
all 18250
imp 18251 89
+ 12967 1
= 18253 140
imp 18254 89
all 18255
imp 18256 89
imp 113 18257
imp 18252 18258
all 18259
all 18260
spec 149 17 2556
spec 18261 17 18262
spec 18248 117 18263
spec 18236 1 18264
spec 97 17 2556
mp 18222 18265 18266
= 1573 5
imp 18268 89
all 18269
imp 18270 89
= 1866 5
imp 18272 89
all 18273
imp 18274 89
imp 197 18230
imp 18275 18276
spec 1825 117 2556
spec 18277 1 18278
+ 138 1866
= 1875 18280
imp 18281 89
all 18282
imp 18283 89
imp 18284 89
all 18285
imp 18286 89
imp 18287 18271
imp 18271 18287
imp 18289 89
imp 18288 18290
+ 12969 2144
= 2143 18292
imp 18293 89
all 18294
imp 18295 89
imp 18296 89
all 18297
imp 18298 89
imp 18299 18275
imp 18275 18299
imp 18301 89
imp 18300 18302
imp 18303 89
+ 117 12201
+ 1897 8877
= 18305 18306
imp 18307 89
all 18308
imp 18309 89
imp 18310 89
all 18311
imp 18312 89
= 2144 5
imp 18314 89
all 18315
imp 18316 89
imp 18313 18317
imp 18317 18313
imp 18319 89
imp 18318 18320
imp 18321 89
all 18322
spec 1912 117 2556
spec 18323 17 18324
spec 18304 1 18325
mp 18288 2556 2556
intro 18327
intro 18328
mp 18291 18326 18329
intro 18330
dne 18331
= 2143 2154
imp 18333 89
all 18334
imp 18335 89
imp 18336 89
all 18337
imp 18338 89
= 1 140
refl 25
law 18341
subst 18340 25 5 2556 18342
subst 18339 5 25 18343 2556
mp 18287 18332 18344
mp 18271 18279 18345
mp 197 18346 2556
mp 826 18267 18347
mp 18186 18218 18348
= 140 1
imp 18350 18196
spec 115 25 2556
spec 18351 5 18352
mp 110 18353 2556
mp 18182 18349 18354
intro 18355
imp 18009 16859
spec 194 17 2556
spec 18357 5 18358
mp 18074 18359 2556
+ 17 0
+ 117 0
= 18362 1
= 18362 118
subst 14393 1 0 2556 14646
refl 18361
law 18366
subst 18364 0 1 18365 18367
subst 18363 25 5 2556 18368
= 1 18362
add0 17
law 18371
subst 18370 18361 17 18372 18367
subst 15686 18361 5 18369 18373
mp 37 18360 18374
intro 18375
mp 197 18356 18376
mp 18178 2556 18377
intro 18378
gen 18379
mp 112 18174 18380
intro 18381
dne 18382
intro 18383
intro 18384
gen 18385
gen 18386
gen 18387
mp 1923 18151 18388
intro 18389
+ 0 1573
= 1582 18391
imp 18392 89
all 18393
imp 18394 89
imp 18395 89
all 18396
imp 18397 89
+ 0 1866
= 13297 18399
imp 18400 89
all 18401
imp 18402 89
imp 18403 89
all 18404
imp 18405 89
imp 18406 18271
spec 1860 17 2556
spec 18407 1 18408
+ 1897 1571
+ 18362 1573
= 18410 18411
imp 18412 89
all 18413
imp 18414 89
imp 18415 89
all 18416
imp 18417 89
+ 1865 1863
+ 18361 1866
= 18419 18420
imp 18421 89
all 18422
imp 18423 89
imp 18424 89
all 18425
imp 18426 89
= 1940 18399
imp 18428 89
all 18429
imp 18430 89
imp 18431 89
all 18432
imp 18433 89
imp 18427 18434
+ 1862 2142
+ 1865 2144
= 18436 18437
imp 18438 89
all 18439
imp 18440 89
imp 18441 89
all 18442
imp 18443 89
= 12452 17497
imp 18445 89
all 18446
imp 18447 89
imp 18448 89
all 18449
imp 18450 89
imp 18444 18451
all 18452
imp 13017 12353
all 18454
all 18455
spec 1887 17 2556
spec 18456 1 18457
spec 18453 0 18458
spec 18435 5 18459
+ 12900 1863
= 18461 1941
imp 18462 89
all 18463
imp 18464 89
imp 18465 89
all 18466
imp 18467 89
= 1 18361
refl 13261
law 18470
subst 18469 13261 5 13263 18471
refl 8
law 18473
spec 18044 8 18056
mp 1905 18475 2556
subst 18043 8 8 18474 18476
subst 18468 5 13261 18472 18477
mp 18418 18460 18478
mp 18398 18409 18479
intro 18480
mp 1906 2556 18481
= 18410 1583
imp 18483 89
all 18484
imp 18485 89
imp 18486 89
all 18487
imp 18488 89
+ 12900 1866
= 13297 18490
imp 18491 89
all 18492
imp 18493 89
imp 18494 89
all 18495
imp 18496 89
imp 18468 18497
spec 18054 8 18055
spec 18498 5 18499
+ 132 0
+ 18501 1866
= 13297 18502
imp 18503 89
all 18504
imp 18505 89
imp 18506 89
all 18507
imp 18508 89
imp 18434 18427
imp 18451 18444
all 18511
all 13018
all 18513
spec 1892 17 2556
spec 18514 1 18515
spec 18512 0 18516
spec 18510 5 18517
imp 18271 18406
spec 1895 17 2556
spec 18519 1 18520
mp 1840 18521 2556
mp 18398 18518 18522
subst 18509 8 8 18474 18523
subst 18468 13261 5 13263 18524
mp 18489 18500 18525
intro 18526
mp 1907 18482 18527
intro 18528
gen 18529
gen 18530
gen 18531
mp 1913 18390 18532
intro 18533
= 1572 18391
imp 18535 89
all 18536
imp 18537 89
imp 18538 89
all 18539
imp 18540 89
+ 17 2111
= 18542 1851
imp 18543 89
all 18544
imp 18545 89
spec 18539 0 2556
+ 0 70
= 13366 18548
spec 18544 1 2556
= 18542 1
= 153 1
+ 0 153
= 1 18553
= 18553 1
+ 0 12469
spec 3 12469 2556
= 18553 2
refl 18548
law 18559
subst 18558 70 12469 12519 18560
subst 18555 18556 12469 18557 18561
subst 18554 18548 12469 18562 18560
subst 18552 12469 18548 18563 12519
= 1 153
refl 70
law 18566
subst 18565 70 5 2556 18567
subst 1647 70 18548 18564 18568
= 18542 25
mul0 17
law 18571
refl 13366
law 18573
subst 18570 2100 0 18572 18574
subst 18551 13261 5 13263 18575
subst 18551 5 18548 18569 18576
mp 18549 18550 18577
intro 18578
mp 18546 18547 18579
intro 18580
mp 18541 2556 18581
intro 18582
gen 18583
mp 1821 2556 18584
intro 18585
dne 18586
intro 18587
gen 18588
gen 18589
mp 1896 18534 18590
intro 18591
+ 13182 2142
+ 13076 2144
= 18593 18594
imp 18595 89
all 18596
imp 18597 89
imp 18598 89
all 18599
imp 18600 89
+ 132 282
+ 18602 12201
+ 18187 8877
= 18603 18604
imp 18605 89
all 18606
imp 18607 89
imp 18608 89
all 18609
imp 18610 89
= 13205 18594
imp 18612 89
all 18613
imp 18614 89
spec 18609 5 2556
spec 18613 1 2556
= 13205 1
+ 17 1875
+ 117 12448
= 18620 1
+ 17 1876
+ 117 12452
= 18623 1
= 1 13109
= 13109 1
subst 18626 13075 13072 13108 13113
subst 18625 1867 13072 18627 13112
= 18623 118
refl 18622
law 18630
subst 18629 1876 12529 12592 18631
subst 18624 13079 13072 13089 18632
subst 18624 13072 1867 18628 18633
= 18620 118
refl 18619
law 18636
subst 18635 1875 1876 2556 18637
subst 18621 18622 1867 18634 18638
= 1 18620
subst 18635 1875 12607 12667 18637
subst 18621 13185 13155 13190 18641
subst 18640 18619 13155 18642 18637
subst 18618 13181 13155 13204 13209
subst 18618 13155 18619 18643 18644
subst 18618 18619 1867 18639 18645
mp 1868 18617 18646
intro 18647
mp 18615 18616 18648
intro 18649
mp 18611 2556 18650
intro 18651
gen 18652
mp 1879 2556 18653
intro 18654
dne 18655
mp 18601 2556 18656
intro 18657
gen 18658
mp 1882 2556 18659
intro 18660
dne 18661
intro 18662
gen 18663
gen 18664
gen 18665
gen 18666
mp 1893 18592 18667
intro 18668
= 12448 2145
imp 18670 89
all 18671
imp 18672 89
spec 12293 5 2556
spec 18671 1 2556
= 18619 18622
+ 1 12448
+ 1 12452
= 18677 18678
= 12448 12452
imp 18679 18680
+ 1 17551
= 18682 13
= 17551 5
imp 18683 18684
all 18685
spec 46 1875 2556
spec 18686 1876 18687
spec 18681 17 18688
= 1 18623
subst 18690 18622 13072 18633 18631
subst 18626 13072 18622 18691 18627
subst 18618 1867 18622 18692 2556
= 1 13205
subst 18694 1864 13155 18644 13208
subst 18621 13155 1864 18695 18642
subst 18621 1864 18622 18693 18696
mp 18676 18689 18697
mp 1877 18675 18698
intro 18699
mp 18673 18674 18700
intro 18701
mp 12295 2556 18702
intro 18703
gen 18704
mp 1870 2556 18705
intro 18706
dne 18707
mp 2152 2556 18708
intro 18709
gen 18710
mp 1873 2556 18711
intro 18712
dne 18713
intro 18714
gen 18715
gen 18716
gen 18717
gen 18718
mp 1888 18669 18719
intro 18720
= 1573 117
imp 18722 89
all 18723
imp 18724 89
+ 117 151
= 1573 18726
imp 18727 89
all 18728
imp 18729 89
= 1573 151
imp 18731 89
all 18732
imp 18733 89
= 1866 13100
imp 18735 89
all 18736
imp 18737 89
= 1866 132
imp 18739 89
all 18740
imp 18741 89
imp 18738 18742
imp 18275 18743
= 2144 18
imp 18745 89
all 18746
imp 18747 89
= 2144 17
imp 18749 89
all 18750
imp 18751 89
imp 18748 18752
imp 18317 18753
all 18754
spec 1849 117 2556
spec 18755 17 18756
spec 18744 153 18757
= 153 153
spec 18732 5 2556
refl 153
law 18761
mp 18759 18760 18762
intro 18763
mp 18734 18758 18764
= 436 1672
spec 18728 1 2556
= 1571 1
= 1 18726
refl 1672
law 18770
subst 18769 1672 1851 2556 18771
+ 0 1571
= 1 18773
= 18773 1
+ 0 12495
spec 3 12495 2556
= 18773 2
spec 12766 1 12767
refl 1851
law 18780
subst 18778 436 12495 18779 18781
subst 18775 18776 12495 18777 18782
subst 18774 1851 12495 18783 18781
subst 18768 12495 1851 18784 18779
subst 18768 1851 1672 18772 18785
mp 18766 18767 18786
intro 18787
mp 18730 18765 18788
mp 18725 2556 18789
intro 18790
gen 18791
mp 1854 2556 18792
intro 18793
dne 18794
mp 440 2556 18795
intro 18796
gen 18797
mp 1857 2556 18798
intro 18799
dne 18800
intro 18801
gen 18802
gen 18803
mp 1861 18721 18804
intro 18805
= 436 18070
imp 18807 89
all 18808
imp 18809 89
= 1573 17
imp 18811 89
all 18812
imp 18813 89
= 1573 18
imp 18815 89
all 18816
imp 18817 89
imp 18818 18271
imp 18814 18819
= 1866 17
imp 18821 89
all 18822
imp 18823 89
= 1866 18
imp 18825 89
all 18826
imp 18827 89
imp 18828 18275
imp 18824 18829
all 18830
spec 1844 17 2556
spec 18831 1 18832
spec 18820 5 18833
mp 1840 18834 2556
spec 15 5 2556
spec 18017 1 18836
subst 18271 8 13 18837 2556
mp 18810 18835 18838
intro 18839
intro 18840
gen 18841
gen 18842
gen 18843
mp 1850 18806 18844
intro 18845
= 1573 1897
imp 18847 89
all 18848
= 1866 117
imp 18850 89
all 18851
imp 18852 89
+ 12900 1
= 18854 132
imp 18855 89
all 18856
imp 18857 89
subst 1532 17 0 2556 3224
spec 92 132 2556
subst 18317 0 17 18859 18860
intro 18861
= 118 0
imp 18863 89
all 18864
imp 18865 89
spec 1831 17 2556
+ 0 132
= 13097 18868
imp 18869 89
all 18870
imp 18871 89
+ 0 5
= 13101 18873
imp 18874 89
all 18875
imp 18876 89
= 133 0
imp 18878 89
all 18879
imp 18880 89
imp 18877 18881
+ 671 1
= 18883 18
imp 18884 89
all 18885
imp 18886 89
= 12657 17
imp 18888 89
all 18889
imp 18890 89
imp 18887 18891
all 18892
spec 171 17 2556
spec 18893 0 18894
spec 18882 117 18895
= 18854 18868
imp 18897 89
all 18898
imp 18899 89
= 13097 12900
imp 18901 89
all 18902
imp 18903 89
= 18188 12919
imp 18905 89
all 18906
imp 18907 89
+ 12919 1
= 18909 5
imp 18910 89
all 18911
imp 18912 89
imp 18913 18200
imp 18908 18914
+ 0 117
spec 18215 1897 18216
spec 18915 18916 18917
= 1865 1897
= 13076 1
imp 18920 18200
spec 115 1865 2556
spec 18921 1897 18922
= 1 12900
refl 1897
law 18925
subst 18924 1897 1865 13116 18926
mp 18919 18923 18927
mp 18904 18918 18928
= 133 18868
imp 18930 89
all 18931
imp 18932 89
= 18909 254
imp 18934 89
all 18935
imp 18936 89
imp 18230 18913
imp 18937 18938
+ 282 254
+ 18940 1
= 18941 17
imp 18942 89
all 18943
imp 18944 89
= 18941 5
imp 18946 89
all 18947
imp 18948 89
imp 113 18949
imp 18945 18950
all 18951
spec 130 1897 2556
spec 18952 117 18953
spec 18939 18916 18954
mp 18858 18955 2556
= 117 18916
imp 3284 18230
spec 115 117 2556
spec 18958 18916 18959
= 1 18868
spec 3 117 2556
refl 18916
law 18963
subst 18961 18916 117 18962 18964
mp 18957 18960 18965
mp 18933 18956 18966
mp 18900 18929 18967
mp 18872 18896 18968
mp 18866 18867 18969
mp 1531 18862 18970
intro 18971
+ 1863 1
= 18973 132
imp 18974 89
all 18975
imp 18976 89
= 18854 1863
imp 18978 89
all 18979
imp 18980 89
= 18909 12296
imp 18982 89
all 18983
imp 18984 89
+ 12296 1
= 18986 5
imp 18987 89
all 18988
imp 18989 89
imp 18990 18913
imp 18985 18991
spec 18952 1573 18953
spec 18992 117 18993
= 1897 1573
= 12900 1
imp 18996 18913
spec 115 1897 2556
spec 18997 1573 18998
= 1 1863
refl 1573
law 19001
subst 19000 1573 1897 2556 19002
mp 18995 18999 19003
mp 18981 18994 19004
+ 12298 1
= 19006 132
imp 19007 89
all 19008
imp 19009 89
= 18973 12298
imp 19011 89
all 19012
imp 19013 89
= 18986 12475
imp 19015 89
all 19016
imp 19017 89
+ 12475 1
= 19019 5
imp 19020 89
all 19021
imp 19022 89
imp 19023 18990
imp 19018 19024
+ 1483 1
= 19026 17
imp 19027 89
all 19028
imp 19029 89
= 19026 5
imp 19031 89
all 19032
imp 19033 89
imp 113 19034
imp 19030 19035
all 19036
spec 130 1573 2556
spec 19037 1571 19038
spec 19025 117 19039
= 17595 282
imp 19041 89
all 19042
imp 19043 89
= 18986 2142
imp 19045 89
all 19046
imp 19047 89
imp 113 19048
imp 19044 19049
= 6387 289
imp 19051 89
all 19052
imp 19053 89
+ 2914 1
= 19055 12201
imp 19056 89
all 19057
imp 19058 89
imp 113 19059
imp 19054 19060
all 19061
= 6391 117
imp 19063 89
all 19064
imp 19065 89
+ 1484 1
= 19067 153
imp 19068 89
all 19069
imp 19070 89
imp 113 19071
imp 19066 19072
all 19073
all 19074
spec 162 132 2556
spec 19075 132 19076
spec 19062 1 19077
spec 19050 5 19078
spec 97 132 2556
mp 18240 19079 19080
imp 470 462
spec 211 5 2556
spec 19082 1 19083
mp 205 19084 2556
mp 209 19081 19085
mp 19014 19040 19086
= 1571 117
= 12298 1
imp 19089 19023
spec 115 1571 2556
spec 19090 117 19091
mp 19088 19092 2556
mp 19010 19087 19093
mp 18977 19005 19094
mp 18858 18972 19095
mp 18853 2556 19096
intro 19097
= 2144 132
imp 19099 89
all 19100
imp 19101 89
spec 19100 1 2556
= 18036 12900
= 13114 12584
= 2142 132
imp 19105 19106
+ 1 2914
= 19108 13
= 2914 5
imp 19109 19110
all 19111
spec 46 1866 2556
spec 19112 117 19113
spec 19107 132 19114
= 2143 1
+ 12298 1866
+ 12475 2142
= 19118 1
* 254 25
* 282 140
= 19121 1
= 19121 2144
refl 19120
law 19124
subst 19123 25 5 2556 19125
subst 19122 1863 12900 2556 19126
= 1 19121
* 282 118
+ 12475 2144
= 19129 19130
* 289 8
+ 12201 8877
= 19132 19133
all 19134
spec 74 254 2556
spec 19135 17 19136
spec 19131 1 19137
subst 19128 19120 19117 19138 19125
subst 19119 19120 12900 19127 19139
= 2143 13114
= 1 12475
refl 12298
law 19143
subst 19142 12298 132 2556 19144
refl 18036
law 19146
subst 19141 132 12298 19145 19147
subst 19116 19117 12900 19140 19148
mp 19104 19115 19149
mp 18850 19103 19150
intro 19151
mp 19102 2556 19152
intro 19153
gen 19154
mp 112 2556 19155
intro 19156
dne 19157
mp 18853 2556 19158
intro 19159
mp 205 19098 19160
intro 19161
dne 19162
mp 18853 2556 19163
intro 19164
gen 19165
mp 18849 2556 19166
intro 19167
dne 19168
mp 18814 2556 19169
intro 19170
gen 19171
mp 439 2556 19172
intro 19173
dne 19174
intro 19175
intro 19176
gen 19177
gen 19178
gen 19179
mp 1845 18846 19180
intro 19181
spec 219 1 2556
spec 218 0 19183
mp 1830 19184 2556
spec 102 1 2556
mp 102 19185 19186
intro 19187
gen 19188
mp 1832 19182 19189
intro 19190
+ 153 1
= 19192 17
imp 19193 89
all 19194
imp 19195 89
= 118 153
imp 19197 89
all 19198
imp 19199 89
= 133 151
imp 19201 89
all 19202
imp 19203 89
= 152 5
imp 19205 89
all 19206
imp 19207 89
imp 19208 826
imp 19204 19209
imp 113 18230
imp 18891 19211
all 19212
spec 130 17 2556
spec 19213 70 19214
spec 19210 5 19215
= 133 1571
imp 19217 89
all 19218
imp 19219 89
imp 427 19220
spec 457 17 2556
spec 19221 1 19222
spec 13399 1 13400
mp 102 19224 19186
subst 196 0 1 2556 13405
mp 196 2556 19226
intro 19227
mp 13397 19225 19228
mp 427 19223 19229
mp 19200 19216 19230
imp 18552 19208
spec 115 70 2556
spec 19232 5 19233
mp 1819 19234 2556
mp 19196 19231 19235
intro 19236
= 153 436
subst 19238 1 0 2556 18567
subst 18552 2100 0 18572 19239
subst 1647 70 0 19240 18568
mp 1551 2556 19241
intro 19242
mp 197 19237 19243
mp 122 2556 19244
intro 19245
gen 19246
mp 1821 2556 19247
intro 19248
dne 19249
intro 19250
intro 19251
gen 19252
gen 19253
mp 1826 19191 19254
intro 19255
imp 1411 89
all 19257
imp 19258 89
imp 19259 89
all 19260
imp 19261 89
imp 1813 19262
all 19263
imp 1289 89
all 19265
imp 19266 89
imp 19267 89
all 19268
imp 19269 89
ind 1813
= 174 348
imp 19272 89
all 19273
imp 19274 89
imp 19275 16349
imp 19276 89
imp 2308 89
imp 19277 19278
imp 19279 89
imp 329 19280
imp 314 19281
imp 298 19282
imp 279 19283
imp 260 19284
all 19285
all 19286
all 19287
all 19288
all 19289
imp 237 1266
imp 19291 89
imp 19292 89
imp 19290 19293
imp 19294 89
imp 19295 89
imp 253 19296
imp 19297 89
imp 19298 89
imp 237 19299
imp 19300 89
imp 19301 89
all 19302
imp 19303 89
imp 19304 89
all 19305
imp 19306 89
imp 19307 89
all 19308
imp 19309 89
imp 19310 89
all 19311
imp 19312 89
imp 19313 89
all 19314
imp 19315 89
spec 19268 51 2556
spec 19314 0 2556
+ 1214 346
+ 19319 2230
= 19320 2287
imp 19321 89
all 19322
imp 19323 89
imp 19324 89
all 19325
imp 19326 89
+ 360 2295
+ 19328 2230
= 19329 2298
imp 19330 89
all 19331
imp 19332 89
imp 19333 89
all 19334
imp 19335 89
imp 19336 89
imp 19327 19337
imp 19338 89
imp 19339 89
imp 19277 19340
imp 19341 89
imp 329 19342
imp 314 19343
imp 298 19344
imp 279 19345
imp 260 19346
all 19347
all 19348
all 19349
all 19350
all 19351
imp 19352 391
imp 19353 89
imp 19354 89
imp 253 19355
imp 19356 89
imp 19357 89
imp 237 19358
imp 19359 89
imp 19360 89
all 19361
imp 19362 89
imp 19363 89
all 19364
imp 19365 89
imp 19366 89
all 19367
imp 19368 89
imp 19369 89
all 19370
imp 19371 89
+ 347 1203
= 19373 1206
imp 19374 89
all 19375
imp 19376 89
imp 19377 89
all 19378
imp 19379 89
+ 362 1203
= 19381 1218
imp 19382 89
all 19383
imp 19384 89
imp 19385 89
all 19386
imp 19387 89
imp 19388 89
imp 19380 19389
imp 19390 89
imp 19391 89
imp 1197 19392
imp 19393 89
imp 329 19394
imp 314 19395
imp 298 19396
imp 279 19397
imp 260 19398
all 19399
all 19400
all 19401
all 19402
all 19403
imp 19404 391
imp 19405 89
imp 19406 89
imp 253 19407
imp 19408 89
imp 19409 89
imp 237 19410
imp 19411 89
imp 19412 89
all 19413
imp 19414 89
imp 19415 89
all 19416
imp 19417 89
imp 19418 89
all 19419
imp 19420 89
imp 19421 89
all 19422
imp 19423 89
all 19424
spec 413 17 2556
spec 19425 5 19426
spec 19372 1 19427
mp 411 19318 19428
intro 19429
mp 19316 19317 19430
intro 19431
mp 19270 19271 19432
= 256 3533
imp 19434 89
all 19435
imp 19436 89
imp 19437 13569
all 19438
all 19439
all 19440
all 19441
all 19442
s 1008
* 19444 117
s 19445
= 1120 19446
imp 19447 89
all 19448
imp 19449 89
* 1 19446
+ 19451 282
= 132 19452
imp 19453 89
all 19454
imp 19455 89
imp 19456 89
imp 19450 19457
imp 19458 89
* 19444 5
s 19460
= 256 19461
imp 19462 89
all 19463
imp 19464 89
* 1 19461
+ 19466 254
= 17 19467
imp 19468 89
all 19469
imp 19470 89
imp 19471 89
imp 19465 19472
imp 19473 89
imp 19474 89
imp 19459 19475
imp 19476 89
imp 19477 89
imp 19443 19478
imp 19479 89
imp 19480 89
imp 253 19481
imp 19482 89
imp 19483 89
imp 237 19484
imp 19485 89
imp 19486 89
all 19487
imp 19488 89
imp 19489 89
all 19490
imp 19491 89
imp 19492 89
all 19493
imp 19494 89
imp 19495 89
all 19496
imp 19497 89
imp 19498 89
all 19499
imp 19500 89
imp 19501 89
all 19502
imp 19503 89
imp 1175 89
all 19505
imp 19506 89
imp 19507 89
all 19508
imp 19509 89
imp 2059 89
all 19511
imp 19512 89
imp 19513 89
all 19514
+ 2001 10157
+ 19516 1989
= 19517 2015
imp 19518 89
all 19519
imp 19520 89
imp 19521 89
all 19522
imp 19523 89
+ 2913 11113
+ 19525 1989
= 19526 2023
imp 19527 89
all 19528
imp 19529 89
imp 19530 89
all 19531
imp 19532 89
imp 19533 89
imp 19524 19534
imp 19535 89
imp 19536 89
imp 1983 19537
imp 19538 89
imp 19539 89
all 19540
imp 19541 89
imp 19542 89
all 19543
imp 19544 89
imp 14651 19545
= 238 263
imp 19547 89
all 19548
imp 19549 89
= 174 1988
imp 19551 89
all 19552
imp 19553 89
imp 17214 89
imp 19554 19555
imp 19556 89
* 1988 254
* 8523 132
+ 19558 19559
+ 19560 2882
= 19561 2885
imp 19562 89
all 19563
imp 19564 89
imp 19565 89
all 19566
imp 19567 89
+ 5263 15329
+ 19569 2882
= 19570 2895
imp 19571 89
all 19572
imp 19573 89
imp 19574 89
all 19575
imp 19576 89
imp 19577 89
imp 19568 19578
imp 19579 89
imp 19580 89
imp 19557 19581
imp 19582 89
imp 19583 89
all 19584
imp 19585 89
imp 19586 89
all 19587
imp 19588 89
imp 19550 19589
all 19590
= 238 270
imp 19592 89
all 19593
imp 19594 89
imp 17233 89
imp 17229 19596
imp 19597 89
+ 360 1701
+ 19599 2497
= 19600 2500
imp 19601 89
all 19602
imp 19603 89
imp 19604 89
all 19605
imp 19606 89
+ 1714 6569
+ 19608 2497
= 19609 2510
imp 19610 89
all 19611
imp 19612 89
imp 19613 89
all 19614
imp 19615 89
imp 19616 89
imp 19607 19617
imp 19618 89
imp 19619 89
imp 19598 19620
imp 19621 89
imp 19622 89
all 19623
imp 19624 89
imp 19625 89
all 19626
imp 19627 89
imp 19595 19628
all 19629
all 19630
= 238 1988
imp 19632 89
all 19633
imp 19634 89
+ 1702 349
= 19636 352
imp 19637 89
all 19638
imp 19639 89
imp 19640 89
all 19641
imp 19642 89
+ 1716 349
= 19644 364
imp 19645 89
all 19646
imp 19647 89
imp 19648 89
all 19649
imp 19650 89
imp 19651 89
imp 19643 19652
imp 19653 89
imp 19654 89
imp 341 19655
imp 19656 89
imp 19657 89
all 19658
imp 19659 89
imp 19660 89
all 19661
imp 19662 89
imp 19635 19663
all 19664
all 19665
all 19666
spec 1742 254 2556
spec 19667 132 19668
spec 19631 117 19669
spec 19591 5 19670
spec 19546 1 19671
mp 14667 19672 2556
= 1120 4488
imp 19674 89
all 19675
imp 19676 89
+ 4493 282
= 132 19678
imp 19679 89
all 19680
imp 19681 89
imp 19682 89
imp 19677 19683
imp 19684 89
imp 19685 4517
imp 19686 89
imp 19687 89
imp 14739 19688
imp 19689 89
imp 19690 89
imp 253 19691
imp 19692 89
imp 19693 89
imp 237 19694
imp 19695 89
imp 19696 89
all 19697
imp 19698 89
imp 19699 89
all 19700
imp 19701 89
imp 19702 89
all 19703
imp 19704 89
imp 19705 89
all 19706
imp 19707 89
imp 19708 89
all 19709
imp 19710 89
imp 19711 89
all 19712
imp 19713 89
imp 14849 89
all 19715
imp 19716 89
imp 19717 89
all 19718
imp 19719 89
imp 14774 89
all 19721
imp 19722 89
spec 19718 5 2556
spec 19721 1 2556
imp 5372 13456
all 19726
all 19727
all 19728
all 19729
all 19730
* 3352 117
s 19732
= 2948 19733
imp 19734 89
all 19735
imp 19736 89
* 1 19733
+ 19738 270
= 132 19739
imp 19740 89
all 19741
imp 19742 89
imp 19743 89
imp 19737 19744
imp 19745 89
* 3352 5
s 19747
= 1009 19748
imp 19749 89
all 19750
imp 19751 89
* 1 19748
+ 19753 263
= 17 19754
imp 19755 89
all 19756
imp 19757 89
imp 19758 89
imp 19752 19759
imp 19760 89
imp 19761 89
imp 19746 19762
imp 19763 89
imp 19764 89
imp 19731 19765
imp 19766 89
imp 19767 89
imp 253 19768
imp 19769 89
imp 19770 89
imp 237 19771
imp 19772 89
imp 19773 89
all 19774
imp 19775 89
imp 19776 89
all 19777
imp 19778 89
imp 19779 89
all 19780
imp 19781 89
imp 19782 89
all 19783
imp 19784 89
imp 1969 1981
imp 19786 89
= 15250 2023
imp 19788 89
all 19789
imp 19790 89
imp 19791 89
all 19792
imp 19793 89
imp 19794 89
imp 15248 19795
imp 19796 89
imp 19797 14774
imp 19787 19798
imp 19785 19799
= 15266 2885
imp 19801 89
all 19802
imp 19803 89
imp 19804 89
all 19805
imp 19806 89
= 15275 2895
imp 19808 89
all 19809
imp 19810 89
imp 19811 89
all 19812
imp 19813 89
imp 19814 89
imp 19807 19815
imp 19816 89
imp 19817 14849
imp 19557 19818
imp 3401 19819
all 19820
= 1027 3429
imp 19822 89
all 19823
imp 19824 89
+ 3434 289
= 17 19826
imp 19827 89
all 19828
imp 19829 89
imp 19830 89
imp 19825 19831
imp 19832 89
imp 19833 89
imp 3427 19834
imp 19835 89
imp 19836 89
imp 3411 19837
imp 19838 89
imp 19839 89
imp 253 19840
imp 19841 89
imp 19842 89
imp 237 19843
imp 19844 89
imp 19845 89
all 19846
imp 19847 89
imp 19848 89
all 19849
imp 19850 89
imp 19851 89
all 19852
imp 19853 89
imp 19854 89
all 19855
imp 19856 89
* 8426 132
+ 2241 19858
+ 19859 2497
= 19860 2500
imp 19861 89
all 19862
imp 19863 89
imp 19864 89
all 19865
imp 19866 89
+ 2227 6569
+ 19868 2497
= 19869 2510
imp 19870 89
all 19871
imp 19872 89
imp 19873 89
all 19874
imp 19875 89
imp 19876 89
imp 19867 19877
imp 19878 89
= 1120 15885
imp 19880 89
all 19881
imp 19882 89
+ 15890 282
= 132 19884
imp 19885 89
all 19886
imp 19887 89
imp 19888 89
imp 19883 19889
imp 19890 89
imp 19891 15914
imp 19892 89
imp 19893 89
imp 15882 19894
imp 19895 89
imp 19896 89
imp 253 19897
imp 19898 89
imp 19899 89
imp 237 19900
imp 19901 89
imp 19902 89
all 19903
imp 19904 89
imp 19905 89
all 19906
imp 19907 89
imp 19908 89
all 19909
imp 19910 89
imp 19911 89
all 19912
imp 19913 89
imp 19879 19914
imp 19598 19915
imp 19857 19916
all 19917
all 19918
imp 374 16032
imp 341 19920
imp 16803 19921
all 19922
all 19923
all 19924
imp 14891 1046
imp 19926 89
imp 19927 89
imp 253 19928
imp 19929 89
imp 19930 89
imp 237 19931
imp 19932 89
imp 19933 89
all 19934
imp 19935 89
imp 19936 89
all 19937
imp 19938 89
imp 19939 89
all 19940
imp 19941 89
imp 19942 89
all 19943
imp 19944 89
imp 1112 3677
all 19946
all 19947
all 19948
all 19949
all 19950
imp 19951 1155
imp 19952 89
imp 19953 89
imp 253 19954
imp 19955 89
imp 19956 89
imp 237 19957
imp 19958 89
imp 19959 89
all 19960
imp 19961 89
imp 19962 89
all 19963
imp 19964 89
imp 19965 89
all 19966
imp 19967 89
imp 19968 89
all 19969
imp 19970 89
imp 2308 19971
imp 19277 19972
imp 19945 19973
all 19974
all 19975
all 19976
all 19977
imp 15031 1046
imp 19979 89
imp 19980 89
imp 253 19981
imp 19982 89
imp 19983 89
imp 237 19984
imp 19985 89
imp 19986 89
all 19987
imp 19988 89
imp 19989 89
all 19990
imp 19991 89
imp 19992 89
all 19993
imp 19994 89
imp 19995 89
all 19996
imp 19997 89
+ 1198 1080
+ 19999 1203
= 20000 1206
imp 20001 89
all 20002
imp 20003 89
imp 20004 89
all 20005
imp 20006 89
+ 1093 1215
+ 20008 1203
= 20009 1218
imp 20010 89
all 20011
imp 20012 89
imp 20013 89
all 20014
imp 20015 89
imp 20016 89
imp 20007 20017
imp 20018 89
imp 1112 15025
all 20020
all 20021
all 20022
all 20023
all 20024
imp 20025 1155
imp 20026 89
imp 20027 89
imp 253 20028
imp 20029 89
imp 20030 89
imp 237 20031
imp 20032 89
imp 20033 89
all 20034
imp 20035 89
imp 20036 89
all 20037
imp 20038 89
imp 20039 89
all 20040
imp 20041 89
imp 20042 89
all 20043
imp 20044 89
imp 20019 20045
imp 1197 20046
imp 19998 20047
all 20048
all 20049
all 20050
all 20051
all 20052
imp 15172 1046
imp 20054 89
imp 20055 89
imp 253 20056
imp 20057 89
imp 20058 89
imp 237 20059
imp 20060 89
imp 20061 89
all 20062
imp 20063 89
imp 20064 89
all 20065
imp 20066 89
imp 20067 89
all 20068
imp 20069 89
imp 20070 89
all 20071
imp 20072 89
+ 1081 1319
= 20074 1322
imp 20075 89
all 20076
imp 20077 89
imp 20078 89
all 20079
imp 20080 89
+ 1095 1319
= 20082 1333
imp 20083 89
all 20084
imp 20085 89
imp 20086 89
all 20087
imp 20088 89
imp 20089 89
imp 20081 20090
imp 20091 89
imp 1112 15166
all 20093
all 20094
all 20095
all 20096
all 20097
imp 20098 1155
imp 20099 89
imp 20100 89
imp 253 20101
imp 20102 89
imp 20103 89
imp 237 20104
imp 20105 89
imp 20106 89
all 20107
imp 20108 89
imp 20109 89
all 20110
imp 20111 89
imp 20112 89
all 20113
imp 20114 89
imp 20115 89
all 20116
imp 20117 89
imp 20092 20118
imp 1314 20119
imp 20073 20120
all 20121
all 20122
all 20123
all 20124
all 20125
all 20126
spec 1185 289 2556
spec 20127 282 20128
spec 20053 254 20129
spec 19978 132 20130
spec 19925 117 20131
spec 19919 17 20132
spec 19821 5 20133
spec 19800 1 20134
mp 1066 20135 2556
mp 1077 20136 2556
mp 1107 20137 2556
mp 1175 19725 20138
intro 20139
mp 19723 19724 20140
intro 20141
intro 20142
mp 1107 2556 2556
intro 20144
intro 20145
mp 2058 2556 20146
intro 20147
dne 20148
mp 1107 20143 20149
intro 20150
mp 1077 2556 2556
intro 20152
intro 20153
mp 2058 2556 20154
intro 20155
dne 20156
mp 1077 20151 20157
intro 20158
mp 2059 20159 2556
mp 19720 2556 20160
intro 20161
gen 20162
mp 19512 2556 20163
intro 20164
dne 20165
mp 19714 2556 20166
intro 20167
gen 20168
mp 19515 19673 20169
intro 20170
dne 20171
mp 19510 2556 20172
intro 20173
gen 20174
mp 1809 2556 20175
intro 20176
dne 20177
mp 19504 2556 20178
intro 20179
gen 20180
mp 1812 2556 20181
intro 20182
dne 20183
intro 20184
gen 20185
mp 19264 19433 20186
intro 20187
gen 20188
gen 20189
gen 20190
mp 1818 19256 20191
intro 20192
= 254 0
* 343 117
* 20195 5
+ 151 20196
= 1 20197
imp 20194 20198
+ 2144 5
* 343 132
* 20201 17
+ 2209 20202
= 20200 20203
imp 20204 89
all 20205
imp 20206 89
imp 20207 89
imp 2077 20208
imp 20209 89
imp 14667 20210
imp 20211 89
imp 20199 20212
imp 20213 89
imp 20214 89
all 20215
= 1 20203
imp 1551 20217
* 343 254
* 20219 117
+ 2879 20220
= 1554 20221
imp 20222 89
all 20223
imp 20224 89
imp 20225 89
imp 575 20226
imp 20227 89
imp 423 20228
imp 20229 89
imp 20218 20230
imp 20231 89
imp 20232 89
all 20233
imp 20234 89
* 343 17
* 20236 1
+ 153 20237
spec 1569 20238 2556
spec 20235 132 20239
* 1079 254
+ 2913 20241
+ 20242 1082
= 20243 1085
imp 20244 89
all 20245
imp 20246 89
imp 20247 89
all 20248
imp 20249 89
+ 2926 1078
+ 20251 1082
= 20252 1097
imp 20253 89
all 20254
imp 20255 89
imp 20256 89
all 20257
imp 20258 89
imp 20259 89
imp 20250 20260
imp 20261 89
imp 20262 89
imp 1077 20263
imp 20264 89
imp 20265 89
all 20266
imp 20267 89
imp 20268 89
all 20269
imp 20270 89
= 282 0
+ 1631 12298
= 1 20273
imp 20272 20274
+ 8877 5
+ 12203 12475
= 20276 20277
imp 20278 89
all 20279
imp 20280 89
imp 20281 89
imp 1696 20282
imp 20283 89
imp 14651 20284
imp 20285 89
imp 20275 20286
imp 20287 89
imp 20288 89
all 20289
= 1 20277
imp 1551 20291
= 1554 1716
imp 20293 89
all 20294
imp 20295 89
imp 20296 89
imp 575 20297
imp 20298 89
imp 423 20299
imp 20300 89
imp 20292 20301
imp 20302 89
imp 20303 89
all 20304
imp 20305 89
+ 545 1571
spec 1569 20307 2556
spec 20306 254 20308
imp 2033 89
imp 1983 20310
imp 20311 89
imp 20312 89
all 20313
imp 20314 89
imp 20315 89
all 20316
imp 20317 89
imp 1467 1075
imp 20319 89
= 20243 1487
imp 20321 89
all 20322
imp 20323 89
imp 20324 89
all 20325
imp 20326 89
imp 20327 20260
imp 20328 89
imp 20329 89
imp 20320 20330
imp 20331 89
imp 20332 89
all 20333
imp 20334 89
spec 20316 5 2556
spec 20333 1 2556
+ 8877 17
= 20338 20221
imp 20339 89
all 20340
imp 20341 89
imp 20342 89
imp 1692 20343
= 5 20203
imp 20272 20345
imp 20344 89
imp 14651 20347
imp 20348 89
imp 20346 20349
mp 20348 2556 2556
intro 20351
intro 20352
mp 20350 2556 20353
intro 20354
dne 20355
mp 14651 20356 2556
mp 1692 2556 2556
intro 20358
intro 20359
mp 20344 20357 20360
intro 20361
dne 20362
mp 1692 2556 20363
mp 20285 2556 2556
intro 20365
intro 20366
mp 20287 2556 20367
intro 20368
dne 20369
mp 14651 20370 2556
mp 1696 2556 2556
intro 20372
intro 20373
mp 20283 20371 20374
intro 20375
dne 20376
mp 1696 20364 20377
intro 20378
mp 1699 2556 20379
+ 1702 1705
= 12238 20381
imp 20382 89
all 20383
imp 20384 89
imp 20385 89
all 20386
imp 20387 89
+ 17 1082
= 20389 1487
imp 20390 89
all 20391
imp 20392 89
imp 20393 89
all 20394
imp 20395 89
imp 12278 20396
+ 117 1989
= 20398 2023
imp 20399 89
all 20400
imp 20401 89
imp 20402 89
all 20403
imp 20404 89
+ 17 1989
= 20406 2015
imp 20407 89
all 20408
imp 20409 89
imp 20410 89
all 20411
imp 20412 89
imp 20405 20413
all 20414
spec 1593 282 2556
spec 20415 5 20416
spec 20397 20203 20417
imp 20350 89
= 289 0
= 1 20221
imp 20420 20421
+ 1705 5
= 20423 1702
imp 20424 89
all 20425
imp 20426 89
imp 20427 89
imp 1074 20428
imp 20429 89
imp 19550 20430
imp 20431 89
imp 20422 20432
imp 20433 89
+ 20242 1084
= 20389 20435
imp 20436 89
all 20437
imp 20438 89
imp 20439 89
all 20440
imp 20441 89
imp 20434 20442
= 1 1702
imp 1551 20444
= 1554 20242
imp 20446 89
all 20447
imp 20448 89
imp 20449 89
imp 575 20450
imp 20451 89
imp 423 20452
imp 20453 89
imp 20445 20454
imp 20455 89
+ 1987 436
= 1672 20457
imp 20458 89
all 20459
imp 20460 89
imp 20461 89
all 20462
imp 20463 89
imp 20456 20464
all 20465
spec 1683 20203 2556
spec 20466 282 20467
spec 20443 5 20468
mp 20419 20469 2556
mp 20388 20418 20470
mp 1713 2556 20471
+ 17 1703
+ 1716 1705
= 20473 20474
imp 20475 89
all 20476
imp 20477 89
imp 20478 89
all 20479
imp 20480 89
= 20389 1085
imp 20482 89
all 20483
imp 20484 89
imp 20485 89
all 20486
imp 20487 89
imp 12271 20488
spec 20415 1 20416
spec 20489 20273 20490
imp 20420 20291
= 20423 1716
imp 20493 89
all 20494
imp 20495 89
imp 20496 89
imp 1074 20497
imp 20498 89
imp 19550 20499
imp 20500 89
imp 20492 20501
imp 20502 89
+ 20251 1084
= 20389 20504
imp 20505 89
all 20506
imp 20507 89
imp 20508 89
all 20509
imp 20510 89
imp 20503 20511
= 1 1716
imp 1551 20513
= 1554 20251
imp 20515 89
all 20516
imp 20517 89
imp 20518 89
imp 575 20519
imp 20520 89
imp 423 20521
imp 20522 89
imp 20514 20523
imp 20524 89
+ 2002 436
= 1672 20526
imp 20527 89
all 20528
imp 20529 89
imp 20530 89
all 20531
imp 20532 89
imp 20525 20533
all 20534
spec 1683 20273 2556
spec 20535 282 20536
spec 20512 1 20537
mp 20288 20538 2556
mp 20481 20491 20539
mp 1725 20472 20540
intro 20541
mp 1728 20380 20542
intro 20543
mp 1731 20337 20544
intro 20545
mp 20335 20336 20546
intro 20547
mp 20318 2556 20548
intro 20549
gen 20550
mp 20290 20309 20551
intro 20552
dne 20553
mp 20271 2556 20554
intro 20555
gen 20556
mp 20216 20240 20557
intro 20558
dne 20559
intro 20560
gen 20561
gen 20562
gen 20563
gen 20564
gen 20565
mp 1743 20193 20566
intro 20567
imp 1531 196
= 19192 132
imp 20570 89
imp 1599 20571
imp 20572 89
imp 20573 89
all 20574
imp 20575 89
imp 689 20576
imp 20577 89
imp 20569 20578
imp 20579 89
imp 20580 89
all 20581
= 1517 254
imp 20583 89
imp 619 20584
imp 20585 89
imp 20586 89
all 20587
imp 20588 89
imp 423 20589
imp 20590 89
imp 1617 20591
imp 20592 89
imp 20593 89
all 20594
imp 20595 89
spec 1625 17 2556
spec 20596 5 20597
+ 254 1573
= 1572 20599
imp 20600 89
all 20601
imp 20602 89
imp 20603 89
all 20604
imp 20605 89
spec 20604 1 2556
+ 117 2100
= 13367 20608
spec 1675 0 2556
= 1672 1
+ 153 17
= 20612 1
+ 132 2111
= 1 20614
= 20614 1
add0 117
law 20617
= 20614 133
refl 20608
law 20620
subst 20619 2100 0 18572 20621
subst 20616 18362 117 20618 20622
subst 20615 20608 117 20623 20621
= 5 117
imp 1531 20625
+ 436 17
= 20627 132
imp 20628 89
all 20629
imp 20630 89
imp 20631 89
imp 928 20632
imp 20633 89
imp 689 20634
imp 20635 89
imp 20626 20636
imp 20637 89
= 117 0
imp 20639 1551
= 152 254
imp 20641 89
imp 1640 20642
imp 20643 89
imp 20644 89
all 20645
imp 20646 89
imp 556 20647
imp 20648 89
imp 20640 20649
imp 20650 89
imp 20639 3250
+ 1573 5
= 20653 254
imp 20654 89
all 20655
imp 20656 89
imp 20657 89
imp 1599 20658
imp 20659 89
imp 556 20660
imp 20661 89
imp 20652 20662
imp 20663 89
imp 20664 20570
imp 20651 20665
= 132 0
imp 20667 1551
= 19006 282
imp 20669 89
imp 2077 20670
imp 20671 89
imp 20672 89
all 20673
imp 20674 89
imp 1688 20675
imp 20676 89
imp 20668 20677
imp 20678 89
imp 20667 15342
+ 1866 5
= 20681 282
imp 20682 89
all 20683
imp 20684 89
imp 20685 89
imp 1640 20686
imp 20687 89
imp 1688 20688
imp 20689 89
imp 20680 20690
imp 20691 89
imp 20692 1642
imp 20679 20693
all 20694
= 1600 289
imp 20696 89
imp 1599 20697
imp 20698 89
imp 20699 89
all 20700
imp 20701 89
imp 689 20702
imp 20703 89
imp 1595 20704
imp 20705 89
imp 1531 15312
= 1534 289
imp 20708 89
all 20709
imp 20710 89
imp 20711 89
imp 619 20712
imp 20713 89
imp 689 20714
imp 20715 89
imp 20707 20716
imp 20717 89
= 1517 282
imp 20718 20719
imp 20706 20720
all 20721
all 20722
spec 1670 117 2556
spec 20723 17 20724
spec 20695 1 20725
spec 20666 5 20726
mp 20580 20727 2556
mp 20638 20728 2556
subst 20613 117 20608 20624 20729
+ 12469 5
= 1 20612
= 20612 42
refl 1554
law 20734
subst 20733 70 12469 12519 20735
subst 20732 1554 20731 20736 20735
+ 5 12469
spec 18017 12469 18836
= 1672 25
refl 13367
law 20741
subst 20740 70 12469 12519 20742
subst 20611 20738 20731 20739 20743
subst 20611 20731 1554 20737 20744
subst 20611 1554 20608 20730 20745
mp 20609 20610 20746
intro 20747
mp 1677 20607 20748
intro 20749
mp 20606 2556 20750
intro 20751
gen 20752
mp 20582 20598 20753
intro 20754
dne 20755
intro 20756
gen 20757
gen 20758
gen 20759
mp 1684 20568 20760
intro 20761
imp 20639 1531
+ 1631 1
= 20764 254
imp 20765 89
imp 1640 20766
imp 20767 89
imp 20768 89
all 20769
imp 20770 89
imp 556 20771
imp 20772 89
imp 20763 20773
imp 20774 89
imp 20664 1604
imp 20775 20776
imp 556 20777
imp 20692 1645
imp 20679 20779
imp 1688 20780
all 20781
imp 20719 89
imp 619 20783
imp 20784 89
imp 20718 20785
imp 20706 20786
imp 689 20787
all 20788
all 20789
spec 1664 117 2556
spec 20790 17 20791
spec 20782 5 20792
spec 20778 1 20793
mp 689 20794 13409
mp 1611 20795 2556
mp 1545 20796 2556
mp 1518 2556 2556
intro 20798
intro 20799
mp 1520 20797 20800
intro 20801
dne 20802
mp 1518 2556 20803
intro 20804
= 641 1
mp 1533 2556 2556
intro 20807
intro 20808
mp 1544 2556 20809
intro 20810
dne 20811
mp 1531 20812 2556
= 641 13
= 545 1
* 0 5
spec 49 5 2556
= 545 12469
refl 69
law 20819
subst 20818 17 0 2556 20820
subst 20815 20816 0 20817 20821
refl 1517
law 20823
subst 20814 69 0 20822 20824
subst 20806 2 1 13331 20825
subst 20806 1 117 20813 20826
mp 1518 2556 20827
intro 20828
mp 2940 20805 20829
intro 20830
dne 20831
intro 20832
intro 20833
gen 20834
gen 20835
gen 20836
gen 20837
mp 1671 20762 20838
intro 20839
mp 1608 2556 2556
intro 20841
intro 20842
mp 1610 2556 20843
intro 20844
dne 20845
mp 689 20846 2556
= 641 132
imp 20848 89
imp 18067 20849
imp 20850 89
+ 1573 17
= 20852 254
imp 20853 89
all 20854
imp 20855 89
imp 20856 89
imp 18067 20857
imp 20858 89
imp 1630 20854
imp 20860 89
+ 12203 1
= 20862 282
imp 20863 89
imp 2077 20864
imp 20865 89
= 5 17
imp 20867 89
imp 15686 20868
+ 1631 5
= 20870 254
imp 20871 89
imp 707 20872
imp 20873 89
= 281 282
imp 20875 89
all 20876
imp 20877 89
+ 12203 17
= 20879 282
imp 20880 89
imp 20878 20881
imp 20882 89
= 18973 282
imp 20884 89
imp 2077 20885
imp 20886 89
= 132 5
imp 20888 1648
imp 20889 89
imp 20887 20890
imp 20883 20891
= 262 289
imp 20893 89
all 20894
imp 20895 89
+ 1714 117
= 20897 289
imp 20898 89
imp 20896 20899
imp 20900 89
+ 2142 1
= 20902 289
imp 20903 89
imp 1696 20904
imp 20905 89
imp 3283 16859
imp 20907 89
imp 20906 20908
imp 20901 20909
all 20910
+ 2926 17
= 20912 263
imp 20913 89
imp 1467 20914
imp 20915 89
+ 12201 1
= 20917 263
imp 20918 89
imp 1074 20919
imp 20920 89
imp 20921 16964
imp 20916 20922
all 20923
all 20924
+ 1471 17
= 20926 270
imp 20927 89
imp 1969 20928
imp 20929 89
+ 1703 1
= 20931 270
imp 20932 89
imp 1980 20933
imp 20934 89
imp 20935 1650
imp 20930 20936
all 20937
all 20938
all 20939
= 1632 1988
imp 20941 89
imp 1630 20942
imp 20943 89
= 1641 1988
imp 20945 89
imp 1640 20946
imp 20947 89
imp 20948 1650
imp 20944 20949
all 20950
all 20951
all 20952
all 20953
spec 1657 254 2556
spec 20954 132 20955
spec 20940 117 20956
spec 20925 5 20957
spec 20911 1 20958
spec 20892 17 20959
mp 20874 20960 2556
mp 20861 20961 2556
mp 20867 2556 2556
intro 20963
intro 20964
mp 20869 20962 20965
intro 20966
dne 20967
subst 20866 5 17 20968 2556
intro 20969
mp 1630 2556 2556
mp 20853 20971 2556
intro 20972
mp 20861 20970 20973
mp 1636 2556 20974
intro 20975
gen 20976
mp 20855 2556 20977
intro 20978
dne 20979
intro 20980
mp 20856 2556 2556
intro 20982
intro 20983
mp 20858 2556 20984
intro 20985
dne 20986
mp 20856 20981 20987
intro 20988
mp 18067 2556 2556
intro 20990
intro 20991
mp 20858 2556 20992
intro 20993
dne 20994
mp 18067 20989 20995
intro 20996
= 5 132
imp 20639 20998
imp 556 20859
imp 21000 89
imp 20999 21001
mp 21000 2556 2556
intro 21003
intro 21004
mp 21002 2556 21005
intro 21006
dne 21007
mp 556 21008 2556
mp 20859 20997 21009
intro 21010
mp 1601 2556 2556
intro 21012
intro 21013
mp 1603 2556 21014
intro 21015
dne 21016
mp 1601 21011 21017
intro 21018
mp 1599 2556 2556
intro 21020
intro 21021
mp 1603 2556 21022
intro 21023
dne 21024
mp 1599 21019 21025
intro 21026
mp 1604 21027 2556
mp 20851 2556 21028
intro 21029
gen 21030
mp 1606 20847 21031
intro 21032
dne 21033
intro 21034
intro 21035
intro 21036
gen 21037
gen 21038
gen 21039
gen 21040
mp 1665 20840 21041
intro 21042
= 254 198
imp 21044 89
all 21045
spec 534 132 2556
= 238 280
imp 21048 89
all 21049
imp 21050 89
= 238 261
imp 21052 89
all 21053
imp 21054 89
imp 18009 427
imp 21055 21056
spec 14681 173 14682
spec 21057 132 21058
imp 102 418
spec 180 0 2556
spec 21060 17 21061
mp 13395 21062 13402
mp 21051 21059 21063
intro 20971
intro 21065
mp 1635 2556 21066
intro 21067
dne 21068
mp 1630 21064 21069
mp 1688 21047 21070
= 262 6
imp 21072 89
all 21073
imp 21074 89
* 198 132
+ 21076 117
= 21077 282
imp 21078 89
imp 21075 21079
imp 21080 89
* 198 17
+ 21082 5
= 21083 282
imp 21084 89
imp 178 21085
imp 21086 89
= 118 254
imp 21088 89
all 21089
imp 21090 89
= 12657 117
imp 21092 89
all 21093
imp 21094 89
= 17595 5
imp 21096 89
all 21097
imp 21098 89
= 8 282
imp 21100 89
all 21101
imp 21102 89
imp 21103 3516
imp 21099 21104
spec 219 132 2556
spec 21105 17 21106
= 281 173
imp 21108 89
all 21109
imp 21110 89
* 6 117
+ 21112 17
= 21113 289
+ 58 132
= 21115 289
imp 21116 560
imp 21114 21117
imp 21111 21118
= 262 280
imp 21120 89
all 21121
imp 21122 89
* 173 5
+ 21124 117
= 21125 263
* 173 1
+ 21127 254
= 21128 263
imp 21129 209
imp 21126 21130
imp 21123 21131
all 21132
= 256 261
imp 21134 89
all 21135
imp 21136 89
* 280 5
+ 21138 132
= 21139 270
= 778 270
imp 21141 209
imp 21140 21142
imp 21137 21143
all 21144
all 21145
= 760 1988
= 763 1988
imp 21148 209
imp 21147 21149
imp 758 21150
all 21151
all 21152
all 21153
= 760 344
= 763 344
imp 21156 209
imp 21155 21157
imp 758 21158
all 21159
all 21160
all 21161
all 21162
spec 772 282 2556
spec 21163 1 21164
spec 21154 5 21165
spec 21146 117 21166
spec 21133 17 21167
spec 21119 132 21168
mp 178 21169 2556
mp 21084 21170 2556
mp 21078 21171 2556
mp 21095 21107 21172
= 256 173
imp 21174 89
all 21175
imp 21176 89
* 6 254
+ 21178 132
= 21179 289
+ 58 17
= 21181 289
imp 21182 21103
imp 21180 21183
imp 21177 21184
= 1120 280
imp 21186 89
all 21187
imp 21188 89
+ 21124 254
= 21190 263
+ 21127 117
= 21192 263
imp 21193 209
imp 21191 21194
imp 21189 21195
all 21196
= 1027 261
imp 21198 89
all 21199
imp 21200 89
+ 21138 282
= 21202 270
imp 21203 21142
imp 21201 21204
all 21205
all 21206
spec 21154 117 21165
spec 21207 5 21208
spec 21197 132 21209
spec 21185 17 21210
mp 21075 21211 2556
mp 21078 21212 2556
mp 21084 21213 2556
mp 21091 21173 21214
mp 15780 2556 21215
+ 21076 5
= 21077 21217
= 12584 42
imp 21219 15780
= 12658 13
imp 21221 3283
all 21222
spec 46 117 2556
spec 21223 5 21224
spec 21220 21076 21225
= 21179 1
= 21113 21181
subst 15342 132 17 21215 15347
refl 21083
law 21230
subst 21228 17 132 21229 21231
= 1 21113
subst 21233 21083 282 2556 21231
subst 16393 21083 21217 21232 21234
subst 21227 282 21217 21235 2556
mp 21218 21226 21236
mp 1646 21216 21237
intro 21238
intro 21239
mp 21084 2556 2556
intro 21241
intro 21242
mp 21086 2556 21243
intro 21244
dne 21245
mp 21084 21240 21246
intro 21247
mp 178 2556 2556
intro 21249
intro 21250
mp 21086 2556 21251
intro 21252
dne 21253
mp 178 21248 21254
intro 21255
+ 12495 17
= 21257 289
imp 21258 89
imp 17999 21259
imp 21260 89
subst 21261 254 198 2556 2556
mp 21087 21256 21262
intro 21263
mp 21078 2556 2556
intro 21265
intro 21266
mp 21080 2556 21267
intro 21268
dne 21269
mp 21078 21264 21270
intro 21271
mp 21075 2556 2556
intro 21273
intro 21274
mp 21080 2556 21275
intro 21276
dne 21277
mp 21075 21272 21278
intro 21279
= 256 5
imp 21281 89
all 21282
imp 21283 89
+ 10331 132
= 21285 289
imp 21286 89
imp 21284 21287
imp 21288 89
subst 21289 254 198 2556 2556
mp 21081 21280 21290
mp 15783 2556 21291
intro 21292
gen 21293
mp 21046 21071 21294
intro 21295
dne 21296
intro 21297
intro 21298
gen 21299
gen 21300
gen 21301
gen 21302
gen 21303
gen 21304
mp 1658 21043 21305
intro 21306
= 1517 132
imp 21308 89
imp 619 21309
imp 21310 89
imp 21311 89
all 21312
imp 21313 89
imp 21314 89
all 21315
imp 21316 89
imp 427 21317
spec 1529 5 2556
spec 21318 1 21319
mp 427 21320 19229
imp 20582 89
imp 20639 196
imp 1645 89
all 21324
imp 21325 89
imp 556 21326
imp 21327 89
imp 21323 21328
imp 21329 89
imp 21330 89
all 21331
imp 21332 89
spec 21331 5 2556
imp 1604 20775
imp 1645 20679
all 21336
imp 20785 20706
all 21338
all 21339
spec 1615 117 2556
spec 21340 17 21341
spec 21337 5 21342
spec 21335 1 21343
mp 1521 21344 2556
mp 1611 21334 21345
intro 21346
mp 21333 2556 21347
intro 21348
gen 21349
mp 1523 2556 21350
intro 21351
dne 21352
mp 21322 2556 21353
intro 21354
gen 21355
mp 1526 21321 21356
intro 21357
dne 21358
mp 1624 2556 21359
intro 21360
= 0 0
imp 196 21362
+ 13257 1
= 21364 17
imp 21365 89
imp 575 21366
imp 21367 89
imp 21368 89
all 21369
imp 21370 89
imp 427 21371
imp 21372 89
imp 21363 21373
imp 21374 89
spec 1622 0 2556
intro 13405
mp 21363 2556 21377
imp 427 13397
spec 194 0 2556
spec 21379 1 21380
mp 427 21381 2556
mp 13396 21382 18365
intro 21383
dne 21384
intro 21385
mp 21372 21378 21386
intro 21387
mp 21375 21376 21388
intro 21389
mp 1624 2556 21390
intro 21391
mp 197 21361 21392
intro 21393
dne 21394
gen 21395
gen 21396
mp 1626 21307 21397
intro 21398
spec 21379 17 21380
= 238 173
imp 21401 89
all 21402
imp 21403 89
imp 191 427
imp 21404 21405
spec 14681 198 14682
spec 21406 17 21407
spec 21060 1 21061
mp 102 21409 19186
mp 418 21408 21410
mp 619 2556 2556
intro 21412
intro 21413
mp 1520 2556 21414
intro 21415
dne 21416
mp 619 21411 21417
mp 689 21400 21418
mp 13390 21419 18859
intro 21420
dne 21421
intro 21422
mp 1595 2556 21423
spec 1605 1 2556
mp 1521 21425 2556
intro 21426
intro 21427
mp 1608 21424 21428
intro 21429
intro 21430
gen 21431
gen 21432
gen 21433
gen 21434
mp 1616 21399 21435
intro 21436
= 1940 18036
imp 21438 89
all 21439
imp 21440 89
imp 21441 89
all 21442
imp 21443 89
+ 254 2144
= 12452 21445
imp 21446 89
all 21447
imp 21448 89
imp 21449 89
all 21450
imp 21451 89
spec 21450 1 2556
= 1574 1572
spec 21439 5 2556
+ 132 12298
= 1 21456
refl 1572
law 21458
subst 21457 1572 1574 2556 21459
mp 21454 21455 21460
intro 21461
mp 21441 21453 21462
intro 21463
mp 21452 2556 21464
intro 21465
gen 21466
mp 1577 2556 21467
intro 21468
dne 21469
mp 21444 2556 21470
intro 21471
gen 21472
mp 1580 2556 21473
intro 21474
dne 21475
intro 21476
gen 21477
gen 21478
gen 21479
mp 1594 21437 21480
intro 21481
imp 1545 89
all 21483
imp 21484 89
imp 20664 89
all 21486
imp 21487 89
spec 21486 1 2556
imp 1604 20664
imp 1645 20692
all 21491
imp 20785 20718
all 21493
all 21494
spec 1549 117 2556
spec 21495 17 21496
spec 21492 5 21497
spec 21490 1 21498
mp 1521 21499 2556
mp 1545 21489 21500
intro 21501
mp 21488 2556 21502
intro 21503
gen 21504
mp 1523 2556 21505
intro 21506
dne 21507
mp 21485 2556 21508
intro 21509
gen 21510
mp 1526 21321 21511
intro 21512
dne 21513
mp 1568 2556 21514
intro 21515
= 5 5
imp 196 21517
+ 59 17
= 21519 17
imp 21520 89
all 21521
imp 21522 89
imp 21523 89
imp 191 21524
imp 21525 89
imp 427 21526
imp 21527 89
imp 21518 21528
imp 21529 89
spec 1566 5 2556
intro 14662
mp 21518 2556 21532
mp 21527 21533 21386
intro 21534
mp 21530 21531 21535
intro 21536
mp 1568 2556 21537
intro 21538
mp 197 21516 21539
intro 21540
dne 21541
gen 21542
gen 21543
mp 1570 21482 21544
intro 21545
mp 1533 2556 21423
mp 619 2556 21417
spec 1536 5 2556
mp 1520 2556 20800
intro 21550
dne 21551
mp 1518 21549 21552
intro 21553
mp 1538 21548 21554
intro 21555
intro 21556
mp 1542 21547 21557
intro 21558
intro 21559
gen 21560
gen 21561
gen 21562
gen 21563
mp 1550 21546 21564
intro 21565
spec 534 1 2556
mp 427 21567 2556
imp 20576 89
all 21569
imp 21570 89
imp 20589 89
all 21572
imp 21573 89
subst 1552 5 198 2556 14662
= 7 173
imp 21576 89
all 21577
imp 21578 89
+ 21127 5
= 21580 132
imp 21581 89
all 21582
imp 21583 89
imp 21584 89
imp 21579 21585
imp 21586 89
imp 21587 89
all 21588
spec 497 1 2556
spec 496 17 21590
= 7 261
imp 21592 89
all 21593
imp 21594 89
+ 21138 1
= 21596 254
imp 21597 89
imp 21595 21598
imp 21599 89
imp 21600 89
all 21601
imp 21602 89
imp 21603 89
all 21604
imp 21605 89
= 7 255
imp 21607 89
all 21608
imp 21609 89
+ 759 1
= 21611 282
imp 21612 89
imp 21610 21613
imp 21614 89
imp 21615 89
all 21616
imp 21617 89
imp 21618 89
all 21619
imp 21620 89
spec 21619 1 2556
imp 777 21582
imp 21623 89
spec 21601 5 2556
mp 777 2556 2556
mp 21581 21626 2556
intro 21627
mp 21624 21625 21628
intro 21629
mp 21603 21622 21630
intro 21631
mp 21621 2556 21632
intro 21633
gen 21634
mp 21583 2556 21635
intro 21636
dne 21637
intro 21638
mp 21584 2556 2556
intro 21640
intro 21641
mp 21586 2556 21642
intro 21643
dne 21644
mp 21584 21639 21645
intro 21646
mp 21579 2556 2556
intro 21648
intro 21649
mp 21586 2556 21650
intro 21651
dne 21652
mp 21579 21647 21653
intro 21654
mp 21587 21655 2556
mp 21606 2556 21656
intro 21657
gen 21658
mp 21589 21591 21659
intro 21660
dne 21661
subst 21574 198 5 21575 21662
mp 21571 2556 21663
intro 21664
gen 21665
mp 201 21568 21666
intro 21667
dne 21668
intro 21669
gen 21670
gen 21671
mp 1530 21566 21672
intro 21673
= 1120 19733
imp 21675 89
all 21676
imp 21677 89
+ 19738 282
= 132 21679
imp 21680 89
all 21681
imp 21682 89
imp 21683 89
imp 21678 21684
imp 21685 89
= 256 19748
imp 21687 89
all 21688
imp 21689 89
+ 19753 254
= 17 21691
imp 21692 89
all 21693
imp 21694 89
imp 21695 89
imp 21690 21696
imp 21697 89
imp 21698 89
imp 21686 21699
imp 21700 89
imp 21701 89
imp 19731 21702
imp 21703 89
imp 21704 89
imp 253 21705
imp 21706 89
imp 21707 89
imp 237 21708
imp 21709 89
imp 21710 89
all 21711
imp 21712 89
imp 21713 89
all 21714
imp 21715 89
imp 21716 89
all 21717
imp 21718 89
imp 21719 89
all 21720
imp 21721 89
imp 21722 13518
imp 21723 89
imp 21724 89
all 21725
imp 21726 89
imp 21727 89
all 21728
imp 21729 89
imp 15728 89
= 1120 344
imp 21732 89
all 21733
imp 21734 89
imp 21735 89
imp 15752 21736
imp 21737 89
= 13870 4330
imp 21739 89
all 21740
imp 21741 89
imp 21742 89
all 21743
imp 21744 89
imp 21745 89
imp 15761 21746
imp 21747 89
imp 21748 89
imp 21738 21749
imp 21750 89
imp 21751 89
imp 14794 21752
imp 21753 89
imp 21754 89
all 21755
imp 21756 89
imp 21757 89
all 21758
imp 21759 89
= 13959 16304
imp 21761 89
all 21762
imp 21763 89
imp 21764 89
all 21765
imp 21766 89
= 13969 16312
imp 21768 89
all 21769
imp 21770 89
imp 21771 89
all 21772
imp 21773 89
imp 21774 89
imp 21767 21775
imp 21776 89
imp 21777 89
imp 16333 21778
imp 21779 89
imp 21780 89
imp 3635 21781
imp 21782 89
imp 21783 89
all 21784
imp 21785 89
imp 21786 89
all 21787
imp 21788 89
* 1008 132
s 21790
= 7 21791
imp 21792 89
all 21793
imp 21794 89
* 1 21791
+ 21796 5
= 254 21797
imp 21798 89
all 21799
imp 21800 89
imp 21801 89
imp 21795 21802
imp 21803 89
imp 21804 89
all 21805
= 7 577
imp 21807 89
all 21808
imp 21809 89
* 1 577
+ 21811 5
= 282 21812
imp 21813 89
all 21814
imp 21815 89
imp 21816 89
imp 21810 21817
imp 21818 89
imp 21819 89
all 21820
imp 21821 89
= 289 515
imp 21823 89
all 21824
imp 21825 89
imp 21826 89
imp 504 21827
imp 21828 89
imp 21829 89
all 21830
imp 21831 89
all 21832
spec 532 117 2556
spec 21833 17 21834
spec 21822 282 21835
= 4443 11890
imp 21837 89
all 21838
imp 21839 89
imp 21840 89
all 21841
imp 21842 89
= 4454 16364
imp 21844 89
all 21845
imp 21846 89
imp 21847 89
all 21848
imp 21849 89
imp 21850 89
imp 21843 21851
imp 21852 89
imp 21853 89
imp 16344 21854
imp 21855 89
imp 21856 89
imp 3786 21857
imp 21858 89
imp 21859 89
all 21860
imp 21861 89
imp 21862 89
all 21863
imp 21864 89
= 7 1012
imp 21866 89
all 21867
imp 21868 89
+ 1017 5
= 132 21870
imp 21871 89
all 21872
imp 21873 89
imp 21874 89
imp 21869 21875
imp 21876 89
imp 21877 89
all 21878
imp 935 89
all 21880
imp 21881 89
= 282 515
imp 21883 89
all 21884
imp 21885 89
imp 21886 89
imp 504 21887
imp 21888 89
imp 21889 89
all 21890
imp 21891 89
all 21892
spec 532 17 2556
spec 21893 5 21894
spec 21882 289 21895
= 4596 11899
imp 21897 89
all 21898
imp 21899 89
imp 21900 89
all 21901
imp 21902 89
= 4607 16424
imp 21904 89
all 21905
imp 21906 89
imp 21907 89
all 21908
imp 21909 89
imp 21910 89
imp 21903 21911
imp 21912 89
imp 21913 89
imp 16411 21914
imp 21915 89
imp 21916 89
imp 3938 21917
imp 21918 89
imp 21919 89
all 21920
imp 21921 89
imp 21922 89
all 21923
imp 21924 89
= 17062 11890
imp 21926 89
all 21927
imp 21928 89
imp 21929 89
all 21930
imp 21931 89
= 17071 16364
imp 21933 89
all 21934
imp 21935 89
imp 21936 89
all 21937
imp 21938 89
imp 21939 89
imp 21932 21940
imp 21941 89
imp 21942 89
imp 16344 21943
imp 21944 89
imp 21945 89
imp 16858 21946
imp 21947 89
imp 21948 89
all 21949
imp 21950 89
spec 21923 5 2556
spec 21949 1 2556
= 270 230
imp 21954 89
all 21955
imp 21956 89
imp 21957 89
imp 228 21958
imp 21959 89
= 946 272
imp 21961 89
all 21962
imp 21963 89
imp 21964 89
imp 269 21965
imp 21966 89
= 946 307
imp 21968 89
all 21969
imp 21970 89
imp 21971 89
imp 305 21972
imp 21973 89
imp 21974 2398
imp 298 21975
imp 21967 21976
imp 3405 21977
all 21978
all 21979
all 21980
all 21981
all 21982
= 256 3414
imp 21984 89
all 21985
imp 21986 89
+ 3419 254
= 270 21988
imp 21989 89
all 21990
imp 21991 89
imp 21992 89
imp 21987 21993
imp 21994 89
= 262 3429
imp 21996 89
all 21997
imp 21998 89
+ 3434 132
= 17 22000
imp 22001 89
all 22002
imp 22003 89
imp 22004 89
imp 21999 22005
imp 22006 89
imp 22007 89
imp 21995 22008
imp 22009 89
imp 22010 89
imp 21983 22011
imp 22012 89
imp 22013 89
imp 253 22014
imp 22015 89
imp 22016 89
imp 21960 22017
imp 22018 89
imp 22019 89
all 22020
imp 22021 89
imp 22022 89
all 22023
imp 22024 89
imp 22025 89
all 22026
imp 22027 89
spec 3633 254 2556
* 51 289
s 22030
= 222 22031
imp 22032 89
all 22033
imp 22034 89
* 1 22031
+ 22036 51
= 263 22037
imp 22038 89
all 22039
imp 22040 89
imp 22041 89
imp 22035 22042
imp 22043 89
* 255 330
s 22045
= 262 22046
imp 22047 89
all 22048
imp 22049 89
* 1 22046
+ 22051 132
= 348 22052
imp 22053 89
all 22054
imp 22055 89
imp 22056 89
imp 22050 22057
imp 22058 89
* 299 330
s 22060
= 174 22061
imp 22062 89
all 22063
imp 22064 89
* 1 22061
+ 22066 17
= 348 22067
imp 22068 89
all 22069
imp 22070 89
imp 22071 89
imp 22065 22072
imp 22073 89
imp 22074 2754
imp 298 22075
imp 22059 22076
imp 3290 22077
all 22078
all 22079
all 22080
all 22081
all 22082
* 3297 289
s 22084
= 262 22085
imp 22086 89
all 22087
imp 22088 89
* 1 22085
+ 22090 132
= 263 22091
imp 22092 89
all 22093
imp 22094 89
imp 22095 89
imp 22089 22096
imp 22097 89
= 281 3314
imp 22099 89
all 22100
imp 22101 89
+ 3319 117
= 17 22103
imp 22104 89
all 22105
imp 22106 89
imp 22107 89
imp 22102 22108
imp 22109 89
imp 22110 89
imp 22098 22111
imp 22112 89
imp 22113 89
imp 22083 22114
imp 22115 89
imp 22116 89
imp 253 22117
imp 22118 89
imp 22119 89
imp 22044 22120
imp 22121 89
imp 22122 89
all 22123
imp 22124 89
imp 22125 89
all 22126
imp 22127 89
spec 22026 132 2556
* 51 282
s 22130
= 222 22131
imp 22132 89
all 22133
imp 22134 89
* 1 22131
+ 22136 51
= 289 22137
imp 22138 89
all 22139
imp 22140 89
imp 22141 89
imp 22135 22142
imp 22143 89
= 254 246
imp 22145 89
all 22146
imp 22147 89
imp 22148 89
imp 244 22149
imp 22150 89
* 255 344
s 22152
= 262 22153
imp 22154 89
all 22155
imp 22156 89
* 1 22153
+ 22158 132
= 330 22159
imp 22160 89
all 22161
imp 22162 89
imp 22163 89
imp 22157 22164
imp 22165 89
= 1988 291
imp 22167 89
all 22168
imp 22169 89
imp 22170 89
imp 288 22171
imp 22172 89
* 299 344
s 22174
= 174 22175
imp 22176 89
all 22177
imp 22178 89
* 1 22175
+ 22180 17
= 330 22181
imp 22182 89
all 22183
imp 22184 89
imp 22185 89
imp 22179 22186
imp 22187 89
= 1988 322
imp 22189 89
all 22190
imp 22191 89
imp 22192 89
imp 320 22193
imp 22194 89
imp 22195 13452
imp 22188 22196
imp 22173 22197
imp 22166 22198
imp 5372 22199
all 22200
all 22201
all 22202
all 22203
all 22204
* 3352 282
s 22206
= 281 22207
imp 22208 89
all 22209
imp 22210 89
* 1 22207
+ 22212 117
= 289 22213
imp 22214 89
all 22215
imp 22216 89
imp 22217 89
imp 22211 22218
imp 22219 89
= 174 19748
imp 22221 89
all 22222
imp 22223 89
+ 19753 17
= 254 22225
imp 22226 89
all 22227
imp 22228 89
imp 22229 89
imp 22224 22230
imp 22231 89
imp 22232 89
imp 22220 22233
imp 22234 89
imp 22235 89
imp 22205 22236
imp 22237 89
imp 22238 89
imp 22151 22239
imp 22240 89
imp 22241 89
imp 22144 22242
imp 22243 89
imp 22244 89
all 22245
imp 22246 89
spec 22126 117 2556
* 51 254
s 22249
= 222 22250
imp 22251 89
all 22252
imp 22253 89
* 1 22250
+ 22255 51
= 282 22256
imp 22257 89
all 22258
imp 22259 89
imp 22260 89
imp 22254 22261
imp 22262 89
= 238 224
imp 22264 89
all 22265
imp 22266 89
+ 229 0
= 132 22268
imp 22269 89
all 22270
imp 22271 89
imp 22272 89
imp 22267 22273
imp 22274 89
* 255 1988
s 22276
= 262 22277
imp 22278 89
all 22279
imp 22280 89
* 1 22277
+ 22282 132
= 344 22283
imp 22284 89
all 22285
imp 22286 89
imp 22287 89
imp 22281 22288
imp 22289 89
= 281 265
imp 22291 89
all 22292
imp 22293 89
+ 271 117
= 270 22295
imp 22296 89
all 22297
imp 22298 89
imp 22299 89
imp 22294 22300
imp 22301 89
* 299 1988
s 22303
= 174 22304
imp 22305 89
all 22306
imp 22307 89
* 1 22304
+ 22309 17
= 344 22310
imp 22311 89
all 22312
imp 22313 89
imp 22314 89
imp 22308 22315
imp 22316 89
= 7 301
imp 22318 89
all 22319
imp 22320 89
+ 306 5
= 270 22322
imp 22323 89
all 22324
imp 22325 89
imp 22326 89
imp 22321 22327
imp 22328 89
imp 22329 997
imp 22317 22330
imp 22302 22331
imp 22290 22332
imp 950 22333
all 22334
all 22335
all 22336
all 22337
all 22338
* 1010 254
s 22340
= 174 22341
imp 22342 89
all 22343
imp 22344 89
* 1 22341
+ 22346 17
= 282 22347
imp 22348 89
all 22349
imp 22350 89
imp 22351 89
imp 22345 22352
imp 22353 89
imp 22354 21878
imp 22355 89
imp 22356 89
imp 22339 22357
imp 22358 89
imp 22359 89
imp 22275 22360
imp 22361 89
imp 22362 89
imp 22263 22363
imp 22364 89
spec 22245 17 2556
mp 22263 2556 2556
mp 22275 2556 2556
= 1120 3836
imp 22369 89
all 22370
imp 22371 89
* 1119 344
s 22373
= 256 22374
imp 22375 89
all 22376
imp 22377 89
* 1 22374
+ 22379 254
= 330 22380
imp 22381 89
all 22382
imp 22383 89
imp 22384 89
imp 22378 22385
imp 22386 89
* 1119 270
s 22388
= 262 22389
imp 22390 89
all 22391
imp 22392 89
* 1 22389
+ 22394 132
= 1988 22395
imp 22396 89
all 22397
imp 22398 89
imp 22399 89
imp 22393 22400
imp 22401 89
* 13640 344
s 22403
= 281 22404
imp 22405 89
all 22406
imp 22407 89
* 1 22404
+ 22409 117
= 330 22410
imp 22411 89
all 22412
imp 22413 89
imp 22414 89
imp 22408 22415
imp 22416 89
* 13640 270
s 22418
= 7 22419
imp 22420 89
all 22421
imp 22422 89
* 1 22419
+ 22424 5
= 1988 22425
imp 22426 89
all 22427
imp 22428 89
imp 22429 89
imp 22423 22430
imp 22431 89
imp 5201 13426
imp 22433 89
* 5923 254
+ 6828 22435
+ 22436 5205
= 22437 5217
imp 22438 89
all 22439
imp 22440 89
imp 22441 89
all 22442
imp 22443 89
+ 6732 2736
+ 22445 5205
= 22446 6843
imp 22447 89
all 22448
imp 22449 89
imp 22450 89
all 22451
imp 22452 89
imp 22453 89
imp 22444 22454
imp 22455 89
imp 22456 89
imp 22434 22457
imp 22458 89
imp 22432 22459
imp 22417 22460
imp 22402 22461
imp 22387 22462
imp 22372 22463
= 1027 4632
imp 22465 89
all 22466
imp 22467 89
* 1026 330
s 22469
= 1120 22470
imp 22471 89
all 22472
imp 22473 89
* 1 22470
+ 22475 282
= 348 22476
imp 22477 89
all 22478
imp 22479 89
imp 22480 89
imp 22474 22481
imp 22482 89
* 1026 1988
s 22484
= 256 22485
imp 22486 89
all 22487
imp 22488 89
* 1 22485
+ 22490 254
= 344 22491
imp 22492 89
all 22493
imp 22494 89
imp 22495 89
imp 22489 22496
imp 22497 89
* 1357 330
s 22499
= 174 22500
imp 22501 89
all 22502
imp 22503 89
* 1 22500
+ 22505 17
= 348 22506
imp 22507 89
all 22508
imp 22509 89
imp 22510 89
imp 22504 22511
imp 22512 89
* 1357 1988
s 22514
= 7 22515
imp 22516 89
all 22517
imp 22518 89
* 1 22515
+ 22520 5
= 344 22521
imp 22522 89
all 22523
imp 22524 89
imp 22525 89
imp 22519 22526
imp 22527 89
* 2722 282
+ 7187 22529
+ 22530 2725
= 22531 2728
imp 22532 89
all 22533
imp 22534 89
imp 22535 89
all 22536
imp 22537 89
+ 6814 7198
+ 22539 2725
= 22540 2740
imp 22541 89
all 22542
imp 22543 89
imp 22544 89
all 22545
imp 22546 89
imp 22547 89
imp 22538 22548
imp 22549 89
imp 22550 89
imp 2721 22551
imp 22552 89
imp 22528 22553
imp 22513 22554
imp 22498 22555
imp 22483 22556
imp 22468 22557
all 22558
= 1009 8093
imp 22560 89
all 22561
imp 22562 89
* 1008 348
s 22564
= 1027 22565
imp 22566 89
all 22567
imp 22568 89
* 1 22565
+ 22570 289
= 946 22571
imp 22572 89
all 22573
imp 22574 89
imp 22575 89
imp 22569 22576
imp 22577 89
* 1008 344
s 22579
= 281 22580
imp 22581 89
all 22582
imp 22583 89
* 1 22580
+ 22585 117
= 330 22586
imp 22587 89
all 22588
imp 22589 89
imp 22590 89
imp 22584 22591
imp 22592 89
* 19444 348
s 22594
= 174 22595
imp 22596 89
all 22597
imp 22598 89
* 1 22595
+ 22600 17
= 946 22601
imp 22602 89
all 22603
imp 22604 89
imp 22605 89
imp 22599 22606
imp 22607 89
* 19444 344
s 22609
= 7 22610
imp 22611 89
all 22612
imp 22613 89
* 1 22610
+ 22615 5
= 330 22616
imp 22617 89
all 22618
imp 22619 89
imp 22620 89
imp 22614 22621
imp 22622 89
+ 7231 2366
+ 22624 2369
= 22625 2372
imp 22626 89
all 22627
imp 22628 89
imp 22629 89
all 22630
imp 22631 89
+ 6922 2381
+ 22633 2369
= 22634 2384
imp 22635 89
all 22636
imp 22637 89
imp 22638 89
all 22639
imp 22640 89
imp 22641 89
imp 22632 22642
imp 22643 89
imp 22644 89
imp 2362 22645
imp 22646 89
imp 22623 22647
imp 22608 22648
imp 22593 22649
imp 22578 22650
imp 22563 22651
all 22652
all 22653
= 2948 15967
imp 22655 89
all 22656
imp 22657 89
* 1010 946
s 22659
= 262 22660
imp 22661 89
all 22662
imp 22663 89
* 1 22660
+ 22665 132
= 1202 22666
imp 22667 89
all 22668
imp 22669 89
imp 22670 89
imp 22664 22671
imp 22672 89
* 1010 330
s 22674
= 281 22675
imp 22676 89
all 22677
imp 22678 89
* 1 22675
+ 22680 117
= 348 22681
imp 22682 89
all 22683
imp 22684 89
imp 22685 89
imp 22679 22686
imp 22687 89
* 1121 946
s 22689
= 174 22690
imp 22691 89
all 22692
imp 22693 89
* 1 22690
+ 22695 17
= 1202 22696
imp 22697 89
all 22698
imp 22699 89
imp 22700 89
imp 22694 22701
imp 22702 89
* 1121 330
s 22704
= 7 22705
imp 22706 89
all 22707
imp 22708 89
* 1 22705
+ 22710 5
= 348 22711
imp 22712 89
all 22713
imp 22714 89
imp 22715 89
imp 22709 22716
imp 22717 89
imp 22718 3031
imp 22703 22719
imp 22688 22720
imp 22673 22721
imp 22658 22722
all 22723
all 22724
all 22725
s 2364
= 256 22727
imp 22728 89
all 22729
imp 22730 89
* 255 1202
s 22732
= 262 22733
imp 22734 89
all 22735
imp 22736 89
* 1 22733
+ 22738 132
= 964 22739
imp 22740 89
all 22741
imp 22742 89
imp 22743 89
imp 22737 22744
imp 22745 89
* 255 348
s 22747
= 281 22748
imp 22749 89
all 22750
imp 22751 89
* 1 22748
+ 22753 117
= 946 22754
imp 22755 89
all 22756
imp 22757 89
imp 22758 89
imp 22752 22759
imp 22760 89
* 299 1202
s 22762
= 174 22763
imp 22764 89
all 22765
imp 22766 89
* 1 22763
+ 22768 17
= 964 22769
imp 22770 89
all 22771
imp 22772 89
imp 22773 89
imp 22767 22774
imp 22775 89
* 299 348
s 22777
= 7 22778
imp 22779 89
all 22780
imp 22781 89
* 1 22778
+ 22783 5
= 946 22784
imp 22785 89
all 22786
imp 22787 89
imp 22788 89
imp 22782 22789
imp 22790 89
imp 22791 3673
imp 22776 22792
imp 22761 22793
imp 22746 22794
imp 22731 22795
all 22796
all 22797
all 22798
all 22799
spec 22800 132 2556
spec 22726 117 22801
spec 22654 17 22802
spec 22559 5 22803
spec 22464 1 22804
+ 946 1
= 22806 1108
imp 22807 89
all 22808
imp 22809 89
+ 1202 1
= 22811 5
imp 22812 89
all 22813
imp 22814 89
= 1120 5
imp 22816 89
all 22817
imp 22818 89
imp 22815 22819
imp 5368 22820
= 1027 17
imp 22822 89
all 22823
imp 22824 89
= 1027 5
imp 22826 89
all 22827
imp 22828 89
imp 113 22829
imp 22825 22830
all 22831
spec 130 261 2556
spec 22832 348 22833
spec 22821 3533 22834
mp 950 22835 2556
spec 107 348 2556
mp 22810 22836 22837
mp 1112 22805 22838
mp 22290 22839 2556
mp 22302 22840 2556
mp 22317 22841 2556
mp 22329 22842 2556
intro 22843
intro 22844
intro 22845
intro 22846
intro 22847
gen 22848
gen 22849
gen 22850
gen 22851
gen 22852
mp 22339 2556 22853
mp 22354 2556 2556
mp 21877 22855 2556
intro 22856
mp 22356 22854 22857
intro 22858
mp 22359 22368 22859
intro 22860
mp 22362 22367 22861
intro 22862
mp 22365 22366 22863
intro 22864
mp 22247 22248 22865
intro 22866
mp 22128 22129 22867
intro 22868
mp 22028 22029 22869
intro 22870
mp 3635 2556 22871
= 1027 1123
imp 22873 89
all 22874
imp 22875 89
+ 1128 289
= 132 22877
imp 22878 89
all 22879
imp 22880 89
imp 22881 89
imp 22876 22882
imp 22883 89
* 1121 254
s 22885
= 1009 22886
imp 22887 89
all 22888
imp 22889 89
* 1 22886
+ 22891 263
= 282 22892
imp 22893 89
all 22894
imp 22895 89
imp 22896 89
imp 22890 22897
imp 22898 89
= 2948 1010
imp 22900 89
all 22901
imp 22902 89
= 3353 3352
imp 22904 89
all 22905
imp 22906 89
* 3352 132
s 22908
= 174 22909
imp 22910 89
all 22911
imp 22912 89
* 1 22909
+ 22914 17
= 254 22915
imp 22916 89
all 22917
imp 22918 89
imp 22919 89
imp 22913 22920
imp 22921 89
* 4486 282
s 22923
= 2948 22924
imp 22925 89
all 22926
imp 22927 89
* 1 22924
+ 22929 270
= 289 22930
imp 22931 89
all 22932
imp 22933 89
imp 22934 89
imp 22928 22935
imp 22936 89
* 4486 132
s 22938
= 7 22939
imp 22940 89
all 22941
imp 22942 89
* 1 22939
+ 22944 5
= 254 22945
imp 22946 89
all 22947
imp 22948 89
imp 22949 89
imp 22943 22950
imp 22951 89
imp 16337 16349
imp 22953 89
+ 2295 10691
+ 22955 2230
= 22956 11890
imp 22957 89
all 22958
imp 22959 89
imp 22960 89
all 22961
imp 22962 89
+ 361 4440
+ 22964 2230
= 22965 2298
imp 22966 89
all 22967
imp 22968 89
imp 22969 89
all 22970
imp 22971 89
imp 22972 89
imp 22963 22973
imp 22974 89
imp 22975 89
imp 22954 22976
imp 22977 89
imp 22952 22978
imp 22937 22979
imp 22922 22980
imp 22220 22981
imp 22907 22982
= 3412 3297
imp 22984 89
all 22985
imp 22986 89
* 3297 254
s 22988
= 281 22989
imp 22990 89
all 22991
imp 22992 89
* 1 22989
+ 22994 117
= 282 22995
imp 22996 89
all 22997
imp 22998 89
imp 22999 89
imp 22993 23000
imp 23001 89
* 4643 289
s 23003
= 174 23004
imp 23005 89
all 23006
imp 23007 89
* 1 23004
+ 23009 17
= 263 23010
imp 23011 89
all 23012
imp 23013 89
imp 23014 89
imp 23008 23015
imp 23016 89
* 4643 254
s 23018
= 7 23019
imp 23020 89
all 23021
imp 23022 89
* 1 23019
+ 23024 5
= 282 23025
imp 23026 89
all 23027
imp 23028 89
imp 23029 89
imp 23023 23030
imp 23031 89
imp 23032 1231
imp 23017 23033
imp 23002 23034
imp 22098 23035
imp 22987 23036
all 23037
= 3532 1299
imp 23039 89
all 23040
imp 23041 89
* 1299 263
s 23043
= 256 23044
imp 23045 89
all 23046
imp 23047 89
* 1 23044
+ 23049 254
= 270 23050
imp 23051 89
all 23052
imp 23053 89
imp 23054 89
imp 23048 23055
imp 23056 89
* 1299 282
s 23058
= 281 23059
imp 23060 89
all 23061
imp 23062 89
* 1 23059
+ 23064 117
= 289 23065
imp 23066 89
all 23067
imp 23068 89
imp 23069 89
imp 23063 23070
imp 23071 89
* 15883 263
s 23073
= 174 23074
imp 23075 89
all 23076
imp 23077 89
* 1 23074
+ 23079 17
= 270 23080
imp 23081 89
all 23082
imp 23083 89
imp 23084 89
imp 23078 23085
imp 23086 89
* 15883 282
s 23088
= 7 23089
imp 23090 89
all 23091
imp 23092 89
* 1 23089
+ 23094 5
= 289 23095
imp 23096 89
all 23097
imp 23098 89
imp 23099 89
imp 23093 23100
imp 23101 89
+ 6629 1317
+ 23103 1319
= 23104 1322
imp 23105 89
all 23106
imp 23107 89
imp 23108 89
all 23109
imp 23110 89
+ 6705 1330
+ 23112 1319
= 23113 1333
imp 23114 89
all 23115
imp 23116 89
imp 23117 89
all 23118
imp 23119 89
imp 23120 89
imp 23111 23121
imp 23122 89
imp 23123 89
imp 1314 23124
imp 23125 89
imp 23102 23126
imp 23087 23127
imp 23072 23128
imp 23057 23129
imp 23042 23130
all 23131
all 23132
= 3684 3533
imp 23134 89
all 23135
imp 23136 89
* 3533 270
s 23138
= 262 23139
imp 23140 89
all 23141
imp 23142 89
* 1 23139
+ 23144 132
= 1988 23145
imp 23146 89
all 23147
imp 23148 89
imp 23149 89
imp 23143 23150
imp 23151 89
* 3533 289
s 23153
= 281 23154
imp 23155 89
all 23156
imp 23157 89
* 1 23154
+ 23159 117
= 263 23160
imp 23161 89
all 23162
imp 23163 89
imp 23164 89
imp 23158 23165
imp 23166 89
* 15978 270
s 23168
= 174 23169
imp 23170 89
all 23171
imp 23172 89
* 1 23169
+ 23174 17
= 1988 23175
imp 23176 89
all 23177
imp 23178 89
imp 23179 89
imp 23173 23180
imp 23181 89
* 15978 289
s 23183
= 7 23184
imp 23185 89
all 23186
imp 23187 89
* 1 23184
+ 23189 5
= 263 23190
imp 23191 89
all 23192
imp 23193 89
imp 23194 89
imp 23188 23195
imp 23196 89
imp 23197 13565
imp 23182 23198
imp 23167 23199
imp 23152 23200
imp 23137 23201
all 23202
all 23203
all 23204
imp 1112 22333
all 23206
all 23207
all 23208
all 23209
spec 23210 263 2556
spec 23205 5 23211
spec 23133 1 23212
spec 23038 289 23213
spec 22983 282 23214
spec 97 1008 2556
mp 22903 23215 23216
mp 22354 23217 2556
mp 21877 23218 2556
mp 22899 23219 2556
mp 22884 23220 2556
mp 21780 22872 23221
intro 23222
mp 21783 21953 23223
intro 23224
mp 21951 21952 23225
intro 23226
mp 21925 2556 23227
intro 23228
gen 23229
mp 21879 21896 23230
intro 23231
dne 23232
mp 21865 2556 23233
intro 23234
gen 23235
mp 21806 21836 23236
intro 23237
dne 23238
intro 23239
mp 1387 2556 2556
intro 23241
intro 23242
mp 1389 2556 23243
intro 23244
dne 23245
mp 1387 23240 23246
intro 23247
mp 1372 2556 2556
intro 23249
intro 23250
mp 1389 2556 23251
intro 23252
dne 23253
mp 1372 23248 23254
intro 23255
mp 1390 2556 2556
intro 23257
intro 23258
mp 1392 2556 23259
intro 23260
dne 23261
mp 1390 23256 23262
intro 23263
mp 1356 2556 2556
intro 23265
intro 23266
mp 1392 2556 23267
intro 23268
dne 23269
mp 1356 23264 23270
intro 23271
mp 1393 2556 2556
intro 23273
intro 23274
mp 1395 2556 23275
intro 23276
dne 23277
mp 1393 23272 23278
intro 23279
mp 253 2556 2556
intro 23281
intro 23282
mp 1395 2556 23283
intro 23284
dne 23285
mp 253 23280 23286
intro 23287
mp 1396 2556 2556
intro 23289
intro 23290
mp 1398 2556 23291
intro 23292
dne 23293
mp 1396 23288 23294
intro 23295
mp 237 2556 2556
intro 23297
intro 23298
mp 1398 2556 23299
intro 23300
dne 23301
mp 237 23296 23302
intro 23303
mp 1399 23304 2556
mp 21789 2556 23305
intro 23306
gen 23307
mp 1401 2556 23308
intro 23309
dne 23310
mp 21760 2556 23311
intro 23312
gen 23313
mp 1404 2556 23314
intro 23315
dne 23316
mp 21731 2556 23317
intro 23318
gen 23319
mp 1407 2556 23320
intro 23321
dne 23322
mp 21730 2556 23323
intro 23324
gen 23325
mp 1410 2556 23326
intro 23327
dne 23328
intro 23329
gen 23330
gen 23331
gen 23332
gen 23333
gen 23334
gen 23335
mp 1516 21674 23336
intro 23337
imp 1551 89
imp 14461 23339
imp 23340 89
imp 2941 89
imp 20639 89
imp 2984 23343
imp 23344 89
= 254 51
imp 20667 89
imp 23346 23347
imp 23348 89
* 51 132
s 23350
= 1027 23351
imp 23352 89
all 23353
imp 23354 89
* 1 23351
+ 23356 289
= 254 23357
imp 23358 89
all 23359
imp 23360 89
imp 23361 89
imp 23355 23362
imp 23363 89
= 7 23351
imp 23365 89
all 23366
imp 23367 89
+ 23356 5
= 254 23369
imp 23370 89
all 23371
imp 23372 89
imp 23373 89
imp 23368 23374
imp 23375 89
imp 23376 3637
imp 23364 23377
= 174 22250
imp 23379 89
all 23380
imp 23381 89
+ 22255 17
= 282 23383
imp 23384 89
all 23385
imp 23386 89
imp 23387 89
imp 23382 23388
imp 23389 89
= 7 22250
imp 23391 89
all 23392
imp 23393 89
+ 22255 5
= 282 23395
imp 23396 89
all 23397
imp 23398 89
imp 23399 89
imp 23394 23400
imp 23401 89
imp 23402 109
imp 23390 23403
all 23404
* 280 282
s 23406
= 174 23407
imp 23408 89
all 23409
imp 23410 89
* 1 23407
+ 23412 17
= 289 23413
imp 23414 89
all 23415
imp 23416 89
imp 23417 89
imp 23411 23418
imp 23419 89
= 7 23407
imp 23421 89
all 23422
imp 23423 89
+ 23412 5
= 289 23425
imp 23426 89
all 23427
imp 23428 89
imp 23429 89
imp 23424 23430
imp 23431 89
imp 23432 109
imp 23420 23433
all 23434
all 23435
= 263 658
imp 23437 89
all 23438
imp 23439 89
imp 23440 89
imp 656 23441
imp 23442 89
= 263 808
imp 23444 89
all 23445
imp 23446 89
imp 23447 89
imp 807 23448
imp 23449 89
imp 23450 109
imp 23443 23451
all 23452
all 23453
all 23454
spec 821 117 2556
spec 23455 17 23456
spec 23436 0 23457
spec 23405 254 23458
spec 23378 51 23459
mp 1253 23460 2556
mp 237 23461 2556
mp 23346 2556 23462
* 51 17
s 23464
= 1120 23465
imp 23466 89
all 23467
imp 23468 89
* 1 23465
+ 23470 282
= 117 23471
imp 23472 89
all 23473
imp 23474 89
imp 23475 89
imp 23469 23476
imp 23477 89
= 7 23465
imp 23479 89
all 23480
imp 23481 89
+ 23470 5
= 117 23483
imp 23484 89
all 23485
imp 23486 89
imp 23487 89
imp 23482 23488
imp 23489 89
imp 23490 3516
imp 23478 23491
= 174 224
imp 23493 89
all 23494
imp 23495 89
+ 229 17
= 132 23497
imp 23498 89
all 23499
imp 23500 89
imp 23501 89
imp 23496 23502
imp 23503 89
= 7 224
imp 23505 89
all 23506
imp 23507 89
+ 229 5
= 132 23509
imp 23510 89
all 23511
imp 23512 89
imp 23513 89
imp 23508 23514
imp 23515 89
imp 23516 109
imp 23504 23517
all 23518
= 282 658
imp 23520 89
all 23521
imp 23522 89
imp 23523 89
imp 656 23524
imp 23525 89
= 282 808
imp 23527 89
all 23528
imp 23529 89
imp 23530 89
imp 807 23531
imp 23532 89
imp 23533 109
imp 23526 23534
all 23535
all 23536
all 23537
spec 821 5 2556
spec 23538 1 23539
spec 819 0 23540
spec 23519 132 23541
spec 23492 0 23542
mp 1265 23543 2556
mp 253 23544 2556
mp 20667 23463 23545
intro 23546
intro 23547
mp 1265 2556 2556
intro 23549
intro 23550
mp 1267 2556 23551
intro 23552
dne 23553
mp 1265 23548 23554
intro 23555
mp 1253 2556 2556
intro 23557
intro 23558
mp 1267 2556 23559
intro 23560
dne 23561
mp 1253 23556 23562
intro 23563
mp 1268 2556 2556
intro 23565
intro 23566
mp 1270 2556 23567
intro 23568
dne 23569
mp 1268 23564 23570
intro 23571
mp 1241 2556 2556
intro 23573
intro 23574
mp 1270 2556 23575
intro 23576
dne 23577
mp 1241 23572 23578
intro 23579
mp 1271 2556 2556
intro 23581
intro 23582
mp 1273 2556 23583
intro 23584
dne 23585
mp 1271 23580 23586
intro 23587
mp 1273 2556 23283
intro 23589
dne 23590
mp 253 23588 23591
intro 23592
mp 1274 2556 2556
intro 23594
intro 23595
mp 1276 2556 23596
intro 23597
dne 23598
mp 1274 23593 23599
intro 23600
mp 1276 2556 23299
intro 23602
dne 23603
mp 237 23601 23604
intro 23605
mp 1277 23606 2556
mp 23349 2556 23607
intro 23608
gen 23609
mp 1279 2556 23610
intro 23611
dne 23612
mp 23345 2556 23613
intro 23614
gen 23615
mp 1282 2556 23616
intro 23617
dne 23618
mp 23342 2556 23619
intro 23620
gen 23621
mp 1285 2556 23622
intro 23623
dne 23624
mp 23341 2556 23625
intro 23626
gen 23627
mp 1288 2556 23628
intro 23629
dne 23630
intro 23631
gen 23632
gen 23633
gen 23634
gen 23635
gen 23636
mp 1298 23338 23637
intro 23638
= 1120 4503
imp 23640 89
all 23641
imp 23642 89
+ 4508 282
= 17 23644
imp 23645 89
all 23646
imp 23647 89
imp 23648 89
imp 23643 23649
imp 23650 89
imp 23651 89
imp 14751 23652
imp 23653 89
imp 23654 89
imp 14739 23655
imp 23656 89
imp 23657 89
imp 253 23658
imp 23659 89
imp 23660 89
imp 237 23661
imp 23662 89
imp 23663 89
all 23664
imp 23665 89
imp 23666 89
all 23667
imp 23668 89
imp 23669 89
all 23670
imp 23671 89
imp 23672 89
all 23673
imp 23674 89
= 1009 15900
imp 23676 89
all 23677
imp 23678 89
+ 15905 263
= 17 23680
imp 23681 89
all 23682
imp 23683 89
imp 23684 89
imp 23679 23685
imp 23686 89
imp 23687 89
imp 15898 23688
imp 23689 89
imp 23690 89
imp 15882 23691
imp 23692 89
imp 23693 89
imp 253 23694
imp 23695 89
imp 23696 89
imp 237 23697
imp 23698 89
imp 23699 89
all 23700
imp 23701 89
imp 23702 89
all 23703
imp 23704 89
imp 23705 89
all 23706
imp 23707 89
imp 23708 89
all 23709
imp 23710 89
= 3353 15980
imp 23712 89
all 23713
imp 23714 89
+ 15985 1988
= 132 23716
imp 23717 89
all 23718
imp 23719 89
imp 23720 89
imp 23715 23721
imp 23722 89
= 2948 15995
imp 23724 89
all 23725
imp 23726 89
+ 16000 270
= 17 23728
imp 23729 89
all 23730
imp 23731 89
imp 23732 89
imp 23727 23733
imp 23734 89
imp 23735 89
imp 23723 23736
imp 23737 89
imp 23738 89
imp 15977 23739
imp 23740 89
imp 23741 89
imp 253 23742
imp 23743 89
imp 23744 89
imp 237 23745
imp 23746 89
imp 23747 89
all 23748
imp 23749 89
imp 23750 89
all 23751
imp 23752 89
imp 23753 89
all 23754
imp 23755 89
imp 23756 89
all 23757
imp 23758 89
= 1009 4660
imp 23760 89
all 23761
imp 23762 89
+ 4665 263
= 17 23764
imp 23765 89
all 23766
imp 23767 89
imp 23768 89
imp 23763 23769
imp 23770 89
= 174 3533
imp 23772 89
all 23773
imp 23774 89
imp 23775 889
all 23776
all 23777
imp 23778 89
imp 23771 23779
imp 23780 89
imp 23781 89
all 23782
imp 23783 89
imp 23784 89
all 23785
= 281 15900
imp 23787 89
all 23788
imp 23789 89
+ 15905 117
= 17 23791
imp 23792 89
all 23793
imp 23794 89
imp 23795 89
imp 23790 23796
imp 23797 89
= 174 1108
imp 23799 89
all 23800
imp 23801 89
imp 920 522
imp 23802 23803
all 23804
all 23805
imp 23806 89
imp 23798 23807
imp 23808 89
imp 23809 89
all 23810
imp 23811 89
imp 23812 89
all 23813
imp 23814 89
* 173 270
s 23816
= 7 23817
imp 23818 89
all 23819
imp 23820 89
* 1 23817
+ 23822 5
= 1988 23823
imp 23824 89
all 23825
imp 23826 89
imp 23827 89
imp 23821 23828
imp 23829 89
imp 23830 522
imp 873 23831
all 23832
all 23833
imp 23834 89
imp 869 23835
imp 23836 89
imp 23837 89
all 23838
imp 23839 89
imp 23840 89
all 23841
imp 23842 89
all 23843
= 344 881
imp 23845 89
all 23846
imp 23847 89
imp 23848 89
imp 879 23849
imp 23850 89
imp 23851 522
imp 873 23852
all 23853
all 23854
imp 23855 89
imp 869 23856
imp 23857 89
imp 23858 89
all 23859
imp 23860 89
imp 23861 89
all 23862
imp 23863 89
all 23864
all 23865
spec 904 117 2556
spec 23866 17 23867
spec 23844 1008 23868
spec 23815 254 23869
imp 22731 3677
all 23871
all 23872
all 23873
all 23874
all 23875
s 1108
* 23877 117
s 23878
= 3412 23879
imp 23880 89
all 23881
imp 23882 89
* 1 23879
+ 23884 344
= 132 23885
imp 23886 89
all 23887
imp 23888 89
imp 23889 89
imp 23883 23890
imp 23891 89
* 23877 5
s 23893
= 3353 23894
imp 23895 89
all 23896
imp 23897 89
* 1 23894
+ 23899 1988
= 17 23900
imp 23901 89
all 23902
imp 23903 89
imp 23904 89
imp 23898 23905
imp 23906 89
imp 23907 89
imp 23892 23908
imp 23909 89
imp 23910 89
imp 23876 23911
imp 23912 89
imp 23913 89
imp 253 23914
imp 23915 89
imp 23916 89
imp 237 23917
imp 23918 89
imp 23919 89
all 23920
imp 23921 89
imp 23922 89
all 23923
imp 23924 89
imp 23925 89
all 23926
imp 23927 89
imp 23928 89
all 23929
imp 23930 89
s 2351
= 256 23932
imp 23933 89
all 23934
imp 23935 89
imp 23936 3829
all 23937
all 23938
all 23939
all 23940
all 23941
s 3836
* 23943 117
s 23944
= 3532 23945
imp 23946 89
all 23947
imp 23948 89
* 1 23945
+ 23950 330
= 132 23951
imp 23952 89
all 23953
imp 23954 89
imp 23955 89
imp 23949 23956
imp 23957 89
* 23943 5
s 23959
= 3412 23960
imp 23961 89
all 23962
imp 23963 89
* 1 23960
+ 23965 344
= 17 23966
imp 23967 89
all 23968
imp 23969 89
imp 23970 89
imp 23964 23971
imp 23972 89
imp 23973 89
imp 23958 23974
imp 23975 89
imp 23976 89
imp 23942 23977
imp 23978 89
imp 23979 89
imp 253 23980
imp 23981 89
imp 23982 89
imp 237 23983
imp 23984 89
imp 23985 89
all 23986
imp 23987 89
imp 23988 89
all 23989
imp 23990 89
imp 23991 89
all 23992
imp 23993 89
imp 23994 89
all 23995
imp 23996 89
= 174 3836
imp 23998 89
all 23999
imp 24000 89
imp 24001 889
all 24002
all 24003
imp 24004 89
imp 23735 24005
imp 24006 89
imp 24007 89
all 24008
imp 24009 89
imp 24010 89
all 24011
= 281 23894
imp 24013 89
all 24014
imp 24015 89
+ 23899 117
= 17 24017
imp 24018 89
all 24019
imp 24020 89
imp 24021 89
imp 24016 24022
imp 24023 89
= 174 4632
imp 24025 89
all 24026
imp 24027 89
imp 24028 23803
all 24029
all 24030
imp 24031 89
imp 24024 24032
imp 24033 89
imp 24034 89
all 24035
imp 24036 89
imp 24037 89
all 24038
imp 24039 89
spec 23844 3352 23868
spec 24040 282 24041
s 2368
= 256 24043
imp 24044 89
all 24045
imp 24046 89
imp 24047 3991
all 24048
all 24049
all 24050
all 24051
all 24052
s 4632
* 24054 117
s 24055
= 3684 24056
imp 24057 89
all 24058
imp 24059 89
* 1 24056
+ 24061 348
= 132 24062
imp 24063 89
all 24064
imp 24065 89
imp 24066 89
imp 24060 24067
imp 24068 89
* 24054 5
s 24070
= 3532 24071
imp 24072 89
all 24073
imp 24074 89
* 1 24071
+ 24076 330
= 17 24077
imp 24078 89
all 24079
imp 24080 89
imp 24081 89
imp 24075 24082
imp 24083 89
imp 24084 89
imp 24069 24085
imp 24086 89
imp 24087 89
imp 24053 24088
imp 24089 89
imp 24090 89
imp 253 24091
imp 24092 89
imp 24093 89
imp 237 24094
imp 24095 89
imp 24096 89
all 24097
imp 24098 89
imp 24099 89
all 24100
imp 24101 89
imp 24102 89
all 24103
imp 24104 89
imp 24105 89
all 24106
imp 24107 89
s 3003
= 256 24109
imp 24110 89
all 24111
imp 24112 89
imp 24113 4830
all 24114
all 24115
all 24116
all 24117
all 24118
+ 1108 1
s 8093
* 24121 117
s 24122
= 24120 24123
imp 24124 89
all 24125
imp 24126 89
* 1 24123
+ 24128 946
= 132 24129
imp 24130 89
all 24131
imp 24132 89
imp 24133 89
imp 24127 24134
imp 24135 89
* 24121 5
s 24137
= 3684 24138
imp 24139 89
all 24140
imp 24141 89
* 1 24138
+ 24143 348
= 17 24144
imp 24145 89
all 24146
imp 24147 89
imp 24148 89
imp 24142 24149
imp 24150 89
imp 24151 89
imp 24136 24152
imp 24153 89
imp 24154 89
imp 24119 24155
imp 24156 89
imp 24157 89
imp 253 24158
imp 24159 89
imp 24160 89
imp 237 24161
imp 24162 89
imp 24163 89
all 24164
imp 24165 89
imp 24166 89
all 24167
imp 24168 89
imp 24169 89
all 24170
imp 24171 89
imp 24172 89
all 24173
imp 24174 89
= 289 230
imp 24176 89
all 24177
imp 24178 89
imp 24179 89
imp 228 24180
imp 24181 89
= 330 272
imp 24183 89
all 24184
imp 24185 89
imp 24186 89
imp 269 24187
imp 24188 89
= 330 307
imp 24190 89
all 24191
imp 24192 89
imp 24193 89
imp 305 24194
imp 24195 89
imp 24196 3988
imp 298 24197
imp 24189 24198
imp 24047 24199
all 24200
all 24201
all 24202
all 24203
all 24204
= 289 24062
imp 24206 89
all 24207
imp 24208 89
imp 24209 89
imp 24060 24210
imp 24211 89
imp 24212 24085
imp 24213 89
imp 24214 89
imp 24205 24215
imp 24216 89
imp 24217 89
imp 253 24218
imp 24219 89
imp 24220 89
imp 24182 24221
imp 24222 89
imp 24223 89
all 24224
imp 24225 89
imp 24226 89
all 24227
imp 24228 89
imp 24229 89
all 24230
imp 24231 89
spec 24173 117 2556
imp 22317 3826
imp 298 24234
imp 22290 24235
imp 23936 24236
all 24237
all 24238
all 24239
all 24240
all 24241
* 23943 254
s 24243
= 3532 24244
imp 24245 89
all 24246
imp 24247 89
* 1 24244
+ 24249 330
= 282 24250
imp 24251 89
all 24252
imp 24253 89
imp 24254 89
imp 24248 24255
imp 24256 89
imp 24257 23974
imp 24258 89
imp 24259 89
imp 24242 24260
imp 24261 89
imp 24262 89
imp 253 24263
imp 24264 89
imp 24265 89
imp 22263 24266
imp 24267 89
imp 24268 89
all 24269
imp 24270 89
imp 24271 89
all 24272
imp 24273 89
spec 24230 17 2556
= 222 23351
imp 24276 89
all 24277
imp 24278 89
+ 23356 51
= 254 24280
imp 24281 89
all 24282
imp 24283 89
imp 24284 89
imp 24279 24285
imp 24286 89
= 117 246
imp 24288 89
all 24289
imp 24290 89
imp 24291 89
imp 244 24292
imp 24293 89
* 255 270
s 24295
= 262 24296
imp 24297 89
all 24298
imp 24299 89
* 1 24296
+ 24301 132
= 1988 24302
imp 24303 89
all 24304
imp 24305 89
imp 24306 89
imp 24300 24307
imp 24308 89
= 263 291
imp 24310 89
all 24311
imp 24312 89
imp 24313 89
imp 288 24314
imp 24315 89
* 299 270
s 24317
= 174 24318
imp 24319 89
all 24320
imp 24321 89
* 1 24318
+ 24323 17
= 1988 24324
imp 24325 89
all 24326
imp 24327 89
imp 24328 89
imp 24322 24329
imp 24330 89
= 263 322
imp 24332 89
all 24333
imp 24334 89
imp 24335 89
imp 320 24336
imp 24337 89
imp 24338 3673
imp 24331 24339
imp 24316 24340
imp 24309 24341
imp 22731 24342
all 24343
all 24344
all 24345
all 24346
all 24347
* 23877 132
s 24349
= 3412 24350
imp 24351 89
all 24352
imp 24353 89
* 1 24350
+ 24355 344
= 254 24356
imp 24357 89
all 24358
imp 24359 89
imp 24360 89
imp 24354 24361
imp 24362 89
= 117 23900
imp 24364 89
all 24365
imp 24366 89
imp 24367 89
imp 23898 24368
imp 24369 89
imp 24370 89
imp 24363 24371
imp 24372 89
imp 24373 89
imp 24348 24374
imp 24375 89
imp 24376 89
imp 24294 24377
imp 24378 89
imp 24379 89
imp 24287 24380
imp 24381 89
imp 24382 89
all 24383
imp 24384 89
spec 24272 5 2556
spec 24383 1 2556
= 238 3533
imp 24388 89
all 24389
imp 24390 89
= 238 1108
imp 24392 89
all 24393
imp 24394 89
s 9839
= 7 24396
imp 24397 89
all 24398
imp 24399 89
* 1 24396
+ 24401 5
= 270 24402
imp 24403 89
all 24404
imp 24405 89
imp 24406 89
imp 24400 24407
imp 24408 89
imp 24409 23376
imp 24395 24410
imp 23830 21819
imp 24001 24412
all 24413
spec 24414 0 2556
spec 24411 51 24415
spec 418 330 2556
mp 24391 24416 24417
mp 22044 24418 2556
mp 237 2556 24419
= 238 22250
imp 24421 89
all 24422
imp 24423 89
+ 22255 0
= 282 24425
imp 24426 89
all 24427
imp 24428 89
imp 24429 89
imp 24424 24430
imp 24431 89
= 7 22131
imp 24433 89
all 24434
imp 24435 89
+ 22136 5
= 289 24437
imp 24438 89
all 24439
imp 24440 89
imp 24441 89
imp 24436 24442
imp 24443 89
imp 24444 23490
imp 24395 24445
spec 24003 0 2556
spec 24446 0 24447
mp 24391 24448 24417
mp 24432 24449 2556
mp 253 2556 24450
= 132 951
imp 24452 89
= 7 22304
imp 24454 89
all 24455
imp 24456 89
+ 22309 5
= 344 24458
imp 24459 89
all 24460
imp 24461 89
imp 24462 89
imp 24457 24463
imp 24464 89
= 281 22277
imp 24466 89
all 24467
imp 24468 89
+ 22282 117
= 344 24470
imp 24471 89
all 24472
imp 24473 89
imp 24474 89
imp 24469 24475
imp 24476 89
= 1120 2364
imp 24478 89
all 24479
imp 24480 89
* 1119 348
s 24482
= 256 24483
imp 24484 89
all 24485
imp 24486 89
* 1 24483
+ 24488 254
= 946 24489
imp 24490 89
all 24491
imp 24492 89
imp 24493 89
imp 24487 24494
imp 24495 89
= 262 22374
imp 24497 89
all 24498
imp 24499 89
+ 22379 132
= 330 24501
imp 24502 89
all 24503
imp 24504 89
imp 24505 89
imp 24500 24506
imp 24507 89
* 13640 348
s 24509
= 281 24510
imp 24511 89
all 24512
imp 24513 89
* 1 24510
+ 24515 117
= 946 24516
imp 24517 89
all 24518
imp 24519 89
imp 24520 89
imp 24514 24521
imp 24522 89
= 7 22404
imp 24524 89
all 24525
imp 24526 89
+ 22409 5
= 330 24528
imp 24529 89
all 24530
imp 24531 89
imp 24532 89
imp 24527 24533
imp 24534 89
= 281 3003
imp 24536 89
all 24537
imp 24538 89
imp 24539 3072
imp 24540 89
* 3003 282
* 3648 254
+ 24542 24543
+ 24544 3078
= 24545 7149
imp 24546 89
all 24547
imp 24548 89
imp 24549 89
all 24550
imp 24551 89
+ 7367 3075
+ 24553 3078
= 24554 3092
imp 24555 89
all 24556
imp 24557 89
imp 24558 89
all 24559
imp 24560 89
imp 24561 89
imp 24552 24562
imp 24563 89
imp 24564 89
imp 24541 24565
imp 24566 89
imp 24535 24567
imp 24523 24568
imp 24508 24569
imp 24496 24570
imp 24481 24571
= 1027 2351
imp 24573 89
all 24574
imp 24575 89
* 1026 946
s 24577
= 1120 24578
imp 24579 89
all 24580
imp 24581 89
* 1 24578
+ 24583 282
= 1202 24584
imp 24585 89
all 24586
imp 24587 89
imp 24588 89
imp 24582 24589
imp 24590 89
= 256 22470
imp 24592 89
all 24593
imp 24594 89
+ 22475 254
= 348 24596
imp 24597 89
all 24598
imp 24599 89
imp 24600 89
imp 24595 24601
imp 24602 89
* 1357 946
s 24604
= 174 24605
imp 24606 89
all 24607
imp 24608 89
* 1 24605
+ 24610 17
= 1202 24611
imp 24612 89
all 24613
imp 24614 89
imp 24615 89
imp 24609 24616
imp 24617 89
= 7 22500
imp 24619 89
all 24620
imp 24621 89
+ 22505 5
= 348 24623
imp 24624 89
all 24625
imp 24626 89
imp 24627 89
imp 24622 24628
imp 24629 89
* 3077 289
* 3799 282
+ 24631 24632
+ 24633 3151
= 24634 3154
imp 24635 89
all 24636
imp 24637 89
imp 24638 89
all 24639
imp 24640 89
* 3003 289
* 3077 282
+ 24642 24643
+ 24644 3151
= 24645 3163
imp 24646 89
all 24647
imp 24648 89
imp 24649 89
all 24650
imp 24651 89
imp 24652 89
imp 24641 24653
imp 24654 89
imp 24655 89
imp 3149 24656
imp 24657 89
imp 24630 24658
imp 24618 24659
imp 24603 24660
imp 24591 24661
imp 24576 24662
all 24663
= 1009 2368
imp 24665 89
all 24666
imp 24667 89
* 1008 1202
s 24669
= 1027 24670
imp 24671 89
all 24672
imp 24673 89
* 1 24670
+ 24675 289
= 964 24676
imp 24677 89
all 24678
imp 24679 89
imp 24680 89
imp 24674 24681
imp 24682 89
= 281 22565
imp 24684 89
all 24685
imp 24686 89
+ 22570 117
= 946 24688
imp 24689 89
all 24690
imp 24691 89
imp 24692 89
imp 24687 24693
imp 24694 89
* 19444 1202
s 24696
= 174 24697
imp 24698 89
all 24699
imp 24700 89
* 1 24697
+ 24702 17
= 964 24703
imp 24704 89
all 24705
imp 24706 89
imp 24707 89
imp 24701 24708
imp 24709 89
= 7 22595
imp 24711 89
all 24712
imp 24713 89
+ 22600 5
= 946 24715
imp 24716 89
all 24717
imp 24718 89
imp 24719 89
imp 24714 24720
imp 24721 89
+ 7343 3957
+ 24723 3960
= 24724 3963
imp 24725 89
all 24726
imp 24727 89
imp 24728 89
all 24729
imp 24730 89
+ 7258 3971
+ 24732 3960
= 24733 3974
imp 24734 89
all 24735
imp 24736 89
imp 24737 89
all 24738
imp 24739 89
imp 24740 89
imp 24731 24741
imp 24742 89
imp 24743 89
imp 3954 24744
imp 24745 89
imp 24722 24746
imp 24710 24747
imp 24695 24748
imp 24683 24749
imp 24668 24750
all 24751
all 24752
= 2948 3003
imp 24754 89
all 24755
imp 24756 89
* 1010 964
s 24758
= 262 24759
imp 24760 89
all 24761
imp 24762 89
* 1 24759
+ 24764 132
= 951 24765
imp 24766 89
all 24767
imp 24768 89
imp 24769 89
imp 24763 24770
imp 24771 89
= 281 22660
imp 24773 89
all 24774
imp 24775 89
+ 22665 117
= 1202 24777
imp 24778 89
all 24779
imp 24780 89
imp 24781 89
imp 24776 24782
imp 24783 89
* 1121 964
s 24785
= 174 24786
imp 24787 89
all 24788
imp 24789 89
* 1 24786
+ 24791 17
= 951 24792
imp 24793 89
all 24794
imp 24795 89
imp 24796 89
imp 24790 24797
imp 24798 89
= 7 22690
imp 24800 89
all 24801
imp 24802 89
+ 22695 5
= 1202 24804
imp 24805 89
all 24806
imp 24807 89
imp 24808 89
imp 24803 24809
imp 24810 89
imp 24811 4826
imp 24799 24812
imp 24784 24813
imp 24772 24814
imp 24757 24815
all 24816
all 24817
all 24818
= 256 3077
imp 24820 89
all 24821
imp 24822 89
* 255 951
s 24824
= 262 24825
imp 24826 89
all 24827
imp 24828 89
* 1 24825
+ 24830 132
= 968 24831
imp 24832 89
all 24833
imp 24834 89
imp 24835 89
imp 24829 24836
imp 24837 89
= 281 22733
imp 24839 89
all 24840
imp 24841 89
+ 22738 117
= 964 24843
imp 24844 89
all 24845
imp 24846 89
imp 24847 89
imp 24842 24848
imp 24849 89
* 299 951
s 24851
= 174 24852
imp 24853 89
all 24854
imp 24855 89
* 1 24852
+ 24857 17
= 968 24858
imp 24859 89
all 24860
imp 24861 89
imp 24862 89
imp 24856 24863
imp 24864 89
= 7 22763
imp 24866 89
all 24867
imp 24868 89
+ 22768 5
= 964 24870
imp 24871 89
all 24872
imp 24873 89
imp 24874 89
imp 24869 24875
imp 24876 89
imp 24877 5735
imp 24865 24878
imp 24850 24879
imp 24838 24880
imp 24823 24881
all 24882
all 24883
all 24884
all 24885
spec 24886 132 2556
spec 24819 117 24887
spec 24753 17 24888
spec 24664 5 24889
spec 24572 1 24890
mp 3525 24891 2556
= 174 23932
imp 24893 89
all 24894
imp 24895 89
* 173 946
s 24897
= 7 24898
imp 24899 89
all 24900
imp 24901 89
* 1 24898
+ 24903 5
= 1202 24904
imp 24905 89
all 24906
imp 24907 89
imp 24908 89
imp 24902 24909
imp 24910 89
* 173 1988
s 24912
= 7 24913
imp 24914 89
all 24915
imp 24916 89
* 1 24913
+ 24918 5
= 344 24919
imp 24920 89
all 24921
imp 24922 89
imp 24923 89
imp 24917 24924
imp 24925 89
imp 24911 24926
imp 24896 24927
all 24928
all 24929
= 174 24043
imp 24931 89
all 24932
imp 24933 89
* 173 1202
s 24935
= 7 24936
imp 24937 89
all 24938
imp 24939 89
* 1 24936
+ 24941 5
= 964 24942
imp 24943 89
all 24944
imp 24945 89
imp 24946 89
imp 24940 24947
imp 24948 89
* 173 344
s 24950
= 7 24951
imp 24952 89
all 24953
imp 24954 89
* 1 24951
+ 24956 5
= 330 24957
imp 24958 89
all 24959
imp 24960 89
imp 24961 89
imp 24955 24962
imp 24963 89
imp 24949 24964
imp 24934 24965
all 24966
all 24967
= 1120 22727
imp 24969 89
all 24970
imp 24971 89
= 7 22389
imp 24973 89
all 24974
imp 24975 89
+ 22394 5
= 1988 24977
imp 24978 89
all 24979
imp 24980 89
imp 24981 89
imp 24976 24982
imp 24983 89
= 7 24483
imp 24985 89
all 24986
imp 24987 89
+ 24488 5
= 946 24989
imp 24990 89
all 24991
imp 24992 89
imp 24993 89
imp 24988 24994
imp 24995 89
imp 24984 24996
imp 24972 24997
imp 24968 24998
= 174 24109
imp 25000 89
all 25001
imp 25002 89
* 173 964
s 25004
= 7 25005
imp 25006 89
all 25007
imp 25008 89
* 1 25005
+ 25010 5
= 951 25011
imp 25012 89
all 25013
imp 25014 89
imp 25015 89
imp 25009 25016
imp 25017 89
* 173 330
s 25019
= 7 25020
imp 25021 89
all 25022
imp 25023 89
* 1 25020
+ 25025 5
= 348 25026
imp 25027 89
all 25028
imp 25029 89
imp 25030 89
imp 25024 25031
imp 25032 89
imp 25018 25033
imp 25003 25034
all 25035
all 25036
imp 24926 24911
imp 24896 25038
imp 25037 25039
all 25040
* 173 951
s 25042
= 7 25043
imp 25044 89
all 25045
imp 25046 89
* 1 25043
+ 25048 5
= 968 25049
imp 25050 89
all 25051
imp 25052 89
imp 25053 89
imp 25047 25054
imp 25055 89
* 173 348
s 25057
= 7 25058
imp 25059 89
all 25060
imp 25061 89
* 1 25058
+ 25063 5
= 946 25064
imp 25065 89
all 25066
imp 25067 89
imp 25068 89
imp 25062 25069
imp 25070 89
imp 25056 25071
imp 707 25072
all 25073
all 25074
imp 24964 24949
imp 928 25076
imp 25075 25077
all 25078
all 25079
* 173 968
s 25081
= 7 25082
imp 25083 89
all 25084
imp 25085 89
* 1 25082
+ 25087 5
= 2364 25088
imp 25089 89
all 25090
imp 25091 89
imp 25092 89
imp 25086 25093
imp 25094 89
= 1202 715
imp 25096 89
all 25097
imp 25098 89
imp 25099 89
imp 713 25100
imp 25101 89
imp 25095 25102
imp 707 25103
all 25104
all 25105
= 348 834
imp 25107 89
all 25108
imp 25109 89
imp 25110 89
imp 832 25111
imp 25112 89
imp 25113 25018
imp 928 25114
imp 25106 25115
all 25116
all 25117
all 25118
* 173 2364
s 25120
= 7 25121
imp 25122 89
all 25123
imp 25124 89
* 1 25121
+ 25126 5
= 2351 25127
imp 25128 89
all 25129
imp 25130 89
imp 25131 89
imp 25125 25132
imp 25133 89
imp 25134 722
imp 707 25135
all 25136
all 25137
imp 935 25056
imp 928 25139
imp 25138 25140
all 25141
all 25142
all 25143
all 25144
= 2368 913
imp 25146 89
all 25147
imp 25148 89
imp 25149 89
imp 911 25150
imp 25151 89
imp 25152 722
imp 707 25153
all 25154
all 25155
= 2364 715
imp 25157 89
all 25158
imp 25159 89
imp 25160 89
imp 713 25161
imp 25162 89
imp 935 25163
imp 928 25164
imp 25156 25165
all 25166
all 25167
all 25168
all 25169
all 25170
spec 944 330 2556
spec 25171 344 25172
spec 25145 263 25173
spec 25119 289 25174
spec 25080 8093 25175
spec 25041 132 25176
spec 24999 117 25177
mp 24930 25178 2556
+ 968 1
= 25180 15967
imp 25181 89
all 25182
imp 25183 89
+ 2364 1
= 25185 5
imp 25186 89
all 25187
imp 25188 89
imp 25189 22819
imp 24481 25190
spec 22832 951 22833
spec 25191 8093 25192
mp 3525 25193 2556
spec 107 951 2556
mp 25184 25194 25195
mp 15971 25179 25196
mp 279 25197 2556
mp 22059 24892 25198
imp 25033 920
imp 24896 25200
all 25201
all 25202
imp 25071 23830
imp 24934 25204
all 25205
all 25206
* 1119 289
s 25208
= 7 25209
imp 25210 89
all 25211
imp 25212 89
* 1 25209
+ 25214 5
= 263 25215
imp 25216 89
all 25217
imp 25218 89
imp 25219 89
imp 25213 25220
imp 25221 89
= 7 22374
imp 25223 89
all 25224
imp 25225 89
+ 22379 5
= 330 25227
imp 25228 89
all 25229
imp 25230 89
imp 25231 89
imp 25226 25232
imp 25233 89
imp 25222 25234
imp 24972 25235
imp 25207 25236
imp 25003 24927
all 25238
all 25239
imp 920 25033
imp 24896 25241
imp 25240 25242
all 25243
imp 707 24965
all 25245
all 25246
imp 23830 25071
imp 928 25248
imp 25247 25249
all 25250
all 25251
= 348 715
imp 25253 89
all 25254
imp 25255 89
imp 25256 89
imp 713 25257
imp 25258 89
imp 25018 25259
imp 707 25260
all 25261
all 25262
= 344 834
imp 25264 89
all 25265
imp 25266 89
imp 25267 89
imp 832 25268
imp 25269 89
imp 25270 24911
imp 928 25271
imp 25263 25272
all 25273
all 25274
all 25275
imp 25056 722
imp 707 25277
all 25278
all 25279
imp 935 24949
imp 928 25281
imp 25280 25282
all 25283
all 25284
all 25285
all 25286
= 2364 913
imp 25288 89
all 25289
imp 25290 89
imp 25291 89
imp 911 25292
imp 25293 89
imp 25294 722
imp 707 25295
all 25296
all 25297
= 951 715
imp 25299 89
all 25300
imp 25301 89
imp 25302 89
imp 713 25303
imp 25304 89
imp 935 25305
imp 928 25306
imp 25298 25307
all 25308
all 25309
all 25310
all 25311
all 25312
spec 944 1988 2556
spec 25313 270 25314
spec 25287 282 25315
spec 25276 254 25316
spec 25252 8093 25317
spec 25244 132 25318
spec 25237 17 25319
mp 25203 25320 2556
mp 15971 25321 25196
mp 298 25322 2556
mp 24477 25199 25323
+ 299 1
= 25325 15967
imp 25326 89
all 25327
imp 25328 89
+ 13640 1
= 25330 22727
imp 25331 89
all 25332
imp 25333 89
= 7 24510
imp 25335 89
all 25336
imp 25337 89
+ 24515 5
= 946 25339
imp 25340 89
all 25341
imp 25342 89
imp 25343 89
imp 25338 25344
imp 25345 89
imp 22432 25346
imp 25334 25347
imp 24968 25348
spec 25041 261 25176
spec 25349 5 25350
mp 24930 25351 2556
= 25330 6
imp 25353 89
all 25354
imp 25355 89
imp 22819 25356
spec 180 261 2556
spec 25357 951 25358
mp 3525 25359 2556
mp 25329 25352 25360
mp 314 25361 2556
mp 22074 25324 25362
* 13640 289
s 25364
= 7 25365
imp 25366 89
all 25367
imp 25368 89
* 1 25365
+ 25370 5
= 263 25371
imp 25372 89
all 25373
imp 25374 89
imp 25375 89
imp 25369 25376
imp 25377 89
imp 25378 24535
imp 25334 25379
imp 25207 25380
spec 25244 261 25318
spec 25381 1 25382
mp 25203 25383 2556
mp 25329 25384 25360
mp 329 25385 2556
mp 24465 25363 25386
intro 25387
= 12657 968
imp 25389 89
all 25390
imp 25391 89
imp 3517 22819
imp 21099 25393
spec 215 132 2556
spec 25394 951 25395
= 1120 6
imp 25397 89
all 25398
imp 25399 89
imp 25400 21099
spec 450 132 2556
spec 25401 951 25402
mp 15971 25403 2556
mp 25392 25396 25404
mp 24453 25405 2556
mp 3525 25388 25406
mp 3031 2556 25407
intro 25408
= 24120 316
imp 25410 89
all 25411
imp 25412 89
+ 321 946
= 289 25414
imp 25415 89
all 25416
imp 25417 89
imp 25418 89
imp 25413 25419
imp 25420 89
= 174 25365
imp 25422 89
all 25423
imp 25424 89
+ 25370 17
= 263 25426
imp 25427 89
all 25428
imp 25429 89
imp 25430 89
imp 25425 25431
imp 25432 89
imp 25378 109
imp 25433 25434
* 1357 263
s 25436
= 174 25437
imp 25438 89
all 25439
imp 25440 89
* 1 25437
+ 25442 17
= 270 25443
imp 25444 89
all 25445
imp 25446 89
imp 25447 89
imp 25441 25448
imp 25449 89
= 7 25437
imp 25451 89
all 25452
imp 25453 89
+ 25442 5
= 270 25455
imp 25456 89
all 25457
imp 25458 89
imp 25459 89
imp 25454 25460
imp 25461 89
imp 25462 109
imp 25450 25463
all 25464
* 280 270
s 25466
= 174 25467
imp 25468 89
all 25469
imp 25470 89
* 1 25467
+ 25472 17
= 1988 25473
imp 25474 89
all 25475
imp 25476 89
imp 25477 89
imp 25471 25478
imp 25479 89
= 7 25467
imp 25481 89
all 25482
imp 25483 89
+ 25472 5
= 1988 25485
imp 25486 89
all 25487
imp 25488 89
imp 25489 89
imp 25484 25490
imp 25491 89
imp 25492 109
imp 25480 25493
all 25494
all 25495
= 344 658
imp 25497 89
all 25498
imp 25499 89
imp 25500 89
imp 656 25501
imp 25502 89
= 344 808
imp 25504 89
all 25505
imp 25506 89
imp 25507 89
imp 807 25508
imp 25509 89
imp 25510 109
imp 25503 25511
all 25512
all 25513
all 25514
spec 821 282 2556
spec 25515 254 25516
spec 25496 261 25517
spec 25465 1 25518
spec 25435 348 25519
mp 329 25520 2556
+ 3836 1
s 6
* 25523 289
s 25524
= 25522 25525
imp 25526 89
all 25527
imp 25528 89
* 1 25525
+ 25530 1202
= 263 25531
imp 25532 89
all 25533
imp 25534 89
imp 25535 89
imp 25529 25536
imp 25537 89
subst 15342 132 951 2556 15347
subst 25538 951 132 25539 2556
mp 25421 25521 25540
subst 14393 1 348 25541 14646
= 25522 3003
imp 25543 89
all 25544
imp 25545 89
imp 25546 89
imp 3071 25547
imp 25548 89
= 24545 3092
imp 25550 89
all 25551
imp 25552 89
imp 25553 89
all 25554
imp 25555 89
+ 964 3080
= 24554 25557
imp 25558 89
all 25559
imp 25560 89
imp 25561 89
all 25562
imp 25563 89
imp 25564 89
imp 25556 25565
imp 25566 89
imp 25567 89
imp 25549 25568
imp 25569 89
= 25522 301
imp 25571 89
all 25572
imp 25573 89
+ 306 1202
= 270 25575
imp 25576 89
all 25577
imp 25578 89
imp 25579 89
imp 25574 25580
imp 25581 89
= 281 22419
imp 25583 89
all 25584
imp 25585 89
+ 22424 117
= 1988 25587
imp 25588 89
all 25589
imp 25590 89
imp 25591 89
imp 25586 25592
imp 25593 89
imp 22432 1647
imp 25594 25595
= 174 22515
imp 25597 89
all 25598
imp 25599 89
+ 22520 17
= 344 25601
imp 25602 89
all 25603
imp 25604 89
imp 25605 89
imp 25600 25606
imp 25607 89
imp 22528 109
imp 25608 25609
all 25610
* 280 344
s 25612
= 174 25613
imp 25614 89
all 25615
imp 25616 89
* 1 25613
+ 25618 17
= 330 25619
imp 25620 89
all 25621
imp 25622 89
imp 25623 89
imp 25617 25624
imp 25625 89
= 7 25613
imp 25627 89
all 25628
imp 25629 89
+ 25618 5
= 330 25631
imp 25632 89
all 25633
imp 25634 89
imp 25635 89
imp 25630 25636
imp 25637 89
imp 25638 109
imp 25626 25639
all 25640
all 25641
= 348 658
imp 25643 89
all 25644
imp 25645 89
imp 25646 89
imp 656 25647
imp 25648 89
= 348 808
imp 25650 89
all 25651
imp 25652 89
imp 25653 89
imp 807 25654
imp 25655 89
imp 25656 109
imp 25649 25657
all 25658
all 25659
all 25660
spec 821 263 2556
spec 25661 289 25662
spec 25642 261 25663
spec 25611 5 25664
spec 25596 946 25665
mp 314 25666 2556
+ 4632 1
* 25523 270
s 25669
= 25668 25670
imp 25671 89
all 25672
imp 25673 89
* 1 25670
+ 25675 964
= 1988 25676
imp 25677 89
all 25678
imp 25679 89
imp 25680 89
imp 25674 25681
imp 25682 89
subst 25683 951 132 25539 2556
mp 25582 25667 25684
subst 1552 5 946 25685 14662
= 25668 3003
imp 25687 89
all 25688
imp 25689 89
imp 25690 25547
imp 25691 89
* 3648 17
+ 24542 25693
+ 25694 3078
+ 951 3080
= 25695 25696
imp 25697 89
all 25698
imp 25699 89
imp 25700 89
all 25701
imp 25702 89
* 3003 17
+ 7367 25704
+ 25705 3078
= 25706 25557
imp 25707 89
all 25708
imp 25709 89
imp 25710 89
all 25711
imp 25712 89
imp 25713 89
imp 25703 25714
imp 25715 89
imp 25716 89
imp 25692 25717
imp 25718 89
= 25668 284
imp 25720 89
all 25721
imp 25722 89
+ 290 964
= 289 25724
imp 25725 89
all 25726
imp 25727 89
imp 25728 89
imp 25723 25729
imp 25730 89
= 262 25209
imp 25732 89
all 25733
imp 25734 89
+ 25214 132
= 263 25736
imp 25737 89
all 25738
imp 25739 89
imp 25740 89
imp 25735 25741
imp 25742 89
imp 25222 15686
imp 25743 25744
* 1026 263
s 25746
= 174 25747
imp 25748 89
all 25749
imp 25750 89
* 1 25747
+ 25752 17
= 270 25753
imp 25754 89
all 25755
imp 25756 89
imp 25757 89
imp 25751 25758
imp 25759 89
= 7 25747
imp 25761 89
all 25762
imp 25763 89
+ 25752 5
= 270 25765
imp 25766 89
all 25767
imp 25768 89
imp 25769 89
imp 25764 25770
imp 25771 89
imp 25772 109
imp 25760 25773
all 25774
spec 25496 132 25517
spec 25775 17 25776
spec 25745 1202 25777
mp 298 25778 2556
+ 8093 1
* 6 289
s 25781
= 25780 25782
imp 25783 89
all 25784
imp 25785 89
* 1 25782
+ 25787 951
= 263 25788
imp 25789 89
all 25790
imp 25791 89
imp 25792 89
imp 25786 25793
imp 25794 89
* 15967 1988
s 25796
= 25668 25797
imp 25798 89
all 25799
imp 25800 89
* 1 25797
+ 25802 964
= 344 25803
imp 25804 89
all 25805
imp 25806 89
imp 25807 89
imp 25801 25808
imp 25809 89
+ 15967 1
= 25811 15967
imp 25812 89
all 25813
imp 25814 89
+ 22727 1
= 25816 22727
imp 25817 89
all 25818
imp 25819 89
* 22727 344
s 25821
= 7 25822
imp 25823 89
all 25824
imp 25825 89
* 1 25822
+ 25827 5
= 330 25828
imp 25829 89
all 25830
imp 25831 89
imp 25832 89
imp 25826 25833
imp 25834 89
* 22727 289
s 25836
= 7 25837
imp 25838 89
all 25839
imp 25840 89
* 1 25837
+ 25842 5
= 263 25843
imp 25844 89
all 25845
imp 25846 89
imp 25847 89
imp 25841 25848
imp 25849 89
imp 25835 25850
imp 25820 25851
spec 25202 951 2556
spec 25852 1202 25853
spec 97 8093 2556
mp 25815 25854 25855
mp 25810 25856 2556
subst 25795 951 132 25539 25857
mp 25731 25779 25858
subst 1532 17 1202 25859 3224
* 3648 968
+ 25704 25861
+ 25862 3078
= 25863 25696
imp 25864 89
all 25865
imp 25866 89
imp 25867 89
all 25868
imp 25869 89
* 2368 17
* 3003 968
+ 25871 25872
+ 25873 3078
= 25874 25557
imp 25875 89
all 25876
imp 25877 89
imp 25878 89
all 25879
imp 25880 89
imp 25881 89
imp 25870 25882
imp 25883 89
imp 25884 89
imp 25692 25885
imp 25886 89
= 25780 265
imp 25888 89
all 25889
imp 25890 89
+ 271 951
= 270 25892
imp 25893 89
all 25894
imp 25895 89
imp 25896 89
imp 25891 25897
imp 25898 89
= 256 22389
imp 25900 89
all 25901
imp 25902 89
+ 22394 254
= 1988 25904
imp 25905 89
all 25906
imp 25907 89
imp 25908 89
imp 25903 25909
imp 25910 89
imp 24984 3284
imp 25911 25912
= 174 22485
imp 25914 89
all 25915
imp 25916 89
+ 22490 17
= 344 25918
imp 25919 89
all 25920
imp 25921 89
imp 25922 89
imp 25917 25923
imp 25924 89
= 7 22485
imp 25926 89
all 25927
imp 25928 89
+ 22490 5
= 344 25930
imp 25931 89
all 25932
imp 25933 89
imp 25934 89
imp 25929 25935
imp 25936 89
imp 25937 109
imp 25925 25938
all 25939
spec 25642 132 25663
spec 25940 117 25941
spec 25913 964 25942
mp 279 25943 2556
* 6 270
s 25945
= 25811 25946
imp 25947 89
all 25948
imp 25949 89
* 1 25946
+ 25951 968
= 1988 25952
imp 25953 89
all 25954
imp 25955 89
imp 25956 89
imp 25950 25957
imp 25958 89
* 15967 330
s 25960
= 25780 25961
imp 25962 89
all 25963
imp 25964 89
* 1 25961
+ 25966 951
= 348 25967
imp 25968 89
all 25969
imp 25970 89
imp 25971 89
imp 25965 25972
imp 25973 89
* 22727 348
s 25975
= 7 25976
imp 25977 89
all 25978
imp 25979 89
* 1 25976
+ 25981 5
= 946 25982
imp 25983 89
all 25984
imp 25985 89
imp 25986 89
imp 25980 25987
imp 25988 89
* 22727 270
s 25990
= 7 25991
imp 25992 89
all 25993
imp 25994 89
* 1 25991
+ 25996 5
= 1988 25997
imp 25998 89
all 25999
imp 26000 89
imp 26001 89
imp 25995 26002
imp 26003 89
imp 25989 26004
imp 25820 26005
spec 24929 951 2556
spec 26006 964 26007
mp 25815 26008 25855
mp 25974 26009 2556
subst 25959 951 132 25539 26010
mp 25899 25944 26011
subst 3250 117 964 26012 3258
* 2368 968
* 3000 951
+ 26014 26015
+ 26016 3004
+ 964 3006
= 26017 26018
imp 26019 89
all 26020
imp 26021 89
imp 26022 89
all 26023
imp 26024 89
* 2351 968
* 2368 951
+ 26026 26027
+ 26028 3004
+ 1202 3006
= 26029 26030
imp 26031 89
all 26032
imp 26033 89
imp 26034 89
all 26035
imp 26036 89
imp 26037 89
imp 26025 26038
imp 26039 89
= 25522 2368
imp 26041 89
all 26042
imp 26043 89
= 24120 2368
imp 26045 89
all 26046
imp 26047 89
imp 26048 89
imp 26044 26049
imp 26050 89
mp 26051 2556 2556
mp 26040 26052 2556
intro 26053
subst 25887 964 117 26013 26054
subst 25719 1202 17 25860 26055
subst 25570 946 5 25686 26056
subst 24567 348 1 25542 26057
mp 3031 2556 26058
intro 26059
mp 24453 25409 26060
intro 26061
dne 26062
intro 26063
intro 26064
intro 26065
intro 26066
intro 26067
gen 26068
gen 26069
gen 26070
gen 26071
gen 26072
mp 15977 2556 26073
mp 23723 2556 2556
mp 23735 26075 2556
intro 26076
mp 23738 26074 26077
intro 26078
mp 23741 24451 26079
intro 26080
mp 23744 24420 26081
intro 26082
mp 23747 24387 26083
intro 26084
mp 24385 24386 26085
intro 26086
mp 24274 24275 26087
intro 26088
mp 24232 24233 26089
intro 26090
intro 26091
mp 24004 2556 2556
intro 26093
intro 26094
mp 24006 2556 26095
intro 26096
dne 26097
mp 24004 26092 26098
intro 26099
mp 23735 2556 2556
intro 26101
intro 26102
mp 24006 2556 26103
intro 26104
dne 26105
mp 23735 26100 26106
intro 26107
mp 24007 26108 2556
mp 24175 2556 26109
intro 26110
gen 26111
mp 24009 2556 26112
intro 26113
dne 26114
mp 24108 2556 26115
intro 26116
gen 26117
mp 24012 24042 26118
intro 26119
dne 26120
intro 26121
mp 23778 2556 2556
intro 26123
intro 26124
mp 23780 2556 26125
intro 26126
dne 26127
mp 23778 26122 26128
intro 26129
mp 23771 2556 2556
intro 26131
intro 26132
mp 23780 2556 26133
intro 26134
dne 26135
mp 23771 26130 26136
intro 26137
mp 23781 26138 2556
mp 23997 2556 26139
intro 26140
gen 26141
mp 23783 2556 26142
intro 26143
dne 26144
mp 23931 2556 26145
intro 26146
gen 26147
mp 23786 23870 26148
intro 26149
dne 26150
intro 26151
mp 1042 2556 2556
intro 26153
intro 26154
mp 1044 2556 26155
intro 26156
dne 26157
mp 1042 26152 26158
intro 26159
mp 1025 2556 2556
intro 26161
intro 26162
mp 1044 2556 26163
intro 26164
dne 26165
mp 1025 26160 26166
intro 26167
mp 1045 2556 2556
intro 26169
intro 26170
mp 1047 2556 26171
intro 26172
dne 26173
mp 1045 26168 26174
intro 26175
mp 1007 2556 2556
intro 26177
intro 26178
mp 1047 2556 26179
intro 26180
dne 26181
mp 1007 26176 26182
intro 26183
mp 1048 2556 2556
intro 26185
intro 26186
mp 1050 2556 26187
intro 26188
dne 26189
mp 1048 26184 26190
intro 26191
mp 1050 2556 23283
intro 26193
dne 26194
mp 253 26192 26195
intro 26196
mp 1051 2556 2556
intro 26198
intro 26199
mp 1053 2556 26200
intro 26201
dne 26202
mp 1051 26197 26203
intro 26204
mp 1053 2556 23299
intro 26206
dne 26207
mp 237 26205 26208
intro 26209
mp 1054 26210 2556
mp 23759 2556 26211
intro 26212
gen 26213
mp 1056 2556 26214
intro 26215
dne 26216
mp 23711 2556 26217
intro 26218
gen 26219
mp 1059 2556 26220
intro 26221
dne 26222
mp 15872 2556 26223
intro 26224
gen 26225
mp 1062 2556 26226
intro 26227
dne 26228
mp 23675 2556 26229
intro 26230
gen 26231
mp 1065 2556 26232
intro 26233
dne 26234
intro 26235
intro 26236
intro 26237
gen 26238
gen 26239
gen 26240
gen 26241
gen 26242
gen 26243
gen 26244
gen 26245
mp 1186 23639 26246
intro 26247
* 280 289
s 26249
= 7 26250
imp 26251 89
all 26252
imp 26253 89
* 1 26250
+ 26255 5
= 263 26256
imp 26257 89
all 26258
imp 26259 89
imp 26260 89
imp 26254 26261
imp 26262 89
imp 26263 89
all 26264
imp 920 89
all 26266
imp 26267 89
= 1988 515
imp 26269 89
all 26270
imp 26271 89
imp 26272 89
imp 504 26273
imp 26274 89
imp 26275 89
all 26276
imp 26277 89
all 26278
spec 532 282 2556
spec 26279 254 26280
spec 26268 5 26281
= 174 26250
imp 26283 89
all 26284
imp 26285 89
+ 26255 17
= 263 26287
imp 26288 89
all 26289
imp 26290 89
imp 26291 89
imp 26286 26292
imp 26293 89
* 261 263
s 26295
= 7 26296
imp 26297 89
all 26298
imp 26299 89
* 1 26296
+ 26301 5
= 270 26302
imp 26303 89
all 26304
imp 26305 89
imp 26306 89
imp 26300 26307
imp 26308 89
= 174 580
imp 26310 89
all 26311
imp 26312 89
* 1 580
+ 26314 17
= 282 26315
imp 26316 89
all 26317
imp 26318 89
imp 26319 89
imp 26313 26320
imp 26321 89
= 7 580
imp 26323 89
all 26324
imp 26325 89
+ 26314 5
= 282 26327
imp 26328 89
all 26329
imp 26330 89
imp 26331 89
imp 26326 26332
imp 26333 89
* 261 282
s 26335
= 174 26336
imp 26337 89
all 26338
imp 26339 89
* 1 26336
+ 26341 17
= 289 26342
imp 26343 89
all 26344
imp 26345 89
imp 26346 89
imp 26340 26347
imp 26348 89
= 7 26336
imp 26350 89
all 26351
imp 26352 89
+ 26341 5
= 289 26354
imp 26355 89
all 26356
imp 26357 89
imp 26358 89
imp 26353 26359
imp 26360 89
imp 26361 109
imp 26349 26362
* 255 289
s 26364
= 174 26365
imp 26366 89
all 26367
imp 26368 89
* 1 26365
+ 26370 17
= 263 26371
imp 26372 89
all 26373
imp 26374 89
imp 26375 89
imp 26369 26376
imp 26377 89
= 7 26365
imp 26379 89
all 26380
imp 26381 89
+ 26370 5
= 263 26383
imp 26384 89
all 26385
imp 26386 89
imp 26387 89
imp 26382 26388
imp 26389 89
imp 26390 109
imp 26378 26391
all 26392
* 280 263
s 26394
= 174 26395
imp 26396 89
all 26397
imp 26398 89
* 1 26395
+ 26400 17
= 270 26401
imp 26402 89
all 26403
imp 26404 89
imp 26405 89
imp 26399 26406
imp 26407 89
= 7 26395
imp 26409 89
all 26410
imp 26411 89
+ 26400 5
= 270 26413
imp 26414 89
all 26415
imp 26416 89
imp 26417 89
imp 26412 26418
imp 26419 89
imp 26420 109
imp 26408 26421
all 26422
all 26423
= 1988 658
imp 26425 89
all 26426
imp 26427 89
imp 26428 89
imp 656 26429
imp 26430 89
= 1988 808
imp 26432 89
all 26433
imp 26434 89
imp 26435 89
imp 807 26436
imp 26437 89
imp 26438 109
imp 26431 26439
all 26440
all 26441
all 26442
spec 821 254 2556
spec 26443 132 26444
spec 26424 17 26445
spec 26393 1 26446
spec 26363 5 26447
= 262 254
imp 26449 89
all 26450
imp 26451 89
imp 26309 26361
imp 26452 26453
imp 23830 888
imp 873 26455
all 26456
spec 26457 17 2556
spec 26454 1 26458
mp 17995 26459 2556
mp 26263 26460 2556
mp 26334 26448 26461
mp 26322 26462 2556
subst 26309 1 5 26463 2556
mp 26294 2556 26464
intro 26465
gen 26466
mp 26265 26282 26467
intro 26468
dne 26469
intro 26470
intro 26471
intro 26472
gen 26473
gen 26474
gen 26475
gen 26476
gen 26477
gen 26478
gen 26479
mp 945 26248 26480
intro 26481
imp 560 466
imp 427 26483
all 26484
= 18241 5
imp 26486 89
all 26487
imp 26488 89
imp 26489 89
imp 26485 26490
imp 26491 89
imp 26492 89
imp 427 26493
imp 26494 89
imp 26495 89
all 26496
+ 282 117
+ 26498 1
= 26499 5
imp 26500 89
all 26501
imp 26502 89
imp 26503 89
imp 469 26504
imp 26505 89
imp 26506 89
imp 427 26507
imp 26508 89
imp 26509 89
all 26510
imp 26511 89
spec 479 118 2556
spec 26512 5 26513
= 262 4274
imp 26515 89
all 26516
imp 26517 89
+ 4279 132
= 17 26519
imp 26520 89
all 26521
imp 26522 89
imp 26523 89
imp 26518 26524
imp 26525 89
imp 1692 23803
all 26527
all 26528
imp 26529 89
imp 26526 26530
imp 26531 89
imp 26532 89
all 26533
imp 26534 89
imp 26535 89
all 26536
imp 26537 89
imp 888 841
imp 873 26539
all 26540
all 26541
imp 26542 89
all 26543
= 8 254
imp 26545 89
all 26546
imp 26547 89
imp 26548 466
imp 427 26549
all 26550
imp 920 841
imp 1692 26552
all 26553
all 26554
imp 26555 89
all 26556
imp 26557 89
imp 21099 26558
imp 26551 26559
imp 427 26560
= 6387 5
imp 26562 89
all 26563
imp 26564 89
imp 23830 841
imp 707 26566
all 26567
all 26568
imp 26569 89
all 26570
imp 26571 89
imp 26565 26572
imp 469 26573
imp 427 26574
all 26575
= 6391 5
imp 26577 89
all 26578
imp 26579 89
= 344 715
imp 26581 89
all 26582
imp 26583 89
imp 26584 89
imp 713 26585
imp 26586 89
imp 26587 841
imp 707 26588
all 26589
all 26590
imp 26591 89
all 26592
imp 26593 89
imp 26580 26594
imp 469 26595
imp 427 26596
all 26597
all 26598
spec 854 132 2556
spec 26599 117 26600
spec 26576 17 26601
spec 26561 1 26602
mp 427 26603 2556
mp 26485 26604 2556
= 12657 12969
imp 26606 89
all 26607
imp 26608 89
= 17595 26498
imp 26610 89
all 26611
imp 26612 89
imp 26503 21099
imp 26613 26614
= 6387 17
imp 26616 89
all 26617
imp 26618 89
imp 113 26565
imp 26619 26620
all 26621
spec 130 132 2556
spec 26622 13100 26623
spec 26615 1 26624
= 13100 13100
spec 26607 5 2556
refl 13100
law 26628
mp 26626 26627 26629
intro 26630
mp 26609 26625 26631
mp 26489 26632 2556
mp 18230 26605 26633
* 1119 5
s 26635
= 256 26636
imp 26637 89
all 26638
imp 26639 89
* 1 26636
+ 26641 254
= 17 26642
imp 26643 89
all 26644
imp 26645 89
imp 26646 89
imp 26640 26647
imp 26648 89
imp 1070 23831
all 26650
all 26651
imp 26652 89
imp 26649 26653
imp 26654 89
imp 26655 89
all 26656
imp 26657 89
imp 26658 89
all 26659
imp 26660 89
= 262 4259
imp 26662 89
all 26663
imp 26664 89
+ 4264 132
= 5 26666
imp 26667 89
all 26668
imp 26669 89
imp 26670 89
imp 26665 26671
imp 26672 89
= 132 21812
imp 26674 89
all 26675
imp 26676 89
imp 26677 89
imp 21810 26678
imp 26679 89
= 117 21812
imp 26681 89
all 26682
imp 26683 89
imp 26684 89
imp 21810 26685
imp 26686 89
imp 26680 26687
imp 1692 26688
all 26689
all 26690
imp 26691 89
imp 26673 26692
imp 26693 89
imp 26694 89
all 26695
imp 26548 612
imp 427 26697
all 26698
imp 21103 693
imp 427 26700
all 26701
* 1119 132
s 26703
= 174 26704
imp 26705 89
all 26706
imp 26707 89
* 1 26704
+ 26709 17
= 5 26710
imp 26711 89
all 26712
imp 26713 89
imp 26714 89
imp 26708 26715
imp 26716 89
= 254 715
imp 26718 89
all 26719
imp 26720 89
imp 26721 89
imp 713 26722
imp 26723 89
imp 26724 729
imp 1070 26725
all 26726
all 26727
imp 26728 89
imp 26717 26729
imp 26730 89
imp 26731 89
all 26732
imp 26733 89
imp 462 26734
imp 26702 26735
imp 689 26736
imp 462 564
imp 427 26738
all 26739
= 5 26315
imp 26741 89
all 26742
imp 26743 89
imp 26744 89
imp 26313 26745
imp 26746 89
= 282 881
imp 26748 89
all 26749
imp 26750 89
imp 26751 89
imp 879 26752
imp 26753 89
= 117 881
imp 26755 89
all 26756
imp 26757 89
imp 26758 89
imp 879 26759
imp 26760 89
imp 26754 26761
imp 707 26762
all 26763
all 26764
imp 26765 89
imp 26747 26766
imp 26767 89
imp 26768 89
all 26769
imp 26770 89
imp 560 26771
imp 26740 26772
imp 556 26773
all 26774
spec 745 1 2556
spec 744 5 26776
spec 26775 117 26777
spec 26737 17 26778
mp 423 26779 2556
mp 26699 26780 2556
= 26499 17
imp 26782 89
all 26783
imp 26784 89
= 118 26498
imp 26786 89
all 26787
imp 26788 89
+ 289 132
= 133 26790
imp 26791 89
all 26792
imp 26793 89
+ 26790 1
= 26795 5
imp 26796 89
all 26797
imp 26798 89
imp 26799 826
imp 26794 26800
spec 19213 12969 19214
spec 26801 5 26802
= 13019 12969
spec 26787 254 2556
spec 17640 254 17641
mp 26804 26805 26806
intro 26807
mp 26789 26803 26808
mp 26785 26809 2556
mp 122 26781 26810
= 1120 1770
imp 26812 89
all 26813
imp 26814 89
+ 1775 282
= 17 26816
imp 26817 89
all 26818
imp 26819 89
imp 26820 89
imp 26815 26821
imp 26822 89
imp 24926 522
imp 1976 26824
all 26825
all 26826
imp 26827 89
imp 26823 26828
imp 26829 89
imp 26830 89
all 26831
imp 26832 89
imp 26833 89
all 26834
imp 26835 89
spec 26834 1 2556
imp 920 26687
imp 1692 26838
all 26839
all 26840
imp 26841 89
imp 26673 26842
imp 26843 89
spec 26656 17 2556
mp 26673 2556 2556
= 254 23425
imp 26847 89
all 26848
imp 26849 89
imp 26850 89
imp 23424 26851
imp 26852 89
= 132 23425
imp 26854 89
all 26855
imp 26856 89
imp 26857 89
imp 23424 26858
imp 26859 89
imp 26853 26860
imp 1467 26861
= 254 881
imp 26863 89
all 26864
imp 26865 89
imp 26866 89
imp 879 26867
imp 26868 89
imp 26754 26869
imp 1976 26870
all 26871
spec 26872 5 2556
spec 26862 1 26873
mp 1692 26874 2556
imp 25492 26853
imp 1467 26876
imp 24926 26754
imp 1976 26878
all 26879
spec 26880 5 2556
spec 26877 1 26881
mp 1692 26882 2556
mp 920 26883 2556
mp 26680 26875 26884
intro 26885
intro 26886
gen 26887
gen 26888
mp 26841 26846 26889
intro 26890
mp 26844 26845 26891
intro 26892
mp 26658 26837 26893
intro 26894
intro 26895
mp 26691 2556 2556
intro 26897
intro 26898
mp 26693 2556 26899
intro 26900
dne 26901
mp 26691 26896 26902
intro 26903
intro 26846
intro 26905
mp 26693 2556 26906
intro 26907
dne 26908
mp 26673 26904 26909
intro 26910
mp 26694 26911 2556
mp 26836 2556 26912
intro 26913
gen 26914
mp 26696 26811 26915
intro 26916
dne 26917
mp 26661 2556 26918
intro 26919
gen 26920
mp 26544 26634 26921
intro 26922
dne 26923
intro 26924
mp 26489 2556 2556
intro 26926
intro 26927
mp 26491 2556 26928
intro 26929
dne 26930
mp 26489 26925 26931
intro 26932
mp 26485 2556 2556
intro 26934
intro 26935
mp 26491 2556 26936
intro 26937
dne 26938
mp 26485 26933 26939
intro 26940
mp 26492 2556 2556
intro 26942
intro 26943
mp 26494 2556 26944
intro 26945
dne 26946
mp 26492 26941 26947
intro 26948
mp 427 2556 2556
intro 26950
intro 26951
mp 26494 2556 26952
intro 26953
dne 26954
mp 427 26949 26955
intro 26956
mp 26495 26957 2556
mp 26538 2556 26958
intro 26959
gen 26960
mp 26497 26514 26961
intro 26962
dne 26963
gen 26964
gen 26965
gen 26966
gen 26967
mp 905 26482 26968
intro 26969
imp 888 26687
imp 18067 26971
all 26972
all 26973
imp 26974 89
all 26975
imp 26976 89
imp 462 26977
all 26978
= 25 17
imp 26980 89
all 26981
imp 26982 89
spec 26978 5 2556
spec 97 5 2556
mp 26983 26984 26985
intro 26986
= 174 261
imp 26988 89
all 26989
imp 26990 89
imp 26991 26971
all 26992
all 26993
imp 26994 89
all 26995
imp 26996 89
imp 619 26997
imp 26978 26998
all 26999
= 2 17
imp 27001 89
all 27002
imp 27003 89
= 174 0
imp 27005 89
all 27006
imp 27007 89
imp 27008 842
all 27009
all 27010
imp 27011 89
all 27012
imp 27013 89
imp 27004 27014
ind 26978
= 0 515
imp 27017 89
all 27018
imp 27019 89
imp 27020 89
imp 504 27021
imp 27022 89
imp 21819 27023
imp 27008 27024
all 27025
all 27026
spec 27012 0 2556
= 281 0
imp 27029 89
all 27030
imp 27031 89
imp 102 17999
imp 27032 27033
spec 18012 0 18013
spec 27034 5 27035
mp 27008 27036 2556
spec 102 5 2556
mp 27004 27037 27038
mp 18101 18102 27039
intro 27040
dne 27041
intro 27042
intro 27043
gen 27044
gen 27045
mp 27027 27028 27046
intro 27047
intro 27048
mp 27015 27016 27049
mp 462 2556 2556
= 174 255
imp 27052 89
all 27053
imp 27054 89
imp 920 729
imp 27055 27056
all 27057
all 27058
imp 27059 89
all 27060
imp 27061 89
imp 23432 89
all 27063
imp 888 89
all 27065
imp 27066 89
= 270 515
imp 27068 89
all 27069
imp 27070 89
imp 27071 89
imp 504 27072
imp 27073 89
imp 27074 89
all 27075
imp 27076 89
all 27077
spec 532 254 2556
spec 27078 132 27079
spec 27067 5 27080
= 174 1119
imp 27082 89
all 27083
imp 27084 89
imp 23830 26761
imp 27085 27086
all 27087
all 27088
imp 27089 89
all 27090
imp 27091 89
* 261 254
s 27093
= 174 27094
imp 27095 89
all 27096
imp 27097 89
* 1 27094
+ 27099 17
= 5 27100
imp 27101 89
all 27102
imp 27103 89
imp 27104 89
imp 27098 27105
imp 27106 89
imp 26869 26761
imp 873 27108
all 27109
all 27110
imp 27111 89
imp 27107 27112
imp 27113 89
imp 27114 89
all 27115
= 59 282
imp 27117 89
all 27118
imp 27119 89
imp 26548 27120
imp 427 27121
all 27122
= 174 284
imp 27124 89
all 27125
imp 27126 89
+ 290 17
= 5 27128
imp 27129 89
all 27130
imp 27131 89
imp 27132 89
imp 27127 27133
imp 27134 89
= 282 913
imp 27136 89
all 27137
imp 27138 89
imp 27139 89
imp 911 27140
imp 27141 89
= 117 913
imp 27143 89
all 27144
imp 27145 89
imp 27146 89
imp 911 27147
imp 27148 89
imp 27142 27149
imp 1692 27150
all 27151
all 27152
imp 27153 89
imp 27135 27154
imp 27155 89
imp 27156 89
all 27157
imp 27158 89
imp 26548 27159
imp 27123 27160
imp 1688 27161
= 59 289
imp 27163 89
all 27164
imp 27165 89
imp 462 27166
imp 427 27167
all 27168
= 5 26287
imp 27170 89
all 27171
imp 27172 89
imp 27173 89
imp 26286 27174
imp 27175 89
= 289 23823
imp 27177 89
all 27178
imp 27179 89
imp 27180 89
imp 23821 27181
imp 27182 89
= 117 23823
imp 27184 89
all 27185
imp 27186 89
imp 27187 89
imp 23821 27188
imp 27189 89
imp 27183 27190
imp 707 27191
all 27192
all 27193
imp 27194 89
imp 27176 27195
imp 27196 89
imp 27197 89
all 27198
imp 27199 89
imp 21103 27200
imp 27169 27201
imp 14667 27202
all 27203
= 263 715
imp 27205 89
all 27206
imp 27207 89
imp 27208 89
imp 713 27209
imp 27210 89
imp 27211 729
imp 707 27212
all 27213
all 27214
imp 27215 89
imp 703 27216
imp 27217 89
imp 27218 89
all 27219
imp 27220 89
imp 462 27221
imp 696 27222
imp 689 27223
all 27224
all 27225
spec 745 5 2556
spec 27226 117 27227
spec 27204 17 27228
spec 27162 1 27229
mp 556 27230 2556
= 8 289
imp 27232 89
all 27233
imp 27234 89
imp 27235 27120
imp 427 27236
spec 27237 1 2556
mp 427 27238 2556
= 133 282
imp 27240 89
all 27241
imp 27242 89
= 25 254
imp 27244 89
all 27245
imp 27246 89
imp 18230 113
imp 27247 27248
spec 130 1 2556
spec 129 117 27250
spec 27249 254 27251
mp 560 27252 2556
mp 27243 27253 2556
mp 21103 27239 27254
intro 27255
intro 27256
gen 27257
mp 567 27231 27258
= 6387 132
imp 27260 89
all 27261
imp 27262 89
= 25 263
imp 27264 89
all 27265
imp 27266 89
imp 26580 113
imp 27267 27268
spec 129 282 27250
spec 27269 117 27270
* 261 289
s 27272
= 7 27273
imp 27274 89
all 27275
imp 27276 89
* 1 27273
+ 27278 5
= 263 27279
imp 27280 89
all 27281
imp 27282 89
imp 27283 89
imp 27277 27284
imp 27285 89
= 8 263
imp 27287 89
all 27288
imp 27289 89
imp 27286 27290
= 8 270
imp 27292 89
all 27293
imp 27294 89
imp 920 27295
all 27296
= 8 1988
imp 27298 89
all 27299
imp 27300 89
imp 26275 27301
all 27302
all 27303
spec 750 282 2556
spec 27304 254 27305
spec 27297 17 27306
spec 27291 1 27307
mp 23432 27308 2556
mp 27235 27271 27309
mp 27263 27310 2556
mp 560 27259 27311
= 174 1026
imp 27313 89
all 27314
imp 27315 89
imp 24926 27149
imp 27316 27317
all 27318
all 27319
imp 27320 89
all 27321
imp 27322 89
spec 27321 1 2556
= 5 254
imp 27325 89
= 282 26413
imp 27327 89
all 27328
imp 27329 89
imp 27330 89
imp 26412 27331
imp 27332 89
= 132 26413
imp 27334 89
all 27335
imp 27336 89
imp 27337 89
imp 26412 27338
imp 27339 89
imp 27333 27340
imp 13414 27341
= 254 23823
imp 27343 89
all 27344
imp 27345 89
imp 27346 89
imp 23821 27347
imp 27348 89
imp 27183 27349
imp 1070 27350
all 27351
spec 27352 5 2556
spec 27342 1 27353
mp 873 27354 2556
* 280 1988
s 27356
= 7 27357
imp 27358 89
all 27359
imp 27360 89
* 1 27357
+ 27362 5
= 344 27363
imp 27364 89
all 27365
imp 27366 89
imp 27367 89
imp 27361 27368
imp 27369 89
imp 27370 27333
imp 13414 27371
imp 24964 27183
imp 1070 27373
all 27374
spec 27375 5 2556
spec 27372 1 27376
mp 873 27377 2556
mp 23830 27378 2556
mp 26869 27355 27379
intro 27380
= 25 282
imp 27382 89
all 27383
imp 27384 89
imp 1648 17999
imp 126 27386
spec 215 5 2556
spec 27387 254 27388
= 281 6
imp 27390 89
all 27391
imp 27392 89
imp 27393 126
spec 450 5 2556
spec 27394 254 27395
mp 27085 27396 2556
mp 27385 27389 27397
mp 27326 27398 2556
mp 873 27381 27399
mp 26761 2556 27400
intro 27401
* 6 263
s 27403
= 174 27404
imp 27405 89
all 27406
imp 27407 89
* 1 27404
+ 27409 17
= 132 27410
imp 27411 89
all 27412
imp 27413 89
imp 27414 89
imp 27408 27415
imp 27416 89
subst 1552 5 254 2556 14662
= 132 25765
imp 27419 89
all 27420
imp 27421 89
imp 27422 89
imp 25764 27423
imp 27424 89
imp 25937 3284
imp 22498 27426
= 174 22580
imp 27428 89
all 27429
imp 27430 89
+ 22585 17
= 330 27432
imp 27433 89
all 27434
imp 27435 89
imp 27436 89
imp 27431 27437
imp 27438 89
= 7 22580
imp 27440 89
all 27441
imp 27442 89
+ 22585 5
= 330 27444
imp 27445 89
all 27446
imp 27447 89
imp 27448 89
imp 27443 27449
imp 27450 89
imp 27451 109
imp 27439 27452
all 27453
* 280 330
s 27455
= 174 27456
imp 27457 89
all 27458
imp 27459 89
* 1 27456
+ 27461 17
= 348 27462
imp 27463 89
all 27464
imp 27465 89
imp 27466 89
imp 27460 27467
imp 27468 89
= 7 27456
imp 27470 89
all 27471
imp 27472 89
+ 27461 5
= 348 27474
imp 27475 89
all 27476
imp 27477 89
imp 27478 89
imp 27473 27479
imp 27480 89
imp 27481 109
imp 27469 27482
all 27483
all 27484
= 946 658
imp 27486 89
all 27487
imp 27488 89
imp 27489 89
imp 656 27490
imp 27491 89
= 946 808
imp 27493 89
all 27494
imp 27495 89
imp 27496 89
imp 807 27497
imp 27498 89
imp 27499 109
imp 27492 27500
all 27501
all 27502
all 27503
spec 821 270 2556
spec 27504 263 27505
spec 27485 254 27506
spec 27454 117 27507
spec 27427 1 27508
mp 22402 27509 2556
mp 24984 27510 2556
subst 27425 117 1 27511 2556
intro 27512
* 6 1988
s 27514
= 174 27515
imp 27516 89
all 27517
imp 27518 89
* 1 27515
+ 27520 17
= 344 27521
imp 27522 89
all 27523
imp 27524 89
imp 27525 89
imp 27519 27526
imp 27527 89
subst 15312 254 5 27418 15318
subst 27528 5 254 27529 2556
mp 24984 27513 27530
subst 27417 254 5 27418 27531
mp 26761 2556 27532
intro 27533
mp 27326 27402 27534
intro 27535
dne 27536
intro 27537
intro 27538
gen 27539
gen 27540
mp 27089 27324 27541
intro 27542
intro 27543
mp 27111 2556 2556
intro 27545
intro 27546
mp 27113 2556 27547
intro 27548
dne 27549
mp 27111 27544 27550
intro 27551
mp 27107 2556 2556
intro 27553
intro 27554
mp 27113 2556 27555
intro 27556
dne 27557
mp 27107 27552 27558
intro 27559
mp 27114 27560 2556
mp 27323 2556 27561
intro 27562
gen 27563
mp 27116 27312 27564
intro 27565
dne 27566
mp 27092 2556 27567
intro 27568
gen 27569
mp 27064 27081 27570
intro 27571
dne 27572
mp 27062 2556 27573
intro 27574
gen 27575
mp 26976 27051 27576
intro 27577
dne 27578
intro 27579
imp 191 113
imp 18155 27581
spec 129 198 27250
spec 27582 17 27583
spec 107 1 2556
mp 107 27584 27585
mp 619 27586 2556
mp 462 27580 27587
intro 27588
intro 27589
gen 27590
mp 27000 27050 27591
mp 26979 26987 27592
intro 27593
intro 27594
intro 27595
gen 27596
gen 27597
gen 27598
gen 27599
mp 855 26970 27600
intro 27601
+ 666 5
= 27603 254
imp 27604 89
all 27605
imp 27606 89
imp 27607 89
imp 807 27608
imp 27609 89
+ 666 17
= 27611 254
imp 27612 89
all 27613
imp 27614 89
imp 27615 89
imp 656 27616
imp 27617 89
= 281 27094
imp 27619 89
all 27620
imp 27621 89
* 27094 1
+ 27623 117
= 27624 282
imp 27625 89
all 27626
imp 27627 89
imp 27628 89
imp 27622 27629
imp 27630 89
= 7 27094
imp 27632 89
all 27633
imp 27634 89
+ 27623 5
= 27636 282
imp 27637 89
all 27638
imp 27639 89
imp 27640 89
imp 27635 27641
imp 27642 89
imp 27643 1647
imp 27631 27644
* 284 1
+ 27646 17
= 27647 289
imp 27648 89
all 27649
imp 27650 89
imp 27651 89
imp 27127 27652
imp 27653 89
= 7 284
imp 27655 89
all 27656
imp 27657 89
+ 27646 5
= 27659 289
imp 27660 89
all 27661
imp 27662 89
imp 27663 89
imp 27658 27664
imp 27665 89
imp 27666 109
imp 27654 27667
all 27668
= 778 263
imp 27670 89
all 27671
imp 27672 89
imp 27673 89
imp 777 27674
imp 27675 89
= 486 263
imp 27677 89
all 27678
imp 27679 89
imp 27680 89
imp 484 27681
imp 27682 89
imp 27683 109
imp 27676 27684
all 27685
all 27686
spec 797 132 2556
spec 27687 499 27688
spec 27669 5 27689
spec 27645 1 27690
+ 27099 5
= 282 27692
imp 27693 89
all 27694
imp 27695 89
imp 27696 89
imp 27635 27697
imp 27698 89
imp 27699 27643
* 709 1
+ 27701 5
= 27702 289
imp 27703 89
all 27704
imp 27705 89
imp 27706 89
imp 713 27707
imp 27708 89
imp 722 27709
all 27710
= 263 515
imp 27712 89
all 27713
imp 27714 89
imp 27715 89
imp 504 27716
imp 27717 89
= 506 263
imp 27719 89
all 27720
imp 27721 89
imp 27722 89
imp 504 27723
imp 27724 89
imp 27718 27725
all 27726
all 27727
spec 802 132 2556
spec 27728 117 27729
spec 27711 17 27730
spec 27700 5 27731
mp 665 27732 2556
mp 27618 27691 27733
spec 27700 1 27731
mp 815 27735 2556
mp 27610 27734 27736
intro 27737
intro 27738
gen 27739
gen 27740
gen 27741
gen 27742
gen 27743
mp 822 27602 27744
intro 27745
mp 504 2556 2556
intro 27747
intro 27748
mp 521 2556 27749
intro 27750
dne 27751
mp 504 2556 27752
mp 519 2556 2556
intro 27754
intro 27755
mp 521 2556 27756
intro 27757
dne 27758
spec 27613 1 2556
* 624 5
+ 27761 17
= 27762 1
subst 15342 132 515 2556 15347
= 27762 42
= 666 657
spec 66 500 2556
spec 27766 1 27767
refl 506
law 27769
subst 27765 505 514 27768 27770
subst 27763 515 132 27764 27771
mp 507 27760 27772
intro 27773
mp 27615 2556 27774
intro 27775
gen 27776
mp 518 27759 27777
intro 27778
dne 27779
mp 510 27753 27780
intro 27781
intro 27782
gen 27783
gen 27784
gen 27785
gen 27786
mp 803 27746 27787
intro 27788
imp 764 89
all 27790
= 117 17
+ 759 17
= 760 27793
= 12584 13143
= 132 117
imp 27795 27796
spec 21223 17 21224
spec 27797 759 27798
* 255 17
+ 27800 132
= 27801 1
* 255 1
+ 27803 117
+ 27800 117
= 27804 27805
= 281 255
imp 27807 89
all 27808
imp 27809 89
= 262 1119
imp 27811 89
all 27812
imp 27813 89
+ 4273 117
= 27815 282
+ 27803 132
= 27817 282
imp 27818 209
imp 27816 27819
imp 27814 27820
= 256 1026
imp 27822 89
all 27823
imp 27824 89
+ 26635 132
= 27826 289
* 1119 1
+ 27828 254
= 27829 289
imp 27830 209
imp 27827 27831
imp 27825 27832
all 27833
= 1120 1008
imp 27835 89
all 27836
imp 27837 89
+ 1769 254
= 27839 263
* 1026 1
+ 27841 17
= 27842 263
imp 27843 209
imp 27840 27844
imp 27838 27845
all 27846
all 27847
= 262 1010
imp 27849 89
all 27850
imp 27851 89
+ 13716 117
= 27853 270
* 1008 1
+ 27855 17
= 27856 270
imp 27857 209
imp 27854 27858
imp 27852 27859
all 27860
all 27861
all 27862
all 21154
spec 772 254 2556
spec 27864 132 27865
spec 27863 17 27866
spec 27848 117 27867
spec 27834 1 27868
spec 27821 5 27869
mp 27810 27870 2556
mp 764 27871 2556
mp 761 27872 2556
mp 113 17968 27873
= 256 1119
imp 27875 89
all 27876
imp 27877 89
= 27801 282
= 27804 282
imp 27880 462
imp 27879 27881
imp 27878 27882
= 1120 1026
imp 27884 89
all 27885
imp 27886 89
+ 26635 254
= 27888 289
+ 27828 132
= 27890 289
imp 27891 209
imp 27889 27892
imp 27887 27893
all 27894
= 1027 1008
imp 27896 89
all 27897
imp 27898 89
+ 1769 282
= 27900 263
imp 27901 27844
imp 27899 27902
all 27903
all 27904
spec 27863 117 27866
spec 27905 17 27906
spec 27895 5 27907
spec 27883 1 27908
mp 758 27909 2556
mp 761 27910 2556
mp 764 27911 2556
mp 209 27874 27912
subst 1552 5 1 27913 14662
subst 14393 1 5 27914 14646
refl 27793
law 27916
subst 27806 5 1 27915 27917
= 1 27815
refl 763
law 27920
subst 27919 763 254 2556 27921
subst 3637 763 27793 27918 27922
subst 27802 254 27793 27923 2556
mp 27794 27799 27924
mp 27792 2556 27925
intro 27926
gen 27927
mp 27791 2556 27928
intro 27929
dne 27930
mp 37 2556 27931
intro 27932
gen 27933
mp 781 2556 27934
intro 27935
dne 27936
intro 27937
mp 789 2556 2556
intro 27939
intro 27940
mp 791 2556 27941
intro 27942
dne 27943
mp 789 27938 27944
intro 27945
mp 484 2556 2556
intro 27947
intro 27948
mp 791 2556 27949
intro 27950
dne 27951
mp 484 27946 27952
intro 27953
mp 792 27954 2556
intro 27955
mp 782 2556 2556
intro 27957
intro 27958
mp 784 2556 27959
intro 27960
dne 27961
mp 782 27956 27962
intro 27963
intro 21626
intro 27965
mp 784 2556 27966
intro 27967
dne 27968
mp 777 27964 27969
intro 27970
mp 785 27971 2556
intro 27972
intro 27973
gen 27974
gen 27975
gen 27976
gen 27977
mp 798 27789 27978
intro 27979
s 27801
+ 27981 1
= 27982 27801
imp 27983 89
all 27984
imp 27985 89
spec 186 760 2556
+ 27815 1
= 27988 27801
imp 27989 89
all 27990
imp 27991 89
= 27982 27815
imp 27993 89
all 27994
imp 27995 89
* 1119 117
+ 27997 254
s 27998
+ 27999 1
* 1119 17
+ 28001 132
= 28000 28002
imp 28003 89
all 28004
imp 28005 89
+ 28002 1
= 28007 5
imp 28008 89
all 28009
imp 28010 89
= 28000 5
imp 28012 89
all 28013
imp 28014 89
imp 28011 28015
imp 28006 28016
* 1026 132
+ 28018 282
s 28019
+ 28020 1
= 28021 17
imp 28022 89
all 28023
imp 28024 89
= 28021 5
imp 28026 89
all 28027
imp 28028 89
imp 113 28029
imp 28025 28030
all 28031
s 760
spec 130 28033 2556
spec 28032 763 28034
spec 28017 760 28035
+ 27800 255
+ 28037 1
= 28038 27815
imp 28039 89
all 28040
imp 28041 89
= 27982 28037
imp 28043 89
all 28044
imp 28045 89
+ 27997 1119
= 28000 28047
imp 28048 89
all 28049
imp 28050 89
+ 28047 1
= 28052 5
imp 28053 89
all 28054
imp 28055 89
imp 28056 28015
imp 28051 28057
+ 759 261
spec 28032 28059 28034
spec 28058 763 28060
+ 27800 261
+ 28062 1
= 28063 28037
imp 28064 89
all 28065
imp 28066 89
= 27982 28062
imp 28068 89
all 28069
imp 28070 89
+ 27997 255
= 28000 28072
imp 28073 89
all 28074
imp 28075 89
+ 28072 1
= 28077 5
imp 28078 89
all 28079
imp 28080 89
imp 28081 28015
imp 28076 28082
+ 759 280
spec 28032 28084 28034
spec 28083 28059 28085
= 28033 28084
= 27981 1
imp 28088 28015
spec 115 28033 2556
spec 28089 28084 28090
= 1 28062
addS 759 117
law 28093
refl 28084
law 28095
subst 28092 28084 28033 28094 28096
mp 28087 28091 28097
mp 28071 28086 28098
+ 27800 1
= 28100 27800
imp 28101 89
all 28102
imp 28103 89
+ 27997 1
= 28105 27997
imp 28106 89
all 28107
imp 28108 89
+ 27997 5
= 28077 28110
imp 28111 89
all 28112
imp 28113 89
imp 21284 28114
imp 28109 28115
+ 28018 1
= 28117 28018
imp 28118 89
all 28119
imp 28120 89
+ 28018 17
+ 28122 1
+ 28018 5
= 28123 28124
imp 28125 89
all 28126
imp 28127 89
imp 113 28128
imp 28121 28129
all 28130
* 1008 254
+ 28132 1
= 28133 117
imp 28134 89
all 28135
imp 28136 89
+ 28132 17
+ 28138 1
= 28139 140
imp 28140 89
all 28141
imp 28142 89
imp 113 28143
imp 28137 28144
all 28145
all 28146
spec 149 759 2556
spec 28147 759 28148
spec 28131 280 28149
spec 28116 261 28150
spec 97 759 2556
mp 28104 28151 28152
mp 758 28153 2556
mp 28067 28099 28154
mp 28046 28061 28155
+ 4273 1
= 28157 27815
imp 28158 89
all 28159
imp 28160 89
= 28038 4273
imp 28162 89
all 28163
imp 28164 89
= 28052 28001
imp 28166 89
all 28167
imp 28168 89
+ 28001 1
= 28170 5
imp 28171 89
all 28172
imp 28173 89
imp 28174 28056
imp 28169 28175
+ 28018 1026
+ 28177 1
= 28178 17
imp 28179 89
all 28180
imp 28181 89
= 28178 5
imp 28183 89
all 28184
imp 28185 89
imp 113 28186
imp 28182 28187
all 28188
spec 130 28059 2556
spec 28189 762 28190
spec 28176 763 28191
* 255 173
+ 28193 1
= 28194 4273
imp 28195 89
all 28196
imp 28197 89
= 28038 28193
imp 28199 89
all 28200
imp 28201 89
* 1119 280
= 28052 28203
imp 28204 89
all 28205
imp 28206 89
+ 28203 1
= 28208 5
imp 28209 89
all 28210
imp 28211 89
imp 28212 28056
imp 28207 28213
* 261 6
spec 28189 28215 28190
spec 28214 762 28216
= 28059 28215
= 28037 1
imp 28219 28056
spec 115 28059 2556
spec 28220 28215 28221
= 1 28193
mulS 261 5
law 28224
refl 28215
law 28226
subst 28223 28215 28059 28225 28227
mp 28218 28222 28228
mp 28202 28217 28229
= 256 255
imp 28231 89
all 28232
imp 28233 89
= 1120 1119
imp 28235 89
all 28236
imp 28237 89
= 28208 26635
imp 28239 89
all 28240
imp 28241 89
imp 17999 28242
imp 28238 28243
= 1027 1026
imp 28245 89
all 28246
imp 28247 89
* 1026 17
+ 28249 1
= 28250 1769
imp 28251 89
all 28252
imp 28253 89
imp 113 28254
imp 28248 28255
all 28256
= 1009 117
imp 28258 89
all 28259
imp 28260 89
* 1008 17
+ 28262 1
= 28263 153
imp 28264 89
all 28265
imp 28266 89
imp 113 28267
imp 28261 28268
all 28269
all 28270
spec 162 261 2556
spec 28271 261 28272
spec 28257 6 28273
spec 28244 1 28274
spec 97 261 2556
mp 28234 28275 28276
mp 191 28277 2556
mp 28198 28230 28278
mp 28165 28192 28279
= 763 763
spec 28159 17 2556
mp 28281 28282 27921
intro 28283
mp 28161 28280 28284
mp 28042 28156 28285
mp 27996 28036 28286
= 763 760
= 27815 1
imp 28289 28011
spec 115 763 2556
spec 28290 760 28291
= 1 27801
refl 760
law 28294
subst 28293 760 254 2556 28295
subst 28289 254 760 28296 2556
mp 28288 28292 28297
mp 27992 28287 28298
mp 27986 27987 28299
intro 28300
imp 209 89
spec 753 1 2556
spec 752 5 28303
mp 28302 28304 2556
mp 191 28301 28305
intro 28306
dne 28307
intro 28308
intro 28309
intro 28310
gen 28311
gen 28312
gen 28313
gen 28314
gen 28315
gen 28316
mp 773 27980 28317
intro 28318
imp 14393 89
spec 215 1 2556
spec 214 5 28321
mp 209 28322 19085
imp 1647 126
spec 115 5 2556
spec 28324 1 28325
subst 14393 1 5 2556 14646
mp 109 28326 28327
mp 113 2556 28328
intro 28329
mp 28320 28323 28330
intro 28331
gen 28332
gen 28333
mp 754 28319 28334
intro 28335
+ 5 514
= 28337 132
spec 27245 514 2556
* 5 624
+ 17 28340
= 28341 1
spec 18017 514 18836
subst 28342 515 132 27764 28343
mp 28338 28339 28344
intro 28345
mp 27247 2556 28346
intro 28347
gen 28348
mp 518 27759 28349
intro 28350
dne 28351
intro 28352
gen 28353
gen 28354
gen 28355
gen 28356
mp 751 28336 28357
intro 28358
s 21178
* 28360 1
* 27094 17
s 28362
= 28361 28363
imp 28364 89
all 28365
imp 28366 89
imp 1599 28367
all 28368
imp 28369 89
all 28370
imp 209 564
imp 427 28372
all 28373
* 6 282
s 28375
* 28376 1
* 23407 17
s 28378
= 28377 28379
imp 28380 89
all 28381
imp 28382 89
imp 619 28383
all 28384
imp 28385 89
all 28386
imp 28387 89
imp 28374 28388
imp 556 28389
spec 638 17 2556
spec 28390 5 28391
mp 689 28392 2556
mp 696 28393 2556
+ 27099 117
= 5 28395
imp 28396 89
all 28397
imp 28398 89
imp 28399 89
imp 27622 28400
imp 28401 89
imp 888 26761
imp 873 28403
all 28404
all 28405
imp 28406 89
imp 28402 28407
imp 28408 89
imp 28409 89
all 28410
imp 28411 89
s 27761
* 623 254
+ 28414 17
* 28413 28415
+ 254 28416
= 28417 658
imp 28418 89
all 28419
imp 28420 89
imp 28421 89
imp 656 28422
imp 28423 89
* 284 117
s 28425
* 283 289
+ 28427 132
* 28426 28428
+ 289 28429
= 28430 715
imp 28431 89
all 28432
imp 28433 89
imp 28434 89
imp 713 28435
imp 28436 89
imp 722 28437
imp 707 28438
all 28439
all 28440
imp 28441 89
imp 28424 28442
imp 28443 89
s 505
* 499 132
+ 28446 5
* 28445 28447
+ 132 28448
spec 28410 28449 2556
= 25 623
imp 28451 89
all 28452
imp 28453 89
imp 126 27393
spec 180 5 2556
spec 28455 499 28456
= 133 623
imp 28458 89
all 28459
imp 28460 89
= 25 132
imp 28462 89
all 28463
imp 28464 89
imp 18230 126
imp 21091 28466
spec 18168 117 18169
spec 28467 499 28468
mp 28465 28469 2556
+ 23350 1
= 28471 623
imp 28472 89
all 28473
imp 28474 89
= 133 23350
imp 28476 89
all 28477
imp 28478 89
= 12657 22249
imp 28480 89
all 28481
imp 28482 89
+ 22249 1
= 28484 5
imp 28485 89
all 28486
imp 28487 89
imp 28488 18230
imp 28483 28489
= 17595 17
imp 28491 89
all 28492
imp 28493 89
imp 113 21099
imp 28494 28495
all 28496
spec 130 117 2556
spec 28497 223 28498
spec 28490 499 28499
= 117 223
spec 18958 223 18959
= 1 23350
spec 56 117 2556
refl 223
law 28505
subst 28503 223 117 28504 28506
mp 28501 28502 28507
mp 28479 28500 28508
= 28484 759
imp 28510 89
all 28511
imp 28512 89
imp 18230 28513
imp 21055 28514
= 238 255
imp 28516 89
all 28517
imp 28518 89
+ 23464 1
= 28520 4273
imp 28521 89
all 28522
imp 28523 89
imp 113 28524
imp 28519 28525
all 28526
= 28520 153
imp 28528 89
all 28529
imp 28530 89
imp 113 28531
imp 689 28532
all 28533
all 28534
spec 162 51 2556
spec 28535 173 28536
spec 28527 117 28537
spec 28515 117 28538
spec 418 17 2556
mp 21051 28539 28540
spec 97 117 2556
mp 18226 28541 28542
mp 28475 28509 28543
mp 28461 28470 28544
mp 28454 28457 28545
mp 656 2556 28546
* 1 28447
+ 28548 132
* 28549 500
+ 28550 5
= 28449 28551
spec 28419 28549 2556
s 666
* 28554 28415
+ 254 28555
* 1 28415
+ 28557 254
* 28558 624
+ 28559 17
= 28556 28560
s 27623
* 27093 282
+ 28563 5
* 28562 28564
+ 282 28565
* 1 28564
+ 28567 282
* 28568 27094
+ 28569 5
= 28566 28570
all 28571
s 27646
* 283 17
+ 28574 5
* 28573 28575
+ 17 28576
* 1 28575
+ 28578 17
* 28579 284
+ 28580 5
= 28577 28581
all 28582
all 28583
spec 651 499 2556
spec 28584 132 28585
spec 28572 5 28586
spec 28561 1 28587
mp 28552 28553 28588
intro 28589
mp 28421 28547 28590
intro 28591
mp 28424 2556 28592
= 27701 28429
imp 28594 89
all 28595
imp 28596 89
* 26250 1
= 28598 5
imp 28599 89
all 28600
imp 28601 89
= 6414 26287
imp 28603 89
all 28604
imp 28605 89
imp 28606 89
imp 26286 28607
imp 28608 89
imp 28602 28609
imp 26294 28610
+ 28563 117
* 28363 28612
= 174 26296
imp 28614 89
all 28615
imp 28616 89
+ 26301 17
= 270 28618
imp 28619 89
all 28620
imp 28621 89
imp 28622 89
imp 28617 28623
imp 28624 89
* 26296 1
= 28626 5
imp 28627 89
all 28628
imp 28629 89
+ 270 5
= 28631 28618
imp 28632 89
all 28633
imp 28634 89
imp 28635 89
imp 28617 28636
imp 28637 89
imp 28630 28638
imp 28625 28639
all 28640
* 25467 1
= 28642 5
imp 28643 89
all 28644
imp 28645 89
= 9781 25473
imp 28647 89
all 28648
imp 28649 89
imp 28650 89
imp 25471 28651
imp 28652 89
imp 28646 28653
imp 25480 28654
all 28655
all 28656
+ 344 5
= 28658 658
imp 28659 89
all 28660
imp 28661 89
imp 28662 89
imp 656 28663
imp 28664 89
imp 670 28665
imp 25503 28666
all 28667
all 28668
all 28669
spec 684 282 2556
spec 28670 254 28671
spec 28657 5 28672
spec 28641 1 28673
spec 28611 28613 28674
mp 722 28675 2556
= 27701 28426
imp 28677 89
all 28678
imp 28679 89
* 25209 132
s 28681
= 28598 28682
imp 28683 89
all 28684
imp 28685 89
* 28682 5
= 28598 28687
imp 28688 89
all 28689
imp 28690 89
imp 28686 28691
= 28626 17
imp 28693 89
all 28694
imp 28695 89
= 28626 69
imp 28697 89
all 28698
imp 28699 89
imp 28696 28700
all 28701
spec 447 28360 2556
spec 28702 28363 28703
spec 28692 28612 28704
* 25782 1
= 28706 28682
imp 28707 89
all 28708
imp 28709 89
imp 2077 28710
spec 28711 5 2556
mp 707 28712 2556
mp 28680 28705 28713
mp 28597 28676 28714
intro 28715
intro 28716
gen 28717
gen 28718
mp 28441 28593 28719
intro 28720
mp 28444 28450 28721
intro 28722
mp 28412 2556 28723
intro 28724
gen 28725
mp 28371 28394 28726
intro 28727
dne 28728
intro 28729
intro 28730
intro 28731
gen 28732
gen 28733
gen 28734
gen 28735
mp 746 28359 28736
intro 28737
mp 656 2556 2556
intro 28739
intro 28740
mp 664 2556 28741
intro 28742
dne 28743
mp 656 2556 28744
mp 662 2556 2556
intro 28746
intro 28747
mp 664 2556 28748
intro 28749
dne 28750
= 12967 28395
imp 28752 89
all 28753
imp 28754 89
= 27623 17
imp 28756 89
all 28757
+ 289 117
+ 290 132
= 28759 28760
imp 28761 89
all 28762
imp 28763 89
* 8 27094
+ 28765 117
= 12967 28766
spec 28762 8 2556
* 18 284
+ 28769 132
= 13143 28770
* 5 27094
+ 28772 117
= 1 289
refl 282
law 28775
subst 28774 282 28773 2556 28776
* 17 284
+ 28778 132
+ 28779 1
= 28780 28770
* 284 5
= 1 28782
refl 27623
law 28784
subst 28783 27623 17 2556 28785
subst 1532 17 27623 28786 3224
+ 28779 28782
= 28788 1
* 1 12424
* 5 12424
+ 12606 117
+ 28791 28792
+ 5 28793
+ 10331 28794
+ 28790 28795
+ 1 28796
= 1 28770
= 28770 1
+ 28791 12606
+ 5 28800
+ 10331 28801
+ 28790 28802
+ 1 28803
+ 28804 117
* 254 282
* 5 28806
* 17 28806
+ 28808 12609
+ 17 28809
+ 12486 28810
+ 28807 28811
+ 5 28812
+ 28813 132
= 28814 1
+ 28803 117
+ 1 28816
+ 28812 132
+ 5 28818
= 28819 8
= 28818 1
+ 28802 117
+ 28790 28822
+ 28811 132
+ 28807 28824
+ 28807 1
= 28825 28826
= 28824 1
+ 28801 117
+ 10331 28829
+ 28810 132
+ 12486 28831
= 28832 12569
= 28831 1
+ 28800 117
+ 5 28835
+ 28809 132
+ 17 28837
= 28838 25
+ 28809 1
+ 28808 12648
= 28840 28841
* 282 289
* 117 28843
+ 28844 5
+ 28845 1
+ 28844 8
= 28846 28847
all 28848
spec 23 28791 2556
spec 28849 12606 28850
spec 28842 117 28851
refl 28836
law 28853
subst 28839 28835 28793 28852 28854
+ 28810 1
+ 17 28840
= 28856 28857
+ 117 8
= 164 28859
all 28860
spec 23 5 2556
spec 28861 28800 28862
spec 28858 117 28863
subst 28834 28836 28794 28855 28864
refl 28830
law 28866
subst 28833 28829 28794 28865 28867
+ 28811 1
+ 12486 28856
= 28869 28870
spec 13138 28801 13139
spec 28871 117 28872
subst 28828 28830 28795 28868 28873
refl 28823
law 28875
subst 28827 28822 28795 28874 28876
+ 28812 1
+ 28807 28869
= 28878 28879
* 17 28843
+ 28881 5
+ 28882 1
+ 28881 8
= 28883 28884
all 28885
spec 23 28790 2556
spec 28886 28802 28887
spec 28880 117 28888
subst 28821 28823 28796 28877 28889
refl 28817
law 28891
subst 28820 28816 28796 28890 28892
+ 28813 1
+ 5 28878
= 28894 28895
spec 23 1 2556
spec 22 28803 28897
spec 28896 117 28898
subst 28815 28817 28797 28893 28899
= 28770 12584
= 28769 1
+ 12424 254
+ 51 28903
* 13 28904
+ 28806 282
+ 51 28906
* 18070 28907
= 28908 1
+ 28790 10331
+ 1 28910
+ 28911 28801
+ 28807 12486
+ 5 28913
+ 28914 28810
= 28915 1
+ 28910 28801
+ 1 28917
+ 28913 28810
+ 5 28919
= 28920 8
+ 28913 1
+ 28807 12569
= 28922 28923
spec 28886 10331 28887
spec 28924 28801 28925
refl 28918
law 28927
subst 28921 28917 28803 28926 28928
+ 28914 1
+ 5 28922
= 28930 28931
spec 22 28910 28897
spec 28932 28801 28933
subst 28916 28918 28804 28929 28934
* 1 28904
* 5 28904
+ 28936 28937
* 5 28907
* 17 28907
+ 28939 28940
= 28941 1
+ 28911 28937
+ 28914 28940
= 28944 28930
= 28940 1
* 5 28903
+ 13253 28947
* 17 28906
+ 2112 28949
= 28950 1
+ 5 28947
+ 17 28949
= 28953 25
+ 28806 1
* 17 28955
+ 28808 70
= 28956 28957
* 117 8
+ 153 436
= 28959 28960
all 28961
spec 74 5 2556
spec 28962 12424 28963
spec 28958 254 28964
refl 28952
law 28966
subst 28954 28947 28800 28965 28967
+ 1 28949
= 28950 28969
refl 28948
law 28971
subst 28970 13253 5 13291 28972
subst 28951 28952 28801 28968 28973
* 17 238
+ 2112 70
= 28975 28976
spec 28962 51 28963
spec 28977 28903 28978
subst 28946 28948 28801 28974 28979
refl 28943
law 28981
subst 28945 28937 28801 28980 28982
+ 1 28940
= 28941 28984
= 28939 1
* 1 28903
+ 52 28987
* 5 28906
+ 13253 28989
= 28990 1
+ 1 28987
+ 5 28989
= 28993 8
* 5 28955
+ 28807 59
= 28995 28996
spec 74 1 2556
spec 73 12424 28998
spec 28997 254 28999
refl 28992
law 29001
subst 28994 28987 28910 29000 29002
+ 1 28989
= 28990 29004
refl 28988
law 29006
subst 29005 52 1 13335 29007
subst 28991 28992 28911 29003 29008
* 5 238
+ 13253 59
= 29010 29011
spec 73 51 28998
spec 29012 28903 29013
subst 28986 28988 28911 29009 29014
refl 28938
law 29016
subst 28985 28936 28911 29015 29017
subst 28942 28943 28912 28983 29018
* 18070 1
+ 59 70
= 29020 29021
spec 80 1 2556
spec 79 5 29023
spec 29022 28904 29024
subst 28909 28938 28912 29019 29025
subst 28909 28912 28804 28935 29026
* 13 27094
* 18070 284
= 29029 29020
= 284 1
+ 28903 51
+ 28906 51
= 29033 1
+ 51 254
+ 12424 29035
+ 28806 238
+ 51 28955
= 29037 29038
+ 28843 8
+ 28843 1
+ 5 29041
= 29040 29042
all 29043
spec 34 12424 2556
spec 29044 51 29045
spec 29039 254 29046
+ 254 51
+ 12424 29048
+ 28806 6474
= 29050 28955
spec 17712 51 17713
refl 29049
law 29053
subst 29051 29048 29035 29052 29054
+ 28906 1
+ 28806 17595
= 29056 29057
+ 28843 5
+ 29059 1
= 29060 29040
all 29061
spec 23 12424 2556
spec 29062 254 29063
spec 29058 51 29064
subst 29034 29049 29036 29055 29065
subst 29034 29036 28904 29047 29066
s 28903
= 1 29033
+ 28903 0
s 29070
+ 28906 0
s 29072
= 29073 198
add0 28903
law 29075
refl 29071
law 29077
subst 29074 29070 28903 29076 29078
addS 28903 0
law 29080
subst 29034 29071 29068 29079 29081
refl 29032
law 29083
subst 29069 29032 29068 29082 29084
= 284 198
= 283 1
+ 51 132
* 29088 254
* 29035 282
= 29090 1
+ 254 12424
spec 17712 12424 17713
+ 22249 12424
+ 22130 28806
+ 1 28806
= 29095 29096
spec 56 254 2556
refl 29094
law 29099
subst 29097 22249 254 29098 29100
* 29035 1
+ 55 1866
= 29102 29103
spec 9035 132 9036
spec 29104 254 29105
subst 29091 29094 29092 29101 29106
subst 29091 29092 28903 29093 29107
= 283 12478
= 255 1
+ 132 51
spec 12659 51 12660
= 1 29048
= 29048 1
s 18501
+ 254 0
s 29116
= 29117 198
add0 132
law 29119
refl 29115
law 29121
subst 29118 18501 132 29120 29122
addS 132 0
law 29124
subst 29114 29115 261 29123 29125
refl 29111
law 29127
subst 29113 29111 261 29126 29128
subst 29110 29111 29088 29112 29129
refl 27093
law 29131
subst 29109 261 29088 29130 29132
subst 29087 29089 28903 29108 29133
refl 27094
law 29135
subst 29086 27093 28903 29134 29136
subst 29031 29068 29032 29085 29137
subst 29031 29032 28904 29067 29138
refl 29028
law 29140
subst 29030 27094 28904 29139 29141
= 28769 290
refl 28765
law 29144
subst 29143 8 13 18837 29145
subst 28902 29028 28905 29142 29146
subst 28902 28905 28804 29027 29147
refl 28766
law 29149
subst 28901 28765 28804 29148 29150
subst 28799 28805 28797 28900 29151
subst 28798 28766 28797 29152 29150
+ 28794 28911
+ 12609 132
+ 28808 29155
+ 17 29156
+ 29157 28914
= 29158 1
+ 10331 28793
+ 28790 29160
+ 1 29161
+ 5 29162
+ 12486 29156
+ 28807 29164
+ 5 29165
+ 17 29166
= 29167 1
+ 5 29161
+ 1 29169
+ 17 29165
+ 5 29171
= 29172 8
= 29171 1
+ 5 29160
+ 28790 29175
+ 17 29164
+ 28807 29177
= 29178 28826
+ 17 12569
+ 12486 25
= 29180 29181
+ 5 118
= 28859 29183
all 29184
spec 34 5 2556
spec 29185 10331 29186
spec 29182 28793 29187
refl 29176
law 29189
subst 29179 29175 28795 29188 29190
+ 17 28826
+ 28807 25
= 29192 29193
spec 29185 28790 29186
spec 29194 29160 29195
subst 29174 29176 28796 29191 29196
refl 29170
law 29198
subst 29173 29169 28796 29197 29199
spec 29185 1 29186
spec 32 29161 29201
subst 29168 29170 28797 29200 29202
+ 28793 28911
+ 5 29204
+ 29156 28914
+ 17 29206
= 29207 25
= 29206 1
+ 10331 28792
+ 28790 29210
+ 1 29211
+ 28791 29212
+ 12486 29155
+ 28807 29214
+ 5 29215
+ 28808 29216
= 29217 1
+ 28791 29211
+ 1 29219
+ 28808 29215
+ 5 29221
= 29222 8
= 29221 1
+ 28791 29210
+ 28790 29225
+ 28808 29214
+ 28807 29227
= 29228 28826
+ 28808 12569
+ 28808 1
+ 12486 29231
= 29230 29232
+ 28844 1
+ 5 29234
= 28847 29235
all 29236
spec 34 28791 2556
spec 29237 10331 29238
spec 29233 28792 29239
refl 29226
law 29241
subst 29229 29225 29160 29240 29242
+ 28808 28826
+ 28807 29231
= 29244 29245
spec 29237 28790 29238
spec 29246 29210 29247
subst 29224 29226 29161 29243 29248
refl 29220
law 29250
subst 29223 29219 29161 29249 29251
+ 28808 8
+ 5 29231
= 29253 29254
spec 29237 1 29238
spec 29255 29211 29256
subst 29218 29220 29162 29252 29257
+ 28792 28911
+ 28791 29259
+ 29155 28914
+ 28808 29261
= 29262 29231
= 29261 1
+ 28790 12529
+ 1 29265
+ 12606 29266
+ 28807 12531
+ 5 29268
+ 12609 29269
= 29270 1
+ 12606 29265
+ 1 29272
+ 12609 29268
+ 5 29274
= 29275 8
= 29274 1
+ 12606 12529
+ 28790 29278
+ 12609 12531
+ 28807 29280
= 29281 28826
+ 12609 12569
+ 12486 12648
= 29283 29284
+ 12854 1
+ 5 29286
= 13171 29287
all 29288
spec 34 12606 2556
spec 29289 10331 29290
spec 29285 117 29291
refl 29279
law 29293
subst 29282 29278 29210 29292 29294
+ 12609 28826
+ 28807 12648
= 29296 29297
spec 29289 28790 29290
spec 29298 12529 29299
subst 29277 29279 29211 29295 29300
refl 29273
law 29302
subst 29276 29272 29211 29301 29303
+ 12609 8
+ 5 12648
= 29305 29306
spec 29289 1 29290
spec 29307 29265 29308
subst 29271 29273 29212 29304 29309
+ 117 28911
+ 12606 29311
+ 132 28914
+ 12609 29313
= 29314 12648
= 29313 1
+ 117 28910
+ 1 29317
+ 132 28913
+ 5 29319
= 29320 8
= 29319 1
+ 28790 12583
+ 28807 13091
= 29324 28826
refl 29323
law 29326
subst 29325 12583 12529 12587 29327
+ 132 28826
+ 28807 133
= 29329 29330
+ 254 8
+ 5 12657
= 29332 29333
all 29334
spec 34 117 2556
spec 29335 28790 29336
spec 29331 10331 29337
subst 29322 29323 29265 29328 29338
refl 29318
law 29340
subst 29321 29317 29265 29339 29341
spec 29335 1 29336
spec 13085 28910 29343
subst 29316 29318 29266 29342 29344
refl 29312
law 29346
subst 29315 29311 29266 29345 29347
+ 29155 1
+ 12609 133
= 29349 29350
spec 13173 117 13174
spec 29351 28911 29352
subst 29264 29312 29267 29348 29353
subst 29264 29267 29212 29310 29354
refl 29260
law 29356
subst 29263 29259 29212 29355 29357
+ 29156 1
+ 28808 29349
= 29359 29360
spec 28849 28792 28850
spec 29361 28911 29362
subst 29209 29260 29213 29358 29363
subst 29209 29213 29162 29258 29364
refl 29205
law 29366
subst 29208 29204 29162 29365 29367
+ 29157 1
+ 17 29359
= 29369 29370
spec 28861 28793 28862
spec 29371 28911 29372
subst 29159 29205 29163 29368 29373
subst 29159 29163 28797 29203 29374
+ 28794 27623
+ 29157 28782
= 29377 29369
= 28782 1
* 28904 1
* 28907 5
= 29381 1
* 28903 1
+ 55 29383
* 28906 5
+ 239 29385
= 29386 1
+ 1 29383
+ 5 29385
= 29389 8
= 29385 1
* 12424 1
+ 29392 1866
* 28806 5
+ 29394 2142
= 29395 1
+ 28790 1866
+ 28807 2142
= 29398 28826
refl 29397
law 29400
subst 29399 1866 10331 12497 29401
= 29395 13114
= 29394 1
* 132 10331
* 254 12486
= 29406 1
* 12765 254
* 12606 1
* 5 1866
= 29409 29410
spec 85 132 12490
spec 29411 254 29412
* 1573 254
* 1863 282
= 29415 12478
spec 12837 1 12838
refl 29414
law 29418
subst 29416 1573 12765 29417 29419
= 1 29415
* 1863 1
* 254 59
= 29422 29423
all 12504
spec 86 132 2556
spec 29425 1 29426
spec 29424 254 29427
subst 29421 29414 29405 29428 29419
subst 29407 29414 29408 29420 29429
subst 29407 29408 28790 29413 29430
* 132 1866
* 254 2142
= 29433 1866
refl 29432
law 29435
subst 29434 1866 10331 12497 29436
* 28806 1
* 254 2144
= 29438 29439
spec 29425 254 29426
spec 29440 1 29441
subst 29404 29432 29405 29437 29442
subst 29404 29405 28790 29431 29443
refl 29393
law 29445
subst 29403 29392 28790 29444 29446
subst 29396 29397 28910 29402 29447
* 28906 1
+ 29438 2144
= 29449 29450
* 29059 1
* 28843 1
+ 29453 59
= 29452 29454
all 29455
spec 80 12424 2556
spec 29456 254 29457
spec 29451 1 29458
subst 29391 29393 28910 29448 29459
refl 29388
law 29461
subst 29390 29383 28910 29460 29462
+ 1 29385
= 29386 29464
spec 56 1 2556
refl 29384
law 29467
subst 29465 55 1 29466 29468
subst 29387 29388 28911 29463 29469
* 28907 1
+ 55 29449
= 29471 29472
spec 9035 28903 9036
spec 29473 1 29474
subst 29382 29384 28911 29470 29475
= 28782 64
subst 29477 27094 28904 29139 28785
subst 29379 29380 28911 29476 29478
refl 29376
law 29480
subst 29378 27623 28911 29479 29481
+ 1 28782
= 28788 29483
= 28779 1
= 28779 12584
= 28778 1
= 28778 70
refl 28772
law 29489
subst 29488 27094 28904 29139 29490
subst 29487 28937 28801 28980 29491
refl 28773
law 29493
subst 29486 28772 28801 29492 29494
subst 29485 28829 28794 28865 29495
+ 28773 27623
refl 29497
law 29498
subst 29484 28773 28794 29496 29499
subst 28789 29376 29154 29482 29500
subst 28789 29154 28797 29375 29501
subst 28789 28797 28766 29153 29502
subst 28781 27623 17 28787 29503
subst 28771 28773 282 28777 29504
mp 28767 28768 29505
intro 29506
mp 28764 2556 29507
intro 29508
gen 29509
mp 28758 2556 29510
intro 29511
dne 29512
mp 28755 2556 29513
intro 29514
gen 29515
mp 661 28751 29516
intro 29517
dne 29518
mp 675 28745 29519
intro 29520
intro 29521
intro 29522
gen 29523
gen 29524
gen 29525
gen 29526
gen 29527
mp 685 28738 29528
intro 29529
* 856 1632
+ 117 29531
= 29532 1
* 1 12471
* 1 2195
* 117 117
* 17 29536
* 1 29537
+ 17 2195
+ 5 29539
+ 29538 29540
+ 29535 29541
+ 29534 29542
+ 64 29543
* 5 1632
+ 29545 117
* 29546 261
+ 29547 17
= 1 29548
= 29548 1
+ 29538 29539
+ 29535 29551
+ 29534 29552
+ 64 29553
+ 29554 5
* 5 2193
* 5 12413
* 132 132
* 117 29558
* 5 29559
+ 117 12413
+ 29560 29561
+ 29557 29562
+ 29556 29563
+ 12620 29564
+ 29565 17
= 29566 1
+ 29553 5
+ 64 29568
+ 29564 17
+ 12620 29570
+ 12620 1
= 29571 29572
= 29570 1
+ 29552 5
+ 29534 29575
+ 29563 17
+ 29556 29577
+ 29556 1
= 29578 29579
= 29577 1
+ 29551 5
+ 29535 29582
+ 29562 17
+ 29557 29584
+ 29557 1
= 29585 29586
= 29584 1
+ 29539 5
+ 29538 29589
+ 29561 17
+ 29560 29591
+ 29560 1
= 29592 29593
= 29591 1
+ 5 2195
+ 17 29596
+ 117 25
+ 17 118
= 29598 29599
spec 13086 5 13087
spec 29600 2195 29601
+ 2195 5
+ 17 29603
+ 12413 17
+ 117 29605
= 29606 118
spec 12464 5 12465
refl 29604
law 29609
subst 29607 29603 29596 29608 29610
+ 29561 1
+ 117 12462
= 29612 29613
spec 13103 2195 13104
spec 29614 5 29615
subst 29595 29604 29597 29611 29616
subst 29595 29597 29540 29602 29617
refl 29590
law 29619
subst 29594 29589 29540 29618 29620
+ 29562 1
+ 29560 29612
= 29622 29623
* 254 254
* 132 29625
* 17 29626
+ 29627 5
+ 29628 1
+ 29627 8
= 29629 29630
all 29631
spec 23 29538 2556
spec 29632 29539 29633
spec 29624 5 29634
subst 29588 29590 29541 29621 29635
refl 29583
law 29637
subst 29587 29582 29541 29636 29638
+ 29563 1
+ 29557 29622
= 29640 29641
* 17 12424
+ 29643 5
+ 29644 1
+ 29643 8
= 29645 29646
all 29647
spec 23 29535 2556
spec 29648 29551 29649
spec 29642 5 29650
subst 29581 29583 29542 29639 29651
refl 29576
law 29653
subst 29580 29575 29542 29652 29654
+ 29564 1
+ 29556 29640
= 29656 29657
* 17 12411
+ 29659 5
+ 29660 1
+ 29659 8
= 29661 29662
all 29663
spec 23 29534 2556
spec 29664 29552 29665
spec 29658 5 29666
subst 29574 29576 29543 29655 29667
refl 29569
law 29669
subst 29573 29568 29543 29668 29670
+ 29565 1
+ 12620 29656
= 29672 29673
+ 29603 1
+ 2195 8
= 29675 29676
all 29677
spec 23 64 2556
spec 29678 29553 29679
spec 29674 5 29680
subst 29567 29569 29544 29671 29681
= 29548 42
= 29547 1
+ 29535 17
+ 64 29685
+ 51 117
* 29686 29687
+ 29557 117
+ 12620 29689
* 29690 29088
= 29691 1
+ 64 29534
+ 29693 29552
+ 12620 29556
+ 29695 1
+ 12620 29579
= 29696 29697
spec 29678 29534 29679
spec 29698 29552 29699
* 64 29687
* 29685 29687
+ 29701 29702
* 12620 29088
* 29689 29088
+ 29704 29705
= 29706 1
+ 29693 29702
+ 29695 29705
= 29709 29696
= 29705 1
+ 29535 29538
+ 29712 29539
+ 29557 29560
+ 29714 1
+ 29557 29593
= 29715 29716
spec 29648 29538 29649
spec 29717 29539 29718
* 29535 29687
* 17 29687
+ 29720 29721
* 29557 29088
* 117 29088
+ 29723 29724
= 29725 1
+ 29712 29721
+ 29714 29724
= 29728 29715
= 29724 1
+ 2112 2195
+ 2099 12413
= 29732 12463
spec 53 17 2556
refl 29731
law 29735
subst 29733 2112 17 29734 29736
* 117 238
+ 2099 436
= 29738 29739
spec 12576 51 12577
spec 29740 117 29741
subst 29730 29731 29539 29737 29742
refl 29727
law 29744
subst 29729 29721 29539 29743 29745
+ 1 29724
= 29725 29747
= 29723 1
* 29535 51
* 29535 117
+ 29750 29751
* 29557 51
* 29557 132
+ 29753 29754
= 29755 1
+ 29535 29751
+ 29557 29754
= 29758 29586
= 29754 1
* 2195 117
* 1 29761
* 12413 132
* 5 29763
= 29764 59
* 12413 1
* 117 1573
= 29766 29767
spec 12559 117 12560
spec 29768 117 29769
refl 29762
law 29771
subst 29765 29761 29537 29770 29772
* 29557 1
* 5 29766
= 29774 29775
spec 85 2195 12490
spec 29776 117 29777
subst 29760 29762 29538 29773 29778
refl 29757
law 29780
subst 29759 29751 29538 29779 29781
+ 1 29754
= 29755 29783
spec 53 29535 2556
refl 29752
law 29786
subst 29784 29750 29535 29785 29787
subst 29756 29757 29712 29782 29788
* 29557 238
+ 29753 29774
= 29790 29791
* 29643 8
* 29643 5
* 29643 1
+ 29794 29795
= 29793 29796
all 29797
spec 74 29535 2556
spec 29798 51 29799
spec 29792 117 29800
subst 29749 29752 29712 29789 29801
refl 29722
law 29803
subst 29748 29720 29712 29802 29804
subst 29726 29727 29713 29746 29805
* 29689 1
+ 29774 436
= 29807 29808
* 29644 1
+ 29795 59
= 29810 29811
all 29812
spec 80 29535 2556
spec 29813 17 29814
spec 29809 29687 29815
subst 29711 29722 29713 29806 29816
subst 29711 29713 29552 29719 29817
refl 29708
law 29819
subst 29710 29702 29552 29818 29820
+ 1 29705
= 29706 29822
= 29704 1
* 64 51
* 64 117
+ 29825 29826
* 12620 51
* 12620 132
+ 29828 29829
= 29830 1
+ 64 29826
+ 12620 29829
= 29833 29572
* 12620 1
* 5 70
= 29835 29836
spec 85 5 12490
spec 29837 117 29838
refl 29832
law 29840
subst 29834 29826 29534 29839 29841
+ 1 29829
= 29830 29843
spec 53 64 2556
refl 29827
law 29846
subst 29844 29825 64 29845 29847
subst 29831 29832 29693 29842 29848
* 12620 238
+ 29828 29835
= 29850 29851
* 2195 8
* 2195 5
+ 29854 12622
= 29853 29855
all 29856
spec 74 64 2556
spec 29857 51 29858
spec 29852 117 29859
subst 29824 29827 29693 29849 29860
refl 29703
law 29862
subst 29823 29701 29693 29861 29863
subst 29707 29708 29694 29821 29864
* 29690 1
+ 29835 29807
= 29866 29867
* 29603 1
+ 12622 59
= 29869 29870
all 29871
spec 80 64 2556
spec 29872 29685 29873
spec 29868 29687 29874
subst 29692 29703 29694 29865 29875
subst 29692 29694 29554 29700 29876
* 29686 280
* 29690 261
= 29879 29866
= 261 1
+ 117 51
spec 12585 51 12586
= 1 29111
= 29111 1
s 18362
= 29115 198
refl 29886
law 29888
subst 29887 18362 117 20618 29889
addS 117 0
law 29891
subst 29885 29886 280 29890 29892
refl 29882
law 29894
subst 29884 29882 280 29893 29895
subst 29881 29882 29687 29883 29896
refl 29878
law 29898
subst 29880 280 29687 29897 29899
* 1 261
= 29547 29901
= 29546 1
+ 64 29535
+ 29904 17
+ 12620 29557
+ 29906 1
+ 12620 29586
= 29907 29908
spec 29678 29535 29679
spec 29909 17 29910
= 29546 13143
= 29545 1
* 1 29596
* 5 25
+ 12620 59
= 29915 29916
spec 73 5 28998
spec 29917 2195 29918
= 29545 59
= 1632 1
= 1632 42
refl 641
law 29923
subst 29922 545 2195 12768 29924
subst 29921 29603 29596 29608 29925
refl 644
law 29927
subst 29920 641 29596 29926 29928
subst 29913 29914 29904 29919 29929
refl 645
law 29931
subst 29912 644 29904 29930 29932
subst 29903 29905 29686 29911 29933
refl 646
law 29935
subst 29902 645 29686 29934 29936
subst 29684 29878 29688 29900 29937
subst 29684 29688 29554 29877 29938
refl 647
law 29940
subst 29683 646 29554 29939 29941
subst 29550 29555 29544 29682 29942
subst 29549 647 29544 29943 29941
+ 29538 29596
+ 29535 29945
+ 29534 29946
+ 64 29947
+ 17 29948
+ 17 12413
+ 29560 29950
+ 29557 29951
+ 29556 29952
+ 12620 29953
+ 117 29954
= 29955 1
+ 17 29947
+ 64 29957
+ 117 29953
+ 12620 29959
= 29960 29572
= 29959 1
+ 17 29946
+ 29534 29963
+ 117 29952
+ 29556 29965
= 29966 29579
= 29965 1
+ 17 29945
+ 29535 29969
+ 117 29951
+ 29557 29971
= 29972 29586
= 29971 1
+ 29538 29597
+ 117 29950
+ 29560 29976
= 29977 29593
refl 29975
law 29979
subst 29978 29597 29540 29602 29980
+ 117 29593
+ 29560 118
= 29982 29983
spec 13086 29538 13087
spec 29984 29596 29985
subst 29974 29975 29541 29981 29986
refl 29970
law 29988
subst 29973 29969 29541 29987 29989
+ 117 29586
+ 29557 118
= 29991 29992
spec 13086 29535 13087
spec 29993 29945 29994
subst 29968 29970 29542 29990 29995
refl 29964
law 29997
subst 29967 29963 29542 29996 29998
+ 117 29579
+ 29556 118
= 30000 30001
spec 13086 29534 13087
spec 30002 29946 30003
subst 29962 29964 29543 29999 30004
refl 29958
law 30006
subst 29961 29957 29543 30005 30007
+ 117 29572
+ 12620 118
= 30009 30010
spec 13086 64 13087
spec 30011 29947 30012
subst 29956 29958 29544 30008 30013
= 29532 118
= 29531 1
+ 1 12495
+ 51 30017
* 30018 29596
* 5 132
+ 5 30020
+ 51 30021
* 30022 29950
= 30023 1
+ 29534 29712
+ 64 30025
+ 29596 30026
+ 29556 29714
+ 12620 30028
+ 29950 30029
= 30030 1
+ 29538 2195
+ 29535 30032
+ 29534 30033
+ 64 30034
+ 5 30035
+ 29560 12413
+ 29557 30037
+ 29556 30038
+ 12620 30039
+ 17 30040
= 30041 1
+ 5 30034
+ 64 30043
+ 17 30039
+ 12620 30045
= 30046 29572
= 30045 1
+ 5 30033
+ 29534 30049
+ 17 30038
+ 29556 30051
= 30052 29579
= 30051 1
+ 5 30032
+ 29535 30055
+ 17 30037
+ 29557 30057
= 30058 29586
+ 17 29593
+ 29560 25
= 30060 30061
spec 29185 29538 29186
spec 30062 2195 30063
refl 30056
law 30065
subst 30059 30055 29945 30064 30066
+ 17 29586
+ 29557 25
= 30068 30069
spec 29185 29535 29186
spec 30070 30032 30071
subst 30054 30056 29946 30067 30072
refl 30050
law 30074
subst 30053 30049 29946 30073 30075
+ 17 29579
+ 29556 25
= 30077 30078
spec 29185 29534 29186
spec 30079 30033 30080
subst 30048 30050 29947 30076 30081
refl 30044
law 30083
subst 30047 30043 29947 30082 30084
+ 17 29572
+ 12620 25
= 30086 30087
spec 29185 64 29186
spec 30088 30034 30089
subst 30042 30044 29948 30085 30090
+ 2195 30026
+ 5 30092
+ 12413 30029
+ 17 30094
= 30095 25
= 30094 1
+ 2195 30025
+ 64 30098
+ 12413 30028
+ 12620 30100
= 30101 29572
= 30100 1
+ 2195 29712
+ 29534 30104
+ 12413 29714
+ 29556 30106
= 30107 29579
= 30106 1
+ 2195 29538
+ 29535 30110
+ 12413 29560
+ 29557 30112
= 30113 29586
spec 12464 29538 12465
refl 30111
law 30116
subst 30114 30110 30032 30115 30117
+ 12413 29586
+ 29557 12462
= 30119 30120
+ 12424 8
+ 12424 1
+ 5 30123
= 30122 30124
all 30125
spec 34 2195 2556
spec 30126 29535 30127
spec 30121 29538 30128
subst 30109 30111 30033 30118 30129
refl 30105
law 30131
subst 30108 30104 30033 30130 30132
+ 12413 29579
+ 29556 12462
= 30134 30135
spec 30126 29534 30127
spec 30136 29712 30137
subst 30103 30105 30034 30133 30138
refl 30099
law 30140
subst 30102 30098 30034 30139 30141
+ 12413 29572
+ 12620 12462
= 30143 30144
spec 30126 64 30127
spec 30145 30025 30146
subst 30097 30099 30035 30142 30147
refl 30093
law 30149
subst 30096 30092 30035 30148 30150
+ 29950 1
+ 17 12462
= 30152 30153
spec 28861 2195 28862
spec 30154 30026 30155
subst 30031 30093 30036 30151 30156
subst 30031 30036 29948 30091 30157
* 51 29596
* 30017 29596
+ 30159 30160
* 51 29950
* 30021 29950
+ 30162 30163
= 30164 1
+ 29596 30160
+ 29950 30163
= 30167 30152
= 30163 1
+ 29534 29538
+ 29904 30170
+ 29556 29560
+ 29906 30172
= 30173 1
+ 29535 30170
+ 64 30175
+ 29557 30172
+ 12620 30177
= 30178 29572
+ 29557 29579
+ 29556 29586
= 30180 30181
+ 29643 1
+ 5 30183
= 29646 30184
all 30185
spec 34 29535 2556
spec 30186 29534 30187
spec 30182 29538 30188
refl 30176
law 30190
subst 30179 30175 30025 30189 30191
spec 29909 30170 29910
subst 30174 30176 30026 30192 30193
* 12495 29596
+ 29914 30195
* 5 29950
* 30020 29950
+ 30197 30198
= 30199 1
+ 29904 30195
+ 29906 30198
= 30202 29907
= 30198 1
* 12495 5
* 12495 2195
+ 30205 30206
* 30020 17
* 30020 12413
+ 30208 30209
= 30210 1
+ 29534 30206
+ 29556 30209
= 30213 29579
= 30209 1
* 117 2195
* 1 30216
* 132 12413
* 5 30218
= 30219 59
= 30218 1
* 545 117
* 1631 132
= 30223 12765
refl 30222
law 30225
subst 30224 545 2195 12768 30226
= 1 30223
* 1631 1
* 132 436
= 30229 30230
all 29424
spec 86 117 2556
spec 30232 17 30233
spec 30231 117 30234
subst 30228 30222 30216 30235 30226
subst 30221 30222 29761 30227 30236
subst 30221 29761 29537 29770 30237
refl 30217
law 30239
subst 30220 30216 29537 30238 30240
* 30020 1
* 5 1573
= 30242 30243
spec 85 117 12490
spec 30244 2195 30245
subst 30215 30217 29538 30241 30246
refl 30212
law 30248
subst 30214 30206 29538 30247 30249
+ 1 30209
= 30210 30251
= 30208 1
* 1 153
* 5 151
= 30255 59
spec 12766 5 12767
refl 30254
law 30258
subst 30256 153 12471 30257 30259
spec 30244 5 30245
subst 30253 30254 29534 30260 30261
refl 30207
law 30263
subst 30252 30205 29534 30262 30264
subst 30211 30212 30170 30250 30265
* 30020 25
+ 30208 30242
= 30267 30268
* 12372 8
* 12372 5
* 12372 1
+ 30271 30272
= 30270 30273
all 30274
spec 74 12495 2556
spec 30275 5 30276
spec 30269 2195 30277
subst 30204 30207 30170 30266 30278
refl 30201
law 30280
subst 30203 30195 30170 30279 30281
+ 1 30198
= 30199 30283
refl 30196
law 30285
subst 30284 29914 29904 29919 30286
subst 30200 30201 30171 30282 30287
* 30021 1
+ 59 30242
= 30289 30290
spec 79 12495 29023
spec 30291 29596 30292
subst 30169 30196 30171 30288 30293
subst 30169 30171 30026 30194 30294
refl 30166
law 30296
subst 30168 30160 30026 30295 30297
+ 1 30163
= 30164 30299
= 30162 1
* 51 2195
+ 239 30302
* 51 12413
+ 23464 30304
= 30305 1
+ 5 30302
+ 17 30304
= 30308 25
spec 56 2195 2556
refl 30307
law 30311
subst 30309 30302 2195 30310 30312
+ 1 30304
= 30305 30314
spec 56 5 2556
refl 30303
law 30317
subst 30315 239 5 30316 30318
subst 30306 30307 29596 30313 30319
* 51 25
+ 23464 55
= 30321 30322
* 51 8
+ 239 55
= 30324 30325
all 30326
spec 74 51 2556
spec 30327 5 30328
spec 30323 2195 30329
subst 30301 30303 29596 30320 30330
refl 30161
law 30332
subst 30300 30159 29596 30331 30333
subst 30165 30166 30027 30298 30334
* 30022 1
+ 55 30289
= 30336 30337
spec 9035 30017 9036
spec 30338 29596 30339
subst 30024 30161 30027 30335 30340
subst 30024 30027 29948 30158 30341
* 30018 641
* 30022 1632
= 30344 30336
refl 30343
law 30346
subst 30345 641 29596 29926 30347
* 1 1632
= 29531 30349
= 856 1
+ 30017 51
+ 30021 51
= 30353 1
+ 51 12495
+ 1 30355
+ 5 238
= 30357 9062
spec 34 1 2556
spec 33 51 30359
spec 30358 12495 30360
+ 12495 51
+ 1 30362
+ 30020 51
+ 5 30364
= 30365 8
+ 30020 1
+ 1 30020
= 30367 30368
spec 15 12495 2556
spec 30369 51 30370
refl 30363
law 30372
subst 30366 30362 30355 30371 30373
+ 30021 1
+ 5 30367
= 30375 30376
spec 22 12495 28897
spec 30377 51 30378
subst 30354 30363 30356 30374 30379
subst 30354 30356 30018 30361 30380
s 30017
= 1 30353
+ 30017 0
s 30384
+ 30021 0
s 30386
= 30387 198
add0 30017
law 30389
refl 30385
law 30391
subst 30388 30384 30017 30390 30392
addS 30017 0
law 30394
subst 30354 30385 30382 30393 30395
refl 30352
law 30397
subst 30383 30352 30382 30396 30398
= 856 198
= 759 1
* 29687 1
* 29088 5
= 30403 1
+ 55 436
+ 239 1571
= 30406 1
+ 1 436
+ 5 1571
= 30409 8
refl 30408
law 30411
subst 30410 436 12495 18779 30412
+ 1 1571
= 30406 30414
refl 30405
law 30416
subst 30415 55 1 29466 30417
subst 30407 30408 30017 30413 30418
* 29088 1
+ 55 1573
= 30420 30421
spec 9035 117 9036
spec 30422 1 30423
subst 30404 30405 30017 30419 30424
= 759 64
refl 485
law 30427
subst 30426 280 29687 29897 30428
subst 30401 30402 30017 30425 30429
refl 640
law 30431
subst 30400 485 30017 30430 30432
subst 30351 30382 30352 30399 30433
subst 30351 30352 30018 30381 30434
refl 642
law 30436
subst 30350 640 30018 30435 30437
subst 30016 30343 30019 30348 30438
subst 30016 30019 29948 30342 30439
refl 643
law 30441
subst 30015 642 29948 30440 30442
subst 29533 29949 29544 30014 30443
subst 29533 29544 647 29944 30444
gen 30445
gen 30446
gen 30447
gen 30448
mp 652 29530 30449
intro 30450
imp 619 28367
all 30452
imp 30453 89
all 30454
imp 30455 89
imp 209 30456
all 30457
spec 30457 1 2556
spec 97 1 2556
mp 97 30459 30460
intro 30461
imp 484 28367
all 30463
imp 30464 89
all 30465
imp 30466 89
imp 575 30467
imp 30457 30468
all 30469
= 7 0
imp 30471 89
all 30472
imp 30473 89
imp 30474 630
all 30475
imp 30476 89
all 30477
imp 30478 89
imp 102 30479
ind 30457
s 21112
* 30482 1
* 500 0
s 30484
= 30483 30485
imp 30486 89
all 30487
imp 30488 89
imp 30474 30489
all 30490
spec 30477 0 2556
spec 186 1 2556
imp 102 191
imp 27008 30494
spec 18077 0 18078
spec 30495 1 30496
mp 30474 30497 2556
mp 102 30498 19186
mp 185 30493 30499
intro 30500
dne 30501
intro 30502
gen 30503
mp 30491 30492 30504
intro 30505
intro 30506
mp 30480 30481 30507
spec 27582 5 27583
mp 107 30509 27585
mp 575 30510 2556
mp 209 2556 30511
* 284 17
s 30513
= 28377 30514
imp 30515 89
all 30516
imp 30517 89
imp 21595 30518
all 30519
imp 30520 89
all 30521
imp 30522 89
* 580 5
= 30524 28562
imp 30525 89
all 30526
imp 30527 89
imp 30528 89
all 30529
* 709 5
= 30531 28573
imp 30532 89
all 30533
imp 30534 89
imp 30535 89
all 30536
imp 30537 89
imp 1599 30538
imp 18226 30539
imp 27123 30540
imp 1688 30541
imp 21103 27166
imp 427 30543
all 30544
* 875 5
s 28598
= 30546 30547
imp 30548 89
all 30549
imp 30550 89
imp 30551 89
all 30552
imp 30553 89
imp 575 30554
imp 27247 30555
imp 30545 30556
imp 14667 30557
all 30558
= 59 263
imp 30560 89
all 30561
imp 30562 89
imp 560 30563
imp 427 30564
all 30565
* 907 5
* 26395 1
s 30568
= 30567 30569
imp 30570 89
all 30571
imp 30572 89
imp 30573 89
all 30574
imp 30575 89
imp 575 30576
imp 571 30577
imp 30566 30578
imp 14651 30579
all 30580
all 30581
spec 596 117 2556
spec 30582 17 30583
spec 30559 17 30584
spec 30542 5 30585
mp 556 30586 2556
mp 567 30587 2556
mp 18222 30588 18266
mp 928 30589 2556
* 25209 17
s 30591
= 28706 30592
imp 30593 89
all 30594
imp 30595 89
imp 21610 30596
all 30597
imp 30598 89
all 30599
imp 30600 89
= 7 1119
imp 30602 89
all 30603
imp 30604 89
* 27404 1
* 25747 17
s 30607
= 30606 30608
imp 30609 89
all 30610
imp 30611 89
imp 30605 30612
all 30613
imp 30614 89
all 30615
imp 30616 89
* 132 30592
+ 30618 17
* 25209 30619
s 30620
= 28706 30621
imp 30622 89
all 30623
imp 30624 89
imp 21610 30625
all 30626
* 17 28562
+ 30628 1
spec 30615 30629 2556
* 907 1
= 30631 5
imp 30632 89
all 30633
imp 30634 89
s 28782
* 28426 30636
* 117 30636
+ 30638 5
* 284 30639
s 30640
= 1 30621
* 25209 1
s 30643
* 132 30644
+ 30645 1
* 25209 30646
s 30647
* 28682 30644
= 30648 30649
* 25747 1
s 30651
* 5 30652
+ 30653 1
* 25747 30654
s 30655
* 25747 5
s 30657
* 30658 30652
= 30656 30659
all 30660
spec 607 284 2556
spec 30661 117 30662
spec 30650 5 30663
refl 30641
law 30665
subst 30642 30641 30637 30664 30666
imp 3250 89
* 28682 30592
= 28706 30669
imp 30670 89
all 30671
imp 30672 89
* 25747 254
s 30674
= 30631 30675
imp 30676 89
all 30677
imp 30678 89
* 30675 5
= 30631 30680
imp 30681 89
all 30682
imp 30683 89
imp 30679 30684
= 28642 17
imp 30686 89
all 30687
imp 30688 89
= 28642 69
imp 30690 89
all 30691
imp 30692 89
imp 30689 30693
all 30694
* 198 282
s 30696
spec 447 30697 2556
spec 30695 28426 30698
spec 30685 30636 30699
= 30606 30675
imp 30701 89
all 30702
imp 30703 89
imp 2077 30704
spec 30705 1 2556
spec 214 132 28321
spec 450 1 2556
spec 449 132 30708
mp 21610 30709 2556
mp 26548 30707 30710
mp 30668 30711 2556
mp 1640 30706 30712
mp 28710 30700 30713
mp 30673 2556 30714
intro 30715
* 25747 117
s 30717
* 30675 30718
= 30606 30719
imp 30720 89
all 30721
imp 30722 89
subst 14393 1 132 2556 14646
* 1119 263
s 30725
* 30726 1
= 30727 5
imp 30728 89
all 30729
imp 30730 89
* 30636 28426
= 1 30669
* 28682 1
* 1 28682
= 30734 30735
spec 66 28426 2556
spec 30736 30636 30737
refl 30637
law 30739
subst 30733 30637 30732 30738 30740
* 26365 1
= 30742 30592
imp 30743 89
all 30744
imp 30745 89
= 30727 30718
imp 30747 89
all 30748
imp 30749 89
* 30718 5
= 30727 30751
imp 30752 89
all 30753
imp 30754 89
imp 30750 30755
* 1026 270
s 30757
* 30758 1
= 30759 17
imp 30760 89
all 30761
imp 30762 89
= 30759 69
imp 30764 89
all 30765
imp 30766 89
imp 30763 30767
all 30768
spec 447 26336 2556
spec 30769 30636 30770
spec 30756 28426 30771
* 26336 17
= 30773 30636
spec 30744 17 2556
mp 30774 30775 2556
intro 30776
mp 30746 30772 30777
subst 30731 30732 30637 30741 30778
subst 30723 132 1 30724 30779
mp 30673 2556 30780
intro 30781
mp 30668 30716 30782
intro 30783
dne 30784
subst 30635 30637 30641 30667 30785
intro 30786
gen 30787
mp 30627 30630 30788
intro 30789
mp 30617 2556 30790
intro 30791
gen 30792
mp 30527 2556 30793
intro 30794
dne 30795
mp 30601 2556 30796
intro 30797
gen 30798
mp 30530 30590 30799
intro 30800
dne 30801
mp 30523 2556 30802
intro 30803
gen 30804
mp 30455 30512 30805
intro 30806
dne 30807
intro 30808
intro 30809
gen 30810
mp 30470 30508 30811
mp 30458 30462 30812
intro 30813
intro 30814
gen 30815
gen 30816
mp 639 30451 30817
intro 30818
s 153
* 17 30820
+ 30821 5
* 117 30822
s 30823
= 30824 1
* 17 17
* 5 30826
* 1 30827
+ 12469 12620
+ 30828 30829
+ 51 30830
s 545
* 30832 30820
= 1 30833
= 30833 1
+ 51 12620
+ 51 12469
* 30836 30837
+ 51 2195
+ 51 12471
* 30839 30840
= 30841 1
+ 30828 12620
+ 30837 30843
* 5 29537
+ 30845 2195
+ 30840 30846
= 30847 1
+ 12469 30843
+ 51 30849
+ 12471 30846
+ 51 30851
= 30852 238
+ 30845 1
+ 12471 30854
+ 12471 1
+ 30845 30856
= 30855 30857
+ 2193 8
+ 2193 1
+ 5 30860
= 30859 30861
all 30862
spec 34 12469 2556
spec 30863 30828 30864
spec 30858 12620 30865
refl 30850
law 30867
subst 30853 30849 30830 30866 30868
+ 30840 1
+ 51 30856
= 30870 30871
spec 9064 12469 9065
spec 30872 30843 30873
subst 30848 30850 30831 30869 30874
* 51 30837
* 12620 30837
+ 30876 30877
* 51 30840
* 2195 30840
+ 30879 30880
= 30881 1
+ 30837 30877
+ 30840 30880
= 30884 30870
= 30880 1
+ 12620 30828
+ 2195 1
+ 1 2195
= 30888 30889
spec 15 12620 2556
spec 30890 30828 30891
* 12620 12469
+ 29828 30893
* 2195 51
* 2195 12471
+ 30895 30896
= 30897 1
+ 12620 30893
+ 2195 30896
= 30900 30888
= 30896 1
* 1 30826
* 5 30903
* 5 29536
* 17 30905
= 30906 1
* 64 30826
spec 29837 30826 29838
* 59 30826
* 69 29536
* 1 29536
= 30911 30912
= 70 12469
spec 66 5 2556
spec 30914 1 30915
refl 30910
law 30917
subst 30913 59 64 30916 30918
= 1 30911
spec 12625 1 12626
spec 84 30826 30921
subst 30920 30910 30904 30922 30918
subst 30907 30910 30908 30919 30923
subst 30907 30908 30828 30909 30924
* 17 12469
* 5 30926
* 117 12471
* 17 30928
= 30929 70
= 30928 1
* 12469 17
spec 12543 17 12544
* 70 17
* 153 117
= 30935 12495
refl 30934
law 30937
subst 30936 70 12469 12519 30938
= 1 30935
spec 12555 17 12561
subst 30940 30934 30926 30941 30938
subst 30931 30934 30932 30939 30942
subst 30931 30932 30903 30933 30943
refl 30927
law 30945
subst 30930 30926 30903 30944 30946
spec 12624 12469 12627
subst 30902 30927 30904 30947 30948
subst 30902 30904 30828 30925 30949
refl 30899
law 30951
subst 30901 30893 30828 30950 30952
+ 1 30896
= 30897 30954
spec 53 12620 2556
refl 30894
law 30957
subst 30955 29828 12620 30956 30958
subst 30898 30899 30887 30953 30959
* 2195 238
+ 30895 12622
= 30961 30962
* 12413 8
* 12413 5
+ 30965 29766
= 30964 30966
all 30967
spec 74 12620 2556
spec 30968 51 30969
spec 30963 12469 30970
subst 30886 30894 30887 30960 30971
subst 30886 30887 30843 30892 30972
refl 30883
law 30974
subst 30885 30877 30843 30973 30975
+ 1 30880
= 30881 30977
= 30879 1
* 51 51
* 51 12469
+ 30980 30981
* 51 12471
+ 30980 30983
= 30984 1
+ 51 30981
+ 51 30983
= 30987 238
spec 56 12469 2556
refl 30986
law 30990
subst 30988 30981 12469 30989 30991
+ 1 30983
= 30984 30993
spec 56 51 2556
refl 30982
law 30996
subst 30994 30980 51 30995 30997
subst 30985 30986 30837 30992 30998
* 51 238
+ 30980 55
= 31000 31001
spec 30327 51 30328
spec 31002 12469 31003
subst 30979 30982 30837 30999 31004
refl 30878
law 31006
subst 30978 30876 30837 31005 31007
subst 30882 30883 30844 30976 31008
* 30839 1
+ 55 12622
= 31010 31011
spec 9035 12620 9036
spec 31012 30837 31013
subst 30842 30878 30844 31009 31014
subst 30842 30844 30831 30875 31015
* 30836 598
* 30839 30820
= 31018 31010
= 30820 1
+ 12469 51
+ 1 12471
= 30856 31022
spec 15 12469 2556
spec 31023 51 31024
s 12469
+ 12471 51
= 1 31027
= 31027 1
+ 12469 0
s 31030
+ 12471 0
s 31032
= 31033 198
add0 12469
law 31035
refl 31031
law 31037
subst 31034 31030 12469 31036 31038
addS 12469 0
law 31040
subst 31029 31031 31026 31039 31041
refl 31021
law 31043
subst 31028 31021 31026 31042 31044
= 30820 198
refl 598
law 31047
subst 31046 70 12469 12519 31048
subst 31020 31026 31021 31045 31049
subst 31020 31021 30837 31025 31050
refl 31017
law 31052
subst 31019 598 30837 31051 31053
* 1 30820
= 30833 31055
= 30832 1
+ 12620 51
spec 30890 51 30891
s 12620
+ 2195 51
= 1 31061
= 31061 1
+ 12620 0
s 31064
+ 2195 0
s 31066
= 31067 198
add0 12620
law 31069
refl 31065
law 31071
subst 31068 31064 12620 31070 31072
addS 12620 0
law 31074
subst 31063 31065 31060 31073 31075
refl 31058
law 31077
subst 31062 31058 31060 31076 31078
= 30832 198
refl 603
law 31081
subst 31080 69 12620 12632 31082
subst 31057 31060 31058 31079 31083
subst 31057 31058 30836 31059 31084
refl 604
law 31086
subst 31056 603 30836 31085 31087
subst 30835 31017 30838 31054 31088
subst 30835 30838 30831 31016 31089
subst 30834 604 30831 31090 31087
+ 30830 51
+ 12471 2195
+ 30845 31093
+ 31094 51
= 31095 1
+ 51 30829
+ 30828 31097
+ 30845 238
+ 51 30854
= 31099 31100
* 17 29559
+ 31102 8
+ 31102 1
+ 5 31104
= 31103 31105
all 31106
spec 34 30828 2556
spec 31107 51 31108
spec 31101 30829 31109
+ 30829 51
+ 30828 31111
+ 31093 51
+ 30845 31113
= 31114 30854
= 31113 1
+ 12469 30836
+ 12471 238
= 31118 30871
spec 30863 51 30864
spec 31119 12620 31120
+ 12469 31058
+ 12471 31061
= 31123 30856
refl 31122
law 31125
subst 31124 31058 30836 31059 31126
+ 31093 1
+ 12471 30888
= 31128 31129
+ 2193 5
+ 31131 1
= 31132 30859
all 31133
spec 23 12469 2556
spec 31134 12620 31135
spec 31130 51 31136
subst 31116 31122 31117 31127 31137
subst 31116 31117 31097 31121 31138
refl 31112
law 31140
subst 31115 31111 31097 31139 31141
+ 31094 1
+ 30845 31128
= 31143 31144
+ 31102 5
+ 31146 1
= 31147 31103
all 31148
spec 23 30828 2556
spec 31149 30829 31150
spec 31145 51 31151
subst 31096 31112 31098 31142 31152
subst 31096 31098 30831 31110 31153
s 30830
= 1 31095
+ 30830 0
s 31157
+ 31094 0
s 31159
= 31160 198
add0 30830
law 31162
refl 31158
law 31164
subst 31161 31157 30830 31163 31165
addS 30830 0
law 31167
subst 31096 31158 31155 31166 31168
refl 31092
law 31170
subst 31156 31092 31155 31169 31171
= 30824 198
= 30823 1
* 1 12620
+ 31175 5
+ 1 31176
* 17 31177
* 5 2195
+ 31179 17
+ 5 31180
* 117 31181
= 31182 1
* 17 31176
+ 70 31184
* 117 31180
+ 153 31186
= 31187 1
+ 12469 31184
+ 12471 31186
= 31190 30856
= 31186 1
* 17 31175
+ 31193 69
* 117 31179
+ 31195 545
= 31196 1
+ 30828 69
+ 30845 545
= 31199 30854
refl 31198
law 31201
subst 31200 69 12620 12632 31202
+ 1 545
= 31196 31204
= 31195 1
* 17 12620
* 1 31207
* 5 30216
= 31209 59
= 30216 1
* 12620 17
spec 12624 17 12627
* 69 17
= 30222 12495
refl 31214
law 31216
subst 31215 69 12620 12632 31217
= 1 30222
spec 12639 17 12640
subst 31219 31214 31207 31220 31217
subst 31211 31214 31212 31218 31221
subst 31211 31212 30827 31213 31222
refl 31208
law 31224
subst 31210 31207 30827 31223 31225
* 12469 12620
spec 12543 12620 12544
* 70 12620
* 153 2195
= 31230 29535
refl 31229
law 31232
subst 31231 70 12469 12519 31233
= 1 31230
spec 12555 12620 12561
subst 31235 31229 31193 31236 31233
subst 31206 31229 31227 31234 31237
subst 31206 31227 31208 31228 31238
subst 31206 31208 30828 31226 31239
refl 31194
law 31241
subst 31205 31193 30828 31240 31242
subst 31197 31198 30843 31203 31243
+ 31179 1
* 117 31245
+ 31195 436
= 31246 31247
spec 12576 31175 12577
spec 31248 5 31249
subst 31192 31194 30843 31244 31250
refl 31189
law 31252
subst 31191 31184 30843 31251 31253
+ 1 31186
= 31187 31255
refl 31185
law 31257
subst 31256 70 12469 12519 31258
subst 31188 31189 30849 31254 31259
spec 12576 1 12577
spec 28961 31176 31261
subst 31183 31185 30849 31260 31262
subst 31183 30849 30830 30866 31263
= 30823 436
= 30822 1
+ 31176 1
+ 31180 5
= 31268 1
+ 31175 13
+ 31179 8
+ 5 31245
= 31271 31272
* 17 12413
+ 31274 8
+ 31274 1
+ 5 31276
= 31275 31277
all 31278
spec 34 31175 2556
spec 31279 1 31280
spec 31273 5 31281
+ 31175 8
+ 31179 18
= 31284 31245
refl 31283
law 31286
subst 31285 8 13 18837 31287
+ 31180 1
+ 31179 25
= 31289 31290
+ 31274 5
+ 31292 1
= 31293 31275
all 31294
spec 23 31175 2556
spec 31295 5 31296
spec 31291 1 31297
subst 31269 31283 31270 31288 31298
subst 31269 31270 31177 31282 31299
= 30822 13
= 30821 1
* 5 30837
* 17 30840
= 31304 1
+ 5 31175
spec 18017 31175 18836
* 5 12469
+ 13253 31308
* 17 12471
+ 2112 31310
= 31311 1
+ 5 31308
+ 17 31310
= 31314 25
= 31310 1
* 64 17
spec 29837 17 29838
* 59 17
* 69 117
= 31320 12495
refl 31319
law 31322
subst 31321 59 64 30916 31323
= 1 31320
spec 84 17 30921
subst 31325 31319 31308 31326 31323
subst 31316 31319 31317 31324 31327
subst 31316 31317 31175 31318 31328
refl 31313
law 31330
subst 31315 31308 31175 31329 31331
+ 1 31310
= 31311 31333
refl 31309
law 31335
subst 31334 13253 5 13291 31336
subst 31312 31313 31306 31332 31337
spec 28977 12469 28978
subst 31305 31309 31306 31338 31339
subst 31305 31306 31176 31307 31340
= 30821 70
refl 599
law 31343
subst 31342 598 30837 31051 31344
subst 31302 31303 31176 31341 31345
refl 600
law 31347
subst 31301 599 31176 31346 31348
subst 31266 31267 31177 31300 31349
refl 601
law 31351
subst 31265 600 31177 31350 31352
subst 31174 31178 30830 31264 31353
refl 602
law 31355
subst 31173 601 30830 31354 31356
subst 30825 31155 31092 31172 31357
subst 30825 31092 30831 31154 31358
subst 30825 30831 604 31091 31359
gen 31360
gen 31361
gen 31362
mp 608 30819 31363
intro 31364
* 23407 5
* 26336 1
s 31367
= 31366 31368
imp 31369 89
all 31370
imp 31371 89
imp 31372 89
all 31373
imp 31374 89
= 58 254
imp 31376 89
all 31377
spec 27122 198 2556
spec 418 1 2556
mp 418 31379 31380
= 118 132
imp 31382 89
all 31383
imp 31384 89
spec 18069 117 18079
+ 198 5
= 31387 17
spec 617 5 2556
+ 6 17
= 31390 1
+ 51 13
+ 173 5
= 1 31393
= 31393 1
+ 51 17
+ 31396 5
= 31397 1
+ 51 18
= 31399 238
refl 9062
law 31401
subst 31400 8 13 18837 31402
+ 31396 1
+ 51 25
= 31404 31405
spec 9064 5 9065
spec 31406 1 31407
subst 31398 9062 31392 31403 31408
= 31393 13
= 173 1
+ 5 51
spec 18017 51 18836
+ 17 51
= 1 31414
= 31414 1
s 13261
s 18361
= 31418 198
refl 31417
law 31420
subst 31419 13261 5 13263 31421
addS 5 0
law 31423
subst 31416 31417 6 31422 31424
refl 31412
law 31426
subst 31415 31412 6 31425 31427
subst 31411 31412 9031 31413 31428
refl 7
law 31430
subst 31410 6 9031 31429 31431
subst 31395 9061 31392 31409 31432
subst 31394 7 31392 31433 31431
+ 238 5
spec 9064 1 9065
spec 9063 5 31436
= 31390 42
= 6 1
+ 1 51
spec 15 1 2556
spec 14 51 31441
= 1 31412
= 31412 1
+ 1 0
s 31445
= 31417 198
add0 1
law 31448
refl 31446
law 31450
subst 31447 31445 1 31449 31451
addS 1 0
law 31453
subst 31444 31446 198 31452 31454
refl 31440
law 31456
subst 31443 31440 198 31455 31457
subst 31439 31440 238 31442 31458
refl 31387
law 31460
subst 31438 198 238 31459 31461
subst 31391 31435 31392 31437 31462
subst 31391 31392 7 31434 31463
subst 31391 7 17 2556 31464
mp 31388 31389 31465
intro 31466
mp 619 31386 31467
mp 31385 31468 2556
mp 1599 31381 31469
* 27273 5
s 30742
= 31471 31472
imp 31473 89
all 31474
imp 31475 89
imp 31476 89
all 31477
imp 31478 89
* 23407 1
* 23406 23406
* 23406 31481
s 31482
= 31480 31483
imp 31484 89
all 31485
= 238 23406
imp 31487 89
all 31488
imp 31489 89
spec 543 576 2556
= 238 759
imp 31492 89
all 31493
imp 31494 89
imp 427 31495
imp 21055 31496
spec 434 173 2556
spec 31497 254 31498
mp 21051 31499 28540
mp 14667 31500 2556
mp 31490 31491 31501
* 265 5
s 30727
= 31503 31504
imp 31505 89
all 31506
imp 31507 89
imp 31508 89
all 31509
imp 31510 89
* 261 17
* 261 27272
* 31512 31513
+ 31514 5
* 27273 31515
= 31516 31472
imp 31517 89
all 31518
imp 31519 89
* 280 23406
* 21138 31521
+ 31522 1
spec 31509 31523 2556
* 23407 31523
* 26336 31522
s 31526
= 31525 31527
spec 31518 31522 2556
= 31516 1
* 23407 31522
+ 31531 31480
* 27273 31514
+ 31533 31471
= 31534 1
+ 31531 31483
* 27272 27272
* 27272 31537
s 31538
+ 31533 31539
= 31540 1
* 708 31522
s 31542
+ 31531 31543
* 26249 31514
s 31545
+ 31533 31546
= 31547 1
+ 23407 708
* 31549 31522
s 31550
+ 27273 26249
* 31552 31514
s 31553
* 1 31514
s 31555
= 31554 31556
= 1 26365
= 26365 1
+ 280 173
* 31560 282
s 31561
+ 261 280
* 31563 289
s 31564
= 31565 1
+ 23406 708
s 31567
= 1 31552
+ 27273 1
+ 27272 1
s 31571
= 31570 31572
spec 11 23406 2556
spec 31573 708 31574
refl 31549
law 31576
subst 31569 31549 31568 31575 31577
= 31565 198
* 31563 1
+ 762 485
= 31580 31581
+ 255 5
* 31583 1
+ 27803 59
= 31584 31585
all 31586
spec 80 280 2556
spec 31587 173 31588
spec 31582 282 31589
refl 31562
law 31591
subst 31579 31561 31567 31590 31592
subst 31566 31568 31549 31578 31593
s 10115
= 26365 31595
+ 280 17
s 31597
= 1 31563
addS 280 17
law 31600
refl 31560
law 31602
subst 31599 31560 31598 31601 31603
= 255 198
+ 261 117
= 1 31606
refl 31597
law 31608
subst 31607 31597 132 2556 31609
refl 261
law 31611
subst 31605 132 31597 31610 31612
subst 29110 31598 31560 31604 31613
refl 26336
law 31615
subst 31596 261 31560 31614 31616
subst 31559 31562 31549 31594 31617
subst 31558 26336 31549 31618 31616
refl 31551
law 31620
subst 31557 31549 26336 31619 31621
+ 31531 31542
s 31623
+ 31533 31545
s 31625
= 31626 198
= 1 31553
* 31552 1
* 27273 1
* 26249 1
+ 31630 31631
= 31629 31632
+ 265 5
* 31634 1
* 265 1
+ 31636 59
= 31635 31637
all 31638
spec 80 23407 2556
spec 31639 708 31640
spec 31633 31522 31641
refl 31550
law 31643
subst 31628 31550 31623 31642 31644
refl 31624
law 31646
subst 31627 31623 31550 31645 31647
addS 31531 31542
law 31649
subst 31548 31624 31551 31648 31650
subst 31548 31551 31527 31622 31651
+ 31533 198
= 31540 31653
= 1 31545
= 31545 1
* 173 21138
* 282 31521
* 31657 31658
* 289 31513
* 1 31660
= 31661 31538
* 280 31512
= 1 31663
= 31663 1
* 280 21124
* 280 17
* 261 31667
= 31668 762
refl 31666
law 31670
subst 31669 21124 282 2556 31671
+ 31179 12471
+ 12620 31673
+ 5 31674
= 1 31668
= 31668 1
+ 5 12620
* 29687 31678
* 29088 29539
= 31680 1
+ 31678 31673
+ 29539 1
+ 17 30888
= 31683 31684
spec 28861 12620 28862
spec 31685 31673 31686
* 51 31678
* 117 31678
+ 31688 31689
* 51 29539
* 132 29539
+ 31691 31692
= 31693 1
+ 31678 31689
+ 29539 31692
= 31696 31683
= 31692 1
+ 12471 31179
+ 1 2193
= 30860 31700
spec 15 12471 2556
spec 31701 31179 31702
* 117 12620
+ 153 31704
* 132 2195
+ 151 31706
= 31707 1
+ 12471 31704
+ 2193 31706
= 31710 30860
= 31706 1
* 5 545
* 17 1631
= 31714 70
refl 31713
law 31716
subst 31715 545 2195 12768 31717
* 12471 17
* 2193 1
* 17 1573
= 31720 31721
spec 12625 117 12626
spec 31722 17 31723
* 153 17
* 151 117
= 31726 12495
refl 31725
law 31728
subst 31727 153 12471 30257 31729
= 1 31726
* 151 1
* 132 70
= 31732 31733
spec 30232 5 30233
spec 31734 17 31735
subst 31731 31725 31704 31736 31729
subst 31712 31725 31719 31730 31737
subst 31712 31719 31713 31724 31738
subst 31712 31713 31179 31718 31739
refl 31709
law 31741
subst 31711 31704 31179 31740 31742
+ 1 31706
= 31707 31744
refl 31705
law 31746
subst 31745 153 12471 30257 31747
subst 31708 31709 31699 31743 31748
* 132 25
+ 151 1573
= 31750 31751
* 254 8
+ 1863 1866
= 31753 31754
all 31755
spec 74 117 2556
spec 31756 5 31757
spec 31752 12620 31758
subst 31698 31705 31699 31749 31759
subst 31698 31699 31673 31703 31760
refl 31695
law 31762
subst 31697 31689 31673 31761 31763
+ 1 31692
= 31693 31765
= 31691 1
* 51 12620
+ 239 31768
+ 23464 30302
= 31770 1
+ 5 31768
+ 17 30302
= 31773 25
spec 56 12620 2556
refl 31772
law 31776
subst 31774 31768 12620 31775 31777
+ 1 30302
= 31770 31779
refl 31769
law 31781
subst 31780 239 5 30316 31782
subst 31771 31772 31678 31778 31783
spec 30323 12620 30329
subst 31767 31769 31678 31784 31785
refl 31690
law 31787
subst 31766 31688 31678 31786 31788
subst 31694 31695 31682 31764 31789
spec 30422 31678 30423
subst 31681 31690 31682 31790 31791
subst 31681 31682 31675 31687 31792
* 29687 21124
* 29088 31667
= 31795 30420
= 31667 1
* 31396 5
* 29687 17
= 31799 1
+ 239 69
+ 23464 545
= 31802 1
+ 5 69
+ 17 545
= 31805 25
refl 31804
law 31807
subst 31806 69 12620 12632 31808
= 31802 31204
refl 31801
law 31811
subst 31810 239 5 30316 31812
subst 31803 31804 31678 31809 31813
= 30402 30405
spec 9035 17 9036
spec 31815 5 31816
subst 31800 31801 31678 31814 31817
= 31667 12469
= 280 1
spec 17640 51 17641
= 1 29882
= 29882 1
= 29886 198
refl 31418
law 31825
subst 31824 18361 17 18372 31826
addS 17 0
law 31828
subst 31823 31418 173 31827 31829
refl 31414
law 31831
subst 31822 31414 173 31830 31832
subst 31820 31414 31396 31821 31833
refl 21124
law 31835
subst 31819 173 31396 31834 31836
subst 31797 31798 31678 31818 31837
refl 31794
law 31839
subst 31796 21124 31678 31838 31840
* 1 31667
= 31668 31842
subst 31843 280 29687 29897 31671
subst 31677 31794 31679 31841 31844
subst 31677 31679 31675 31793 31845
subst 31676 31666 31675 31846 31671
+ 5 12471
* 31396 31848
+ 17 2193
* 29687 31850
= 31851 1
+ 12620 31179
+ 31848 31853
+ 2195 31274
+ 31850 31855
= 31856 1
+ 12471 31853
+ 5 31858
+ 2193 31855
+ 17 31860
= 31861 25
= 31860 1
+ 12620 31699
+ 2193 31274
+ 2195 31865
= 31866 30888
refl 31864
law 31868
subst 31867 31699 31673 31703 31869
+ 2193 30888
+ 2195 30860
= 31871 31872
+ 12411 8
+ 5 12672
= 31874 31875
all 31876
spec 34 12471 2556
spec 31877 12620 31878
spec 31873 31179 31879
subst 31863 31864 31674 31870 31880
refl 31859
law 31882
subst 31862 31858 31674 31881 31883
+ 31850 1
+ 17 30860
= 31885 31886
spec 28861 12471 28862
spec 31887 31853 31888
subst 31857 31859 31675 31884 31889
* 51 31848
* 17 31848
+ 31891 31892
* 51 31850
* 117 31850
+ 31894 31895
= 31896 1
+ 31848 31892
+ 31850 31895
= 31899 31885
= 31895 1
+ 69 31310
* 117 2193
+ 545 31903
= 31904 1
+ 12620 31310
+ 2195 31903
= 31907 30888
= 31903 1
* 12620 117
spec 12624 117 12627
* 545 132
= 31912 12765
refl 31320
law 31914
subst 31913 69 12620 12632 31915
= 1 31912
spec 12639 117 12640
subst 31917 31320 31310 31918 31915
subst 31909 31320 31910 31916 31919
subst 31909 31910 31179 31911 31920
refl 31906
law 31922
subst 31908 31310 31179 31921 31923
+ 1 31903
= 31904 31925
refl 31902
law 31927
subst 31926 69 12620 12632 31928
subst 31905 31906 31853 31924 31929
* 117 25
+ 545 436
= 31931 31932
spec 12576 5 12577
spec 31933 12471 31934
subst 31901 31902 31853 31930 31935
refl 31898
law 31937
subst 31900 31892 31853 31936 31938
+ 1 31895
= 31896 31940
= 31894 1
+ 239 30983
* 51 2193
+ 23464 31944
= 31945 1
+ 5 30983
+ 17 31944
= 31948 25
spec 56 12471 2556
refl 31947
law 31951
subst 31949 30983 12471 31950 31952
+ 1 31944
= 31945 31954
refl 31943
law 31956
subst 31955 239 5 30316 31957
subst 31946 31947 31848 31953 31958
spec 30323 12471 30329
subst 31942 31943 31848 31959 31960
refl 31893
law 31962
subst 31941 31891 31848 31961 31963
subst 31897 31898 31854 31939 31964
spec 31815 31848 31816
subst 31852 31893 31854 31965 31966
subst 31852 31854 31675 31890 31967
* 31396 21138
* 29687 31512
= 31970 30402
= 31512 1
* 29687 5
* 29088 17
= 31974 1
+ 239 153
+ 23464 151
= 31977 1
+ 5 153
+ 17 151
= 31980 25
refl 31979
law 31982
subst 31981 153 12471 30257 31983
+ 1 151
= 31977 31985
refl 31976
law 31987
subst 31986 239 5 30316 31988
subst 31978 31979 31848 31984 31989
spec 30422 5 30423
subst 31975 31976 31848 31990 31991
= 31512 12469
refl 21138
law 31994
subst 31993 280 29687 29897 31995
subst 31972 31973 31848 31992 31996
refl 31969
law 31998
subst 31971 21138 31848 31997 31999
* 1 31512
= 31663 32001
refl 31657
law 32003
subst 32002 173 31396 31834 32004
subst 31665 31969 31849 32000 32005
subst 31665 31849 31675 31968 32006
subst 31665 31675 31666 31847 32007
subst 31665 31666 23406 31672 32008
subst 31664 31657 23406 32009 32004
* 27272 1
= 32011 31538
= 1 31660
= 31660 1
* 282 280
* 32015 23406
* 289 261
* 32017 27272
* 1 27272
= 32018 32019
= 8877 10115
spec 66 282 2556
spec 32021 280 32022
refl 32016
law 32024
subst 32020 32015 23406 32023 32025
= 1 32018
* 32017 1
* 289 762
= 32028 32029
spec 8892 280 8893
spec 32030 23406 32031
subst 32027 32016 31658 32032 32025
subst 32014 32016 31481 32026 32033
refl 31658
law 32035
subst 32013 31658 31481 32034 32036
refl 31482
law 32038
subst 32012 31481 31658 32037 32039
subst 31662 23406 31657 32010 32040
* 31512 1
* 26249 32042
* 31663 8877
= 32043 32044
* 26295 59
* 759 1705
= 32046 32047
all 32048
* 27800 59
* 4273 70
= 32050 32051
all 32052
all 32053
spec 551 173 2556
spec 32054 282 32055
spec 32049 21138 32056
spec 32045 31521 32057
subst 31656 31659 31482 32041 32058
refl 31542
law 32060
subst 31655 31542 31482 32059 32061
refl 31536
law 32063
subst 31654 31482 31542 32062 32064
subst 31541 31544 31527 31652 32065
+ 31533 1
= 31534 32067
refl 31532
law 32069
subst 32068 31480 31483 2556 32070
subst 31535 31536 31527 32066 32071
+ 31514 1
* 27273 32073
+ 31533 31630
= 32074 32075
* 265 8
+ 31503 31636
= 32077 32078
all 32079
spec 74 23407 2556
spec 32080 31522 32081
spec 32076 1 32082
subst 31530 31532 31527 32072 32083
mp 31528 31529 32084
intro 32085
mp 31520 31524 32086
intro 32087
mp 31511 2556 32088
intro 32089
gen 32090
mp 31486 31502 32091
intro 32092
dne 32093
mp 31479 2556 32094
intro 32095
gen 32096
mp 31378 31470 32097
intro 32098
dne 32099
mp 31375 2556 32100
intro 32101
gen 32102
mp 574 2556 32103
intro 32104
dne 32105
intro 32106
intro 32107
intro 32108
intro 32109
gen 32110
gen 32111
gen 32112
gen 32113
mp 597 31365 32114
intro 32115
* 1631 69
= 32117 1
* 117 83
* 117 69
* 132 32120
= 32121 1
* 117 29836
* 151 153
= 1 32124
spec 31734 70 31735
refl 547
law 32127
subst 32125 547 32123 32126 32128
= 32121 1573
= 32120 1
* 17 153
= 1 32132
= 32132 1
= 32132 70
refl 29836
law 32136
subst 32135 70 12469 12519 32137
subst 32134 31308 31175 31329 32138
subst 32133 29836 31175 32139 32137
* 17 64
= 31704 1
* 1 69
= 31713 59
refl 32143
law 32145
subst 32144 69 12620 12632 32146
* 12469 5
spec 12543 5 12544
* 70 5
= 31725 12469
refl 32150
law 32152
subst 32151 70 12469 12519 32153
= 1 31725
spec 12555 5 12561
subst 32155 32150 32141 32156 32153
subst 32142 32150 32148 32154 32157
subst 32142 32148 32143 32149 32158
subst 32142 32143 31175 32147 32159
= 32120 436
refl 83
law 32162
subst 32161 59 64 30916 32163
subst 32131 32141 31175 32160 32164
subst 32131 31175 29836 32140 32165
refl 32119
law 32167
subst 32130 83 29836 32166 32168
subst 32122 32123 547 32129 32169
spec 30231 59 30234
subst 32118 32119 547 32170 32171
gen 32172
gen 32173
gen 32174
gen 32175
mp 552 32116 32176
intro 32177
* 17 30826
s 32179
= 21127 32180
imp 32181 89
all 32182
imp 32183 89
s 59
* 6 32185
= 32186 538
spec 32182 32185 2556
s 64
* 198 32189
* 1 1
* 1 32191
s 32192
= 32190 32193
* 6 5
s 32195
* 25523 32196
= 32197 1
+ 32191 32192
+ 32191 32199
+ 32191 32200
+ 1 32201
+ 1 32202
+ 1 32203
+ 51 32204
+ 51 32205
* 198 198
* 198 32207
s 32208
* 6 6
* 6 32210
s 32211
= 1 32212
= 32212 1
+ 32205 51
+ 536 537
+ 536 32216
+ 536 32217
+ 5 32218
+ 5 32219
+ 5 32220
+ 51 32221
+ 32222 51
= 32223 1
+ 32204 51
+ 51 32225
+ 32221 51
+ 51 32227
= 32228 238
= 32227 1
+ 51 32203
+ 1 32231
spec 30358 32203 30360
+ 32203 51
+ 1 32234
+ 32220 51
+ 5 32236
= 32237 8
= 32236 1
+ 51 32202
+ 1 32240
spec 30358 32202 30360
+ 32202 51
+ 1 32243
+ 32219 51
+ 5 32245
= 32246 8
= 32245 1
+ 51 32201
+ 1 32249
spec 30358 32201 30360
+ 32201 51
+ 1 32252
+ 32218 51
+ 5 32254
= 32255 8
= 32254 1
+ 51 32200
+ 32191 32258
+ 536 238
+ 536 1
+ 51 32261
= 32260 32262
+ 30826 8
+ 30826 1
+ 5 32265
= 32264 32266
all 32267
spec 34 32191 2556
spec 32268 51 32269
spec 32263 32200 32270
+ 32200 51
+ 32191 32272
+ 32217 51
+ 536 32274
= 32275 32261
= 32274 1
+ 51 32199
+ 32191 32278
spec 32263 32199 32270
+ 32199 51
+ 32191 32281
+ 32216 51
+ 536 32283
= 32284 32261
= 32283 1
+ 51 32192
+ 32191 32287
spec 32263 32192 32270
+ 32192 51
+ 32191 32290
+ 537 51
+ 536 32292
= 32293 32261
+ 537 1
+ 1 537
= 32295 32296
spec 15 32192 2556
spec 32297 51 32298
refl 32291
law 32300
subst 32294 32290 32287 32299 32301
+ 32216 1
+ 536 32295
= 32303 32304
+ 30826 5
+ 32306 1
= 32307 32264
all 32308
spec 23 32191 2556
spec 32309 32192 32310
spec 32305 51 32311
subst 32286 32291 32288 32302 32312
subst 32286 32288 32278 32289 32313
refl 32282
law 32315
subst 32285 32281 32278 32314 32316
+ 32217 1
+ 536 32303
= 32318 32319
spec 32309 32199 32310
spec 32320 51 32321
subst 32277 32282 32279 32317 32322
subst 32277 32279 32258 32280 32323
refl 32273
law 32325
subst 32276 32272 32258 32324 32326
+ 32218 1
+ 536 32318
= 32328 32329
spec 32309 32200 32310
spec 32330 51 32331
subst 32257 32273 32259 32327 32332
subst 32257 32259 32249 32271 32333
refl 32253
law 32335
subst 32256 32252 32249 32334 32336
+ 32219 1
+ 5 32328
= 32338 32339
spec 22 32201 28897
spec 32340 51 32341
subst 32248 32253 32250 32337 32342
subst 32248 32250 32240 32251 32343
refl 32244
law 32345
subst 32247 32243 32240 32344 32346
+ 32220 1
+ 5 32338
= 32348 32349
spec 22 32202 28897
spec 32350 51 32351
subst 32239 32244 32241 32347 32352
subst 32239 32241 32231 32242 32353
refl 32235
law 32355
subst 32238 32234 32231 32354 32356
+ 32221 1
+ 5 32348
= 32358 32359
spec 22 32203 28897
spec 32360 51 32361
subst 32230 32235 32232 32357 32362
subst 32230 32232 32205 32233 32363
refl 32226
law 32365
subst 32229 32225 32205 32364 32366
+ 32222 1
+ 51 32358
= 32368 32369
spec 9064 32204 9065
spec 32370 51 32371
subst 32224 32226 32206 32367 32372
s 32205
= 1 32223
+ 32205 0
s 32376
+ 32222 0
s 32378
= 32379 198
add0 32205
law 32381
refl 32377
law 32383
subst 32380 32376 32205 32382 32384
addS 32205 0
law 32386
subst 32224 32377 32374 32385 32387
refl 32215
law 32389
subst 32375 32215 32374 32388 32390
= 32212 198
= 32211 1
+ 1 32191
+ 1 32394
+ 51 32395
* 238 32396
+ 5 536
+ 5 32398
+ 51 32399
* 9031 32400
= 32401 1
+ 1 32200
+ 32396 32403
+ 5 32217
+ 32400 32405
= 32406 1
+ 32395 32403
+ 51 32408
+ 32399 32405
+ 51 32410
= 32411 238
= 32410 1
+ 32394 32403
+ 1 32414
+ 32398 32405
+ 5 32416
= 32417 8
= 32416 1
+ 32191 32403
+ 1 32420
+ 536 32405
+ 5 32422
= 32423 8
+ 536 8
+ 5 32261
= 32425 32426
spec 32268 1 32269
spec 32427 32200 32428
refl 32421
law 32430
subst 32424 32420 32202 32429 32431
+ 32398 1
= 32433 32426
spec 22 32191 28897
spec 32434 32403 32435
subst 32419 32421 32203 32432 32436
refl 32415
law 32438
subst 32418 32414 32203 32437 32439
+ 32399 1
+ 5 32433
= 32441 32442
spec 22 32394 28897
spec 32443 32403 32444
subst 32413 32415 32204 32440 32445
refl 32409
law 32447
subst 32412 32408 32204 32446 32448
+ 32400 1
+ 51 32441
= 32450 32451
spec 9064 32395 9065
spec 32452 32403 32453
subst 32407 32409 32205 32449 32454
* 51 32396
* 1 32396
+ 32456 32457
* 51 32400
* 5 32400
+ 32459 32460
= 32461 1
+ 32396 32457
+ 32400 32460
= 32464 32450
= 32460 1
* 1 32395
+ 52 32467
* 5 32399
+ 13253 32469
= 32470 1
+ 1 32467
+ 5 32469
= 32473 8
= 32469 1
* 1 32394
+ 32191 32476
* 5 32398
+ 536 32478
= 32479 32261
* 5 8
+ 536 59
= 32481 32482
spec 73 1 28998
spec 32483 32191 32484
refl 32477
law 32486
subst 32480 32476 32199 32485 32487
spec 32483 32394 32484
subst 32475 32477 32200 32488 32489
refl 32472
law 32491
subst 32474 32467 32200 32490 32492
+ 1 32469
= 32470 32494
refl 32468
law 32496
subst 32495 52 1 13335 32497
subst 32471 32472 32403 32493 32498
spec 29012 32395 29013
subst 32466 32468 32403 32499 32500
refl 32463
law 32502
subst 32465 32457 32403 32501 32503
+ 1 32460
= 32461 32505
= 32459 1
* 51 32395
+ 30980 32508
* 51 32399
+ 30980 32510
= 32511 1
+ 51 32508
+ 51 32510
= 32514 238
= 32510 1
* 51 32394
+ 55 32517
* 51 32398
+ 239 32519
= 32520 1
+ 1 32517
+ 5 32519
= 32523 8
= 32519 1
* 51 32191
+ 55 32526
* 51 536
+ 239 32528
= 32529 1
+ 1 32526
+ 5 32528
= 32532 8
spec 56 32191 2556
refl 32531
law 32535
subst 32533 32526 32191 32534 32536
+ 1 32528
= 32529 32538
refl 32527
law 32540
subst 32539 55 1 29466 32541
subst 32530 32531 32394 32537 32542
spec 30327 1 30328
spec 30326 32191 32544
subst 32525 32527 32394 32543 32545
refl 32522
law 32547
subst 32524 32517 32394 32546 32548
+ 1 32519
= 32520 32550
refl 32518
law 32552
subst 32551 55 1 29466 32553
subst 32521 32522 32395 32549 32554
spec 30326 32394 32544
subst 32516 32518 32395 32555 32556
refl 32513
law 32558
subst 32515 32508 32395 32557 32559
+ 1 32510
= 32511 32561
refl 32509
law 32563
subst 32562 30980 51 30995 32564
subst 32512 32513 32396 32560 32565
spec 31002 32395 31003
subst 32507 32509 32396 32566 32567
refl 32458
law 32569
subst 32506 32456 32396 32568 32570
subst 32462 32463 32404 32504 32571
spec 9035 1 9036
spec 9034 32396 32573
subst 32402 32458 32404 32572 32574
subst 32402 32404 32205 32455 32575
* 238 32207
* 9031 32210
= 32578 9032
= 32210 1
* 238 238
* 9031 9031
= 32582 1
+ 238 32394
spec 9063 32394 31436
* 1 238
+ 31000 32586
* 51 9031
* 5 9031
+ 32588 32589
= 32590 1
+ 238 32586
+ 9031 32589
= 32593 9061
= 32589 1
+ 52 32191
+ 13253 536
+ 1 536
= 32597 32598
refl 32596
law 32600
subst 32599 52 1 13335 32601
spec 29012 1 29013
subst 32595 32596 32394 32602 32603
refl 32592
law 32605
subst 32594 32586 32394 32604 32606
+ 1 32589
= 32590 32608
= 32588 1
+ 30980 239
= 32611 1
+ 51 55
+ 51 239
= 32614 238
refl 32613
law 32616
subst 32615 55 1 29466 32617
+ 1 239
= 32611 32619
refl 31001
law 32621
subst 32620 30980 51 30995 32622
subst 32612 32613 238 32618 32623
spec 31002 1 31003
subst 32610 31001 238 32624 32625
refl 32587
law 32627
subst 32609 31000 238 32626 32628
subst 32591 32592 32584 32607 32629
spec 9034 238 32573
subst 32583 32587 32584 32630 32631
subst 32583 32584 32396 32585 32632
* 238 198
* 9031 6
= 32635 9032
refl 32634
law 32637
subst 32636 198 238 31459 32638
* 1 6
= 32210 32640
refl 32207
law 32642
subst 32641 198 238 31459 32643
subst 32580 32634 32581 32639 32644
subst 32580 32581 32396 32633 32645
refl 32577
law 32647
subst 32579 32207 32396 32646 32648
* 1 32210
= 32211 32650
refl 32208
law 32652
subst 32651 198 238 31459 32653
subst 32393 32577 32397 32649 32654
subst 32393 32397 32205 32576 32655
refl 32209
law 32657
subst 32392 32208 32205 32656 32658
subst 32214 32374 32215 32391 32659
subst 32214 32215 32206 32373 32660
subst 32213 32209 32206 32661 32658
+ 51 32394
* 9059 32663
+ 51 9031
+ 51 32398
* 32665 32666
= 32667 1
+ 1 32403
+ 51 32669
+ 32663 32670
+ 5 32405
+ 51 32672
+ 32666 32673
= 32674 1
+ 32394 32670
+ 51 32676
+ 32398 32673
+ 51 32678
= 32679 238
= 32678 1
+ 32191 32670
+ 1 32682
+ 536 32673
+ 5 32684
= 32685 8
= 32684 1
+ 32191 32669
+ 51 32688
+ 536 32672
+ 51 32690
= 32691 238
= 32690 1
spec 32427 32403 32428
subst 32693 32421 32203 32432 32694
refl 32689
law 32696
subst 32692 32688 32203 32695 32697
spec 32263 32669 32270
subst 32687 32689 32231 32698 32699
refl 32683
law 32701
subst 32686 32682 32231 32700 32702
spec 32434 32670 32435
subst 32681 32683 32232 32703 32704
subst 32681 32232 32205 32233 32705
refl 32677
law 32707
subst 32680 32676 32205 32706 32708
+ 32666 1
+ 51 32433
= 32710 32711
spec 9064 32394 9065
spec 32712 32670 32713
subst 32675 32677 32206 32709 32714
* 51 32663
* 238 32663
+ 32716 32717
* 51 32666
* 9031 32666
+ 32719 32720
= 32721 1
+ 32663 32717
+ 32666 32720
= 32724 32710
= 32720 1
+ 1 32199
+ 32663 32727
+ 5 32216
+ 32666 32729
= 32730 1
+ 32394 32727
+ 51 32732
+ 32398 32729
+ 51 32734
= 32735 238
= 32734 1
+ 32191 32727
+ 1 32738
+ 536 32729
+ 5 32740
= 32741 8
spec 32427 32199 32428
refl 32739
law 32744
subst 32742 32738 32403 32743 32745
spec 32434 32727 32435
subst 32737 32739 32669 32746 32747
refl 32733
law 32749
subst 32736 32732 32669 32748 32750
spec 32712 32727 32713
subst 32731 32733 32670 32751 32752
* 1 32663
+ 32716 32754
* 5 32666
+ 32719 32756
= 32757 1
+ 32663 32754
+ 32666 32756
= 32760 32710
= 32756 1
+ 52 32476
+ 13253 32478
= 32764 1
+ 1 32476
+ 5 32478
= 32767 8
refl 32766
law 32769
subst 32768 32476 32199 32485 32770
+ 1 32478
= 32764 32772
refl 32763
law 32774
subst 32773 52 1 13335 32775
subst 32765 32766 32727 32771 32776
spec 29012 32394 29013
subst 32762 32763 32727 32777 32778
refl 32759
law 32780
subst 32761 32754 32727 32779 32781
+ 1 32756
= 32757 32783
= 32719 1
+ 30980 32517
+ 30980 32519
= 32787 1
+ 51 32517
+ 51 32519
= 32790 238
refl 32789
law 32792
subst 32791 32517 32394 32546 32793
= 32787 32550
refl 32786
law 32796
subst 32795 30980 51 30995 32797
subst 32788 32789 32663 32794 32798
spec 31002 32394 31003
subst 32785 32786 32663 32799 32800
refl 32755
law 32802
subst 32784 32716 32663 32801 32803
subst 32758 32759 32728 32782 32804
spec 9034 32663 32573
subst 32726 32755 32728 32805 32806
subst 32726 32728 32670 32753 32807
refl 32723
law 32809
subst 32725 32717 32670 32808 32810
+ 1 32720
= 32721 32812
refl 32718
law 32814
subst 32813 32716 32663 32801 32815
subst 32722 32723 32671 32811 32816
* 32665 1
+ 55 9032
= 32818 32819
spec 9035 238 9036
spec 32820 32663 32821
subst 32668 32718 32671 32817 32822
subst 32668 32671 32206 32715 32823
* 198 1
s 32825
* 9059 32826
* 32665 32196
= 32828 32818
= 32196 1
+ 32394 51
+ 32398 51
= 32832 1
+ 51 32191
+ 1 32834
spec 30358 32191 30360
+ 32191 51
+ 1 32837
+ 536 51
+ 5 32839
= 32840 8
= 32261 32598
spec 15 32191 2556
spec 32842 51 32843
refl 32838
law 32845
subst 32841 32837 32834 32844 32846
spec 32434 51 32435
subst 32833 32838 32835 32847 32848
subst 32833 32835 32663 32836 32849
s 32394
= 1 32832
+ 32394 0
s 32853
+ 32398 0
s 32855
= 32856 198
add0 32394
law 32858
refl 32854
law 32860
subst 32857 32853 32394 32859 32861
addS 32394 0
law 32863
subst 32833 32854 32851 32862 32864
refl 32831
law 32866
subst 32852 32831 32851 32865 32867
= 32196 198
= 32195 1
* 238 1
* 9031 5
= 32872 1
+ 55 32191
+ 239 536
= 32875 32598
refl 32874
law 32877
subst 32876 55 1 29466 32878
spec 9034 1 32573
subst 32873 32874 32394 32879 32880
= 32195 64
refl 32825
law 32883
subst 32882 198 238 31459 32884
subst 32870 32871 32394 32881 32885
refl 32826
law 32887
subst 32869 32825 32394 32886 32888
subst 32830 32851 32831 32868 32889
subst 32830 32831 32663 32850 32890
refl 32827
law 32892
subst 32829 32826 32663 32891 32893
* 1 32196
= 32197 32895
s 198
= 25523 1
+ 238 51
+ 9031 51
= 32900 1
+ 51 31440
+ 51 31412
= 32903 238
refl 32902
law 32905
subst 32904 31440 238 31442 32906
spec 9063 51 31436
subst 32901 32902 9059 32907 32908
s 238
= 1 32900
+ 238 0
s 32912
+ 9031 0
s 32914
= 32915 198
add0 238
law 32917
refl 32913
law 32919
subst 32916 32912 238 32918 32920
addS 238 0
law 32922
subst 32901 32913 32910 32921 32923
refl 32899
law 32925
subst 32911 32899 32910 32924 32926
= 25523 198
refl 32897
law 32929
subst 32928 198 238 31459 32930
subst 32898 32910 32899 32927 32931
subst 32898 32899 9059 32909 32932
* 32897 32826
refl 32934
law 32935
subst 32896 32897 9059 32933 32936
subst 32198 32827 32664 32894 32937
subst 32198 32664 32206 32824 32938
subst 32198 32206 32209 32662 32939
subst 32194 198 5 21575 32940
mp 32187 32188 32941
intro 32942
mp 32184 2556 32943
intro 32944
gen 32945
mp 201 21568 32946
intro 32947
dne 32948
intro 32949
gen 32950
mp 544 32178 32951
intro 32952
spec 203 1 2556
mp 197 32954 21384
intro 32955
gen 32956
mp 535 32953 32957
intro 32958
imp 513 89
all 32960
= 27603 17
imp 32962 89
all 32963
imp 32964 89
imp 32965 89
imp 807 32966
imp 32967 89
imp 32968 89
all 32969
imp 32970 89
* 198 5
spec 497 32972 2556
spec 32971 17 32973
imp 815 89
all 32975
imp 32976 89
spec 32975 1 2556
imp 27610 815
* 577 1
+ 32980 5
= 32981 282
imp 32982 89
all 32983
imp 32984 89
imp 32985 89
imp 21810 32986
imp 32987 89
imp 32988 21819
all 32989
= 506 289
imp 32991 89
all 32992
imp 32993 89
imp 32994 89
imp 504 32995
imp 32996 89
imp 32997 21829
all 32998
all 32999
spec 526 117 2556
spec 33000 17 33001
spec 32990 5 33002
spec 32979 1 33003
mp 513 33004 2556
mp 522 32978 33005
intro 33006
mp 32977 2556 33007
intro 33008
gen 33009
mp 32961 32974 33010
intro 33011
dne 33012
gen 33013
gen 33014
gen 33015
mp 533 32959 33016
intro 33017
mp 512 2556 27749
intro 33019
dne 33020
mp 504 2556 33021
mp 510 2556 2556
intro 33023
intro 33024
mp 512 2556 33025
intro 33026
dne 33027
spec 660 1 2556
= 1 27762
subst 33030 506 132 2556 27770
subst 3516 506 515 27771 33031
mp 516 33029 33032
intro 33033
mp 662 2556 33034
intro 33035
gen 33036
mp 509 33028 33037
intro 33038
dne 33039
mp 519 33022 33040
intro 33041
intro 33042
gen 33043
gen 33044
gen 33045
gen 33046
mp 527 33018 33047
intro 33048
= 486 173
imp 33050 89
all 33051
imp 33052 89
imp 33053 89
imp 484 33054
imp 33055 89
imp 33056 89
all 33057
imp 33058 89
imp 496 33059
all 33060
= 21580 0
imp 33062 89
all 33063
imp 33064 89
imp 33065 89
imp 21579 33066
imp 33067 89
imp 33068 89
all 33069
imp 33070 89
ind 496
+ 58 0
= 33073 0
imp 33074 89
all 33075
imp 33076 89
imp 33077 89
imp 418 33078
imp 33079 89
spec 33069 0 2556
mp 418 2556 31380
* 198 0
+ 33083 0
= 33084 0
spec 33075 0 2556
* 6 0
+ 33087 0
= 33088 1
mul0 198
law 33090
add0 33083
law 33092
subst 33089 33083 0 33091 33093
mp 33085 33086 33094
intro 33095
mp 33077 33082 33096
intro 33097
mp 33080 33081 33098
intro 33099
mp 33071 33072 33100
+ 762 5
= 33102 280
imp 33103 89
all 33104
imp 33105 89
imp 33106 89
imp 21595 33107
imp 33108 89
imp 33109 89
all 33110
imp 33111 89
mp 490 2556 2556
intro 33113
intro 33114
mp 492 2556 33115
intro 33116
dne 33117
+ 27803 5
= 33119 261
imp 33120 89
all 33121
imp 33122 89
imp 33123 89
imp 21610 33124
imp 33125 89
imp 33126 89
all 33127
imp 33128 89
= 6 280
imp 33130 89
s 173
+ 33132 1
= 33133 261
imp 33134 89
all 33135
imp 33136 89
+ 762 173
= 33138 280
imp 33139 89
all 33140
imp 33141 89
imp 33142 89
imp 33137 33143
imp 33144 89
spec 33127 6 2556
imp 31411 89
s 280
+ 33148 1
= 33149 5
imp 33150 89
all 33151
imp 33152 89
imp 33147 33153
imp 17999 33154
spec 215 6 2556
spec 33155 280 33156
mp 26991 33157 2556
mp 33131 33158 2556
mp 33137 2556 33159
+ 485 6
= 33161 173
spec 33140 1 2556
+ 759 173
= 33164 1
s 486
s 27793
= 33167 198
refl 33166
law 33169
subst 33168 486 17 2556 33170
addS 485 5
law 33172
subst 33165 33166 173 33171 33173
mp 33162 33163 33174
intro 33175
mp 33142 33160 33176
intro 33177
mp 33145 33146 33178
intro 33179
mp 33129 2556 33180
intro 33181
+ 762 0
= 33183 280
imp 33184 89
all 33185
imp 33186 89
imp 33187 89
imp 21055 33188
imp 33189 89
spec 33127 0 2556
spec 418 117 2556
mp 21055 2556 33192
* 280 198
+ 33194 0
= 33195 173
spec 33185 198 2556
+ 28215 0
= 33198 1
+ 485 280
= 28059 1
+ 64 1
+ 64 173
= 33202 33203
= 1 261
= 1 173
refl 6
law 33207
subst 33206 6 280 2556 33208
refl 280
law 33210
subst 33205 280 6 33209 33211
+ 58 6
refl 33213
law 33214
subst 33204 6 280 33212 33215
subst 33201 33161 173 33174 33216
mulS 280 1
law 33218
add0 33194
law 33220
subst 33199 33194 33200 33219 33221
subst 33199 33200 173 33217 33222
mp 33196 33197 33223
intro 33224
mp 33187 33193 33225
intro 33226
mp 33190 33191 33227
intro 33228
mp 33129 2556 33229
intro 33230
mp 33131 33182 33231
intro 33232
dne 33233
mp 33129 2556 33234
intro 33235
gen 33236
mp 489 33118 33237
intro 33238
dne 33239
intro 33240
mp 492 2556 27949
intro 33242
dne 33243
mp 484 33241 33244
mp 33112 2556 33245
intro 33246
gen 33247
mp 495 2556 33248
intro 33249
dne 33250
intro 33251
gen 33252
mp 33061 33101 33253
gen 33254
mp 498 33049 33255
intro 33256
= 8 280
imp 33258 89
all 33259
imp 33260 89
imp 33261 466
imp 427 33262
all 33263
imp 33264 470
imp 33265 89
imp 33266 89
imp 427 33267
imp 33268 89
imp 33269 89
all 33270
imp 33271 89
imp 478 33272
all 33273
imp 1830 466
imp 427 33275
all 33276
imp 33277 205
imp 33278 89
imp 33279 89
imp 427 33280
imp 33281 89
imp 33282 89
all 33283
imp 33284 89
ind 478
= 59 173
imp 33287 89
all 33288
imp 33289 89
imp 1830 33290
imp 427 33291
all 33292
imp 107 89
imp 33293 33294
imp 33295 89
imp 33296 89
imp 418 33297
imp 33298 89
spec 33283 198 2556
= 238 0
imp 33301 89
all 33302
imp 33303 89
spec 186 0 2556
spec 14681 1 14682
spec 14680 0 33306
mp 427 33307 2556
mp 1830 33308 2556
mp 33304 33305 33309
intro 33310
dne 33311
intro 33312
intro 33313
gen 33314
mp 33293 2556 33315
mp 107 33316 27585
intro 33317
mp 33296 33082 33318
intro 33319
mp 33299 33300 33320
intro 33321
mp 33285 33286 33322
= 8 261
imp 33324 89
all 33325
imp 33326 89
imp 33327 466
imp 427 33328
all 33329
imp 826 89
imp 33330 33331
imp 33332 89
imp 33333 89
imp 427 33334
imp 33335 89
imp 33336 89
all 33337
imp 33338 89
* 5 173
= 238 33340
imp 33341 89
all 33342
imp 33343 89
* 17 280
= 59 33345
imp 33346 89
all 33347
imp 33348 89
imp 33261 33349
imp 427 33350
all 33351
= 118 33340
imp 33353 89
all 33354
imp 33355 89
imp 33356 89
imp 33352 33357
imp 33358 89
imp 33359 89
imp 33344 33360
imp 33361 89
spec 33337 32640 2556
spec 434 1 2556
spec 433 6 33364
mp 427 33365 2556
spec 418 5 2556
mp 21404 33366 33367
mp 33344 2556 33368
imp 33206 89
= 70 117
imp 33371 89
all 33372
imp 33373 89
= 70 153
imp 33375 89
all 33376
imp 33377 89
imp 33374 33378
spec 447 1 2556
spec 446 5 33380
spec 33379 173 33381
imp 560 612
imp 427 33383
spec 33384 1 2556
mp 427 33385 2556
spec 449 17 30708
spec 214 173 28321
mp 33261 33388 2556
mp 33370 33389 2556
mp 484 33387 33390
mp 462 33386 33391
mp 466 33382 33392
mp 33349 2556 33393
intro 33394
= 64 33340
spec 33347 5 2556
= 12469 33345
subst 14393 1 173 2556 14646
* 1 280
= 485 33400
spec 66 173 2556
spec 33401 5 33402
subst 33398 173 1 33399 33403
mp 33396 33397 33404
intro 33405
mp 33349 2556 33406
intro 33407
mp 33370 33395 33408
intro 33409
dne 33410
intro 33411
intro 33412
gen 33413
mp 33352 2556 33414
= 8 33340
imp 33416 89
all 33417
imp 33418 89
spec 19213 1 19214
spec 18167 32640 33420
mp 126 33421 2556
spec 457 1 2556
spec 456 6 33423
mp 21404 33424 33367
mp 33419 33422 33425
mp 33356 33415 33426
intro 33427
mp 33359 33369 33428
intro 33429
mp 33362 33363 33430
intro 33431
intro 33432
mp 126 2556 2556
intro 33434
intro 33435
mp 471 2556 33436
intro 33437
dne 33438
mp 126 33433 33439
intro 33440
mp 469 2556 2556
intro 33442
intro 33443
mp 471 2556 33444
intro 33445
dne 33446
mp 469 33441 33447
intro 33448
mp 472 2556 2556
intro 33450
intro 33451
mp 474 2556 33452
intro 33453
dne 33454
mp 472 33449 33455
intro 33456
mp 474 2556 26952
intro 33458
dne 33459
mp 427 33457 33460
intro 33461
mp 475 33462 2556
mp 33339 2556 33463
intro 33464
gen 33465
mp 477 2556 33466
intro 33467
dne 33468
intro 33469
gen 33470
mp 33274 33323 33471
gen 33472
mp 480 33257 33473
intro 33474
+ 2112 1
= 33476 69
imp 33477 89
all 33478
imp 33479 89
= 25 2112
imp 33481 89
all 33482
imp 33483 89
= 118 2099
imp 33485 89
all 33486
imp 33487 89
+ 2099 1
= 33489 5
imp 33490 89
all 33491
imp 33492 89
imp 33493 126
imp 33488 33494
spec 18168 13253 18169
spec 33495 59 33496
= 5 13253
spec 28324 13253 28325
= 1 2112
refl 13253
law 33501
subst 33500 13253 5 13291 33502
mp 33498 33499 33503
mp 33484 33497 33504
= 33489 153
imp 33506 89
all 33507
imp 33508 89
imp 427 33509
imp 18222 33510
= 152 1571
imp 33512 89
all 33513
imp 33514 89
imp 113 33515
imp 18226 33516
all 33517
= 19006 153
imp 33519 89
all 33520
imp 33521 89
imp 113 33522
imp 21095 33523
all 33524
all 33525
spec 162 5 2556
spec 33526 5 33527
spec 33518 51 33528
spec 33511 1 33529
mp 26983 33530 26985
mp 427 33531 2556
mp 33480 33505 33532
intro 33533
gen 33534
gen 33535
mp 458 33475 33536
intro 33537
+ 31414 1
= 33539 31412
imp 33540 89
all 33541
imp 33542 89
= 13101 18
imp 33544 89
all 33545
imp 33546 89
imp 33547 18165
all 33548
spec 171 5 2556
spec 33549 1 33550
spec 169 51 33551
= 174 31412
imp 33553 89
all 33554
imp 33555 89
= 33539 173
imp 33557 89
all 33558
imp 33559 89
+ 29882 1
= 33561 280
imp 33562 89
all 33563
imp 33564 89
= 33561 5
imp 33566 89
all 33567
imp 33568 89
imp 17999 33569
imp 33565 33570
+ 29111 1
= 33572 17
imp 33573 89
all 33574
imp 33575 89
= 33572 5
imp 33577 89
all 33578
imp 33579 89
imp 113 33580
imp 33576 33581
all 33582
spec 130 31412 2556
spec 33583 6 33584
spec 33571 31440 33585
= 31412 6
imp 31416 33569
spec 115 31412 2556
spec 33588 6 33589
subst 33206 6 9031 31429 33208
subst 31416 9031 6 33591 31413
mp 33587 33590 33592
mp 33560 33586 33593
= 7 31412
imp 33595 89
all 33596
imp 33597 89
imp 191 17999
imp 21111 33599
spec 18012 198 18013
spec 33600 31440 33601
mp 178 33602 2556
= 198 31440
imp 31439 191
spec 115 198 2556
spec 33605 31440 33606
subst 31443 31440 238 31442 31457
subst 31439 238 31440 33608 31459
mp 33604 33607 33609
mp 33598 33603 33610
mp 33556 33594 33611
mp 33543 33552 33612
intro 33613
gen 33614
gen 33615
mp 451 33538 33616
intro 33617
= 1573 545
imp 33619 89
all 33620
imp 33621 89
* 117 64
= 33623 69
spec 33620 64 2556
* 132 12620
= 33626 1
* 436 5
* 1571 17
= 33629 12469
refl 33628
law 33631
subst 33630 436 17 2556 33632
= 1 33629
spec 30232 1 30233
spec 12558 5 33635
subst 33634 33628 33623 33636 33632
subst 33627 33628 69 33633 33637
mp 33624 33625 33638
intro 33639
mp 33622 2556 33640
intro 33641
gen 33642
mp 439 2556 33643
intro 33644
dne 33645
intro 33646
gen 33647
gen 33648
gen 33649
mp 448 33618 33650
intro 33651
+ 30980 1
= 33653 69
imp 33654 89
all 33655
imp 33656 89
= 238 30980
imp 33658 89
all 33659
imp 33660 89
= 33653 5
imp 33662 89
all 33663
imp 33664 89
imp 33665 427
imp 33661 33666
spec 14681 30980 14682
spec 33667 59 33668
= 51 30980
= 51 1
imp 33671 427
spec 115 51 2556
spec 33672 30980 33673
= 1 30980
refl 30980
law 33676
subst 33675 30980 51 30995 33677
mp 33670 33674 33678
mp 33661 33669 33679
= 33653 153
imp 33681 89
all 33682
imp 33683 89
imp 427 33684
imp 689 33685
= 28520 1571
imp 33687 89
all 33688
imp 33689 89
imp 113 33690
imp 556 33691
all 33692
spec 28535 5 28536
spec 33693 51 33694
spec 33686 1 33695
mp 423 33696 2556
mp 427 33697 2556
mp 33657 33680 33698
intro 33699
intro 33700
gen 33701
gen 33702
mp 435 33652 33703
intro 33704
gen 21410
mp 419 33705 33706
intro 33707
= 51 230
imp 33709 89
all 33710
imp 33711 89
imp 33712 89
imp 228 33713
imp 33714 89
= 51 272
imp 33716 89
all 33717
imp 33718 89
imp 33719 89
imp 269 33720
imp 33721 89
= 51 307
imp 33723 89
all 33724
imp 33725 89
imp 33726 89
imp 305 33727
imp 33728 89
+ 360 19858
+ 33730 2497
= 33731 2500
imp 33732 89
all 33733
imp 33734 89
imp 33735 89
all 33736
imp 33737 89
+ 19558 6569
+ 33739 2497
= 33740 2510
imp 33741 89
all 33742
imp 33743 89
imp 33744 89
all 33745
imp 33746 89
imp 33747 89
imp 33738 33748
imp 33749 89
imp 33750 89
imp 19598 33751
imp 33752 89
imp 329 33753
imp 33729 33754
imp 298 33755
imp 33722 33756
imp 260 33757
all 33758
all 33759
all 33760
all 33761
all 33762
imp 33715 388
imp 33764 89
imp 33765 89
imp 33763 33766
imp 33767 89
imp 33768 89
imp 253 33769
imp 33770 89
imp 33771 89
imp 33715 33772
imp 33773 89
imp 33774 89
all 33775
imp 33776 89
imp 33777 89
all 33778
imp 33779 89
imp 33780 89
all 33781
imp 33782 89
spec 409 51 2556
s 30980
= 222 33785
imp 33786 89
all 33787
imp 33788 89
* 1 33785
+ 33790 51
= 51 33791
imp 33792 89
all 33793
imp 33794 89
imp 33795 89
imp 33789 33796
imp 33797 89
* 255 51
s 33799
= 262 33800
imp 33801 89
all 33802
imp 33803 89
* 1 33800
+ 33805 132
= 51 33806
imp 33807 89
all 33808
imp 33809 89
imp 33810 89
imp 33804 33811
imp 33812 89
* 299 51
s 33814
= 174 33815
imp 33816 89
all 33817
imp 33818 89
* 1 33815
+ 33820 17
= 51 33821
imp 33822 89
all 33823
imp 33824 89
imp 33825 89
imp 33819 33826
imp 33827 89
imp 329 19583
imp 33828 33829
imp 298 33830
imp 33813 33831
imp 260 33832
all 33833
all 33834
all 33835
all 33836
all 33837
imp 33798 388
imp 33839 89
imp 33840 89
imp 33838 33841
imp 33842 89
imp 33843 89
imp 253 33844
imp 33845 89
imp 33846 89
imp 33798 33847
imp 33848 89
imp 33849 89
all 33850
imp 33851 89
imp 33852 89
all 33853
imp 33854 89
spec 33781 51 2556
= 0 246
imp 33857 89
all 33858
imp 33859 89
imp 33860 89
imp 244 33861
imp 33862 89
= 0 291
imp 33864 89
all 33865
imp 33866 89
imp 33867 89
imp 288 33868
imp 33869 89
= 0 322
imp 33871 89
all 33872
imp 33873 89
imp 33874 89
imp 320 33875
imp 33876 89
+ 10158 1989
= 33878 2015
imp 33879 89
all 33880
imp 33881 89
imp 33882 89
all 33883
imp 33884 89
+ 1078 11113
+ 33886 1989
= 33887 2023
imp 33888 89
all 33889
imp 33890 89
imp 33891 89
all 33892
imp 33893 89
imp 33894 89
imp 33885 33895
imp 33896 89
imp 33897 89
imp 1983 33898
imp 33899 89
imp 33877 33900
imp 33828 33901
imp 33870 33902
imp 33813 33903
imp 260 33904
all 33905
all 33906
all 33907
all 33908
all 33909
imp 33863 89
imp 33798 33911
imp 33912 89
imp 33913 89
imp 33910 33914
imp 33915 89
imp 33916 89
imp 33863 33917
imp 33918 89
imp 33919 89
imp 33798 33920
imp 33921 89
imp 33922 89
all 33923
imp 33924 89
spec 33853 0 2556
= 238 33785
imp 33927 89
all 33928
imp 33929 89
+ 33790 0
= 0 33931
imp 33932 89
all 33933
imp 33934 89
imp 33935 89
imp 33930 33936
imp 33937 89
= 281 33800
imp 33939 89
all 33940
imp 33941 89
+ 33805 117
= 0 33943
imp 33944 89
all 33945
imp 33946 89
imp 33947 89
imp 33942 33948
imp 33949 89
= 7 33815
imp 33951 89
all 33952
imp 33953 89
+ 33820 5
= 0 33955
imp 33956 89
all 33957
imp 33958 89
imp 33959 89
imp 33954 33960
imp 33961 89
imp 33962 2059
imp 33828 33963
imp 33950 33964
imp 33813 33965
imp 260 33966
all 33967
all 33968
all 33969
all 33970
all 33971
imp 33938 89
imp 33798 33973
imp 33974 89
imp 33975 89
imp 33972 33976
imp 33977 89
imp 33978 89
imp 33938 33979
imp 33980 89
imp 33981 89
imp 33798 33982
imp 33983 89
spec 33923 51 2556
+ 221 0
= 33986 33785
spec 33787 0 2556
= 33986 1
= 1 33785
= 33785 1
= 33785 198
refl 33785
law 33993
subst 33992 30980 51 30995 33994
subst 33991 221 8996 9101 33995
subst 33990 33785 8996 33996 33994
= 33986 31445
refl 33986
law 33999
subst 33998 221 8996 9101 34000
subst 33989 9071 8996 9075 34001
subst 33989 8996 33785 33997 34002
mp 33987 33988 34003
intro 34004
mp 33789 2556 34005
* 0 33785
+ 34007 51
= 51 34008
spec 33793 0 2556
= 1 34008
= 34008 1
+ 0 51
spec 3 51 2556
= 34008 31440
= 34007 1
* 0 8996
spec 49 8996 2556
= 34007 48
refl 34007
law 34020
subst 34019 33785 8996 33996 34021
subst 34016 34017 0 34018 34022
refl 34008
law 34024
subst 34015 34007 0 34023 34025
subst 34012 34013 51 34014 34026
subst 34011 34008 51 34027 34025
mp 34009 34010 34028
intro 34029
mp 33795 34006 34030
intro 34031
mp 33798 2556 34032
= 8996 33785
spec 33928 51 2556
mp 34034 34035 33997
intro 34036
mp 33930 2556 34037
+ 34007 0
= 0 34039
spec 33933 0 2556
= 1 34039
= 34039 1
+ 0 0
add0 0
law 34045
= 34039 31445
refl 34039
law 34048
subst 34047 34007 0 34023 34049
subst 34043 34044 0 34046 34050
subst 34042 34039 0 34051 34049
mp 34040 34041 34052
intro 34053
mp 33935 34038 34054
intro 34055
mp 33938 2556 34056
= 256 254
imp 34058 89
all 34059
imp 34060 89
spec 186 132 2556
= 2 254
imp 34063 89
all 34064
imp 34065 89
= 1120 0
imp 34067 89
all 34068
imp 34069 89
imp 102 22819
imp 34070 34071
spec 22832 0 22833
spec 34072 132 34073
mp 260 34074 2556
spec 102 132 2556
mp 34066 34075 34076
mp 34061 34062 34077
intro 34078
dne 34079
intro 34080
intro 34081
intro 34082
intro 34083
intro 34084
gen 34085
gen 34086
gen 34087
gen 34088
gen 34089
mp 33972 2556 34090
mp 33938 34033 34056
intro 34092
mp 33975 34091 34093
intro 34094
mp 33978 34057 34095
intro 34096
mp 33981 34033 34097
intro 34098
mp 33984 33985 34099
intro 34100
mp 33925 33926 34101
intro 34102
mp 33855 33856 34103
intro 34104
mp 33783 33784 34105
intro 34106
gen 34107
gen 34108
gen 34109
mp 414 33708 34110
intro 34111
spec 18012 1 18013
spec 18076 5 34113
spec 27387 1 27388
mp 113 34115 2556
mp 192 34116 2556
mp 191 34114 34117
mp 209 34118 2556
mp 18101 18102 34119
intro 34120
dne 34121
intro 34122
intro 34123
gen 34124
gen 34125
mp 220 34112 34126
intro 34127
mp 197 32954 2556
= 262 117
imp 34130 89
all 34131
imp 34132 89
spec 34131 1 2556
+ 261 5
= 34135 1
= 1 138
refl 140
law 34138
subst 34137 140 17 2556 34139
subst 1532 17 140 34140 3224
= 34135 133
+ 51 13143
+ 117 198
+ 132 6
= 1 34145
= 34145 1
+ 117 238
+ 132 9031
= 34149 1
+ 51 118
+ 51 13100
= 34152 238
spec 12585 1 12586
refl 34151
law 34155
subst 34153 118 13143 34154 34156
+ 132 238
+ 51 133
= 34158 34159
spec 29335 51 29336
spec 34160 1 34161
subst 34150 34151 34143 34157 34162
= 34145 133
refl 34144
law 34165
subst 34164 198 238 31459 34166
subst 34147 34148 34143 34163 34167
subst 34146 34144 34143 34168 34166
+ 29687 1
+ 29088 5
= 34171 1
+ 29088 1
= 34173 34159
spec 9064 117 9065
spec 34174 1 34175
subst 34172 34151 34143 34157 34176
= 34135 13
refl 281
law 34179
subst 34178 280 29687 29897 34180
subst 34136 34170 34143 34177 34181
subst 34136 34143 34144 34169 34182
subst 34142 198 5 21575 34183
subst 34136 140 17 34141 34184
mp 18071 34134 34185
intro 34186
mp 34133 2556 34187
intro 34188
gen 34189
mp 201 34129 34190
intro 34191
dne 34192
mp 18074 2556 34193
intro 34194
= 117 118
subst 34196 0 1 18365 18373
subst 15686 25 5 2556 34197
mp 37 2556 34198
intro 34199
dne 34200
mp 18074 2556 34201
intro 34202
mp 197 34195 34203
intro 34204
dne 34205
mp 18074 2556 34206
intro 34207
gen 34208
mp 112 2556 34209
intro 34210
dne 34211
intro 34212
intro 34213
gen 34214
gen 34215
mp 216 34128 34216
intro 34217
imp 191 89
= 8 173
imp 34220 89
all 34221
imp 34222 89
imp 34219 34223
all 34224
imp 211 34225
all 34226
imp 102 89
imp 34228 1830
all 34229
ind 211
mp 102 2556 19186
intro 34232
dne 34233
intro 34234
gen 34235
mp 34230 34231 34236
= 25 280
imp 34238 89
all 34239
imp 34240 89
spec 180 1 2556
spec 179 17 34242
imp 33331 560
spec 34244 1 2556
imp 826 21075
spec 180 17 2556
spec 34246 1 34247
mp 126 34248 2556
subst 18009 198 5 21575 34249
mp 18074 2556 34250
intro 34251
mp 470 34245 34252
mp 462 34243 34253
subst 33327 198 5 21575 34254
mp 34241 2556 34255
intro 34256
gen 34257
mp 201 34129 34258
intro 34259
dne 34260
mp 34223 2556 34261
intro 34262
spec 102 6 2556
subst 33261 0 1 18365 34264
mp 34223 2556 34265
intro 34266
mp 197 34263 34267
intro 34268
dne 34269
intro 34270
gen 34271
intro 34272
gen 34273
mp 34227 34237 34274
mp 212 34218 34275
intro 34276
= 198 0
imp 34278 89
= 6 198
imp 34280 89
all 34281
imp 34282 89
imp 34279 34283
imp 203 34284
all 34285
imp 21362 89
= 0 198
imp 34288 89
all 34289
imp 34290 89
imp 34287 34291
ind 203
mp 21362 2556 13405
intro 34294
dne 34295
intro 34296
mp 34292 34293 34297
= 198 198
spec 34281 1 2556
refl 198
law 34301
mp 34299 34300 34302
intro 34303
intro 34304
intro 34305
gen 34306
mp 34286 34298 34307
mp 204 34277 34308
intro 34309
mp 191 34114 2556
spec 115 1 2556
spec 114 5 34312
subst 1552 5 1 2556 14662
mp 14393 34313 34314
mp 209 34311 34315
mp 18101 18102 34316
intro 34317
intro 34318
gen 34319
gen 34320
mp 195 34310 34321
intro 34322
nz 1
law 34324
+ 5 198
= 34326 13261
+ 1 6
= 34328 31445
= 6 0
imp 34329 34330
+ 1 173
= 34332 13
= 173 5
imp 34333 34334
all 34335
spec 46 198 2556
spec 34336 0 34337
spec 34331 5 34338
+ 17 6
= 34340 1
subst 31395 5 13261 18472 2556
+ 17 9031
= 34343 1
+ 17 238
= 34345 31405
spec 29185 51 29186
spec 34346 1 34347
subst 34344 9062 31392 31403 34348
= 34340 25
refl 34326
law 34351
subst 34350 198 238 31459 34352
subst 34341 30357 31392 34349 34353
subst 34341 31392 7 31434 34354
subst 34341 7 13261 34342 34355
mp 34327 34339 34356
mp 34278 34325 34357
mp 89 2556 34358
intro 34359
gen 34360
mp 184 2556 34361
intro 34362
dne 34363
intro 34364
gen 34365
mp 187 34323 34366
intro 34367
spec 21109 1 2556
+ 280 5
= 34370 198
subst 1552 5 25 18343 14662
= 34370 1
+ 51 42
s 25
s 140
= 1 34376
= 34376 1
+ 42 51
+ 1924 51
= 34380 1
+ 1 31396
spec 30358 17 30360
+ 1 31414
+ 5 29882
= 34385 8
refl 34384
law 34387
subst 34386 31414 31396 31821 34388
= 18103 29183
spec 22 17 28897
spec 34390 51 34391
subst 34381 34384 34382 34389 34392
subst 34381 34382 34374 34383 34393
s 42
= 1 34380
+ 42 0
s 34397
+ 1924 0
s 34399
= 34400 198
add0 42
law 34402
refl 34398
law 34404
subst 34401 34397 42 34403 34405
addS 42 0
law 34407
subst 34381 34398 34395 34406 34408
refl 34379
law 34410
subst 34396 34379 34395 34409 34411
= 34376 198
refl 34375
law 34414
subst 34413 25 42 17642 34415
subst 34378 34395 34379 34412 34416
subst 34378 34379 34374 34394 34417
subst 34377 34375 34374 34418 34415
+ 29687 5
= 34420 1
+ 51 140
= 34422 238
refl 31405
law 34424
subst 34423 25 42 17642 34425
= 34170 34151
spec 9064 17 9065
spec 34427 1 34428
subst 34421 31405 34374 34426 34429
= 34370 13
refl 174
law 34432
subst 34431 173 31396 31834 34433
subst 34373 31404 34374 34430 34434
subst 34373 34374 34375 34419 34435
subst 34371 25 5 34372 34436
mp 175 34369 34437
intro 34438
mp 21111 2556 34439
intro 34440
gen 34441
mp 112 2556 34442
intro 34443
dne 34444
intro 34445
gen 34446
gen 34447
mp 181 34368 34448
intro 34449
spec 135 1 2556
+ 118 5
= 34452 18
= 13101 118
= 13100 117
imp 34454 34455
= 18241 8
= 12969 5
imp 34457 34458
all 34459
spec 40 118 2556
spec 34460 17 34461
spec 34456 5 34462
+ 13100 17
= 34464 1
+ 1 1924
+ 138 5
= 1 34467
= 34467 1
+ 1862 5
= 34470 1
+ 5 13143
spec 32 117 29201
+ 17 13100
= 34474 25
refl 29183
law 34476
subst 34475 118 13143 34154 34477
+ 17 133
= 18112 34479
spec 28861 117 28862
spec 34480 1 34481
subst 34471 29183 34472 34478 34482
subst 34471 34472 34466 34473 34483
= 34467 13
refl 164
law 34486
subst 34485 140 1924 17918 34487
subst 34469 18103 34466 34484 34488
subst 34468 164 34466 34489 34487
+ 13143 5
+ 17969 17
= 34492 1
+ 1 140
+ 5 138
= 34495 8
refl 34494
law 34497
subst 34496 140 1924 17918 34498
+ 17969 1
= 34500 13084
spec 22 117 28897
spec 34501 5 34502
subst 34493 34494 34466 34499 34503
= 34464 42
refl 34452
law 34506
subst 34505 118 13143 34154 34507
subst 34465 34491 34466 34504 34508
subst 34465 34466 164 34490 34509
subst 34465 164 18 2556 34510
mp 34453 34463 34511
mp 119 34451 34512
intro 34513
mp 137 2556 34514
intro 34515
gen 34516
mp 167 2556 34517
intro 34518
dne 34519
intro 34520
gen 34521
gen 34522
gen 34523
mp 172 34450 34524
intro 34525
+ 2209 1
= 34527 151
imp 34528 89
all 34529
imp 34530 89
+ 2879 1
= 34532 2209
imp 34533 89
all 34534
imp 34535 89
+ 12471 1573
+ 2209 34537
= 34538 151
spec 34534 34537 2556
+ 2193 64
+ 2879 34541
= 34542 12495
= 1 12967
refl 671
law 34545
subst 34544 671 132 2556 34546
subst 15342 132 671 34547 15347
* 12967 5
+ 2193 34549
+ 2879 34550
* 12967 1
= 34551 34552
= 1 13100
refl 118
law 34555
subst 34554 118 17 2556 34556
subst 1532 17 118 34557 3224
= 34551 1
+ 12471 12411
+ 10331 34560
+ 64 34561
* 671 118
* 12967 13100
= 1 34564
= 34564 1
* 17976 13143
+ 17 282
* 34568 17969
= 34569 1
+ 64 12471
+ 10331 12411
+ 34571 34572
+ 12620 2193
+ 12486 12422
+ 34574 34575
= 34576 1
+ 12471 34572
+ 64 34578
+ 2193 34575
+ 12620 34580
= 34581 29572
+ 2193 12569
+ 12486 30860
= 34583 34584
spec 31877 10331 31878
spec 34585 12411 34586
refl 34579
law 34588
subst 34582 34578 34561 34587 34589
+ 34574 1
+ 12620 30860
= 34591 34592
spec 29678 12471 29679
spec 34593 34572 34594
subst 34577 34579 34562 34590 34595
* 5 13143
* 254 13143
+ 34597 34598
* 17 17969
* 282 17969
+ 34600 34601
= 34602 1
+ 34571 34598
+ 34574 34601
= 34605 34591
= 34601 1
+ 1866 2209
+ 2142 2879
= 34609 1
+ 10331 2209
+ 12486 2879
= 34612 12569
spec 12479 117 12480
refl 34611
law 34615
subst 34613 2209 12411 34614 34616
+ 1 2879
= 34609 34618
refl 34608
law 34620
subst 34619 1866 10331 12497 34621
subst 34610 34611 34572 34617 34622
* 282 8
+ 2142 2144
= 34624 34625
spec 19135 1 19136
spec 34626 117 34627
subst 34607 34608 34572 34623 34628
refl 34604
law 34630
subst 34606 34598 34572 34629 34631
+ 1 34601
= 34602 34633
= 34600 1
+ 59 12471
+ 69 2193
= 34637 31700
refl 34636
law 34639
subst 34638 59 64 30916 34640
spec 28962 1 28963
spec 72 117 34642
subst 34635 34636 34571 34641 34643
refl 34599
law 34645
subst 34634 34597 34571 34644 34646
subst 34603 34604 34573 34632 34647
* 34568 1
+ 70 2144
= 34649 34650
* 140 1
+ 436 59
= 34652 34653
all 34654
spec 80 5 2556
spec 34655 254 34656
spec 34651 13143 34657
subst 34570 34599 34573 34648 34658
subst 34570 34573 34562 34596 34659
* 17976 118
* 34568 13100
= 34662 34649
refl 34661
law 34664
subst 34663 118 13143 34154 34665
* 1 13100
= 34564 34667
spec 17712 5 17713
refl 34563
law 34670
subst 34668 671 17976 34669 34671
subst 34566 34661 34567 34666 34672
subst 34566 34567 34562 34660 34673
subst 34565 34563 34562 34674 34671
+ 10331 12471
+ 64 34676
+ 12411 34677
+ 12486 2193
+ 12620 34679
+ 12422 34680
= 34681 1
+ 12411 34676
+ 64 34683
+ 12422 34679
+ 12620 34685
= 34686 29572
= 34685 1
+ 12411 12471
+ 10331 34689
+ 12422 2193
+ 12486 34691
= 34692 12569
+ 12422 1
+ 1 12422
= 34694 34695
spec 15 12411 2556
spec 34696 12471 34697
refl 34690
law 34699
subst 34693 34689 34560 34698 34700
+ 12422 12569
+ 12486 34694
= 34702 34703
* 254 289
+ 34705 8
+ 34705 1
+ 5 34707
= 34706 34708
all 34709
spec 34 12411 2556
spec 34710 10331 34711
spec 34704 12471 34712
subst 34688 34690 34561 34701 34713
refl 34684
law 34715
subst 34687 34683 34561 34714 34716
+ 12422 29572
+ 12620 34694
= 34718 34719
spec 34710 64 34711
spec 34720 34676 34721
subst 34682 34684 34562 34717 34722
* 671 1
+ 12471 34724
+ 12411 34725
+ 12422 34550
= 34727 34694
= 34550 1
+ 64 10331
+ 12471 34730
+ 12620 12486
+ 2193 34732
= 34733 1
+ 12471 10331
+ 64 34735
+ 2193 12486
+ 12620 34737
= 34738 29572
spec 31701 10331 31702
refl 34736
law 34741
subst 34739 34735 34676 34740 34742
+ 2193 29572
= 34744 34592
spec 31877 64 31878
spec 34745 10331 34746
subst 34734 34736 34677 34743 34747
= 34550 30860
= 34549 1
* 17976 1
* 34568 5
= 34752 1
+ 59 1866
+ 69 2142
= 34755 1
+ 64 1866
+ 12620 2142
= 34758 29572
refl 34757
law 34760
subst 34759 1866 10331 12497 34761
= 34755 13114
refl 34754
law 34764
subst 34763 59 64 30916 34765
subst 34756 34757 34730 34762 34766
spec 34651 1 34657
subst 34753 34754 34730 34767 34768
= 34549 64
refl 34724
law 34771
subst 34770 671 17976 34669 34772
subst 34750 34751 34730 34769 34773
refl 34725
law 34775
subst 34749 34724 34730 34774 34776
subst 34729 34731 34677 34748 34777
refl 34726
law 34779
subst 34728 34725 34677 34778 34780
+ 1 34550
= 34551 34782
+ 2209 34725
refl 34784
law 34785
subst 34783 2209 12411 34614 34786
subst 34559 34726 34678 34781 34787
subst 34559 34678 34562 34723 34788
subst 34559 34562 34563 34675 34789
subst 34553 118 17 34558 34790
subst 34543 671 132 34548 34791
mp 34539 34540 34792
intro 34793
mp 34536 2556 34794
intro 34795
gen 34796
mp 121 2556 34797
intro 34798
dne 34799
mp 34531 2556 34800
intro 34801
gen 34802
mp 136 2556 34803
intro 34804
dne 34805
intro 34806
intro 34807
gen 34808
gen 34809
gen 34810
gen 34811
mp 163 34526 34812
intro 34813
+ 2162 1
= 34815 138
imp 34816 89
all 34817
imp 34818 89
+ 12917 1
= 34820 2162
imp 34821 89
all 34822
imp 34823 89
+ 2162 8
= 34825 138
spec 34822 8 2556
+ 12917 18
= 34828 13143
= 34828 18253
= 34828 1
+ 5 13182
+ 1 34832
+ 671 118
+ 12967 13100
= 1 34835
= 34835 1
+ 17976 13143
+ 34568 17969
= 34839 1
+ 1 13182
+ 5 34841
spec 32 13182 29201
+ 254 13143
+ 5 34844
+ 282 17969
+ 17 34846
= 34847 25
= 34846 1
+ 1 2162
+ 5 12917
= 34851 8
spec 17712 117 17713
refl 34850
law 34854
subst 34852 2162 13182 34853 34855
+ 289 8
+ 5 6387
= 34857 34858
all 34859
spec 34 254 2556
spec 34860 1 34861
spec 17597 117 34862
subst 34849 34850 34841 34856 34863
refl 34845
law 34865
subst 34848 34844 34841 34864 34866
+ 34568 1
+ 17 17595
= 34868 34869
spec 28861 254 28862
spec 34870 13143 34871
subst 34840 34845 34842 34867 34872
subst 34840 34842 34833 34843 34873
+ 17976 118
+ 34568 13100
= 34876 34868
refl 34875
law 34878
subst 34877 118 13143 34154 34879
+ 1 13100
= 34835 34881
refl 34834
law 34883
subst 34882 671 17976 34669 34884
subst 34837 34875 34838 34880 34885
subst 34837 34838 34833 34874 34886
subst 34836 34834 34833 34887 34884
+ 13182 13
+ 18602 18070
= 34890 1
+ 1 17976
+ 117 34892
+ 5 34568
+ 132 34894
= 34895 1
+ 117 17976
+ 1 34897
+ 132 34568
+ 5 34899
= 34900 8
+ 132 25
= 34902 34479
spec 29335 5 29336
spec 34903 254 34904
refl 34898
law 34906
subst 34901 34897 34832 34905 34907
spec 13085 17976 29343
subst 34896 34898 34833 34908 34909
+ 254 13
+ 117 34911
+ 282 18070
+ 132 34913
= 34914 133
= 34913 1
+ 1 671
+ 5 12967
= 34918 8
refl 34917
law 34920
subst 34919 671 17976 34669 34921
spec 17597 5 34862
subst 34916 34917 34892 34922 34923
refl 34912
law 34925
subst 34915 34911 34892 34924 34926
+ 18602 1
+ 132 17595
= 34928 34929
= 18883 29332
all 34931
spec 23 117 2556
spec 34932 254 34933
spec 34930 13 34934
subst 34891 34912 34893 34927 34935
subst 34891 34893 34833 34910 34936
+ 13182 8
+ 18602 18
= 34939 34928
refl 34938
law 34941
subst 34940 8 13 18837 34942
+ 1 18
= 34828 34944
refl 34825
law 34946
subst 34945 2162 13182 34853 34947
subst 34831 34938 34889 34943 34948
subst 34831 34889 34833 34937 34949
subst 34831 34833 34834 34888 34950
subst 34830 118 17 34558 34951
subst 34829 671 132 34548 34952
mp 34826 34827 34953
intro 34954
mp 34824 2556 34955
intro 34956
gen 34957
mp 121 2556 34958
intro 34959
dne 34960
mp 34819 2556 34961
intro 34962
gen 34963
mp 136 2556 34964
intro 34965
dne 34966
intro 34967
intro 34968
gen 34969
gen 34970
gen 34971
gen 34972
mp 150 34814 34973
intro 34974
= 13083 17
spec 21093 8 2556
+ 254 18
= 34978 1
= 34978 13
= 1 12969
subst 34981 13100 117 2556 26629
subst 3250 117 13100 34982 3258
+ 1 17969
+ 12969 5
= 1 34985
= 34985 1
+ 13019 5
= 34988 1
+ 5 12584
spec 32 132 29201
+ 17 671
= 34992 25
spec 12659 1 12660
refl 13084
law 34995
subst 34993 133 12584 34994 34996
+ 17 12657
= 18124 34998
spec 28861 132 28862
spec 34999 1 35000
subst 34989 13084 34990 34997 35001
subst 34989 34990 34984 34991 35002
= 34985 13
spec 12659 5 12660
refl 13101
law 35006
subst 35004 13100 17969 35005 35007
subst 34987 34500 34984 35003 35008
subst 34986 13101 34984 35009 35007
+ 132 13
+ 254 18070
= 35012 1
+ 5 12969
= 35014 8
refl 34881
law 35016
subst 35015 13100 17969 35005 35017
spec 17598 1 17599
spec 29334 5 35019
subst 35013 34881 34984 35018 35020
= 34978 12657
refl 13083
law 35023
subst 35022 8 13 18837 35024
subst 34979 35011 34984 35021 35025
subst 34979 34984 13101 35010 35026
subst 34980 13100 117 34983 35027
subst 34979 118 17 34558 35028
mp 34976 34977 35029
intro 35030
mp 21095 2556 35031
intro 35032
gen 35033
mp 121 2556 35034
intro 35035
dne 35036
mp 18165 2556 35037
intro 35038
gen 35039
mp 121 2556 35040
intro 35041
dne 35042
intro 35043
intro 35044
gen 35045
gen 35046
gen 35047
mp 131 34975 35048
intro 35049
= 13261 1
spec 111 0 2556
= 18361 1
subst 35053 5 1 2556 13263
mp 35051 35052 35054
intro 35055
intro 35056
gen 35057
gen 35058
mp 116 35050 35059
intro 35060
= 31440 198
spec 105 51 2556
= 1 6
subst 35064 198 238 31459 34302
subst 31444 238 198 35065 31442
mp 35062 35063 35066
intro 35067
gen 35068
mp 108 35061 35069
intro 35070
spec 100 1 2556
mp 3 35072 13331
intro 35073
gen 35074
mp 103 35071 35075
intro 35076
= 31445 1
spec 95 0 2556
mp 35078 35079 31449
intro 35080
gen 35081
mp 98 35077 35082
intro 35083
= 13254 0
spec 90 0 2556
mp 35085 35086 13275
intro 35087
gen 35088
mp 93 35084 35089
intro 35090
* 69 198
* 5 198
* 17 35093
= 35092 35094
imp 84 35095
all 35096
* 59 0
* 5 13254
= 35098 35099
ind 84
* 69 0
= 35102 1
= 2100 70
= 1 13257
refl 13254
law 35106
subst 35105 13254 0 13275 35107
refl 13257
law 35109
subst 35104 0 13254 35108 35110
= 1 2100
subst 35112 13257 0 13342 35110
subst 13396 13257 35099 35111 35113
mul0 59
law 35115
subst 35103 0 35099 35114 35116
mp 35100 35101 35117
* 545 6
= 35119 1
+ 82 69
* 545 5
+ 35122 545
= 35123 1
+ 83 69
+ 32120 545
= 35126 1
+ 59 5
* 17 35128
+ 69 17
* 117 35130
= 35131 436
* 17 6
= 1 35133
mulS 5 1
law 35135
refl 35093
law 35137
subst 35134 35093 35128 35136 35138
refl 35129
law 35140
subst 35132 35128 35093 35139 35141
= 1 35131
* 117 1517
+ 32120 436
= 35144 35145
spec 12576 59 12577
spec 35146 5 35147
subst 35143 35129 35125 35148 35141
subst 35127 35129 35094 35142 35149
= 35123 31204
refl 35121
law 35152
subst 35151 82 83 2556 35153
subst 35124 35125 35094 35150 35154
mulS 69 1
law 35156
subst 35120 35121 35094 35155 35157
intro 35158
gen 35159
mp 35097 35118 35160
gen 35161
gen 35162
mp 87 35091 35163
intro 35164
* 1897 5
= 35166 1
* 1 18
* 5 1897
= 35169 1
+ 12469 64
+ 12471 12620
= 35172 1
+ 70 64
+ 153 12620
= 35175 19192
spec 66 1 2556
spec 65 5 35177
refl 35174
law 35179
subst 35176 64 59 35178 35180
+ 1 12620
= 35172 35182
spec 65 17 35177
refl 35171
law 35185
subst 35183 12469 70 35184 35186
subst 35173 35174 77 35181 35187
* 5 118
+ 12471 59
= 35189 35190
spec 73 17 28998
spec 35191 5 35192
subst 35170 35171 77 35188 35193
* 1897 1
* 1 1897
= 35195 35196
spec 66 18 2556
spec 35197 1 35198
subst 35167 35168 77 35194 35199
gen 35200
gen 35201
gen 35202
mp 81 35165 35203
intro 35204
* 17 34326
* 17 198
+ 69 35207
= 35206 35208
imp 72 35209
all 35210
* 5 31445
+ 59 13257
= 35212 35213
ind 72
* 17 13261
= 35216 1
= 69 1
+ 59 0
+ 69 0
= 35220 1517
refl 35219
law 35222
subst 35221 0 13257 35113 35223
= 1 35220
add0 59
law 35226
subst 35225 35219 59 35227 35223
subst 35218 35219 35213 35224 35228
= 35216 70
refl 35212
law 35231
subst 35230 31445 1 31449 35232
subst 35217 59 35213 35229 35233
mp 35214 35215 35234
* 117 34340
= 35236 1
* 17 9
s 18
* 117 35239
= 35240 1
+ 68 17
* 117 18
+ 35243 117
= 35244 1
+ 71 17
+ 545 153
+ 35247 117
= 35248 1
+ 70 17
+ 69 35250
+ 153 117
+ 545 35252
= 35253 1600
* 117 6
= 1 35255
mulS 17 1
law 35257
refl 35207
law 35259
subst 35256 35207 35250 35258 35260
refl 35251
law 35262
subst 35254 35250 35207 35261 35263
+ 35247 1
+ 545 19192
= 35265 35266
+ 20870 1
+ 1631 8
= 35268 35269
all 35270
spec 23 69 2556
spec 35271 70 35272
spec 35267 17 35273
subst 35249 35251 35208 35264 35274
= 35244 13143
refl 35242
law 35277
subst 35276 68 71 2556 35278
subst 35245 35246 35208 35275 35279
mulS 17 8
law 35281
subst 35241 35242 35208 35280 35282
= 35236 436
addS 5 1
law 35285
refl 35206
law 35287
subst 35284 34326 9 35286 35288
subst 35237 35238 35208 35283 35289
intro 35290
gen 35291
mp 35211 35235 35292
gen 35293
gen 35294
mp 75 35205 35295
intro 35296
= 35093 32972
imp 65 35298
all 35299
= 13254 48
ind 65
= 13257 1
= 1 20816
spec 49 1 2556
refl 48
law 35306
subst 35304 48 0 35305 35307
subst 35303 0 48 35308 13275
mp 35301 35302 35309
= 35133 1
= 35130 1
+ 64 5
* 6 17
= 1 35314
spec 62 1 2556
spec 61 5 35316
refl 32972
law 35318
subst 35315 32972 35313 35317 35319
= 35130 42
refl 35128
law 35322
subst 35321 59 64 2556 35323
subst 35312 35313 32972 35320 35324
subst 35311 35128 32972 35325 35136
intro 35326
gen 35327
mp 35300 35310 35328
gen 35329
mp 67 35297 35330
intro 35331
* 6 198
+ 35093 198
= 35333 35334
imp 61 35335
all 35336
+ 13254 0
= 33083 35338
ind 61
= 33087 1
+ 13257 0
= 1 35342
add0 13254
law 35344
refl 35338
law 35346
subst 35343 35338 13254 35345 35347
subst 13396 13254 35338 35348 35108
subst 35341 0 35338 35349 33091
mp 35339 35340 35350
* 173 6
= 35352 1
+ 21124 173
= 35354 1
+ 60 6
+ 69 5
+ 35357 173
= 35358 1
+ 60 5
s 35360
+ 35357 17
s 35362
= 35363 1
+ 35128 1
s 35365
+ 35130 5
s 35367
= 35368 1
+ 35128 198
+ 35130 6
= 35371 34328
refl 35370
law 35373
subst 35372 35128 35093 35139 35374
= 1 35371
addS 35128 1
law 35377
subst 35376 35370 35366 35378 35374
subst 35369 35370 35334 35375 35379
= 35363 198
+ 35357 1
+ 1517 5
= 35382 35383
+ 641 1
+ 1600 5
= 35385 35386
all 35387
spec 29 59 2556
spec 35388 1 35389
spec 35384 5 35390
refl 35361
law 35392
subst 35381 35360 35365 35391 35393
subst 35364 35366 35334 35380 35394
addS 60 5
law 35396
subst 35359 35361 35334 35395 35397
= 35354 34332
subst 35399 58 60 2556 33215
subst 35355 35356 35334 35398 35400
mulS 6 1
law 35402
subst 35353 33213 35334 35401 35403
intro 35404
gen 35405
mp 35337 35351 35406
gen 35407
mp 63 35332 35408
intro 35409
* 51 198
= 35411 198
imp 56 35412
all 35413
* 51 0
= 35415 0
ind 56
mul0 51
law 35418
mp 35416 35417 35419
* 51 6
= 35421 1
+ 55 51
+ 239 51
= 35424 1
+ 55 0
s 35426
+ 239 0
s 35428
= 35429 1
s 55
= 240 198
refl 35431
law 35433
subst 35432 55 1 2556 35434
= 35429 198
add0 55
law 35437
refl 35427
law 35439
subst 35436 35426 55 35438 35440
subst 35430 35431 198 35435 35441
addS 55 0
law 35443
subst 35425 35427 198 35442 35444
mulS 51 1
law 35446
subst 35422 35423 198 35445 35447
intro 35448
gen 35449
mp 35414 35420 35450
mp 57 35410 35451
intro 35452
= 13253 1
+ 13254 1
+ 13257 5
= 35456 1
= 35456 13
refl 35455
law 35459
subst 35458 13254 0 13275 35460
subst 35457 2 1 13331 35461
mulS 1 0
law 35463
subst 35454 35455 1 35462 35464
gen 35465
mp 54 35453 35466
intro 35467
* 0 198
= 35469 0
imp 49 35470
all 35471
* 0 0
= 35473 0
ind 49
mul0 0
law 35476
mp 35474 35475 35477
* 0 6
= 35479 1
+ 48 0
+ 20816 0
= 35482 1
add0 48
law 35484
subst 35483 48 0 2556 35485
mulS 0 1
law 35487
subst 35480 35481 0 35486 35488
intro 35489
gen 35490
mp 35472 35478 35491
mp 50 35468 35492
intro 35493
= 118 25
imp 35495 27792
= 133 8
imp 35497 20888
all 35498
spec 40 17 2556
spec 35499 5 35500
spec 35496 1 35501
= 1924 1
spec 14 5 31441
subst 35503 13 8 35504 2556
subst 18350 42 8 35505 17642
mp 36 35502 35506
intro 35507
gen 35508
gen 35509
gen 35510
mp 47 35494 35511
intro 35512
+ 17 198
= 35514 34326
imp 35515 37
imp 38 35516
all 35517
= 13261 31445
imp 35519 109
ind 38
subst 35053 31445 1 31449 2556
subst 1647 13261 1 35522 18472
intro 35523
mp 35520 35521 35524
= 34375 9
inj 25 8
law 35527
+ 117 6
= 35529 1
subst 35530 34326 9 35286 2556
= 1 35529
addS 17 1
law 35533
refl 35514
law 35535
subst 35532 35514 34375 35534 35536
subst 34378 35514 9 35531 35537
mp 35526 35528 35538
mp 36 2556 35539
intro 35540
intro 35541
gen 35542
mp 35518 35525 35543
gen 35544
gen 35545
mp 41 35513 35546
intro 35547
+ 117 18
= 35549 1
+ 1897 5
= 35551 1
+ 18070 1
= 1914 29599
spec 28861 17 28862
spec 35554 1 35555
= 35551 13
refl 19
law 35558
subst 35557 18 18070 18084 35559
subst 35552 35553 31 35556 35560
= 1 35551
+ 1897 1
= 35563 29598
spec 13103 5 13104
spec 35564 1 35565
subst 35562 19 20 35566 35559
subst 35550 19 31 35561 35567
gen 35568
gen 35569
gen 35570
mp 35 35548 35571
intro 35572
+ 17 13
+ 140 17
= 1 35575
spec 13103 1 13104
spec 28860 5 35577
refl 26
law 35579
subst 35576 26 35574 35578 35580
= 35549 118
refl 20
law 35583
subst 35582 8 13 18837 35584
subst 35550 35574 26 35581 35585
subst 35552 20 26 35586 35566
gen 35587
gen 35588
gen 35589
mp 30 35573 35590
intro 35591
+ 18 198
+ 17 34326
= 35593 35594
imp 21 35595
all 35596
+ 8 0
+ 5 31445
= 35598 35599
ind 21
+ 18 0
= 35602 1
= 18 25
= 1 13261
refl 31445
law 35606
subst 35605 31445 1 31449 35607
subst 35604 1 31445 35608 18474
add0 8
law 35610
subst 35603 8 35599 35609 35611
mp 35600 35601 35612
+ 1897 6
= 35614 1
s 19
s 35551
= 35617 1
s 20
s 35549
= 35620 1
+ 17 9
+ 117 35239
= 35623 118
= 1 34340
subst 35625 34326 9 35286 34352
refl 35622
law 35627
subst 35624 9 34326 35626 35628
= 1 35623
addS 17 8
law 35631
subst 35630 35622 35619 35632 35628
subst 35621 35622 35594 35629 35633
= 35617 198
refl 35616
law 35636
subst 35635 19 20 2556 35637
subst 35618 35619 35594 35634 35638
addS 18 1
law 35640
subst 35615 35616 35594 35639 35641
intro 35642
gen 35643
mp 35597 35613 35644
gen 35645
gen 35646
mp 24 35592 35647
intro 35648
= 34326 31387
imp 14 35650
all 35651
= 31445 2
ind 14
= 1 18873
refl 2
law 35656
subst 35655 2 1 13331 35657
subst 35051 1 2 35658 31449
mp 35653 35654 35659
= 35239 1
s 13
= 1 31390
spec 11 1 2556
spec 10 5 35664
subst 35663 31387 35662 35665 31461
= 35239 198
refl 9
law 35668
subst 35667 8 13 2556 35669
subst 35661 35662 31387 35666 35670
subst 34341 9 31387 35671 35286
intro 35672
gen 35673
mp 35652 35660 35674
gen 35675
mp 16 35649 35676
intro 35677
+ 6 198
s 34326
= 35679 35680
imp 10 35681
all 35682
+ 198 0
= 35684 31446
ind 10
+ 6 0
= 35687 1
subst 34280 1 31445 35608 34302
add0 198
law 35690
subst 35688 198 31446 35689 35691
mp 35685 35686 35692
+ 173 6
= 35694 1
s 7
s 31393
= 35697 1
s 9
s 35239
= 35700 198
refl 35699
law 35702
subst 35701 9 34326 35626 35703
= 35697 198
refl 35696
law 35706
subst 35705 7 9 2556 35707
subst 35698 35699 35680 35704 35708
addS 6 1
law 35710
subst 35695 35696 35680 35709 35711
intro 35712
gen 35713
mp 35683 35693 35714
gen 35715
mp 12 35678 35716
intro 35717
+ 0 198
= 35719 198
imp 3 35720
all 35721
= 34044 0
ind 3
mp 35723 35724 34046
+ 0 6
= 35726 1
s 2
s 18873
= 35729 198
refl 35728
law 35731
subst 35730 2 1 2556 35732
addS 0 1
law 35734
subst 35727 35728 198 35733 35735
intro 35736
gen 35737
mp 35722 35725 35738
mp 4 35718 35739"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n7) + n12) = 0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n7) * n4))) → False)) → False) → (((∀ n12 : Nat, ((n3 = ((n12 * (Nat.succ ((Nat.succ n7) * n4))) + n8)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ n7) * n6))) + n9)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n4))) → False)) → False) → (((∀ n12 : Nat, ((n3 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n4))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n0) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((n1 * n8) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n2) * n9)) + (n0 * n12)) = (n10 + (n0 * n13))) → False)) → False) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, (((((n2 * n8) + (n1 * n9)) + (n0 * n12)) = (n11 + (n0 * n13))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n12) + n17) = n3) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n12) * n9))) → False)) → False) → (((∀ n17 : Nat, ((n8 = ((n17 * (Nat.succ ((Nat.succ n12) * n9))) + n13)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n17 : Nat, ((n10 = ((n17 * (Nat.succ ((Nat.succ n12) * n11))) + n14)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n9))) → False)) → False) → (((∀ n17 : Nat, ((n8 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n9))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n17 : Nat, ((n10 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + n16)) → False)) → False) → False)) → False) → ((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n0) → False)) → False) → (((∀ n17 : Nat, ((((Nat.succ n16) + n17) = n0) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((n1 * n13) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n2) * n14)) + (n0 * n17)) = (n15 + (n0 * n18))) → False)) → False) → False)) → False) → (((∀ n17 : Nat, (((∀ n18 : Nat, (((((n2 * n13) + (n1 * n14)) + (n0 * n17)) = (n16 + (n0 * n18))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n12 : Nat, ((((Nat.succ n4) + n12) = (Nat.succ ((Nat.succ n3) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n3) * n9))) + n4)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n5) + n12) = (Nat.succ ((Nat.succ n3) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n3) * n11))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n0) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((n1 * n4) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n2) * n5)) + (n0 * n8)) = (n6 + (n0 * n9))) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n2 * n4) + (n1 * n5)) + (n0 * n8)) = (n7 + (n0 * n9))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n12) + n17) = (Nat.succ n3)) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n12) * n9))) → False)) → False) → (((∀ n17 : Nat, ((n8 = ((n17 * (Nat.succ ((Nat.succ n12) * n9))) + n13)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n17 : Nat, ((n10 = ((n17 * (Nat.succ ((Nat.succ n12) * n11))) + n14)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n9))) → False)) → False) → (((∀ n17 : Nat, ((n8 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n9))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n17 : Nat, ((n10 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + n16)) → False)) → False) → False)) → False) → ((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n0) → False)) → False) → (((∀ n17 : Nat, ((((Nat.succ n16) + n17) = n0) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((n1 * n13) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n2) * n14)) + (n0 * n17)) = (n15 + (n0 * n18))) → False)) → False) → False)) → False) → (((∀ n17 : Nat, (((∀ n18 : Nat, (((((n2 * n13) + (n1 * n14)) + (n0 * n17)) = (n16 + (n0 * n18))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n12 : Nat, ((((Nat.succ n6) + n12) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n9))) + n6)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n9) + n14) = 0) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n9) * n6))) → False)) → False) → (((∀ n14 : Nat, ((n5 = ((n14 * (Nat.succ ((Nat.succ n9) * n6))) + n10)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n14 : Nat, ((n7 = ((n14 * (Nat.succ ((Nat.succ n9) * n8))) + n11)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) → False)) → False) → (((∀ n14 : Nat, ((n5 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n14 : Nat, ((n7 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n13)) → False)) → False) → False)) → False) → ((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n0) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n0) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((n1 * n10) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n2) * n11)) + (n0 * n14)) = (n12 + (n0 * n15))) → False)) → False) → False)) → False) → (((∀ n14 : Nat, (((∀ n15 : Nat, (((((n2 * n10) + (n1 * n11)) + (n0 * n14)) = (n13 + (n0 * n15))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + n3)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n3 = (Nat.succ 0)) → ((n4 = 0) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ n3)) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n10) * n7))) → False)) → False) → (((∀ n15 : Nat, ((n6 = ((n15 * (Nat.succ ((Nat.succ n10) * n7))) + n11)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n15 : Nat, ((n8 = ((n15 * (Nat.succ ((Nat.succ n10) * n9))) + n12)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) → False)) → False) → (((∀ n15 : Nat, ((n6 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n15 : Nat, ((n8 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n14)) → False)) → False) → False)) → False) → ((((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n0) → False)) → False) → (((∀ n15 : Nat, ((((Nat.succ n14) + n15) = n0) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((n1 * n11) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n2) * n12)) + (n0 * n15)) = (n13 + (n0 * n16))) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, (((((n2 * n11) + (n1 * n12)) + (n0 * n15)) = (n14 + (n0 * n16))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n10 : Nat, ((((Nat.succ n4) + n10) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n7))) + n4)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n12) + n17) = n3) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n12) * n9))) → False)) → False) → (((∀ n17 : Nat, ((n8 = ((n17 * (Nat.succ ((Nat.succ n12) * n9))) + n13)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n17 : Nat, ((n10 = ((n17 * (Nat.succ ((Nat.succ n12) * n11))) + n14)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n9))) → False)) → False) → (((∀ n17 : Nat, ((n8 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n9))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n17 : Nat, ((n10 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + n16)) → False)) → False) → False)) → False) → ((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n0) → False)) → False) → (((∀ n17 : Nat, ((((Nat.succ n16) + n17) = n0) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((n1 * n13) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n2) * n14)) + (n0 * n17)) = (n15 + (n0 * n18))) → False)) → False) → False)) → False) → (((∀ n17 : Nat, (((∀ n18 : Nat, (((((n2 * n13) + (n1 * n14)) + (n0 * n17)) = (n16 + (n0 * n18))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n12 : Nat, ((((Nat.succ n6) + n12) = (Nat.succ ((Nat.succ n3) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n3) * n9))) + n6)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n3) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n3) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = n0) → False)) → False) → (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n0) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((n1 * n6) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n2) * n7)) + (n0 * n8)) = (n4 + (n0 * n9))) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n2 * n6) + (n1 * n7)) + (n0 * n8)) = (n5 + (n0 * n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n10) + n15) = n3) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n10) * n7))) → False)) → False) → (((∀ n15 : Nat, ((n6 = ((n15 * (Nat.succ ((Nat.succ n10) * n7))) + n11)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n15 : Nat, ((n8 = ((n15 * (Nat.succ ((Nat.succ n10) * n9))) + n12)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) → False)) → False) → (((∀ n15 : Nat, ((n6 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n15 : Nat, ((n8 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n14)) → False)) → False) → False)) → False) → ((((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n0) → False)) → False) → (((∀ n15 : Nat, ((((Nat.succ n14) + n15) = n0) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((n1 * n11) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n2) * n12)) + (n0 * n15)) = (n13 + (n0 * n16))) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, (((((n2 * n11) + (n1 * n12)) + (n0 * n15)) = (n14 + (n0 * n16))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n10 : Nat, ((((Nat.succ n4) + n10) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n3) * n7))) + n4)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n3) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n12) + n17) = n3) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n12) * n9))) → False)) → False) → (((∀ n17 : Nat, ((n8 = ((n17 * (Nat.succ ((Nat.succ n12) * n9))) + n13)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n17 : Nat, ((n10 = ((n17 * (Nat.succ ((Nat.succ n12) * n11))) + n14)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n9))) → False)) → False) → (((∀ n17 : Nat, ((n8 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n9))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n17 : Nat, ((n10 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + n16)) → False)) → False) → False)) → False) → ((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n0) → False)) → False) → (((∀ n17 : Nat, ((((Nat.succ n16) + n17) = n0) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((n1 * n13) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n2) * n14)) + (n0 * n17)) = (n15 + (n0 * n18))) → False)) → False) → False)) → False) → (((∀ n17 : Nat, (((∀ n18 : Nat, (((((n2 * n13) + (n1 * n14)) + (n0 * n17)) = (n16 + (n0 * n18))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n12 : Nat, ((((Nat.succ n4) + n12) = (Nat.succ ((Nat.succ n3) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n3) * n9))) + n4)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n5) + n12) = (Nat.succ ((Nat.succ n3) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n3) * n11))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n12) + n17) = n3) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n12) * n9))) → False)) → False) → (((∀ n17 : Nat, ((n8 = ((n17 * (Nat.succ ((Nat.succ n12) * n9))) + n13)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n17 : Nat, ((n10 = ((n17 * (Nat.succ ((Nat.succ n12) * n11))) + n14)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n9))) → False)) → False) → (((∀ n17 : Nat, ((n8 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n9))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n17 : Nat, ((n10 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + n16)) → False)) → False) → False)) → False) → ((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n0) → False)) → False) → (((∀ n17 : Nat, ((((Nat.succ n16) + n17) = n0) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((n1 * n13) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n2) * n14)) + (n0 * n17)) = (n15 + (n0 * n18))) → False)) → False) → False)) → False) → (((∀ n17 : Nat, (((∀ n18 : Nat, (((((n2 * n13) + (n1 * n14)) + (n0 * n17)) = (n16 + (n0 * n18))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n12 : Nat, ((((Nat.succ n6) + n12) = (Nat.succ ((Nat.succ n3) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n3) * n9))) + n6)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n3) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n3) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 = n6) → ((n5 = n7) → False)) → False))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n12) + n17) = n3) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n12) * n9))) → False)) → False) → (((∀ n17 : Nat, ((n8 = ((n17 * (Nat.succ ((Nat.succ n12) * n9))) + n13)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n17 : Nat, ((n10 = ((n17 * (Nat.succ ((Nat.succ n12) * n11))) + n14)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n9))) → False)) → False) → (((∀ n17 : Nat, ((n8 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n9))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n17 : Nat, ((n10 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + n16)) → False)) → False) → False)) → False) → ((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n0) → False)) → False) → (((∀ n17 : Nat, ((((Nat.succ n16) + n17) = n0) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((n1 * n13) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n2) * n14)) + (n0 * n17)) = (n15 + (n0 * n18))) → False)) → False) → False)) → False) → (((∀ n17 : Nat, (((∀ n18 : Nat, (((((n2 * n13) + (n1 * n14)) + (n0 * n17)) = (n16 + (n0 * n18))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n12 : Nat, ((((Nat.succ n4) + n12) = (Nat.succ ((Nat.succ n3) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n3) * n9))) + n4)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n5) + n12) = (Nat.succ ((Nat.succ n3) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n3) * n11))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n12) + n17) = (Nat.succ n3)) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n12) * n9))) → False)) → False) → (((∀ n17 : Nat, ((n8 = ((n17 * (Nat.succ ((Nat.succ n12) * n9))) + n13)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n17 : Nat, ((n10 = ((n17 * (Nat.succ ((Nat.succ n12) * n11))) + n14)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n9))) → False)) → False) → (((∀ n17 : Nat, ((n8 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n9))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n17 : Nat, ((n10 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + n16)) → False)) → False) → False)) → False) → ((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n0) → False)) → False) → (((∀ n17 : Nat, ((((Nat.succ n16) + n17) = n0) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((n1 * n13) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n2) * n14)) + (n0 * n17)) = (n15 + (n0 * n18))) → False)) → False) → False)) → False) → (((∀ n17 : Nat, (((∀ n18 : Nat, (((((n2 * n13) + (n1 * n14)) + (n0 * n17)) = (n16 + (n0 * n18))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n12 : Nat, ((((Nat.succ n6) + n12) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n9))) + n6)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n0) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((n1 * n4) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n2) * n5)) + (n0 * n8)) = (n6 + (n0 * n9))) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n2 * n4) + (n1 * n5)) + (n0 * n8)) = (n7 + (n0 * n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n10) + n15) = n3) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n10) * n7))) → False)) → False) → (((∀ n15 : Nat, ((n6 = ((n15 * (Nat.succ ((Nat.succ n10) * n7))) + n11)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n15 : Nat, ((n8 = ((n15 * (Nat.succ ((Nat.succ n10) * n9))) + n12)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) → False)) → False) → (((∀ n15 : Nat, ((n6 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n15 : Nat, ((n8 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n14)) → False)) → False) → False)) → False) → ((((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n0) → False)) → False) → (((∀ n15 : Nat, ((((Nat.succ n14) + n15) = n0) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((n1 * n11) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n2) * n12)) + (n0 * n15)) = (n13 + (n0 * n16))) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, (((((n2 * n11) + (n1 * n12)) + (n0 * n15)) = (n14 + (n0 * n16))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n10 : Nat, ((((Nat.succ n4) + n10) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n3) * n7))) + n4)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n3) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n0) → False)) → False) → False)) → False))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n10) + n15) = n3) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n10) * n7))) → False)) → False) → (((∀ n15 : Nat, ((n6 = ((n15 * (Nat.succ ((Nat.succ n10) * n7))) + n11)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n15 : Nat, ((n8 = ((n15 * (Nat.succ ((Nat.succ n10) * n9))) + n12)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) → False)) → False) → (((∀ n15 : Nat, ((n6 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n15 : Nat, ((n8 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n14)) → False)) → False) → False)) → False) → ((((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n0) → False)) → False) → (((∀ n15 : Nat, ((((Nat.succ n14) + n15) = n0) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((n1 * n11) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n2) * n12)) + (n0 * n15)) = (n13 + (n0 * n16))) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, (((((n2 * n11) + (n1 * n12)) + (n0 * n15)) = (n14 + (n0 * n16))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n10 : Nat, ((((Nat.succ n4) + n10) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n3) * n7))) + n4)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n3) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n15) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n15) * n12))) → False)) → False) → (((∀ n20 : Nat, ((n11 = ((n20 * (Nat.succ ((Nat.succ n15) * n12))) + n16)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n20 : Nat, ((n13 = ((n20 * (Nat.succ ((Nat.succ n15) * n14))) + n17)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) → False)) → False) → (((∀ n20 : Nat, ((n11 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n20 : Nat, ((n13 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + n19)) → False)) → False) → False)) → False) → ((((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n0) → False)) → False) → (((∀ n20 : Nat, ((((Nat.succ n19) + n20) = n0) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, (((∀ n21 : Nat, (((((n1 * n16) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n2) * n17)) + (n0 * n20)) = (n18 + (n0 * n21))) → False)) → False) → False)) → False) → (((∀ n20 : Nat, (((∀ n21 : Nat, (((((n2 * n16) + (n1 * n17)) + (n0 * n20)) = (n19 + (n0 * n21))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n15 : Nat, ((((Nat.succ n7) + n15) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n6) * n12))) + n7)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n8) + n15) = (Nat.succ ((Nat.succ n6) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n6) * n14))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n15) + n20) = (n3 + n6)) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n15) * n12))) → False)) → False) → (((∀ n20 : Nat, ((n11 = ((n20 * (Nat.succ ((Nat.succ n15) * n12))) + n16)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n20 : Nat, ((n13 = ((n20 * (Nat.succ ((Nat.succ n15) * n14))) + n17)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) → False)) → False) → (((∀ n20 : Nat, ((n11 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n20 : Nat, ((n13 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + n19)) → False)) → False) → False)) → False) → ((((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n0) → False)) → False) → (((∀ n20 : Nat, ((((Nat.succ n19) + n20) = n0) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, (((∀ n21 : Nat, (((((n1 * n16) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n2) * n17)) + (n0 * n20)) = (n18 + (n0 * n21))) → False)) → False) → False)) → False) → (((∀ n20 : Nat, (((∀ n21 : Nat, (((((n2 * n16) + (n1 * n17)) + (n0 * n20)) = (n19 + (n0 * n21))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n15 : Nat, ((((Nat.succ n9) + n15) = (Nat.succ ((Nat.succ (n3 + n6)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (n3 + n6)) * n12))) + n9)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ (n3 + n6)) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ (n3 + n6)) * n14))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (((∀ n12 : Nat, (((((n4 * n7) + ((Nat.succ (Nat.succ (Nat.succ 0))) * (n5 * n8))) + (n0 * n11)) = (n9 + (n0 * n12))) → False)) → False) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((((n4 * n8) + (n5 * n7)) + (n0 * n11)) = (n10 + (n0 * n12))) → False)) → False) → False)) → False) → False)) → False))))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n7) + n12) = 0)) → (((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n7) * n4)))) ∧ (∃ n12 : Nat, (n3 = ((n12 * (Nat.succ ((Nat.succ n7) * n4))) + n8)))) → (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ n7) * n6))) + n9)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n4)))) ∧ (∃ n12 : Nat, (n3 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n4))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) ∧ (∃ n12 : Nat, (((Nat.succ n11) + n12) = n0))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, ((((n1 * n8) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n2) * n9)) + (n0 * n12)) = (n10 + (n0 * n13))))) ∧ (∃ n12 : Nat, (∃ n13 : Nat, ((((n2 * n8) + (n1 * n9)) + (n0 * n12)) = (n11 + (n0 * n13))))))))))))))))) ∧ (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ (((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n12) + n17) = n3)) → (((∃ n17 : Nat, (((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n12) * n9)))) ∧ (∃ n17 : Nat, (n8 = ((n17 * (Nat.succ ((Nat.succ n12) * n9))) + n13)))) → (((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n17 : Nat, (n10 = ((n17 * (Nat.succ ((Nat.succ n12) * n11))) + n14)))) → (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n9)))) ∧ (∃ n17 : Nat, (n8 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n9))) + n15)))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n17 : Nat, (n10 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + n16)))) → (((∃ n17 : Nat, (((Nat.succ n15) + n17) = n0)) ∧ (∃ n17 : Nat, (((Nat.succ n16) + n17) = n0))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, ((((n1 * n13) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n2) * n14)) + (n0 * n17)) = (n15 + (n0 * n18))))) ∧ (∃ n17 : Nat, (∃ n18 : Nat, ((((n2 * n13) + (n1 * n14)) + (n0 * n17)) = (n16 + (n0 * n18))))))))))))))))) ∧ (((∃ n12 : Nat, (((Nat.succ n4) + n12) = (Nat.succ ((Nat.succ n3) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n3) * n9))) + n4)))) ∧ ((∃ n12 : Nat, (((Nat.succ n5) + n12) = (Nat.succ ((Nat.succ n3) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n3) * n11))) + n5)))))))))))) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) ∧ (∃ n8 : Nat, (((Nat.succ n7) + n8) = n0))) → (((∃ n8 : Nat, (∃ n9 : Nat, ((((n1 * n4) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n2) * n5)) + (n0 * n8)) = (n6 + (n0 * n9))))) ∧ (∃ n8 : Nat, (∃ n9 : Nat, ((((n2 * n4) + (n1 * n5)) + (n0 * n8)) = (n7 + (n0 * n9)))))) → (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ (((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n12) + n17) = (Nat.succ n3))) → (((∃ n17 : Nat, (((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n12) * n9)))) ∧ (∃ n17 : Nat, (n8 = ((n17 * (Nat.succ ((Nat.succ n12) * n9))) + n13)))) → (((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n17 : Nat, (n10 = ((n17 * (Nat.succ ((Nat.succ n12) * n11))) + n14)))) → (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n9)))) ∧ (∃ n17 : Nat, (n8 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n9))) + n15)))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n17 : Nat, (n10 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + n16)))) → (((∃ n17 : Nat, (((Nat.succ n15) + n17) = n0)) ∧ (∃ n17 : Nat, (((Nat.succ n16) + n17) = n0))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, ((((n1 * n13) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n2) * n14)) + (n0 * n17)) = (n15 + (n0 * n18))))) ∧ (∃ n17 : Nat, (∃ n18 : Nat, ((((n2 * n13) + (n1 * n14)) + (n0 * n17)) = (n16 + (n0 * n18))))))))))))))))) ∧ (((∃ n12 : Nat, (((Nat.succ n6) + n12) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n9))) + n6)))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n11))) + n7))))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n9) + n14) = 0)) → (((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n9) * n6)))) ∧ (∃ n14 : Nat, (n5 = ((n14 * (Nat.succ ((Nat.succ n9) * n6))) + n10)))) → (((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n14 : Nat, (n7 = ((n14 * (Nat.succ ((Nat.succ n9) * n8))) + n11)))) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6)))) ∧ (∃ n14 : Nat, (n5 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n14 : Nat, (n7 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n13)))) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = n0)) ∧ (∃ n14 : Nat, (((Nat.succ n13) + n14) = n0))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, ((((n1 * n10) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n2) * n11)) + (n0 * n14)) = (n12 + (n0 * n15))))) ∧ (∃ n14 : Nat, (∃ n15 : Nat, ((((n2 * n10) + (n1 * n11)) + (n0 * n14)) = (n13 + (n0 * n15))))))))))))))))) ∧ (((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + n3)))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + n4)))))))))))) → ((n3 = (Nat.succ 0)) ∧ (n4 = 0)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ n3))) → (((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n10) * n7)))) ∧ (∃ n15 : Nat, (n6 = ((n15 * (Nat.succ ((Nat.succ n10) * n7))) + n11)))) → (((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n15 : Nat, (n8 = ((n15 * (Nat.succ ((Nat.succ n10) * n9))) + n12)))) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n7)))) ∧ (∃ n15 : Nat, (n6 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n15 : Nat, (n8 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n14)))) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = n0)) ∧ (∃ n15 : Nat, (((Nat.succ n14) + n15) = n0))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, ((((n1 * n11) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n2) * n12)) + (n0 * n15)) = (n13 + (n0 * n16))))) ∧ (∃ n15 : Nat, (∃ n16 : Nat, ((((n2 * n11) + (n1 * n12)) + (n0 * n15)) = (n14 + (n0 * n16))))))))))))))))) ∧ (((∃ n10 : Nat, (((Nat.succ n4) + n10) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n7))) + n4)))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n9))) + n5)))))))))))) → (∃ n6 : Nat, (∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ (((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n12) + n17) = n3)) → (((∃ n17 : Nat, (((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n12) * n9)))) ∧ (∃ n17 : Nat, (n8 = ((n17 * (Nat.succ ((Nat.succ n12) * n9))) + n13)))) → (((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n17 : Nat, (n10 = ((n17 * (Nat.succ ((Nat.succ n12) * n11))) + n14)))) → (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n9)))) ∧ (∃ n17 : Nat, (n8 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n9))) + n15)))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n17 : Nat, (n10 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + n16)))) → (((∃ n17 : Nat, (((Nat.succ n15) + n17) = n0)) ∧ (∃ n17 : Nat, (((Nat.succ n16) + n17) = n0))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, ((((n1 * n13) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n2) * n14)) + (n0 * n17)) = (n15 + (n0 * n18))))) ∧ (∃ n17 : Nat, (∃ n18 : Nat, ((((n2 * n13) + (n1 * n14)) + (n0 * n17)) = (n16 + (n0 * n18))))))))))))))))) ∧ (((∃ n12 : Nat, (((Nat.succ n6) + n12) = (Nat.succ ((Nat.succ n3) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n3) * n9))) + n6)))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n3) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n3) * n11))) + n7)))))))))))) ∧ (((∃ n8 : Nat, (((Nat.succ n4) + n8) = n0)) ∧ (∃ n8 : Nat, (((Nat.succ n5) + n8) = n0))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, ((((n1 * n6) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n2) * n7)) + (n0 * n8)) = (n4 + (n0 * n9))))) ∧ (∃ n8 : Nat, (∃ n9 : Nat, ((((n2 * n6) + (n1 * n7)) + (n0 * n8)) = (n5 + (n0 * n9))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n10) + n15) = n3)) → (((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n10) * n7)))) ∧ (∃ n15 : Nat, (n6 = ((n15 * (Nat.succ ((Nat.succ n10) * n7))) + n11)))) → (((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n15 : Nat, (n8 = ((n15 * (Nat.succ ((Nat.succ n10) * n9))) + n12)))) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n7)))) ∧ (∃ n15 : Nat, (n6 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n15 : Nat, (n8 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n14)))) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = n0)) ∧ (∃ n15 : Nat, (((Nat.succ n14) + n15) = n0))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, ((((n1 * n11) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n2) * n12)) + (n0 * n15)) = (n13 + (n0 * n16))))) ∧ (∃ n15 : Nat, (∃ n16 : Nat, ((((n2 * n11) + (n1 * n12)) + (n0 * n15)) = (n14 + (n0 * n16))))))))))))))))) ∧ (((∃ n10 : Nat, (((Nat.succ n4) + n10) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n3) * n7))) + n4)))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n3) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n5))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ (((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n12) + n17) = n3)) → (((∃ n17 : Nat, (((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n12) * n9)))) ∧ (∃ n17 : Nat, (n8 = ((n17 * (Nat.succ ((Nat.succ n12) * n9))) + n13)))) → (((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n17 : Nat, (n10 = ((n17 * (Nat.succ ((Nat.succ n12) * n11))) + n14)))) → (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n9)))) ∧ (∃ n17 : Nat, (n8 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n9))) + n15)))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n17 : Nat, (n10 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + n16)))) → (((∃ n17 : Nat, (((Nat.succ n15) + n17) = n0)) ∧ (∃ n17 : Nat, (((Nat.succ n16) + n17) = n0))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, ((((n1 * n13) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n2) * n14)) + (n0 * n17)) = (n15 + (n0 * n18))))) ∧ (∃ n17 : Nat, (∃ n18 : Nat, ((((n2 * n13) + (n1 * n14)) + (n0 * n17)) = (n16 + (n0 * n18))))))))))))))))) ∧ (((∃ n12 : Nat, (((Nat.succ n4) + n12) = (Nat.succ ((Nat.succ n3) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n3) * n9))) + n4)))) ∧ ((∃ n12 : Nat, (((Nat.succ n5) + n12) = (Nat.succ ((Nat.succ n3) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n3) * n11))) + n5)))))))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ (((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n12) + n17) = n3)) → (((∃ n17 : Nat, (((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n12) * n9)))) ∧ (∃ n17 : Nat, (n8 = ((n17 * (Nat.succ ((Nat.succ n12) * n9))) + n13)))) → (((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n17 : Nat, (n10 = ((n17 * (Nat.succ ((Nat.succ n12) * n11))) + n14)))) → (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n9)))) ∧ (∃ n17 : Nat, (n8 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n9))) + n15)))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n17 : Nat, (n10 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + n16)))) → (((∃ n17 : Nat, (((Nat.succ n15) + n17) = n0)) ∧ (∃ n17 : Nat, (((Nat.succ n16) + n17) = n0))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, ((((n1 * n13) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n2) * n14)) + (n0 * n17)) = (n15 + (n0 * n18))))) ∧ (∃ n17 : Nat, (∃ n18 : Nat, ((((n2 * n13) + (n1 * n14)) + (n0 * n17)) = (n16 + (n0 * n18))))))))))))))))) ∧ (((∃ n12 : Nat, (((Nat.succ n6) + n12) = (Nat.succ ((Nat.succ n3) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n3) * n9))) + n6)))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n3) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n3) * n11))) + n7)))))))))))) → ((n4 = n6) ∧ (n5 = n7)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ (((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n12) + n17) = n3)) → (((∃ n17 : Nat, (((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n12) * n9)))) ∧ (∃ n17 : Nat, (n8 = ((n17 * (Nat.succ ((Nat.succ n12) * n9))) + n13)))) → (((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n17 : Nat, (n10 = ((n17 * (Nat.succ ((Nat.succ n12) * n11))) + n14)))) → (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n9)))) ∧ (∃ n17 : Nat, (n8 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n9))) + n15)))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n17 : Nat, (n10 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + n16)))) → (((∃ n17 : Nat, (((Nat.succ n15) + n17) = n0)) ∧ (∃ n17 : Nat, (((Nat.succ n16) + n17) = n0))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, ((((n1 * n13) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n2) * n14)) + (n0 * n17)) = (n15 + (n0 * n18))))) ∧ (∃ n17 : Nat, (∃ n18 : Nat, ((((n2 * n13) + (n1 * n14)) + (n0 * n17)) = (n16 + (n0 * n18))))))))))))))))) ∧ (((∃ n12 : Nat, (((Nat.succ n4) + n12) = (Nat.succ ((Nat.succ n3) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n3) * n9))) + n4)))) ∧ ((∃ n12 : Nat, (((Nat.succ n5) + n12) = (Nat.succ ((Nat.succ n3) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n3) * n11))) + n5)))))))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ (((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n12) + n17) = (Nat.succ n3))) → (((∃ n17 : Nat, (((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n12) * n9)))) ∧ (∃ n17 : Nat, (n8 = ((n17 * (Nat.succ ((Nat.succ n12) * n9))) + n13)))) → (((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n17 : Nat, (n10 = ((n17 * (Nat.succ ((Nat.succ n12) * n11))) + n14)))) → (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n9)))) ∧ (∃ n17 : Nat, (n8 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n9))) + n15)))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n17 : Nat, (n10 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + n16)))) → (((∃ n17 : Nat, (((Nat.succ n15) + n17) = n0)) ∧ (∃ n17 : Nat, (((Nat.succ n16) + n17) = n0))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, ((((n1 * n13) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n2) * n14)) + (n0 * n17)) = (n15 + (n0 * n18))))) ∧ (∃ n17 : Nat, (∃ n18 : Nat, ((((n2 * n13) + (n1 * n14)) + (n0 * n17)) = (n16 + (n0 * n18))))))))))))))))) ∧ (((∃ n12 : Nat, (((Nat.succ n6) + n12) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n9))) + n6)))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n11))) + n7)))))))))))) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) ∧ (∃ n8 : Nat, (((Nat.succ n7) + n8) = n0))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, ((((n1 * n4) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n2) * n5)) + (n0 * n8)) = (n6 + (n0 * n9))))) ∧ (∃ n8 : Nat, (∃ n9 : Nat, ((((n2 * n4) + (n1 * n5)) + (n0 * n8)) = (n7 + (n0 * n9))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) → ((∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n10) + n15) = n3)) → (((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n10) * n7)))) ∧ (∃ n15 : Nat, (n6 = ((n15 * (Nat.succ ((Nat.succ n10) * n7))) + n11)))) → (((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n15 : Nat, (n8 = ((n15 * (Nat.succ ((Nat.succ n10) * n9))) + n12)))) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n7)))) ∧ (∃ n15 : Nat, (n6 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n15 : Nat, (n8 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n14)))) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = n0)) ∧ (∃ n15 : Nat, (((Nat.succ n14) + n15) = n0))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, ((((n1 * n11) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n2) * n12)) + (n0 * n15)) = (n13 + (n0 * n16))))) ∧ (∃ n15 : Nat, (∃ n16 : Nat, ((((n2 * n11) + (n1 * n12)) + (n0 * n15)) = (n14 + (n0 * n16))))))))))))))))) ∧ (((∃ n10 : Nat, (((Nat.succ n4) + n10) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n3) * n7))) + n4)))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n3) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n5)))))))))))) → ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) ∧ (∃ n6 : Nat, (((Nat.succ n5) + n6) = n0))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n10) + n15) = n3)) → (((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n10) * n7)))) ∧ (∃ n15 : Nat, (n6 = ((n15 * (Nat.succ ((Nat.succ n10) * n7))) + n11)))) → (((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n15 : Nat, (n8 = ((n15 * (Nat.succ ((Nat.succ n10) * n9))) + n12)))) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n7)))) ∧ (∃ n15 : Nat, (n6 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n15 : Nat, (n8 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n14)))) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = n0)) ∧ (∃ n15 : Nat, (((Nat.succ n14) + n15) = n0))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, ((((n1 * n11) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n2) * n12)) + (n0 * n15)) = (n13 + (n0 * n16))))) ∧ (∃ n15 : Nat, (∃ n16 : Nat, ((((n2 * n11) + (n1 * n12)) + (n0 * n15)) = (n14 + (n0 * n16))))))))))))))))) ∧ (((∃ n10 : Nat, (((Nat.succ n4) + n10) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n3) * n7))) + n4)))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n3) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n5)))))))))))) → (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ (((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n15) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n15) * n12)))) ∧ (∃ n20 : Nat, (n11 = ((n20 * (Nat.succ ((Nat.succ n15) * n12))) + n16)))) → (((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n20 : Nat, (n13 = ((n20 * (Nat.succ ((Nat.succ n15) * n14))) + n17)))) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n12)))) ∧ (∃ n20 : Nat, (n11 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n20 : Nat, (n13 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + n19)))) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = n0)) ∧ (∃ n20 : Nat, (((Nat.succ n19) + n20) = n0))) ∧ ((∃ n20 : Nat, (∃ n21 : Nat, ((((n1 * n16) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n2) * n17)) + (n0 * n20)) = (n18 + (n0 * n21))))) ∧ (∃ n20 : Nat, (∃ n21 : Nat, ((((n2 * n16) + (n1 * n17)) + (n0 * n20)) = (n19 + (n0 * n21))))))))))))))))) ∧ (((∃ n15 : Nat, (((Nat.succ n7) + n15) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n6) * n12))) + n7)))) ∧ ((∃ n15 : Nat, (((Nat.succ n8) + n15) = (Nat.succ ((Nat.succ n6) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n6) * n14))) + n8)))))))))))) → ((∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ (((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n15) + n20) = (n3 + n6))) → (((∃ n20 : Nat, (((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n15) * n12)))) ∧ (∃ n20 : Nat, (n11 = ((n20 * (Nat.succ ((Nat.succ n15) * n12))) + n16)))) → (((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n20 : Nat, (n13 = ((n20 * (Nat.succ ((Nat.succ n15) * n14))) + n17)))) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n12)))) ∧ (∃ n20 : Nat, (n11 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n20 : Nat, (n13 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + n19)))) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = n0)) ∧ (∃ n20 : Nat, (((Nat.succ n19) + n20) = n0))) ∧ ((∃ n20 : Nat, (∃ n21 : Nat, ((((n1 * n16) + (((Nat.succ (Nat.succ (Nat.succ 0))) * n2) * n17)) + (n0 * n20)) = (n18 + (n0 * n21))))) ∧ (∃ n20 : Nat, (∃ n21 : Nat, ((((n2 * n16) + (n1 * n17)) + (n0 * n20)) = (n19 + (n0 * n21))))))))))))))))) ∧ (((∃ n15 : Nat, (((Nat.succ n9) + n15) = (Nat.succ ((Nat.succ (n3 + n6)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (n3 + n6)) * n12))) + n9)))) ∧ ((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ (n3 + n6)) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ (n3 + n6)) * n14))) + n10)))))))))))) → ((∃ n11 : Nat, (∃ n12 : Nat, ((((n4 * n7) + ((Nat.succ (Nat.succ (Nat.succ 0))) * (n5 * n8))) + (n0 * n11)) = (n9 + (n0 * n12))))) ∧ (∃ n11 : Nat, (∃ n12 : Nat, ((((n4 * n8) + (n5 * n7)) + (n0 * n11)) = (n10 + (n0 * n12)))))))))))))))))))))))))))) :=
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
