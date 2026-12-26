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
v n5
= 3 4
bot
imp 5 6
all 7
imp 8 6
s 1
+ 10 2
v n1
* 1 12
s 13
= 11 14
imp 15 6
all 16
imp 17 6
v n2
* 2 14
+ 20 1
= 19 21
imp 22 6
all 23
imp 24 6
imp 25 6
imp 18 26
imp 27 6
s 19
+ 29 2
v n8
= 30 31
imp 32 6
all 33
imp 34 6
s 12
+ 36 2
v n3
* 29 38
s 39
= 37 40
imp 41 6
all 42
imp 43 6
v n4
* 2 40
+ 46 12
= 45 47
imp 48 6
all 49
imp 50 6
imp 51 6
imp 44 52
imp 53 6
s 10
* 12 55
s 56
+ 57 2
s 29
* 59 38
s 60
= 58 61
imp 62 6
all 63
imp 64 6
* 2 61
+ 66 56
= 45 67
imp 68 6
all 69
imp 70 6
imp 71 6
imp 65 72
imp 73 6
imp 54 74
imp 35 75
all 76
all 77
s 4
+ 79 2
v n6
s 81
* 82 12
s 83
= 80 84
imp 85 6
all 86
imp 87 6
* 2 84
+ 89 4
= 19 90
imp 91 6
all 92
imp 93 6
imp 94 6
imp 88 95
imp 96 6
imp 97 6
imp 78 98
imp 99 6
imp 100 6
imp 28 101
imp 102 6
imp 103 6
all 104
imp 105 6
imp 106 6
all 107
imp 108 6
* 1 38
s 110
= 11 111
imp 112 6
all 113
imp 114 6
* 2 111
+ 116 1
= 45 117
imp 118 6
all 119
imp 120 6
imp 121 6
imp 115 122
imp 123 6
= 3 14
imp 125 6
all 126
imp 127 6
+ 20 0
= 19 129
imp 130 6
all 131
imp 132 6
imp 133 6
imp 128 134
imp 135 6
v n13
* 10 137
s 138
= 80 139
imp 140 6
all 141
imp 142 6
s 45
+ 144 2
* 79 31
s 146
= 145 147
imp 148 6
all 149
imp 150 6
v n9
* 2 147
+ 153 45
= 152 154
imp 155 6
all 156
imp 157 6
imp 158 6
imp 151 159
imp 160 6
s 38
+ 162 2
* 79 81
s 164
= 163 165
imp 166 6
all 167
imp 168 6
v n7
* 2 165
+ 171 38
= 170 172
imp 173 6
all 174
imp 175 6
imp 176 6
imp 169 177
imp 178 6
s 79
* 180 31
s 181
= 30 182
imp 183 6
all 184
imp 185 6
* 2 182
+ 187 19
= 152 188
imp 189 6
all 190
imp 191 6
imp 192 6
imp 186 193
imp 194 6
* 180 81
s 196
= 37 197
imp 198 6
all 199
imp 200 6
* 2 197
+ 202 12
= 170 203
imp 204 6
all 205
imp 206 6
imp 207 6
imp 201 208
imp 209 6
v n14
= 30 211
imp 212 6
all 213
imp 214 6
= 37 211
imp 216 6
all 217
imp 218 6
imp 219 6
imp 215 220
imp 221 6
* 0 4
* 55 1
* 224 45
+ 223 225
v n15
* 227 12
+ 226 228
* 227 2
+ 38 230
= 229 231
imp 232 6
all 233
imp 234 6
imp 235 6
all 236
imp 237 6
* 1 4
* 0 45
+ 239 240
+ 241 228
+ 19 230
= 242 243
imp 244 6
all 245
imp 246 6
imp 247 6
all 248
imp 249 6
imp 250 6
imp 238 251
imp 252 6
imp 253 6
imp 222 254
imp 255 6
imp 210 256
imp 195 257
imp 179 258
imp 161 259
imp 143 260
all 261
all 262
all 263
all 264
all 265
+ 82 2
* 10 31
s 268
s 269
* 270 38
s 271
= 267 272
imp 273 6
all 274
imp 275 6
* 2 272
+ 277 81
= 45 278
imp 279 6
all 280
imp 281 6
imp 282 6
imp 276 283
imp 284 6
* 270 12
s 286
= 80 287
imp 288 6
all 289
imp 290 6
* 2 287
+ 292 4
= 19 293
imp 294 6
all 295
imp 296 6
imp 297 6
imp 291 298
imp 299 6
imp 300 6
imp 285 301
imp 302 6
imp 303 6
imp 266 304
imp 305 6
imp 306 6
imp 136 307
imp 308 6
imp 309 6
imp 124 310
imp 311 6
imp 312 6
all 313
imp 314 6
imp 315 6
all 316
imp 317 6
imp 318 6
all 319
imp 320 6
imp 321 6
all 322
imp 323 6
* 81 12
+ 38 325
* 81 2
+ 0 327
= 326 328
imp 329 6
all 330
imp 331 6
imp 332 6
all 333
imp 334 6
+ 19 325
+ 45 327
= 336 337
imp 338 6
all 339
imp 340 6
imp 341 6
all 342
imp 343 6
imp 344 6
imp 335 345
imp 346 6
imp 324 347
imp 109 348
imp 9 349
all 350
all 351
all 352
all 353
all 354
= 3 12
imp 356 6
all 357
imp 358 6
v n10
= 30 360
imp 361 6
all 362
imp 363 6
* 12 10
s 365
+ 366 2
= 367 61
imp 368 6
all 369
imp 370 6
+ 66 365
= 45 372
imp 373 6
all 374
imp 375 6
imp 376 6
imp 371 377
imp 378 6
imp 54 379
imp 364 380
all 381
all 382
s 170
+ 384 2
s 31
* 386 12
s 387
= 385 388
imp 389 6
all 390
imp 391 6
* 2 388
+ 393 170
= 19 394
imp 395 6
all 396
imp 397 6
imp 398 6
imp 392 399
imp 400 6
imp 401 6
imp 383 402
imp 403 6
imp 404 6
imp 28 405
imp 406 6
imp 407 6
all 408
imp 409 6
imp 410 6
all 411
imp 412 6
* 10 227
= 80 414
imp 415 6
all 416
imp 417 6
v n16
= 30 419
imp 420 6
all 421
imp 422 6
= 37 419
imp 424 6
all 425
imp 426 6
imp 427 6
imp 423 428
imp 429 6
+ 239 225
v n17
* 432 12
+ 431 433
* 432 2
+ 38 435
= 434 436
imp 437 6
all 438
imp 439 6
imp 440 6
all 441
imp 442 6
* 1 45
+ 239 444
+ 445 433
+ 19 435
= 446 447
imp 448 6
all 449
imp 450 6
imp 451 6
all 452
imp 453 6
imp 454 6
imp 443 455
imp 456 6
imp 457 6
imp 430 458
imp 459 6
imp 210 460
imp 195 461
imp 179 462
imp 161 463
imp 418 464
all 465
all 466
all 467
all 468
all 469
+ 386 2
* 10 360
s 472
* 473 38
s 474
= 471 475
imp 476 6
all 477
imp 478 6
* 2 475
+ 480 31
= 45 481
imp 482 6
all 483
imp 484 6
imp 485 6
imp 479 486
imp 487 6
* 473 12
s 489
= 385 490
imp 491 6
all 492
imp 493 6
* 2 490
+ 495 170
= 19 496
imp 497 6
all 498
imp 499 6
imp 500 6
imp 494 501
imp 502 6
imp 503 6
imp 488 504
imp 505 6
imp 506 6
imp 470 507
imp 508 6
imp 509 6
imp 136 510
imp 511 6
imp 512 6
imp 124 513
imp 514 6
imp 515 6
all 516
imp 517 6
imp 518 6
all 519
imp 520 6
imp 521 6
all 522
imp 523 6
imp 524 6
all 525
imp 526 6
= 80 227
imp 528 6
all 529
imp 530 6
* 10 4
+ 532 225
+ 533 433
= 534 436
imp 535 6
all 536
imp 537 6
imp 538 6
all 539
imp 540 6
* 10 45
+ 239 542
+ 543 433
= 544 447
imp 545 6
all 546
imp 547 6
imp 548 6
all 549
imp 550 6
imp 551 6
imp 541 552
imp 553 6
imp 554 6
imp 430 555
imp 556 6
imp 210 557
imp 195 558
imp 179 559
imp 161 560
imp 531 561
all 562
all 563
all 564
all 565
all 566
s 360
* 568 38
s 569
= 267 570
imp 571 6
all 572
imp 573 6
* 2 570
+ 575 81
= 45 576
imp 577 6
all 578
imp 579 6
imp 580 6
imp 574 581
imp 582 6
* 568 12
s 584
= 80 585
imp 586 6
all 587
imp 588 6
* 2 585
+ 590 4
= 19 591
imp 592 6
all 593
imp 594 6
imp 595 6
imp 589 596
imp 597 6
imp 598 6
imp 583 599
imp 600 6
imp 601 6
imp 567 602
imp 603 6
imp 604 6
imp 136 605
imp 606 6
imp 607 6
imp 124 608
imp 609 6
imp 610 6
all 611
imp 612 6
imp 613 6
all 614
imp 615 6
imp 616 6
all 617
imp 618 6
imp 619 6
all 620
imp 621 6
* 31 12
+ 4 623
* 81 38
* 31 2
+ 625 626
= 624 627
imp 628 6
all 629
imp 630 6
imp 631 6
all 632
imp 633 6
+ 45 623
* 81 19
+ 636 626
= 635 637
imp 638 6
all 639
imp 640 6
imp 641 6
all 642
imp 643 6
imp 644 6
imp 634 645
imp 646 6
imp 622 647
imp 527 648
imp 413 649
all 650
all 651
all 652
all 653
all 654
all 655
imp 359 656
all 657
imp 658 6
imp 355 659
imp 660 6"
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
= 238 5
imp 415 89
all 416
imp 417 89
imp 418 202
all 419
= 238 6
imp 421 89
all 422
imp 423 89
all 424
= 7 280
imp 426 89
all 427
imp 428 89
* 280 1
+ 430 5
= 431 17
imp 432 89
all 433
imp 434 89
imp 435 89
imp 429 436
imp 437 89
imp 438 89
all 439
imp 440 89
all 441
all 442
= 7 117
imp 444 89
all 445
imp 446 89
+ 69 1
= 448 117
imp 449 89
imp 447 450
imp 451 89
imp 452 89
all 453
imp 454 89
imp 455 89
all 456
imp 457 89
imp 418 458
all 459
all 460
= 17 0
= 1 117
imp 462 463
= 238 117
imp 465 89
all 466
imp 467 89
* 117 1
+ 469 5
= 470 132
imp 471 89
all 472
imp 473 89
imp 474 89
imp 447 475
imp 476 89
imp 468 477
imp 478 89
imp 464 479
imp 480 89
imp 452 481
all 482
all 483
all 484
all 485
= 5 0
= 1 17
imp 487 488
= 238 17
imp 490 89
all 491
imp 492 89
= 7 17
imp 494 89
all 495
imp 496 89
+ 70 5
= 498 117
imp 499 89
all 500
imp 501 89
imp 502 89
imp 497 503
imp 504 89
imp 493 505
imp 506 89
imp 489 507
imp 508 89
imp 509 89
all 510
imp 511 89
all 512
all 513
* 132 5
+ 117 515
* 132 1
+ 17 517
= 516 518
imp 519 89
all 520
imp 521 89
imp 522 89
all 523
imp 524 89
+ 17 515
+ 117 517
= 526 527
imp 528 89
all 529
imp 530 89
imp 531 89
all 532
imp 533 89
imp 525 534
all 535
all 536
all 537
imp 462 487
= 7 132
imp 540 89
all 541
imp 542 89
* 117 17
+ 544 1
= 545 132
imp 546 89
imp 543 547
imp 548 89
imp 549 89
all 550
imp 551 89
imp 468 552
imp 553 89
imp 539 554
imp 555 89
imp 452 556
all 557
all 558
all 559
all 560
imp 487 196
imp 493 455
imp 563 89
imp 562 564
imp 565 89
imp 566 89
all 567
imp 568 89
all 569
all 570
imp 205 497
all 572
all 573
= 262 255
imp 575 89
all 576
imp 577 89
* 261 5
+ 579 117
= 580 254
* 261 1
+ 582 17
= 583 254
imp 584 209
imp 581 585
imp 578 586
all 587
all 588
all 589
all 590
all 591
all 592
= 281 254
imp 594 89
all 595
imp 596 89
* 132 117
+ 598 17
= 599 254
imp 600 89
imp 597 601
imp 602 89
= 7 254
imp 604 89
all 605
imp 606 89
+ 515 1
= 608 254
imp 609 89
imp 607 610
imp 611 89
= 117 5
= 17 1
imp 614 89
imp 613 615
imp 616 89
imp 612 617
imp 603 618
all 619
all 620
all 621
all 622
all 623
all 624
imp 481 452
imp 556 626
imp 468 627
all 628
all 629
all 630
all 631
imp 481 449
imp 556 633
all 634
all 635
all 636
all 637
+ 17 153
+ 132 469
= 639 640
imp 641 89
all 642
imp 643 89
imp 644 89
all 645
imp 646 89
imp 509 647
all 648
all 649
all 650
= 238 254
imp 652 89
all 653
imp 654 89
= 174 289
imp 656 89
all 657
imp 658 89
= 7 289
imp 660 89
all 661
imp 662 89
imp 663 89
imp 659 664
imp 665 89
* 289 254
* 343 282
* 668 132
+ 667 669
* 263 5
+ 670 671
* 263 1
+ 117 673
= 672 674
imp 675 89
all 676
imp 677 89
imp 678 89
all 679
imp 680 89
* 282 254
* 289 132
+ 682 683
+ 684 671
+ 17 673
= 685 686
imp 687 89
all 688
imp 689 89
imp 690 89
all 691
imp 692 89
imp 693 89
imp 681 694
imp 695 89
imp 696 89
imp 666 697
imp 698 89
imp 699 89
all 700
imp 701 89
imp 702 89
all 703
imp 704 89
imp 655 705
all 706
all 707
all 708
all 709
all 710
= 238 69
imp 712 89
all 713
imp 714 89
imp 418 715
imp 493 716
all 717
all 718
= 469 17
imp 720 89
all 721
imp 722 89
= 469 69
imp 724 89
all 725
imp 726 89
imp 723 727
all 728
all 729
all 730
imp 178 113
all 732
all 733
= 25 69
imp 735 89
all 736
imp 737 89
imp 418 738
all 739
all 740
= 8 117
imp 742 89
all 743
imp 744 89
= 59 17
imp 746 89
all 747
imp 748 89
imp 745 749
imp 418 750
all 751
imp 126 89
imp 752 753
imp 754 89
imp 755 89
imp 418 756
imp 757 89
imp 758 89
all 759
imp 760 89
all 761
all 762
* 173 117
s 764
= 7 765
imp 766 89
all 767
imp 768 89
* 765 1
+ 770 5
= 771 132
imp 772 89
all 773
imp 774 89
imp 775 89
imp 769 776
imp 777 89
* 1 765
+ 779 5
= 132 780
imp 781 89
all 782
imp 783 89
imp 784 89
imp 769 785
imp 786 89
imp 778 787
all 788
all 789
all 790
all 791
imp 787 89
all 793
imp 794 89
all 795
all 796
all 797
* 5 5
* 5 799
s 800
= 58 801
imp 802 89
all 803
imp 804 89
imp 418 805
all 806
* 544 59
* 153 70
= 808 809
all 810
all 811
all 812
all 813
= 238 132
imp 815 89
all 816
imp 817 89
= 8 132
imp 819 89
all 820
imp 821 89
= 59 254
imp 823 89
all 824
imp 825 89
imp 822 826
imp 418 827
all 828
= 25 117
imp 830 89
all 831
imp 832 89
* 173 254
s 834
* 835 5
* 280 254
s 837
* 838 1
s 839
= 836 840
imp 841 89
all 842
imp 843 89
imp 844 89
all 845
imp 846 89
imp 497 847
imp 833 848
imp 829 849
imp 818 850
all 851
all 852
all 853
all 854
s 70
* 5 856
+ 857 1
* 17 858
s 859
s 69
* 861 856
= 860 862
all 863
all 864
all 865
= 59 117
imp 867 89
all 868
imp 869 89
imp 209 870
imp 418 871
all 872
* 6 132
s 874
* 875 1
* 280 132
s 877
* 878 17
s 879
= 876 880
imp 881 89
all 882
imp 883 89
imp 447 884
all 885
imp 886 89
all 887
imp 888 89
imp 873 889
imp 493 890
all 891
all 892
s 430
+ 544 5
* 894 895
+ 17 896
* 1 895
+ 898 17
* 899 280
+ 900 5
= 897 901
all 902
all 903
all 904
all 905
= 174 878
imp 907 89
all 908
imp 909 89
* 1 878
+ 911 17
= 254 912
imp 913 89
all 914
imp 915 89
imp 916 89
imp 910 917
imp 918 89
* 878 1
= 920 5
imp 921 89
all 922
imp 923 89
+ 254 5
= 925 912
imp 926 89
all 927
imp 928 89
imp 929 89
imp 910 930
imp 931 89
imp 924 932
imp 919 933
all 934
all 935
all 936
all 937
all 938
= 59 132
imp 940 89
all 941
imp 942 89
imp 745 943
imp 418 944
all 945
= 5 912
imp 947 89
all 948
imp 949 89
imp 950 89
imp 910 951
imp 952 89
= 174 254
imp 954 89
all 955
imp 956 89
* 173 282
s 958
= 7 959
imp 960 89
all 961
imp 962 89
* 1 959
+ 964 5
= 289 965
imp 966 89
all 967
imp 968 89
imp 969 89
imp 963 970
imp 971 89
= 117 965
imp 973 89
all 974
imp 975 89
imp 976 89
imp 963 977
imp 978 89
imp 972 979
imp 957 980
all 981
all 982
imp 983 89
imp 953 984
imp 985 89
imp 986 89
all 987
imp 988 89
imp 745 989
imp 946 990
imp 468 991
all 992
all 993
all 994
all 995
imp 787 822
all 997
all 998
all 999
all 1000
= 174 280
imp 1002 89
all 1003
imp 1004 89
+ 430 17
= 1006 132
imp 1007 89
all 1008
imp 1009 89
imp 1010 89
imp 1005 1011
imp 1012 89
= 431 132
imp 1014 89
all 1015
imp 1016 89
imp 1017 89
imp 429 1018
imp 1019 89
imp 1020 109
imp 1013 1021
all 1022
all 1023
all 1024
all 1025
imp 787 778
all 1027
all 1028
all 1029
all 1030
= 7 878
imp 1032 89
all 1033
imp 1034 89
+ 911 5
= 254 1036
imp 1037 89
all 1038
imp 1039 89
imp 1040 89
imp 1035 1041
imp 1042 89
imp 1043 109
imp 919 1044
all 1045
all 1046
all 1047
all 1048
all 1049
= 133 5
imp 1051 89
all 1052
imp 1053 89
* 173 132
s 1055
= 7 1056
imp 1057 89
all 1058
imp 1059 89
* 1 1056
+ 1061 5
= 117 1062
imp 1063 89
all 1064
imp 1065 89
imp 1066 89
imp 1060 1067
imp 1068 89
imp 972 1069
imp 957 1070
all 1071
all 1072
imp 1073 89
all 1074
imp 1075 89
imp 1054 1076
imp 752 1077
imp 418 1078
all 1079
all 1080
all 1081
all 1082
s 579
= 281 1084
imp 1085 89
all 1086
imp 1087 89
* 1 1084
+ 1089 117
= 17 1090
imp 1091 89
all 1092
imp 1093 89
imp 1094 89
imp 1088 1095
imp 1096 89
= 174 282
imp 1098 89
all 1099
imp 1100 89
* 173 289
s 1102
= 7 1103
imp 1104 89
all 1105
imp 1106 89
* 1 1103
+ 1108 5
= 263 1109
imp 1110 89
all 1111
imp 1112 89
imp 1113 89
imp 1107 1114
imp 1115 89
imp 1116 787
imp 1101 1117
all 1118
all 1119
imp 1120 89
imp 1097 1121
imp 1122 89
imp 1123 89
all 1124
imp 1125 89
imp 1126 89
all 1127
imp 1128 89
all 1129
all 1130
all 1131
all 1132
* 173 263
s 1134
= 7 1135
imp 1136 89
all 1137
imp 1138 89
* 1 1135
+ 1140 5
= 270 1141
imp 1142 89
all 1143
imp 1144 89
imp 1145 89
imp 1139 1146
imp 1147 89
imp 1148 972
imp 957 1149
all 1150
all 1151
= 174 117
imp 1153 89
all 1154
imp 1155 89
= 254 1062
imp 1157 89
all 1158
imp 1159 89
imp 1160 89
imp 1060 1161
imp 1162 89
imp 1163 972
imp 1156 1164
imp 1152 1165
all 1166
all 1167
all 1168
all 1169
all 1170
all 1171
all 1172
v n14
= 256 1174
imp 1175 89
all 1176
imp 1177 89
v n17
= 174 1179
imp 1180 89
all 1181
imp 1182 89
= 7 1179
imp 1184 89
all 1185
imp 1186 89
imp 1187 89
imp 1183 1188
imp 1189 89
* 1179 254
v n16
* 343 1192
* 1193 132
+ 1191 1194
v n18
* 1196 5
+ 1195 1197
* 1196 1
+ 117 1199
= 1198 1200
imp 1201 89
all 1202
imp 1203 89
imp 1204 89
all 1205
imp 1206 89
* 1192 254
* 1179 132
+ 1208 1209
+ 1210 1197
+ 17 1199
= 1211 1212
imp 1213 89
all 1214
imp 1215 89
imp 1216 89
all 1217
imp 1218 89
imp 1219 89
imp 1207 1220
imp 1221 89
imp 1222 89
imp 1190 1223
imp 1224 89
imp 329 1225
imp 314 1226
imp 298 1227
imp 279 1228
imp 1178 1229
all 1230
all 1231
all 1232
all 1233
all 1234
s 263
+ 1236 1
s 270
* 1238 117
s 1239
= 1237 1240
imp 1241 89
all 1242
imp 1243 89
* 1 1240
+ 1245 263
= 132 1246
imp 1247 89
all 1248
imp 1249 89
imp 1250 89
imp 1244 1251
imp 1252 89
s 289
+ 1254 1
* 1238 5
s 1256
= 1255 1257
imp 1258 89
all 1259
imp 1260 89
* 1 1257
+ 1262 289
= 17 1263
imp 1264 89
all 1265
imp 1266 89
imp 1267 89
imp 1261 1268
imp 1269 89
imp 1270 89
imp 1253 1271
imp 1272 89
imp 1273 89
imp 1235 1274
imp 1275 89
imp 1276 89
imp 253 1277
imp 1278 89
imp 1279 89
imp 237 1280
imp 1281 89
imp 1282 89
all 1283
imp 1284 89
imp 1285 89
all 1286
imp 1287 89
imp 1288 89
all 1289
imp 1290 89
imp 1291 89
all 1292
imp 1293 89
= 174 263
imp 1295 89
all 1296
imp 1297 89
= 7 263
imp 1299 89
all 1300
imp 1301 89
imp 1302 89
imp 1298 1303
imp 1304 89
* 263 254
* 343 289
* 1307 132
+ 1306 1308
* 270 5
+ 1309 1310
* 270 1
+ 117 1312
= 1311 1313
imp 1314 89
all 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
* 263 132
+ 667 1321
+ 1322 1310
+ 17 1312
= 1323 1324
imp 1325 89
all 1326
imp 1327 89
imp 1328 89
all 1329
imp 1330 89
imp 1331 89
imp 1320 1332
imp 1333 89
s 1174
= 256 1335
imp 1336 89
all 1337
imp 1338 89
imp 1339 1229
all 1340
all 1341
all 1342
all 1343
all 1344
s 282
+ 1346 1
s 1238
* 1348 117
s 1349
= 1347 1350
imp 1351 89
all 1352
imp 1353 89
* 1 1350
+ 1355 282
= 132 1356
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
imp 1354 1361
imp 1362 89
* 1348 5
s 1364
= 256 1365
imp 1366 89
all 1367
imp 1368 89
* 1 1365
+ 1370 254
= 17 1371
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
imp 1369 1376
imp 1377 89
imp 1378 89
imp 1363 1379
imp 1380 89
imp 1381 89
imp 1345 1382
imp 1383 89
imp 1384 89
imp 253 1385
imp 1386 89
imp 1387 89
imp 237 1388
imp 1389 89
imp 1390 89
all 1391
imp 1392 89
imp 1393 89
all 1394
imp 1395 89
imp 1396 89
all 1397
imp 1398 89
imp 1399 89
all 1400
imp 1401 89
imp 1334 1402
imp 1305 1403
imp 1294 1404
all 1405
all 1406
all 1407
all 1408
all 1409
all 1410
all 1411
all 1412
= 256 330
imp 1414 89
all 1415
imp 1416 89
v n15
= 174 1418
imp 1419 89
all 1420
imp 1421 89
= 7 1418
imp 1423 89
all 1424
imp 1425 89
imp 1426 89
imp 1422 1427
imp 1428 89
* 1418 254
* 343 1174
* 1431 132
+ 1430 1432
* 1192 5
+ 1433 1434
* 1192 1
+ 117 1436
= 1435 1437
imp 1438 89
all 1439
imp 1440 89
imp 1441 89
all 1442
imp 1443 89
* 1174 254
* 1418 132
+ 1445 1446
+ 1447 1434
+ 17 1436
= 1448 1449
imp 1450 89
all 1451
imp 1452 89
imp 1453 89
all 1454
imp 1455 89
imp 1456 89
imp 1444 1457
imp 1458 89
imp 1459 89
imp 1429 1460
imp 1461 89
imp 329 1462
imp 314 1463
imp 298 1464
imp 279 1465
imp 1417 1466
all 1467
all 1468
all 1469
all 1470
all 1471
* 1254 117
s 1473
= 1347 1474
imp 1475 89
all 1476
imp 1477 89
* 1 1474
+ 1479 282
= 132 1480
imp 1481 89
all 1482
imp 1483 89
imp 1484 89
imp 1478 1485
imp 1486 89
* 1254 5
s 1488
= 256 1489
imp 1490 89
all 1491
imp 1492 89
* 1 1489
+ 1494 254
= 17 1495
imp 1496 89
all 1497
imp 1498 89
imp 1499 89
imp 1493 1500
imp 1501 89
imp 1502 89
imp 1487 1503
imp 1504 89
imp 1505 89
imp 1472 1506
imp 1507 89
imp 1508 89
imp 253 1509
imp 1510 89
imp 1511 89
imp 237 1512
imp 1513 89
imp 1514 89
all 1515
imp 1516 89
imp 1517 89
all 1518
imp 1519 89
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
all 1524
imp 1525 89
imp 1526 89
all 1527
imp 1528 89
imp 1529 89
all 1530
imp 1531 89
all 1532
imp 468 1533
all 1534
all 1535
all 1536
* 254 5
+ 132 1538
* 254 1
+ 117 1540
= 1539 1541
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
+ 117 1538
+ 17 1540
= 1549 1550
imp 1551 89
all 1552
imp 1553 89
imp 1554 89
all 1555
imp 1556 89
= 1539 1550
imp 1558 89
all 1559
imp 1560 89
imp 1561 89
all 1562
imp 1563 89
imp 1557 1564
imp 1548 1565
all 1566
all 1567
all 1568
all 1569
s 330
= 256 1571
imp 1572 89
all 1573
imp 1574 89
imp 1575 1466
all 1576
all 1577
all 1578
all 1579
all 1580
s 1254
* 1582 117
s 1583
= 1347 1584
imp 1585 89
all 1586
imp 1587 89
* 1 1584
+ 1589 282
= 132 1590
imp 1591 89
all 1592
imp 1593 89
imp 1594 89
imp 1588 1595
imp 1596 89
* 1582 5
s 1598
= 256 1599
imp 1600 89
all 1601
imp 1602 89
* 1 1599
+ 1604 254
= 17 1605
imp 1606 89
all 1607
imp 1608 89
imp 1609 89
imp 1603 1610
imp 1611 89
imp 1612 89
imp 1597 1613
imp 1614 89
imp 1615 89
imp 1581 1616
imp 1617 89
imp 1618 89
imp 253 1619
imp 1620 89
imp 1621 89
imp 237 1622
imp 1623 89
imp 1624 89
all 1625
imp 1626 89
imp 1627 89
all 1628
imp 1629 89
imp 1630 89
all 1631
imp 1632 89
imp 1633 89
all 1634
imp 1635 89
= 1347 1240
imp 1637 89
all 1638
imp 1639 89
+ 1245 282
= 132 1641
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
imp 1640 1646
imp 1647 89
= 256 1257
imp 1649 89
all 1650
imp 1651 89
+ 1262 254
= 17 1653
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
imp 1652 1658
imp 1659 89
imp 1660 89
imp 1648 1661
imp 1662 89
imp 1663 89
imp 1235 1664
imp 1665 89
imp 1666 89
imp 253 1667
imp 1668 89
imp 1669 89
imp 237 1670
imp 1671 89
imp 1672 89
all 1673
imp 1674 89
imp 1675 89
all 1676
imp 1677 89
imp 1678 89
all 1679
imp 1680 89
imp 1681 89
all 1682
imp 1683 89
= 262 263
imp 1685 89
all 1686
imp 1687 89
= 281 263
imp 1689 89
all 1690
imp 1691 89
imp 1692 89
imp 1688 1693
imp 1694 89
* 263 117
* 1307 17
+ 1696 1697
+ 1698 1310
+ 254 1312
= 1699 1700
imp 1701 89
all 1702
imp 1703 89
imp 1704 89
all 1705
imp 1706 89
* 289 117
* 263 17
+ 1708 1709
+ 1710 1310
+ 132 1312
= 1711 1712
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
all 1717
imp 1718 89
imp 1719 89
imp 1707 1720
imp 1721 89
imp 1722 89
imp 1695 1723
imp 1724 89
imp 1725 89
imp 1684 1726
imp 1727 89
imp 1728 89
all 1729
imp 1730 89
imp 1731 89
all 1732
imp 1733 89
imp 1636 1734
all 1735
all 1736
all 1737
all 1738
all 1739
all 1740
= 174 1174
imp 1742 89
all 1743
imp 1744 89
= 7 1174
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
imp 1745 1750
imp 1751 89
* 343 348
* 1753 132
+ 1445 1754
* 1418 5
+ 1755 1756
* 1418 1
+ 117 1758
= 1757 1759
imp 1760 89
all 1761
imp 1762 89
imp 1763 89
all 1764
imp 1765 89
* 348 254
* 1174 132
+ 1767 1768
+ 1769 1756
+ 17 1758
= 1770 1771
imp 1772 89
all 1773
imp 1774 89
imp 1775 89
all 1776
imp 1777 89
imp 1778 89
imp 1766 1779
imp 1780 89
imp 1781 89
imp 1752 1782
imp 1783 89
imp 329 1784
imp 314 1785
imp 298 1786
imp 279 1787
imp 260 1788
all 1789
all 1790
all 1791
all 1792
all 1793
= 1347 224
imp 1795 89
all 1796
imp 1797 89
+ 229 282
= 132 1799
imp 1800 89
all 1801
imp 1802 89
imp 1803 89
imp 1798 1804
imp 1805 89
= 256 240
imp 1807 89
all 1808
imp 1809 89
+ 245 254
= 17 1811
imp 1812 89
all 1813
imp 1814 89
imp 1815 89
imp 1810 1816
imp 1817 89
imp 1818 89
imp 1806 1819
imp 1820 89
imp 1821 89
imp 1794 1822
imp 1823 89
imp 1824 89
imp 253 1825
imp 1826 89
imp 1827 89
imp 237 1828
imp 1829 89
imp 1830 89
all 1831
imp 1832 89
imp 1833 89
all 1834
imp 1835 89
imp 1836 89
all 1837
imp 1838 89
imp 1839 89
all 1840
imp 1841 89
= 5 51
imp 1843 197
imp 1844 89
imp 1842 1845
all 1846
all 1847
all 1848
all 1849
all 1850
= 70 5
imp 1852 89
all 1853
imp 1854 89
imp 197 113
imp 1855 1856
all 1857
all 1858
= 8 0
imp 1860 89
all 1861
imp 1862 89
imp 1863 196
all 1864
= 469 18
imp 1866 89
all 1867
imp 1868 89
= 469 5
imp 1870 89
all 1871
imp 1872 89
imp 1869 1873
imp 723 1874
all 1875
all 1876
all 1877
imp 1869 723
imp 1873 1879
all 1880
all 1881
all 1882
+ 0 469
= 639 1884
imp 1885 89
all 1886
imp 1887 89
imp 1888 89
all 1889
imp 1890 89
imp 1891 1855
all 1892
all 1893
+ 17 132
+ 1895 1538
+ 17 117
+ 1897 1540
= 1896 1898
imp 1899 89
all 1900
imp 1901 89
imp 1902 89
all 1903
imp 1904 89
imp 1905 1548
all 1906
all 1907
all 1908
all 1909
imp 1548 1905
all 1911
all 1912
all 1913
all 1914
imp 1855 1891
all 1916
all 1917
+ 117 17
+ 1919 517
= 516 1920
imp 1921 89
all 1922
imp 1923 89
imp 1924 89
all 1925
imp 1926 89
imp 1927 1873
imp 1873 1927
imp 1929 89
imp 1928 1930
imp 1931 89
all 1932
all 1933
all 1934
+ 1897 1
= 1936 5
imp 1937 89
all 1938
imp 1939 89
imp 191 1940
imp 525 1941
all 1942
all 1943
all 1944
+ 5 117
= 174 1946
imp 1947 89
all 1948
imp 1949 89
imp 1950 113
imp 525 1951
all 1952
all 1953
all 1954
imp 447 109
imp 1156 1956
imp 525 1957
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
imp 2033 617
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
imp 1684 617
imp 1294 2047
all 2048
all 2049
all 2050
all 2051
all 2052
all 2053
all 2054
all 2055
imp 1334 89
imp 1305 2057
imp 2058 89
imp 1402 2059
imp 1294 2060
all 2061
all 2062
all 2063
all 2064
all 2065
all 2066
all 2067
all 2068
+ 151 1538
+ 544 1540
= 2070 2071
imp 2072 89
all 2073
imp 2074 89
imp 2075 89
all 2076
imp 2077 89
imp 1548 2078
all 2079
all 2080
all 2081
all 2082
* 17 132
+ 2084 1538
* 17 117
+ 2086 1540
= 2085 2087
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
all 2092
imp 2093 89
imp 1548 2094
all 2095
all 2096
all 2097
all 2098
* 282 5
+ 254 2100
* 282 1
+ 132 2102
= 2101 2103
imp 2104 89
all 2105
imp 2106 89
imp 2107 89
all 2108
imp 2109 89
+ 117 2100
+ 17 2102
= 2111 2112
imp 2113 89
all 2114
imp 2115 89
imp 2116 89
all 2117
imp 2118 89
* 254 117
+ 2120 2100
+ 151 2102
= 2121 2122
imp 2123 89
all 2124
imp 2125 89
imp 2126 89
all 2127
imp 2128 89
imp 2119 2129
imp 2110 2130
all 2131
all 2132
all 2133
all 2134
all 2135
+ 17 469
= 639 2137
imp 2138 89
all 2139
imp 2140 89
imp 2141 89
all 2142
imp 2143 89
all 2144
all 2145
* 221 1418
= 256 2147
imp 2148 89
all 2149
imp 2150 89
= 174 1192
imp 2152 89
all 2153
imp 2154 89
= 7 1192
imp 2156 89
all 2157
imp 2158 89
imp 2159 89
imp 2155 2160
imp 2161 89
* 0 254
* 343 51
* 2164 132
+ 2163 2165
* 1179 5
+ 2166 2167
* 1179 1
+ 117 2169
= 2168 2170
imp 2171 89
all 2172
imp 2173 89
imp 2174 89
all 2175
imp 2176 89
* 51 254
* 0 132
+ 2178 2179
+ 2180 2167
+ 17 2169
= 2181 2182
imp 2183 89
all 2184
imp 2185 89
imp 2186 89
all 2187
imp 2188 89
imp 2189 89
imp 2177 2190
imp 2191 89
imp 2192 89
imp 2162 2193
imp 2194 89
imp 329 2195
imp 314 2196
imp 298 2197
imp 279 2198
imp 2151 2199
all 2200
all 2201
all 2202
all 2203
all 2204
* 221 1988
s 2206
* 2207 117
s 2208
= 1347 2209
imp 2210 89
all 2211
imp 2212 89
* 1 2209
+ 2214 282
= 132 2215
imp 2216 89
all 2217
imp 2218 89
imp 2219 89
imp 2213 2220
imp 2221 89
* 2207 5
s 2223
= 256 2224
imp 2225 89
all 2226
imp 2227 89
* 1 2224
+ 2229 254
= 17 2230
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
imp 2228 2235
imp 2236 89
imp 2237 89
imp 2222 2238
imp 2239 89
imp 2240 89
imp 2205 2241
imp 2242 89
imp 2243 89
imp 253 2244
imp 2245 89
imp 2246 89
imp 237 2247
imp 2248 89
imp 2249 89
all 2250
imp 2251 89
imp 2252 89
all 2253
imp 2254 89
imp 2255 89
all 2256
imp 2257 89
imp 2258 89
all 2259
imp 2260 89
s 2147
= 256 2262
imp 2263 89
all 2264
imp 2265 89
imp 2266 2199
all 2267
all 2268
all 2269
all 2270
all 2271
s 2207
* 2273 117
s 2274
= 1237 2275
imp 2276 89
all 2277
imp 2278 89
* 1 2275
+ 2280 263
= 132 2281
imp 2282 89
all 2283
imp 2284 89
imp 2285 89
imp 2279 2286
imp 2287 89
* 2273 5
s 2289
= 1255 2290
imp 2291 89
all 2292
imp 2293 89
* 1 2290
+ 2295 289
= 17 2296
imp 2297 89
all 2298
imp 2299 89
imp 2300 89
imp 2294 2301
imp 2302 89
imp 2303 89
imp 2288 2304
imp 2305 89
imp 2306 89
imp 2272 2307
imp 2308 89
imp 2309 89
imp 253 2310
imp 2311 89
imp 2312 89
imp 237 2313
imp 2314 89
imp 2315 89
all 2316
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
imp 2321 89
all 2322
imp 2323 89
imp 2324 89
all 2325
imp 2326 89
+ 117 671
+ 282 673
= 2328 2329
imp 2330 89
all 2331
imp 2332 89
imp 2333 89
all 2334
imp 2335 89
+ 17 671
+ 0 673
= 2337 2338
imp 2339 89
all 2340
imp 2341 89
imp 2342 89
all 2343
imp 2344 89
imp 2345 89
imp 2336 2346
imp 2347 89
+ 254 671
= 2349 2338
imp 2350 89
all 2351
imp 2352 89
imp 2353 89
all 2354
imp 2355 89
+ 132 671
= 2357 2329
imp 2358 89
all 2359
imp 2360 89
imp 2361 89
all 2362
imp 2363 89
imp 2364 89
imp 2356 2365
imp 2366 89
imp 2348 2367
imp 2327 2368
imp 2261 2369
all 2370
all 2371
all 2372
all 2373
all 2374
all 2375
all 2376
= 222 240
imp 2378 89
all 2379
imp 2380 89
+ 245 51
= 17 2382
imp 2383 89
all 2384
imp 2385 89
imp 2386 89
imp 2381 2387
imp 2388 89
= 174 0
imp 2390 89
all 2391
imp 2392 89
* 5 282
s 2394
+ 2395 1
s 173
* 2397 117
s 2398
= 2396 2399
imp 2400 89
all 2401
imp 2402 89
* 1 2399
+ 2404 2394
= 132 2405
imp 2406 89
all 2407
imp 2408 89
imp 2409 89
imp 2403 2410
imp 2411 89
imp 787 2412
imp 2393 2413
all 2414
all 2415
= 281 240
imp 2417 89
all 2418
imp 2419 89
+ 245 117
= 17 2421
imp 2422 89
all 2423
imp 2424 89
imp 2425 89
imp 2420 2426
imp 2427 89
imp 2428 89
imp 2416 2429
imp 2430 89
imp 2431 89
imp 2389 2432
imp 2433 89
imp 2434 89
all 2435
imp 2436 89
imp 2437 89
all 2438
imp 2439 89
= 1 51
imp 2440 2441
all 2442
all 2443
= 174 1346
imp 2445 89
all 2446
imp 2447 89
* 5 289
s 2449
+ 2450 1
= 2451 2399
imp 2452 89
all 2453
imp 2454 89
+ 2404 2449
= 132 2456
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
imp 2455 2461
imp 2462 89
imp 787 2463
imp 2448 2464
all 2465
all 2466
s 261
* 2468 5
s 2469
= 281 2470
imp 2471 89
all 2472
imp 2473 89
* 1 2470
+ 2475 117
= 17 2476
imp 2477 89
all 2478
imp 2479 89
imp 2480 89
imp 2474 2481
imp 2482 89
imp 2483 89
imp 2467 2484
imp 2485 89
imp 2486 89
imp 2389 2487
imp 2488 89
imp 2489 89
all 2490
imp 2491 89
imp 2492 89
all 2493
imp 2494 89
* 5 263
s 2496
+ 2497 1
= 2498 2399
imp 2499 89
all 2500
imp 2501 89
+ 2404 2496
= 132 2503
imp 2504 89
all 2505
imp 2506 89
imp 2507 89
imp 2502 2508
imp 2509 89
imp 787 2510
imp 659 2511
all 2512
all 2513
* 255 5
s 2515
= 281 2516
imp 2517 89
all 2518
imp 2519 89
* 1 2516
+ 2521 117
= 17 2522
imp 2523 89
all 2524
imp 2525 89
imp 2526 89
imp 2520 2527
imp 2528 89
imp 2529 89
imp 2514 2530
imp 2531 89
imp 2532 89
imp 2389 2533
imp 2534 89
imp 2535 89
all 2536
imp 2537 89
imp 2538 89
all 2539
imp 2540 89
* 1 117
= 5 2542
imp 2543 89
imp 2541 2544
imp 2545 89
imp 2546 89
all 2547
imp 2548 89
imp 2495 2549
all 2550
all 2551
all 2552
* 5 343
s 2554
+ 2555 1
= 2556 2399
imp 2557 89
all 2558
imp 2559 89
+ 2404 2554
= 132 2561
imp 2562 89
all 2563
imp 2564 89
imp 2565 89
imp 2560 2566
imp 2567 89
imp 787 2568
imp 1298 2569
all 2570
all 2571
* 1346 5
s 2573
= 256 2574
imp 2575 89
all 2576
imp 2577 89
* 1 2574
+ 2579 254
= 17 2580
imp 2581 89
all 2582
imp 2583 89
imp 2584 89
imp 2578 2585
imp 2586 89
imp 2587 89
imp 2572 2588
imp 2589 89
imp 2590 89
imp 2389 2591
imp 2592 89
imp 2593 89
all 2594
imp 2595 89
imp 2596 89
all 2597
imp 2598 89
* 221 348
= 256 2600
imp 2601 89
all 2602
imp 2603 89
+ 2166 1756
= 2605 1759
imp 2606 89
all 2607
imp 2608 89
imp 2609 89
all 2610
imp 2611 89
+ 2180 1756
= 2613 1771
imp 2614 89
all 2615
imp 2616 89
imp 2617 89
all 2618
imp 2619 89
imp 2620 89
imp 2612 2621
imp 2622 89
imp 2623 89
imp 1752 2624
imp 2625 89
imp 329 2626
imp 314 2627
imp 298 2628
imp 279 2629
imp 2604 2630
all 2631
all 2632
all 2633
all 2634
all 2635
* 221 263
s 2637
* 2638 117
s 2639
= 1347 2640
imp 2641 89
all 2642
imp 2643 89
* 1 2640
+ 2645 282
= 132 2646
imp 2647 89
all 2648
imp 2649 89
imp 2650 89
imp 2644 2651
imp 2652 89
* 2638 5
s 2654
= 256 2655
imp 2656 89
all 2657
imp 2658 89
* 1 2655
+ 2660 254
= 17 2661
imp 2662 89
all 2663
imp 2664 89
imp 2665 89
imp 2659 2666
imp 2667 89
imp 2668 89
imp 2653 2669
imp 2670 89
imp 2671 89
imp 2636 2672
imp 2673 89
imp 2674 89
imp 253 2675
imp 2676 89
imp 2677 89
imp 237 2678
imp 2679 89
imp 2680 89
all 2681
imp 2682 89
imp 2683 89
all 2684
imp 2685 89
imp 2686 89
all 2687
imp 2688 89
imp 2689 89
all 2690
imp 2691 89
= 2111 2103
imp 2693 89
all 2694
imp 2695 89
imp 2696 89
all 2697
imp 2698 89
+ 17 2100
+ 0 2102
= 2700 2701
imp 2702 89
all 2703
imp 2704 89
imp 2705 89
all 2706
imp 2707 89
imp 2708 89
imp 2699 2709
imp 2710 89
imp 2692 2711
imp 2599 2712
all 2713
all 2714
all 2715
all 2716
imp 418 2717
all 2718
s 2600
= 256 2720
imp 2721 89
all 2722
imp 2723 89
imp 2724 2630
all 2725
all 2726
all 2727
all 2728
all 2729
s 2638
* 2731 117
s 2732
= 1347 2733
imp 2734 89
all 2735
imp 2736 89
* 1 2733
+ 2738 282
= 132 2739
imp 2740 89
all 2741
imp 2742 89
imp 2743 89
imp 2737 2744
imp 2745 89
* 2731 5
s 2747
= 256 2748
imp 2749 89
all 2750
imp 2751 89
* 1 2748
+ 2753 254
= 17 2754
imp 2755 89
all 2756
imp 2757 89
imp 2758 89
imp 2752 2759
imp 2760 89
imp 2761 89
imp 2746 2762
imp 2763 89
imp 2764 89
imp 2730 2765
imp 2766 89
imp 2767 89
imp 253 2768
imp 2769 89
imp 2770 89
imp 237 2771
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
= 2111 2701
imp 2786 89
all 2787
imp 2788 89
imp 2789 89
all 2790
imp 2791 89
= 2700 2103
imp 2793 89
all 2794
imp 2795 89
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
imp 2792 2800
imp 2801 89
imp 2785 2802
imp 2599 2803
imp 655 2804
all 2805
all 2806
all 2807
all 2808
all 2809
+ 138 1538
+ 1919 1540
= 2811 2812
imp 2813 89
all 2814
imp 2815 89
imp 2816 89
all 2817
imp 2818 89
imp 1548 2819
all 2820
all 2821
all 2822
all 2823
+ 254 117
+ 2825 2100
+ 138 2102
= 2826 2827
imp 2828 89
all 2829
imp 2830 89
imp 2831 89
all 2832
imp 2833 89
imp 2119 2834
imp 2110 2835
all 2836
all 2837
all 2838
all 2839
all 2840
= 174 1988
imp 2842 89
all 2843
imp 2844 89
* 5 221
s 2846
+ 2847 1
= 2848 2399
imp 2849 89
all 2850
imp 2851 89
+ 2404 2846
= 132 2853
imp 2854 89
all 2855
imp 2856 89
imp 2857 89
imp 2852 2858
imp 2859 89
imp 787 2860
imp 2845 2861
all 2862
all 2863
* 1236 5
s 2865
= 1255 2866
imp 2867 89
all 2868
imp 2869 89
* 1 2866
+ 2871 289
= 17 2872
imp 2873 89
all 2874
imp 2875 89
imp 2876 89
imp 2870 2877
imp 2878 89
imp 2879 89
imp 2864 2880
imp 2881 89
imp 2882 89
imp 2389 2883
imp 2884 89
imp 2885 89
all 2886
imp 2887 89
imp 2888 89
all 2889
imp 2890 89
+ 2178 2165
+ 2892 2167
= 2893 2170
imp 2894 89
all 2895
imp 2896 89
imp 2897 89
all 2898
imp 2899 89
* 51 132
+ 2178 2901
+ 2902 2167
= 2903 2182
imp 2904 89
all 2905
imp 2906 89
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
imp 2900 2911
imp 2912 89
imp 2913 89
imp 2162 2914
imp 2915 89
imp 329 2916
imp 314 2917
imp 298 2918
imp 279 2919
imp 2151 2920
all 2921
all 2922
all 2923
all 2924
all 2925
= 1237 2209
imp 2927 89
all 2928
imp 2929 89
+ 2214 263
= 132 2931
imp 2932 89
all 2933
imp 2934 89
imp 2935 89
imp 2930 2936
imp 2937 89
= 1255 2224
imp 2939 89
all 2940
imp 2941 89
+ 2229 289
= 17 2943
imp 2944 89
all 2945
imp 2946 89
imp 2947 89
imp 2942 2948
imp 2949 89
imp 2950 89
imp 2938 2951
imp 2952 89
imp 2953 89
imp 2926 2954
imp 2955 89
imp 2956 89
imp 253 2957
imp 2958 89
imp 2959 89
imp 237 2960
imp 2961 89
imp 2962 89
all 2963
imp 2964 89
imp 2965 89
all 2966
imp 2967 89
imp 2968 89
all 2969
imp 2970 89
imp 2971 89
all 2972
imp 2973 89
= 256 1418
imp 2975 89
all 2976
imp 2977 89
* 221 254
+ 2979 2165
+ 2980 2167
= 2981 2170
imp 2982 89
all 2983
imp 2984 89
imp 2985 89
all 2986
imp 2987 89
* 221 132
+ 2178 2989
+ 2990 2167
= 2991 2182
imp 2992 89
all 2993
imp 2994 89
imp 2995 89
all 2996
imp 2997 89
imp 2998 89
imp 2988 2999
imp 3000 89
imp 3001 89
imp 2162 3002
imp 3003 89
imp 329 3004
imp 314 3005
imp 298 3006
imp 279 3007
imp 2978 3008
all 3009
all 3010
all 3011
all 3012
all 3013
s 1988
* 3015 117
s 3016
= 1347 3017
imp 3018 89
all 3019
imp 3020 89
* 1 3017
+ 3022 282
= 132 3023
imp 3024 89
all 3025
imp 3026 89
imp 3027 89
imp 3021 3028
imp 3029 89
* 3015 5
s 3031
= 256 3032
imp 3033 89
all 3034
imp 3035 89
* 1 3032
+ 3037 254
= 17 3038
imp 3039 89
all 3040
imp 3041 89
imp 3042 89
imp 3036 3043
imp 3044 89
imp 3045 89
imp 3030 3046
imp 3047 89
imp 3048 89
imp 3014 3049
imp 3050 89
imp 3051 89
imp 253 3052
imp 3053 89
imp 3054 89
imp 237 3055
imp 3056 89
imp 3057 89
all 3058
imp 3059 89
imp 3060 89
all 3061
imp 3062 89
imp 3063 89
all 3064
imp 3065 89
imp 3066 89
all 3067
imp 3068 89
* 282 117
+ 3070 673
= 2349 3071
imp 3072 89
all 3073
imp 3074 89
imp 3075 89
all 3076
imp 3077 89
* 282 17
+ 3079 673
= 2357 3080
imp 3081 89
all 3082
imp 3083 89
imp 3084 89
all 3085
imp 3086 89
imp 3087 89
imp 3078 3088
imp 3089 89
imp 3069 3090
imp 2974 3091
imp 2891 3092
all 3093
all 3094
all 3095
all 3096
all 3097
all 3098
imp 418 3099
all 3100
hyp
mp 2810 3102 3102
mp 3101 3103 3102
intro 3104
intro 3105
= 174 3015
imp 3107 89
all 3108
imp 3109 89
imp 3110 2861
all 3111
all 3112
s 1236
* 3114 5
s 3115
= 1255 3116
imp 3117 89
all 3118
imp 3119 89
* 1 3116
+ 3121 289
= 17 3122
imp 3123 89
all 3124
imp 3125 89
imp 3126 89
imp 3120 3127
imp 3128 89
imp 3129 89
imp 3113 3130
imp 3131 89
imp 3132 89
imp 2389 3133
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
imp 3138 89
all 3139
imp 3140 89
s 1418
* 221 3142
= 256 3143
imp 3144 89
all 3145
imp 3146 89
imp 3147 2920
all 3148
all 3149
all 3150
all 3151
all 3152
* 221 3015
s 3154
* 3155 117
s 3156
= 1237 3157
imp 3158 89
all 3159
imp 3160 89
* 1 3157
+ 3162 263
= 132 3163
imp 3164 89
all 3165
imp 3166 89
imp 3167 89
imp 3161 3168
imp 3169 89
* 3155 5
s 3171
= 1255 3172
imp 3173 89
all 3174
imp 3175 89
* 1 3172
+ 3177 289
= 17 3178
imp 3179 89
all 3180
imp 3181 89
imp 3182 89
imp 3176 3183
imp 3184 89
imp 3185 89
imp 3170 3186
imp 3187 89
imp 3188 89
imp 3153 3189
imp 3190 89
imp 3191 89
imp 253 3192
imp 3193 89
imp 3194 89
imp 237 3195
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
imp 3206 89
all 3207
imp 3208 89
= 256 3142
imp 3210 89
all 3211
imp 3212 89
imp 3213 3008
all 3214
all 3215
all 3216
all 3217
all 3218
s 3015
* 3220 117
s 3221
= 1347 3222
imp 3223 89
all 3224
imp 3225 89
* 1 3222
+ 3227 282
= 132 3228
imp 3229 89
all 3230
imp 3231 89
imp 3232 89
imp 3226 3233
imp 3234 89
* 3220 5
s 3236
= 256 3237
imp 3238 89
all 3239
imp 3240 89
* 1 3237
+ 3242 254
= 17 3243
imp 3244 89
all 3245
imp 3246 89
imp 3247 89
imp 3241 3248
imp 3249 89
imp 3250 89
imp 3235 3251
imp 3252 89
imp 3253 89
imp 3219 3254
imp 3255 89
imp 3256 89
imp 253 3257
imp 3258 89
imp 3259 89
imp 237 3260
imp 3261 89
imp 3262 89
all 3263
imp 3264 89
imp 3265 89
all 3266
imp 3267 89
imp 3268 89
all 3269
imp 3270 89
imp 3271 89
all 3272
imp 3273 89
imp 3274 3090
imp 3209 3275
imp 3141 3276
all 3277
all 3278
all 3279
all 3280
all 3281
imp 3098 3282
all 3283
imp 2393 2861
all 3285
all 3286
= 1255 240
imp 3288 89
all 3289
imp 3290 89
+ 245 289
= 17 3292
imp 3293 89
all 3294
imp 3295 89
imp 3296 89
imp 3291 3297
imp 3298 89
imp 3299 89
imp 3287 3300
imp 3301 89
imp 3302 89
imp 2389 3303
imp 3304 89
imp 3305 89
all 3306
imp 3307 89
imp 3308 89
all 3309
imp 3310 89
* 221 0
= 256 3312
imp 3313 89
all 3314
imp 3315 89
+ 2892 1434
= 3317 1437
imp 3318 89
all 3319
imp 3320 89
imp 3321 89
all 3322
imp 3323 89
+ 2902 1434
= 3325 1449
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
all 3330
imp 3331 89
imp 3332 89
imp 3324 3333
imp 3334 89
imp 3335 89
imp 1429 3336
imp 3337 89
imp 329 3338
imp 314 3339
imp 298 3340
imp 279 3341
imp 3316 3342
all 3343
all 3344
all 3345
all 3346
all 3347
s 3312
* 3349 117
s 3350
= 1237 3351
imp 3352 89
all 3353
imp 3354 89
* 1 3351
+ 3356 263
= 132 3357
imp 3358 89
all 3359
imp 3360 89
imp 3361 89
imp 3355 3362
imp 3363 89
* 3349 5
s 3365
= 1255 3366
imp 3367 89
all 3368
imp 3369 89
* 1 3366
+ 3371 289
= 17 3372
imp 3373 89
all 3374
imp 3375 89
imp 3376 89
imp 3370 3377
imp 3378 89
imp 3379 89
imp 3364 3380
imp 3381 89
imp 3382 89
imp 3348 3383
imp 3384 89
imp 3385 89
imp 253 3386
imp 3387 89
imp 3388 89
imp 237 3389
imp 3390 89
imp 3391 89
all 3392
imp 3393 89
imp 3394 89
all 3395
imp 3396 89
imp 3397 89
all 3398
imp 3399 89
imp 3400 89
all 3401
imp 3402 89
+ 2980 1434
= 3404 1437
imp 3405 89
all 3406
imp 3407 89
imp 3408 89
all 3409
imp 3410 89
+ 2990 1434
= 3412 1449
imp 3413 89
all 3414
imp 3415 89
imp 3416 89
all 3417
imp 3418 89
imp 3419 89
imp 3411 3420
imp 3421 89
imp 3422 89
imp 1429 3423
imp 3424 89
imp 329 3425
imp 314 3426
imp 298 3427
imp 279 3428
imp 260 3429
all 3430
all 3431
all 3432
all 3433
all 3434
imp 3435 1822
imp 3436 89
imp 3437 89
imp 253 3438
imp 3439 89
imp 3440 89
imp 237 3441
imp 3442 89
imp 3443 89
all 3444
imp 3445 89
imp 3446 89
all 3447
imp 3448 89
imp 3449 89
all 3450
imp 3451 89
imp 3452 89
all 3453
imp 3454 89
* 289 5
+ 254 3456
* 289 1
+ 3070 3458
= 3457 3459
imp 3460 89
all 3461
imp 3462 89
imp 3463 89
all 3464
imp 3465 89
+ 132 3456
+ 3079 3458
= 3467 3468
imp 3469 89
all 3470
imp 3471 89
imp 3472 89
all 3473
imp 3474 89
imp 3475 89
imp 3466 3476
imp 3477 89
imp 3455 3478
imp 3403 3479
imp 3311 3480
all 3481
all 3482
all 3483
all 3484
all 3485
ind 3098
+ 282 671
= 3488 686
imp 3489 89
all 3490
imp 3491 89
imp 3492 89
all 3493
imp 3494 89
= 51 1
* 51 51
= 3497 1
* 132 51
* 254 51
= 3500 1540
imp 260 3008
all 3502
all 3503
all 3504
all 3505
all 3506
= 1255 224
imp 3508 89
all 3509
imp 3510 89
+ 229 289
= 132 3512
imp 3513 89
all 3514
imp 3515 89
imp 3516 89
imp 3511 3517
imp 3518 89
imp 3519 1819
imp 3520 89
imp 3521 89
imp 3507 3522
imp 3523 89
imp 3524 89
imp 253 3525
imp 3526 89
imp 3527 89
imp 237 3528
imp 3529 89
imp 3530 89
all 3531
imp 3532 89
imp 3533 89
all 3534
imp 3535 89
imp 3536 89
all 3537
imp 3538 89
imp 3539 89
all 3540
imp 3541 89
= 17 51
imp 3543 197
imp 3544 89
imp 3542 3545
+ 2980 1197
= 3547 1200
imp 3548 89
all 3549
imp 3550 89
imp 3551 89
all 3552
imp 3553 89
+ 2990 1197
= 3555 1212
imp 3556 89
all 3557
imp 3558 89
imp 3559 89
all 3560
imp 3561 89
imp 3562 89
imp 3554 3563
imp 3564 89
imp 3565 89
imp 1190 3566
imp 3567 89
imp 329 3568
imp 314 3569
imp 298 3570
imp 279 3571
imp 260 3572
all 3573
all 3574
all 3575
all 3576
all 3577
imp 3578 1822
imp 3579 89
imp 3580 89
imp 253 3581
imp 3582 89
imp 3583 89
imp 237 3584
imp 3585 89
imp 3586 89
all 3587
imp 3588 89
imp 3589 89
all 3590
imp 3591 89
imp 3592 89
all 3593
imp 3594 89
imp 3595 89
all 3596
imp 3597 89
imp 3598 1845
all 3599
= 174 1196
imp 3601 89
all 3602
imp 3603 89
= 7 1196
imp 3605 89
all 3606
imp 3607 89
imp 3608 89
imp 3604 3609
imp 3610 89
+ 2979 1754
v n19
* 3613 5
+ 3612 3614
* 3613 1
+ 117 3616
= 3615 3617
imp 3618 89
all 3619
imp 3620 89
imp 3621 89
all 3622
imp 3623 89
+ 1767 2989
+ 3625 3614
+ 17 3616
= 3626 3627
imp 3628 89
all 3629
imp 3630 89
imp 3631 89
all 3632
imp 3633 89
imp 3634 89
imp 3624 3635
imp 3636 89
imp 3637 89
imp 3611 3638
imp 3639 89
imp 329 3640
imp 314 3641
imp 298 3642
imp 279 3643
imp 260 3644
all 3645
all 3646
all 3647
all 3648
all 3649
imp 3650 1822
imp 3651 89
imp 3652 89
imp 253 3653
imp 3654 89
imp 3655 89
imp 237 3656
imp 3657 89
imp 3658 89
all 3659
imp 3660 89
imp 3661 89
all 3662
imp 3663 89
imp 3664 89
all 3665
imp 3666 89
imp 3667 89
all 3668
imp 3669 89
imp 3670 1845
all 3671
all 3672
= 174 3613
imp 3674 89
all 3675
imp 3676 89
= 7 3613
imp 3678 89
all 3679
imp 3680 89
imp 3681 89
imp 3677 3682
imp 3683 89
v n20
* 3685 5
+ 1755 3686
* 3685 1
+ 117 3688
= 3687 3689
imp 3690 89
all 3691
imp 3692 89
imp 3693 89
all 3694
imp 3695 89
+ 1769 3686
+ 17 3688
= 3697 3698
imp 3699 89
all 3700
imp 3701 89
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
imp 3696 3706
imp 3707 89
imp 3708 89
imp 3684 3709
imp 3710 89
imp 329 3711
imp 314 3712
imp 298 3713
imp 279 3714
imp 260 3715
all 3716
all 3717
all 3718
all 3719
all 3720
imp 3721 1822
imp 3722 89
imp 3723 89
imp 253 3724
imp 3725 89
imp 3726 89
imp 237 3727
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
imp 3738 89
all 3739
imp 3740 89
imp 3741 1845
all 3742
all 3743
all 3744
spec 1850 254 3102
spec 3745 221 3746
spec 3673 51 3747
spec 3600 5 3748
spec 3546 1 3749
mp 3455 3750 3102
mp 1843 3102 3102
intro 3752
intro 3753
mp 1844 3751 3754
intro 3755
dne 3756
refl 5
law 3758
subst 488 5 51 3757 3759
refl 3499
law 3761
subst 3501 51 5 3760 3762
= 3497 52
= 1 254
imp 3287 2429
imp 3766 89
imp 3767 89
imp 2389 3768
imp 3769 89
imp 3770 89
all 3771
imp 3772 89
imp 3773 89
all 3774
imp 3775 89
imp 3776 2441
spec 2443 221 3102
spec 3777 132 3778
mp 3311 3779 3102
refl 132
law 3781
subst 3765 132 51 3780 3782
refl 3497
law 3784
subst 3764 51 132 3783 3785
subst 3498 3499 515 3763 3786
= 1 3497
spec 56 51 3102
subst 3788 3497 51 3789 3785
subst 3496 3497 515 3787 3790
+ 51 673
= 2337 3792
imp 3793 89
all 3794
imp 3795 89
imp 3796 89
all 3797
imp 3798 89
= 1 132
= 117 51
imp 462 89
imp 3801 3802
imp 260 3342
all 3804
all 3805
all 3806
all 3807
all 3808
= 1237 224
imp 3810 89
all 3811
imp 3812 89
+ 229 263
= 132 3814
imp 3815 89
all 3816
imp 3817 89
imp 3818 89
imp 3813 3819
imp 3820 89
imp 3821 3300
imp 3822 89
imp 3823 89
imp 3809 3824
imp 3825 89
imp 3826 89
imp 253 3827
imp 3828 89
imp 3829 89
imp 237 3830
imp 3831 89
imp 3832 89
all 3833
imp 3834 89
imp 3835 89
all 3836
imp 3837 89
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
all 3842
imp 3843 89
imp 260 2920
all 3845
all 3846
all 3847
all 3848
all 3849
+ 1238 1
= 3851 224
imp 3852 89
all 3853
imp 3854 89
+ 229 270
= 132 3856
imp 3857 89
all 3858
imp 3859 89
imp 3860 89
imp 3855 3861
imp 3862 89
imp 3863 1819
imp 3864 89
imp 3865 89
imp 3850 3866
imp 3867 89
imp 3868 89
imp 253 3869
imp 3870 89
imp 3871 89
imp 237 3872
imp 3873 89
imp 3874 89
all 3875
imp 3876 89
imp 3877 89
all 3878
imp 3879 89
imp 3880 89
all 3881
imp 3882 89
imp 3883 89
all 3884
imp 3885 89
= 132 51
imp 3887 197
imp 3888 89
imp 3886 3889
+ 2892 1197
= 3891 1200
imp 3892 89
all 3893
imp 3894 89
imp 3895 89
all 3896
imp 3897 89
+ 2902 1197
= 3899 1212
imp 3900 89
all 3901
imp 3902 89
imp 3903 89
all 3904
imp 3905 89
imp 3906 89
imp 3898 3907
imp 3908 89
imp 3909 89
imp 1190 3910
imp 3911 89
imp 329 3912
imp 314 3913
imp 298 3914
imp 279 3915
imp 260 3916
all 3917
all 3918
all 3919
all 3920
all 3921
imp 3922 1822
imp 3923 89
imp 3924 89
imp 253 3925
imp 3926 89
imp 3927 89
imp 237 3928
imp 3929 89
imp 3930 89
all 3931
imp 3932 89
imp 3933 89
all 3934
imp 3935 89
imp 3936 89
all 3937
imp 3938 89
imp 3939 89
all 3940
imp 3941 89
imp 3942 1845
all 3943
+ 2178 1754
+ 3945 3614
= 3946 3617
imp 3947 89
all 3948
imp 3949 89
imp 3950 89
all 3951
imp 3952 89
+ 1767 2901
+ 3954 3614
= 3955 3627
imp 3956 89
all 3957
imp 3958 89
imp 3959 89
all 3960
imp 3961 89
imp 3962 89
imp 3953 3963
imp 3964 89
imp 3965 89
imp 3611 3966
imp 3967 89
imp 329 3968
imp 314 3969
imp 298 3970
imp 279 3971
imp 260 3972
all 3973
all 3974
all 3975
all 3976
all 3977
imp 3978 1822
imp 3979 89
imp 3980 89
imp 253 3981
imp 3982 89
imp 3983 89
imp 237 3984
imp 3985 89
imp 3986 89
all 3987
imp 3988 89
imp 3989 89
all 3990
imp 3991 89
imp 3992 89
all 3993
imp 3994 89
imp 3995 89
all 3996
imp 3997 89
imp 3998 1845
all 3999
all 4000
spec 3745 51 3746
spec 4001 51 4002
spec 3944 117 4003
spec 3890 17 4004
= 256 1988
imp 4006 89
all 4007
imp 4008 89
imp 4009 2920
all 4010
all 4011
all 4012
all 4013
all 4014
* 255 117
s 4016
= 3851 4017
imp 4018 89
all 4019
imp 4020 89
* 1 4017
+ 4022 270
= 132 4023
imp 4024 89
all 4025
imp 4026 89
imp 4027 89
imp 4021 4028
imp 4029 89
= 1237 2516
imp 4031 89
all 4032
imp 4033 89
+ 2521 263
= 17 4035
imp 4036 89
all 4037
imp 4038 89
imp 4039 89
imp 4034 4040
imp 4041 89
imp 4042 89
imp 4030 4043
imp 4044 89
imp 4045 89
imp 4015 4046
imp 4047 89
imp 4048 89
imp 253 4049
imp 4050 89
imp 4051 89
imp 237 4052
imp 4053 89
imp 4054 89
all 4055
imp 4056 89
imp 4057 89
all 4058
imp 4059 89
imp 4060 89
all 4061
imp 4062 89
imp 4063 89
all 4064
imp 4065 89
= 3312 1
+ 51 51
* 4068 0
mul0 4068
law 4070
* 1 0
= 3312 4072
= 1 4068
= 4068 1
+ 51 0
s 4076
= 4077 198
add0 51
law 4079
refl 4077
law 4081
subst 4078 4076 51 4080 4082
addS 51 0
law 4084
subst 4075 4077 221 4083 4085
refl 4068
law 4087
subst 4074 4068 221 4086 4088
refl 3312
law 4090
subst 4073 221 4068 4089 4091
subst 4067 4069 0 4071 4092
subst 4066 3312 0 4093 3102
mp 3844 4005 4094
mp 3801 3102 3102
intro 4096
intro 4097
mp 3803 4095 4098
intro 4099
dne 4100
refl 117
law 4102
subst 3800 117 51 4101 4103
= 2337 686
imp 4105 89
all 4106
imp 4107 89
imp 4108 89
all 4109
imp 4110 89
spec 2145 254 3102
spec 4111 51 4112
subst 3799 51 117 4104 4113
subst 3495 51 515 3791 4114
mp 3466 3102 4115
= 2349 686
imp 4117 89
all 4118
imp 4119 89
imp 4120 89
all 4121
imp 4122 89
= 0 1
* 132 0
* 254 0
= 4126 1540
= 1 5
mp 196 3102 3102
intro 4129
intro 4130
mp 1844 3751 4131
intro 4132
dne 4133
refl 1
law 4135
subst 4128 1 0 4134 4136
refl 4125
law 4138
subst 4127 0 1 4137 4139
= 1 4126
mul0 132
law 4142
subst 4141 4125 0 4143 4139
subst 4124 4125 517 4140 4144
mp 462 3102 3102
intro 4146
intro 4147
mp 3803 4095 4148
intro 4149
dne 4150
refl 17
law 4152
subst 463 17 0 4151 4153
spec 4111 0 4112
subst 2345 0 17 4154 4155
subst 4123 0 517 4145 4156
mp 3475 4116 4157
intro 4158
intro 4159
intro 4160
intro 4161
gen 4162
gen 4163
gen 4164
gen 4165
gen 4166
mp 3486 3487 4167
= 174 344
imp 4169 89
all 4170
imp 4171 89
imp 4172 2861
all 4173
all 4174
= 281 1257
imp 4176 89
all 4177
imp 4178 89
+ 1262 117
= 17 4180
imp 4181 89
all 4182
imp 4183 89
imp 4184 89
imp 4179 4185
imp 4186 89
imp 4187 89
imp 4175 4188
imp 4189 89
imp 4190 89
imp 2389 4191
imp 4192 89
imp 4193 89
all 4194
imp 4195 89
imp 4196 89
all 4197
imp 4198 89
* 1 221
= 254 4200
imp 4201 89
imp 4199 4202
imp 4203 89
imp 4204 89
all 4205
s 344
= 174 4207
imp 4208 89
all 4209
imp 4210 89
imp 4211 2861
all 4212
all 4213
= 281 1365
imp 4215 89
all 4216
imp 4217 89
+ 1370 117
= 17 4219
imp 4220 89
all 4221
imp 4222 89
imp 4223 89
imp 4218 4224
imp 4225 89
imp 4226 89
imp 4214 4227
imp 4228 89
imp 4229 89
imp 2389 4230
imp 4231 89
imp 4232 89
all 4233
imp 4234 89
imp 4235 89
all 4236
imp 4237 89
imp 334 2861
all 4239
all 4240
= 281 3032
imp 4242 89
all 4243
imp 4244 89
+ 3037 117
= 17 4246
imp 4247 89
all 4248
imp 4249 89
imp 4250 89
imp 4245 4251
imp 4252 89
imp 4253 89
imp 4241 4254
imp 4255 89
imp 4256 89
imp 2389 4257
imp 4258 89
imp 4259 89
all 4260
imp 4261 89
imp 4262 89
all 4263
imp 4264 89
= 5 4200
imp 4266 89
imp 4265 4267
imp 4268 89
imp 4269 89
all 4270
imp 4271 89
imp 4238 4272
imp 2448 2861
all 4274
all 4275
imp 4276 2484
imp 4277 89
imp 4278 89
imp 2389 4279
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
imp 4284 89
all 4285
imp 4286 89
imp 659 2861
all 4288
all 4289
imp 4290 2530
imp 4291 89
imp 4292 89
imp 2389 4293
imp 4294 89
imp 4295 89
all 4296
imp 4297 89
imp 4298 89
all 4299
imp 4300 89
imp 4301 4267
imp 4302 89
imp 4303 89
all 4304
imp 4305 89
imp 4287 4306
all 4307
spec 2552 221 3102
spec 4308 254 4309
spec 4273 132 4310
mp 3141 4311 3102
+ 282 1310
+ 683 1312
= 4313 4314
imp 4315 89
all 4316
imp 4317 89
imp 4318 89
all 4319
imp 4320 89
+ 254 1310
+ 1708 1312
= 4322 4323
imp 4324 89
all 4325
imp 4326 89
imp 4327 89
all 4328
imp 4329 89
imp 4330 89
imp 4321 4331
imp 4332 89
* 221 1196
= 256 4334
imp 4335 89
all 4336
imp 4337 89
+ 2892 3686
= 4339 3689
imp 4340 89
all 4341
imp 4342 89
imp 4343 89
all 4344
imp 4345 89
+ 2902 3686
= 4347 3698
imp 4348 89
all 4349
imp 4350 89
imp 4351 89
all 4352
imp 4353 89
imp 4354 89
imp 4346 4355
imp 4356 89
imp 4357 89
imp 3684 4358
imp 4359 89
imp 329 4360
imp 314 4361
imp 298 4362
imp 279 4363
imp 4338 4364
all 4365
all 4366
all 4367
all 4368
all 4369
* 2720 117
s 4371
= 1347 4372
imp 4373 89
all 4374
imp 4375 89
* 1 4372
+ 4377 282
= 132 4378
imp 4379 89
all 4380
imp 4381 89
imp 4382 89
imp 4376 4383
imp 4384 89
* 2720 5
s 4386
= 256 4387
imp 4388 89
all 4389
imp 4390 89
* 1 4387
+ 4392 254
= 17 4393
imp 4394 89
all 4395
imp 4396 89
imp 4397 89
imp 4391 4398
imp 4399 89
imp 4400 89
imp 4385 4401
imp 4402 89
imp 4403 89
imp 4370 4404
imp 4405 89
imp 4406 89
imp 253 4407
imp 4408 89
imp 4409 89
imp 237 4410
imp 4411 89
imp 4412 89
all 4413
imp 4414 89
imp 4415 89
all 4416
imp 4417 89
imp 4418 89
all 4419
imp 4420 89
imp 4421 89
all 4422
imp 4423 89
imp 4424 89
all 4425
imp 4426 89
imp 4427 89
all 4428
= 174 3685
imp 4430 89
all 4431
imp 4432 89
= 7 3685
imp 4434 89
all 4435
imp 4436 89
imp 4437 89
imp 4433 4438
imp 4439 89
v n21
* 4441 5
+ 2892 4442
* 4441 1
+ 117 4444
= 4443 4445
imp 4446 89
all 4447
imp 4448 89
imp 4449 89
all 4450
imp 4451 89
+ 2902 4442
+ 17 4444
= 4453 4454
imp 4455 89
all 4456
imp 4457 89
imp 4458 89
all 4459
imp 4460 89
imp 4461 89
imp 4452 4462
imp 4463 89
imp 4464 89
imp 4440 4465
imp 4466 89
imp 329 4467
imp 314 4468
imp 298 4469
imp 279 4470
imp 1417 4471
all 4472
all 4473
all 4474
all 4475
all 4476
imp 4477 1506
imp 4478 89
imp 4479 89
imp 253 4480
imp 4481 89
imp 4482 89
imp 237 4483
imp 4484 89
imp 4485 89
all 4486
imp 4487 89
imp 4488 89
all 4489
imp 4490 89
imp 4491 89
all 4492
imp 4493 89
imp 4494 89
all 4495
imp 4496 89
imp 4497 89
all 4498
imp 4499 89
imp 4500 89
all 4501
imp 4502 89
* 221 282
= 238 263
imp 4505 89
all 4506
imp 4507 89
= 238 270
imp 4509 89
all 4510
imp 4511 89
= 174 4441
imp 4513 89
all 4514
imp 4515 89
= 7 4441
imp 4517 89
all 4518
imp 4519 89
imp 4520 89
imp 4516 4521
imp 4522 89
+ 2178 1432
v n22
* 4525 5
+ 4524 4526
* 4525 1
+ 117 4528
= 4527 4529
imp 4530 89
all 4531
imp 4532 89
imp 4533 89
all 4534
imp 4535 89
+ 1445 2901
+ 4537 4526
+ 17 4528
= 4538 4539
imp 4540 89
all 4541
imp 4542 89
imp 4543 89
all 4544
imp 4545 89
imp 4546 89
imp 4536 4547
imp 4548 89
imp 4549 89
imp 4523 4550
imp 4551 89
imp 329 4552
imp 314 4553
imp 298 4554
imp 279 4555
imp 1417 4556
all 4557
all 4558
all 4559
all 4560
all 4561
imp 4562 1506
imp 4563 89
imp 4564 89
imp 253 4565
imp 4566 89
imp 4567 89
imp 237 4568
imp 4569 89
imp 4570 89
all 4571
imp 4572 89
imp 4573 89
all 4574
imp 4575 89
imp 4576 89
all 4577
imp 4578 89
imp 4579 89
all 4580
imp 4581 89
imp 4582 89
all 4583
imp 4584 89
imp 4585 89
all 4586
imp 4587 89
all 4588
imp 4512 4589
= 238 1988
imp 4591 89
all 4592
imp 4593 89
= 174 4525
imp 4595 89
all 4596
imp 4597 89
= 7 4525
imp 4599 89
all 4600
imp 4601 89
imp 4602 89
imp 4598 4603
imp 4604 89
v n23
* 4606 5
+ 1433 4607
* 4606 1
+ 117 4609
= 4608 4610
imp 4611 89
all 4612
imp 4613 89
imp 4614 89
all 4615
imp 4616 89
+ 1447 4607
+ 17 4609
= 4618 4619
imp 4620 89
all 4621
imp 4622 89
imp 4623 89
all 4624
imp 4625 89
imp 4626 89
imp 4617 4627
imp 4628 89
imp 4629 89
imp 4605 4630
imp 4631 89
imp 329 4632
imp 314 4633
imp 298 4634
imp 279 4635
imp 1417 4636
all 4637
all 4638
all 4639
all 4640
all 4641
imp 4642 1506
imp 4643 89
imp 4644 89
imp 253 4645
imp 4646 89
imp 4647 89
imp 237 4648
imp 4649 89
imp 4650 89
all 4651
imp 4652 89
imp 4653 89
all 4654
imp 4655 89
imp 4656 89
all 4657
imp 4658 89
imp 4659 89
all 4660
imp 4661 89
imp 4662 89
all 4663
imp 4664 89
imp 4665 89
all 4666
imp 4667 89
all 4668
imp 4594 4669
all 4670
spec 1536 289 3102
spec 4671 51 4672
spec 4590 51 4673
mp 4508 4674 3102
spec 4503 4504 4675
+ 289 1989
+ 1306 1991
= 4677 4678
imp 4679 89
all 4680
imp 4681 89
imp 4682 89
all 4683
imp 4684 89
+ 282 1989
+ 1321 1991
= 4686 4687
imp 4688 89
all 4689
imp 4690 89
imp 4691 89
all 4692
imp 4693 89
imp 4694 89
imp 4685 4695
imp 4696 89
* 344 5
+ 263 4698
* 344 1
+ 2001 4700
= 4699 4701
imp 4702 89
all 4703
imp 4704 89
imp 4705 89
all 4706
imp 4707 89
+ 289 4698
* 270 254
+ 4710 4700
= 4709 4711
imp 4712 89
all 4713
imp 4714 89
imp 4715 89
all 4716
imp 4717 89
imp 4718 89
imp 4708 4719
imp 4720 89
= 256 3685
imp 4722 89
all 4723
imp 4724 89
+ 2980 4526
= 4726 4529
imp 4727 89
all 4728
imp 4729 89
imp 4730 89
all 4731
imp 4732 89
+ 2990 4526
= 4734 4539
imp 4735 89
all 4736
imp 4737 89
imp 4738 89
all 4739
imp 4740 89
imp 4741 89
imp 4733 4742
imp 4743 89
imp 4744 89
imp 4523 4745
imp 4746 89
imp 329 4747
imp 314 4748
imp 298 4749
imp 279 4750
imp 4725 4751
all 4752
all 4753
all 4754
all 4755
all 4756
* 3142 117
s 4758
= 1347 4759
imp 4760 89
all 4761
imp 4762 89
* 1 4759
+ 4764 282
= 132 4765
imp 4766 89
all 4767
imp 4768 89
imp 4769 89
imp 4763 4770
imp 4771 89
* 3142 5
s 4773
= 256 4774
imp 4775 89
all 4776
imp 4777 89
* 1 4774
+ 4779 254
= 17 4780
imp 4781 89
all 4782
imp 4783 89
imp 4784 89
imp 4778 4785
imp 4786 89
imp 4787 89
imp 4772 4788
imp 4789 89
imp 4790 89
imp 4757 4791
imp 4792 89
imp 4793 89
imp 253 4794
imp 4795 89
imp 4796 89
imp 237 4797
imp 4798 89
imp 4799 89
all 4800
imp 4801 89
imp 4802 89
all 4803
imp 4804 89
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
all 4809
imp 4810 89
imp 4811 89
all 4812
imp 4813 89
imp 4814 89
all 4815
+ 2980 4607
= 4817 4610
imp 4818 89
all 4819
imp 4820 89
imp 4821 89
all 4822
imp 4823 89
+ 2990 4607
= 4825 4619
imp 4826 89
all 4827
imp 4828 89
imp 4829 89
all 4830
imp 4831 89
imp 4832 89
imp 4824 4833
imp 4834 89
imp 4835 89
imp 4605 4836
imp 4837 89
imp 329 4838
imp 314 4839
imp 298 4840
imp 279 4841
imp 1417 4842
all 4843
all 4844
all 4845
all 4846
all 4847
imp 4848 1506
imp 4849 89
imp 4850 89
imp 253 4851
imp 4852 89
imp 4853 89
imp 237 4854
imp 4855 89
imp 4856 89
all 4857
imp 4858 89
imp 4859 89
all 4860
imp 4861 89
imp 4862 89
all 4863
imp 4864 89
imp 4865 89
all 4866
imp 4867 89
imp 4868 89
all 4869
imp 4870 89
imp 4871 89
all 4872
imp 4873 89
= 238 344
imp 4875 89
all 4876
imp 4877 89
= 174 4606
imp 4879 89
all 4880
imp 4881 89
= 7 4606
imp 4883 89
all 4884
imp 4885 89
imp 4886 89
imp 4882 4887
imp 4888 89
+ 2979 1432
v n24
* 4891 5
+ 4890 4892
* 4891 1
+ 117 4894
= 4893 4895
imp 4896 89
all 4897
imp 4898 89
imp 4899 89
all 4900
imp 4901 89
+ 1445 2989
+ 4903 4892
+ 17 4894
= 4904 4905
imp 4906 89
all 4907
imp 4908 89
imp 4909 89
all 4910
imp 4911 89
imp 4912 89
imp 4902 4913
imp 4914 89
imp 4915 89
imp 4889 4916
imp 4917 89
imp 329 4918
imp 314 4919
imp 298 4920
imp 279 4921
imp 1417 4922
all 4923
all 4924
all 4925
all 4926
all 4927
imp 4928 1506
imp 4929 89
imp 4930 89
imp 253 4931
imp 4932 89
imp 4933 89
imp 237 4934
imp 4935 89
imp 4936 89
all 4937
imp 4938 89
imp 4939 89
all 4940
imp 4941 89
imp 4942 89
all 4943
imp 4944 89
imp 4945 89
all 4946
imp 4947 89
imp 4948 89
all 4949
imp 4950 89
imp 4951 89
all 4952
imp 4953 89
all 4954
imp 4878 4955
= 238 330
imp 4957 89
all 4958
imp 4959 89
= 174 4891
imp 4961 89
all 4962
imp 4963 89
= 7 4891
imp 4965 89
all 4966
imp 4967 89
imp 4968 89
imp 4964 4969
imp 4970 89
v n25
* 4972 5
+ 1433 4973
* 4972 1
+ 117 4975
= 4974 4976
imp 4977 89
all 4978
imp 4979 89
imp 4980 89
all 4981
imp 4982 89
+ 1447 4973
+ 17 4975
= 4984 4985
imp 4986 89
all 4987
imp 4988 89
imp 4989 89
all 4990
imp 4991 89
imp 4992 89
imp 4983 4993
imp 4994 89
imp 4995 89
imp 4971 4996
imp 4997 89
imp 329 4998
imp 314 4999
imp 298 5000
imp 279 5001
imp 1417 5002
all 5003
all 5004
all 5005
all 5006
all 5007
imp 5008 1506
imp 5009 89
imp 5010 89
imp 253 5011
imp 5012 89
imp 5013 89
imp 237 5014
imp 5015 89
imp 5016 89
all 5017
imp 5018 89
imp 5019 89
all 5020
imp 5021 89
imp 5022 89
all 5023
imp 5024 89
imp 5025 89
all 5026
imp 5027 89
imp 5028 89
all 5029
imp 5030 89
imp 5031 89
all 5032
imp 5033 89
all 5034
imp 4960 5035
all 5036
spec 1536 270 3102
spec 5037 221 5038
spec 4956 51 5039
mp 4594 5040 3102
spec 4874 263 5041
* 330 5
+ 270 5043
* 1988 289
* 330 1
+ 5045 5046
= 5044 5047
imp 5048 89
all 5049
imp 5050 89
imp 5051 89
all 5052
imp 5053 89
+ 263 5043
* 1988 282
+ 5056 5046
= 5055 5057
imp 5058 89
all 5059
imp 5060 89
imp 5061 89
all 5062
imp 5063 89
imp 5064 89
imp 5054 5065
imp 5066 89
+ 1988 349
* 344 263
+ 5069 351
= 5068 5070
imp 5071 89
all 5072
imp 5073 89
imp 5074 89
all 5075
imp 5076 89
+ 270 349
* 344 289
+ 5079 351
= 5078 5080
imp 5081 89
all 5082
imp 5083 89
imp 5084 89
all 5085
imp 5086 89
imp 5087 89
imp 5077 5088
imp 5089 89
* 221 4525
s 5091
= 256 5092
imp 5093 89
all 5094
imp 5095 89
+ 2892 4892
= 5097 4895
imp 5098 89
all 5099
imp 5100 89
imp 5101 89
all 5102
imp 5103 89
+ 2902 4892
= 5105 4905
imp 5106 89
all 5107
imp 5108 89
imp 5109 89
all 5110
imp 5111 89
imp 5112 89
imp 5104 5113
imp 5114 89
imp 5115 89
imp 4889 5116
imp 5117 89
imp 329 5118
imp 314 5119
imp 298 5120
imp 279 5121
imp 5096 5122
all 5123
all 5124
all 5125
all 5126
all 5127
* 221 1179
s 5129
s 5130
* 5131 117
s 5132
= 1347 5133
imp 5134 89
all 5135
imp 5136 89
* 1 5133
+ 5138 282
= 132 5139
imp 5140 89
all 5141
imp 5142 89
imp 5143 89
imp 5137 5144
imp 5145 89
* 5131 5
s 5147
= 256 5148
imp 5149 89
all 5150
imp 5151 89
* 1 5148
+ 5153 254
= 17 5154
imp 5155 89
all 5156
imp 5157 89
imp 5158 89
imp 5152 5159
imp 5160 89
imp 5161 89
imp 5146 5162
imp 5163 89
imp 5164 89
imp 5128 5165
imp 5166 89
imp 5167 89
imp 253 5168
imp 5169 89
imp 5170 89
imp 237 5171
imp 5172 89
imp 5173 89
all 5174
imp 5175 89
imp 5176 89
all 5177
imp 5178 89
imp 5179 89
all 5180
imp 5181 89
imp 5182 89
all 5183
imp 5184 89
imp 5185 89
all 5186
imp 5187 89
imp 5188 89
all 5189
+ 2892 4973
= 5191 4976
imp 5192 89
all 5193
imp 5194 89
imp 5195 89
all 5196
imp 5197 89
+ 2902 4973
= 5199 4985
imp 5200 89
all 5201
imp 5202 89
imp 5203 89
all 5204
imp 5205 89
imp 5206 89
imp 5198 5207
imp 5208 89
imp 5209 89
imp 4971 5210
imp 5211 89
imp 329 5212
imp 314 5213
imp 298 5214
imp 279 5215
imp 1417 5216
all 5217
all 5218
all 5219
all 5220
all 5221
imp 5222 1506
imp 5223 89
imp 5224 89
imp 253 5225
imp 5226 89
imp 5227 89
imp 237 5228
imp 5229 89
imp 5230 89
all 5231
imp 5232 89
imp 5233 89
all 5234
imp 5235 89
imp 5236 89
all 5237
imp 5238 89
imp 5239 89
all 5240
imp 5241 89
imp 5242 89
all 5243
imp 5244 89
imp 5245 89
all 5246
imp 5247 89
= 238 348
imp 5249 89
all 5250
imp 5251 89
= 174 4972
imp 5253 89
all 5254
imp 5255 89
= 7 4972
imp 5257 89
all 5258
imp 5259 89
imp 5260 89
imp 5256 5261
imp 5262 89
v n26
* 5264 5
+ 4524 5265
* 5264 1
+ 117 5267
= 5266 5268
imp 5269 89
all 5270
imp 5271 89
imp 5272 89
all 5273
imp 5274 89
+ 4537 5265
+ 17 5267
= 5276 5277
imp 5278 89
all 5279
imp 5280 89
imp 5281 89
all 5282
imp 5283 89
imp 5284 89
imp 5275 5285
imp 5286 89
imp 5287 89
imp 5263 5288
imp 5289 89
imp 329 5290
imp 314 5291
imp 298 5292
imp 279 5293
imp 1417 5294
all 5295
all 5296
all 5297
all 5298
all 5299
imp 5300 1506
imp 5301 89
imp 5302 89
imp 253 5303
imp 5304 89
imp 5305 89
imp 237 5306
imp 5307 89
imp 5308 89
all 5309
imp 5310 89
imp 5311 89
all 5312
imp 5313 89
imp 5314 89
all 5315
imp 5316 89
imp 5317 89
all 5318
imp 5319 89
imp 5320 89
all 5321
imp 5322 89
imp 5323 89
all 5324
imp 5325 89
all 5326
imp 5252 5327
= 238 1174
imp 5329 89
all 5330
imp 5331 89
= 174 5264
imp 5333 89
all 5334
imp 5335 89
= 7 5264
imp 5337 89
all 5338
imp 5339 89
imp 5340 89
imp 5336 5341
imp 5342 89
v n27
* 5344 5
+ 1433 5345
* 5344 1
+ 117 5347
= 5346 5348
imp 5349 89
all 5350
imp 5351 89
imp 5352 89
all 5353
imp 5354 89
+ 1447 5345
+ 17 5347
= 5356 5357
imp 5358 89
all 5359
imp 5360 89
imp 5361 89
all 5362
imp 5363 89
imp 5364 89
imp 5355 5365
imp 5366 89
imp 5367 89
imp 5343 5368
imp 5369 89
imp 329 5370
imp 314 5371
imp 298 5372
imp 279 5373
imp 1417 5374
all 5375
all 5376
all 5377
all 5378
all 5379
imp 5380 1506
imp 5381 89
imp 5382 89
imp 253 5383
imp 5384 89
imp 5385 89
imp 237 5386
imp 5387 89
imp 5388 89
all 5389
imp 5390 89
imp 5391 89
all 5392
imp 5393 89
imp 5394 89
all 5395
imp 5396 89
imp 5397 89
all 5398
imp 5399 89
imp 5400 89
all 5401
imp 5402 89
imp 5403 89
all 5404
imp 5405 89
all 5406
imp 5332 5407
all 5408
spec 1536 344 3102
spec 5409 51 5410
spec 5328 51 5411
mp 4960 5412 3102
spec 5248 2207 5413
* 1174 5
+ 344 5415
* 330 270
* 1174 1
+ 5417 5418
= 5416 5419
imp 5420 89
all 5421
imp 5422 89
imp 5423 89
all 5424
imp 5425 89
+ 1988 5415
* 330 263
+ 5428 5418
= 5427 5429
imp 5430 89
all 5431
imp 5432 89
imp 5433 89
all 5434
imp 5435 89
imp 5436 89
imp 5426 5437
imp 5438 89
+ 330 1756
* 348 1988
+ 5441 1758
= 5440 5442
imp 5443 89
all 5444
imp 5445 89
imp 5446 89
all 5447
imp 5448 89
+ 344 1756
* 348 270
+ 5451 1758
= 5450 5452
imp 5453 89
all 5454
imp 5455 89
imp 5456 89
all 5457
imp 5458 89
imp 5459 89
imp 5449 5460
imp 5461 89
* 2164 17
+ 223 5463
+ 5464 1756
= 5465 5442
imp 5466 89
all 5467
imp 5468 89
imp 5469 89
all 5470
imp 5471 89
+ 5464 1758
= 5440 5473
imp 5474 89
all 5475
imp 5476 89
imp 5477 89
all 5478
imp 5479 89
+ 348 1434
* 2164 117
+ 2901 5482
+ 5483 1436
= 5481 5484
imp 5485 89
all 5486
imp 5487 89
imp 5488 89
all 5489
imp 5490 89
+ 5483 1434
= 5492 1449
imp 5493 89
all 5494
imp 5495 89
imp 5496 89
all 5497
imp 5498 89
= 5481 1449
imp 5500 89
all 5501
imp 5502 89
imp 5503 89
all 5504
imp 5505 89
imp 5499 5506
imp 5491 5507
+ 1174 2167
= 5509 2170
imp 5510 89
all 5511
imp 5512 89
imp 5513 89
all 5514
imp 5515 89
+ 117 2167
= 5517 2182
imp 5518 89
all 5519
imp 5520 89
imp 5521 89
all 5522
imp 5523 89
= 5509 2182
imp 5525 89
all 5526
imp 5527 89
imp 5528 89
all 5529
imp 5530 89
imp 5524 5531
imp 5516 5532
all 5533
* 2164 1
+ 239 5535
+ 132 1197
= 5537 1200
imp 5538 89
all 5539
imp 5540 89
imp 5541 89
all 5542
imp 5543 89
+ 117 1197
= 5545 1212
imp 5546 89
all 5547
imp 5548 89
imp 5549 89
all 5550
imp 5551 89
= 5537 1212
imp 5553 89
all 5554
imp 5555 89
imp 5556 89
all 5557
imp 5558 89
imp 5552 5559
imp 5544 5560
all 5561
all 5562
spec 1569 348 3102
spec 5563 1988 5564
spec 5534 5536 5565
spec 5508 5069 5566
refl 5536
law 5568
+ 17 1434
= 5570 5484
imp 5571 89
all 5572
imp 5573 89
imp 5574 89
all 5575
imp 5576 89
refl 1988
law 5578
+ 330 1758
= 5465 5580
imp 5581 89
all 5582
imp 5583 89
imp 5584 89
all 5585
imp 5586 89
imp 5499 5577
+ 17 2167
= 5589 2170
imp 5590 89
all 5591
imp 5592 89
imp 5593 89
all 5594
imp 5595 89
imp 5524 5596
all 5597
spec 537 348 3102
spec 5598 5536 5599
spec 5588 1988 5600
* 51 17
+ 223 5602
+ 5603 1756
+ 344 1758
= 5604 5605
imp 5606 89
all 5607
imp 5608 89
imp 5609 89
all 5610
imp 5611 89
imp 5612 89
imp 5587 5613
+ 4207 1
= 5615 1174
imp 5616 89
all 5617
imp 5618 89
+ 3015 1
= 5620 1174
imp 5621 89
all 5622
imp 5623 89
imp 5624 89
imp 5619 5625
imp 5626 89
imp 5614 89
imp 5628 89
imp 5627 5629
s 5092
= 256 5631
imp 5632 89
all 5633
imp 5634 89
imp 5635 5122
all 5636
all 5637
all 5638
all 5639
all 5640
+ 3142 1
s 5131
* 5643 117
s 5644
= 5642 5645
imp 5646 89
all 5647
imp 5648 89
* 1 5645
+ 5650 1418
= 132 5651
imp 5652 89
all 5653
imp 5654 89
imp 5655 89
imp 5649 5656
imp 5657 89
+ 1335 1
* 5643 5
s 5660
= 5659 5661
imp 5662 89
all 5663
imp 5664 89
* 1 5661
+ 5666 1174
= 17 5667
imp 5668 89
all 5669
imp 5670 89
imp 5671 89
imp 5665 5672
imp 5673 89
imp 5674 89
imp 5658 5675
imp 5676 89
imp 5677 89
imp 5641 5678
imp 5679 89
imp 5680 89
imp 253 5681
imp 5682 89
imp 5683 89
imp 237 5684
imp 5685 89
imp 5686 89
all 5687
imp 5688 89
imp 5689 89
all 5690
imp 5691 89
imp 5692 89
all 5693
imp 5694 89
imp 5695 89
all 5696
imp 5697 89
* 221 4606
s 5699
= 256 5700
imp 5701 89
all 5702
imp 5703 89
imp 5704 5216
all 5705
all 5706
all 5707
all 5708
all 5709
s 4334
s 5711
* 5712 117
s 5713
= 1255 5714
imp 5715 89
all 5716
imp 5717 89
* 1 5714
+ 5719 289
= 132 5720
imp 5721 89
all 5722
imp 5723 89
imp 5724 89
imp 5718 5725
imp 5726 89
* 5712 5
s 5728
= 1347 5729
imp 5730 89
all 5731
imp 5732 89
* 1 5729
+ 5734 282
= 17 5735
imp 5736 89
all 5737
imp 5738 89
imp 5739 89
imp 5733 5740
imp 5741 89
imp 5742 89
imp 5727 5743
imp 5744 89
imp 5745 89
imp 5710 5746
imp 5747 89
imp 5748 89
imp 253 5749
imp 5750 89
imp 5751 89
imp 237 5752
imp 5753 89
imp 5754 89
all 5755
imp 5756 89
imp 5757 89
all 5758
imp 5759 89
imp 5760 89
all 5761
imp 5762 89
imp 5763 89
all 5764
imp 5765 89
s 5700
= 256 5767
imp 5768 89
all 5769
imp 5770 89
imp 5771 5216
all 5772
all 5773
all 5774
all 5775
all 5776
s 1192
+ 5778 1
s 5712
* 5780 117
s 5781
= 5779 5782
imp 5783 89
all 5784
imp 5785 89
* 1 5782
+ 5787 1192
= 132 5788
imp 5789 89
all 5790
imp 5791 89
imp 5792 89
imp 5786 5793
imp 5794 89
* 5780 5
s 5796
= 256 5797
imp 5798 89
all 5799
imp 5800 89
* 1 5797
+ 5802 254
= 17 5803
imp 5804 89
all 5805
imp 5806 89
imp 5807 89
imp 5801 5808
imp 5809 89
imp 5810 89
imp 5795 5811
imp 5812 89
imp 5813 89
imp 5777 5814
imp 5815 89
imp 5816 89
imp 253 5817
imp 5818 89
imp 5819 89
imp 237 5820
imp 5821 89
imp 5822 89
all 5823
imp 5824 89
imp 5825 89
all 5826
imp 5827 89
imp 5828 89
all 5829
imp 5830 89
imp 5831 89
all 5832
imp 5833 89
+ 1571 1
= 5835 1418
imp 5836 89
all 5837
imp 5838 89
imp 5839 1427
imp 5840 89
+ 348 1436
= 5492 5842
imp 5843 89
all 5844
imp 5845 89
imp 5846 89
all 5847
imp 5848 89
+ 2901 223
+ 5850 1434
= 5851 1449
imp 5852 89
all 5853
imp 5854 89
imp 5855 89
all 5856
imp 5857 89
imp 5858 89
imp 5849 5859
imp 5860 89
imp 5861 89
imp 5841 5862
imp 5863 89
imp 5834 5864
imp 5766 5865
* 221 4891
s 5867
= 256 5868
imp 5869 89
all 5870
imp 5871 89
+ 2892 5265
= 5873 5268
imp 5874 89
all 5875
imp 5876 89
imp 5877 89
all 5878
imp 5879 89
+ 2902 5265
= 5881 5277
imp 5882 89
all 5883
imp 5884 89
imp 5885 89
all 5886
imp 5887 89
imp 5888 89
imp 5880 5889
imp 5890 89
imp 5891 89
imp 5263 5892
imp 5893 89
imp 329 5894
imp 314 5895
imp 298 5896
imp 279 5897
imp 5872 5898
all 5899
all 5900
all 5901
all 5902
all 5903
* 221 3613
s 5905
s 5906
* 5907 117
s 5908
= 1237 5909
imp 5910 89
all 5911
imp 5912 89
* 1 5909
+ 5914 263
= 132 5915
imp 5916 89
all 5917
imp 5918 89
imp 5919 89
imp 5913 5920
imp 5921 89
* 5907 5
s 5923
= 1255 5924
imp 5925 89
all 5926
imp 5927 89
* 1 5924
+ 5929 289
= 17 5930
imp 5931 89
all 5932
imp 5933 89
imp 5934 89
imp 5928 5935
imp 5936 89
imp 5937 89
imp 5922 5938
imp 5939 89
imp 5940 89
imp 5904 5941
imp 5942 89
imp 5943 89
imp 253 5944
imp 5945 89
imp 5946 89
imp 237 5947
imp 5948 89
imp 5949 89
all 5950
imp 5951 89
imp 5952 89
all 5953
imp 5954 89
imp 5955 89
all 5956
imp 5957 89
imp 5958 89
all 5959
imp 5960 89
s 5868
= 256 5962
imp 5963 89
all 5964
imp 5965 89
imp 5966 5898
all 5967
all 5968
all 5969
all 5970
all 5971
s 5907
* 5973 117
s 5974
= 1347 5975
imp 5976 89
all 5977
imp 5978 89
* 1 5975
+ 5980 282
= 132 5981
imp 5982 89
all 5983
imp 5984 89
imp 5985 89
imp 5979 5986
imp 5987 89
* 5973 5
s 5989
= 256 5990
imp 5991 89
all 5992
imp 5993 89
* 1 5990
+ 5995 254
= 17 5996
imp 5997 89
all 5998
imp 5999 89
imp 6000 89
imp 5994 6001
imp 6002 89
imp 6003 89
imp 5988 6004
imp 6005 89
imp 6006 89
imp 5972 6007
imp 6008 89
imp 6009 89
imp 253 6010
imp 6011 89
imp 6012 89
imp 237 6013
imp 6014 89
imp 6015 89
all 6016
imp 6017 89
imp 6018 89
all 6019
imp 6020 89
imp 6021 89
all 6022
imp 6023 89
imp 6024 89
all 6025
imp 6026 89
imp 6027 2916
imp 5961 6028
all 6029
* 221 4972
s 6031
= 256 6032
imp 6033 89
all 6034
imp 6035 89
+ 2892 5345
= 6037 5348
imp 6038 89
all 6039
imp 6040 89
imp 6041 89
all 6042
imp 6043 89
+ 2902 5345
= 6045 5357
imp 6046 89
all 6047
imp 6048 89
imp 6049 89
all 6050
imp 6051 89
imp 6052 89
imp 6044 6053
imp 6054 89
imp 6055 89
imp 5343 6056
imp 6057 89
imp 329 6058
imp 314 6059
imp 298 6060
imp 279 6061
imp 6036 6062
all 6063
all 6064
all 6065
all 6066
all 6067
* 221 3685
s 6069
s 6070
* 6071 117
s 6072
= 3851 6073
imp 6074 89
all 6075
imp 6076 89
* 1 6073
+ 6078 270
= 132 6079
imp 6080 89
all 6081
imp 6082 89
imp 6083 89
imp 6077 6084
imp 6085 89
* 6071 5
s 6087
= 1255 6088
imp 6089 89
all 6090
imp 6091 89
* 1 6088
+ 6093 289
= 17 6094
imp 6095 89
all 6096
imp 6097 89
imp 6098 89
imp 6092 6099
imp 6100 89
imp 6101 89
imp 6086 6102
imp 6103 89
imp 6104 89
imp 6068 6105
imp 6106 89
imp 6107 89
imp 253 6108
imp 6109 89
imp 6110 89
imp 237 6111
imp 6112 89
imp 6113 89
all 6114
imp 6115 89
imp 6116 89
all 6117
imp 6118 89
imp 6119 89
all 6120
imp 6121 89
imp 6122 89
all 6123
imp 6124 89
s 6032
= 256 6126
imp 6127 89
all 6128
imp 6129 89
imp 6130 6062
all 6131
all 6132
all 6133
all 6134
all 6135
s 6071
* 6137 117
s 6138
= 1347 6139
imp 6140 89
all 6141
imp 6142 89
* 1 6139
+ 6144 282
= 132 6145
imp 6146 89
all 6147
imp 6148 89
imp 6149 89
imp 6143 6150
imp 6151 89
* 6137 5
s 6153
= 256 6154
imp 6155 89
all 6156
imp 6157 89
* 1 6154
+ 6159 254
= 17 6160
imp 6161 89
all 6162
imp 6163 89
imp 6164 89
imp 6158 6165
imp 6166 89
imp 6167 89
imp 6152 6168
imp 6169 89
imp 6170 89
imp 6136 6171
imp 6172 89
imp 6173 89
imp 253 6174
imp 6175 89
imp 6176 89
imp 237 6177
imp 6178 89
imp 6179 89
all 6180
imp 6181 89
imp 6182 89
all 6183
imp 6184 89
imp 6185 89
all 6186
imp 6187 89
imp 6188 89
all 6189
imp 6190 89
* 51 282
+ 6192 2165
+ 6193 1197
= 6194 1200
imp 6195 89
all 6196
imp 6197 89
imp 6198 89
all 6199
imp 6200 89
+ 6192 2901
+ 6202 1197
= 6203 1212
imp 6204 89
all 6205
imp 6206 89
imp 6207 89
all 6208
imp 6209 89
imp 6210 89
imp 6201 6211
imp 6212 89
imp 6213 89
imp 1190 6214
imp 6215 89
imp 6191 6216
imp 6125 6217
all 6218
all 6219
* 221 5264
s 6221
= 256 6222
imp 6223 89
all 6224
imp 6225 89
= 174 5344
imp 6227 89
all 6228
imp 6229 89
= 7 5344
imp 6231 89
all 6232
imp 6233 89
imp 6234 89
imp 6230 6235
imp 6236 89
v n28
* 6238 5
+ 2892 6239
* 6238 1
+ 117 6241
= 6240 6242
imp 6243 89
all 6244
imp 6245 89
imp 6246 89
all 6247
imp 6248 89
+ 2902 6239
+ 17 6241
= 6250 6251
imp 6252 89
all 6253
imp 6254 89
imp 6255 89
all 6256
imp 6257 89
imp 6258 89
imp 6249 6259
imp 6260 89
imp 6261 89
imp 6237 6262
imp 6263 89
imp 329 6264
imp 314 6265
imp 298 6266
imp 279 6267
imp 6226 6268
all 6269
all 6270
all 6271
all 6272
all 6273
* 221 4441
s 6275
s 6276
* 6277 117
s 6278
= 1237 6279
imp 6280 89
all 6281
imp 6282 89
* 1 6279
+ 6284 263
= 132 6285
imp 6286 89
all 6287
imp 6288 89
imp 6289 89
imp 6283 6290
imp 6291 89
* 6277 5
s 6293
= 1255 6294
imp 6295 89
all 6296
imp 6297 89
* 1 6294
+ 6299 289
= 17 6300
imp 6301 89
all 6302
imp 6303 89
imp 6304 89
imp 6298 6305
imp 6306 89
imp 6307 89
imp 6292 6308
imp 6309 89
imp 6310 89
imp 6274 6311
imp 6312 89
imp 6313 89
imp 253 6314
imp 6315 89
imp 6316 89
imp 237 6317
imp 6318 89
imp 6319 89
all 6320
imp 6321 89
imp 6322 89
all 6323
imp 6324 89
imp 6325 89
all 6326
imp 6327 89
imp 6328 89
all 6329
imp 6330 89
s 6222
= 256 6332
imp 6333 89
all 6334
imp 6335 89
imp 6336 6268
all 6337
all 6338
all 6339
all 6340
all 6341
s 6277
* 6343 117
s 6344
= 1347 6345
imp 6346 89
all 6347
imp 6348 89
* 1 6345
+ 6350 282
= 132 6351
imp 6352 89
all 6353
imp 6354 89
imp 6355 89
imp 6349 6356
imp 6357 89
* 6343 5
s 6359
= 256 6360
imp 6361 89
all 6362
imp 6363 89
* 1 6360
+ 6365 254
= 17 6366
imp 6367 89
all 6368
imp 6369 89
imp 6370 89
imp 6364 6371
imp 6372 89
imp 6373 89
imp 6358 6374
imp 6375 89
imp 6376 89
imp 6342 6377
imp 6378 89
imp 6379 89
imp 253 6380
imp 6381 89
imp 6382 89
imp 237 6383
imp 6384 89
imp 6385 89
all 6386
imp 6387 89
imp 6388 89
all 6389
imp 6390 89
imp 6391 89
all 6392
imp 6393 89
imp 6394 89
all 6395
imp 6396 89
+ 2892 3614
= 6398 3617
imp 6399 89
all 6400
imp 6401 89
imp 6402 89
all 6403
imp 6404 89
+ 2902 3614
= 6406 3627
imp 6407 89
all 6408
imp 6409 89
imp 6410 89
all 6411
imp 6412 89
imp 6413 89
imp 6405 6414
imp 6415 89
imp 6416 89
imp 3611 6417
imp 6418 89
imp 6397 6419
imp 6331 6420
all 6421
all 6422
all 6423
= 174 6238
imp 6425 89
all 6426
imp 6427 89
= 7 6238
imp 6429 89
all 6430
imp 6431 89
imp 6432 89
imp 6428 6433
imp 6434 89
v n29
* 6436 5
+ 2892 6437
* 6436 1
+ 117 6439
= 6438 6440
imp 6441 89
all 6442
imp 6443 89
imp 6444 89
all 6445
imp 6446 89
+ 2902 6437
+ 17 6439
= 6448 6449
imp 6450 89
all 6451
imp 6452 89
imp 6453 89
all 6454
imp 6455 89
imp 6456 89
imp 6447 6457
imp 6458 89
imp 6459 89
imp 6435 6460
imp 6461 89
imp 329 6462
imp 314 6463
imp 298 6464
imp 279 6465
imp 1178 6466
all 6467
all 6468
all 6469
all 6470
all 6471
imp 6472 1274
imp 6473 89
imp 6474 89
imp 253 6475
imp 6476 89
imp 6477 89
imp 237 6478
imp 6479 89
imp 6480 89
all 6481
imp 6482 89
imp 6483 89
all 6484
imp 6485 89
imp 6486 89
all 6487
imp 6488 89
imp 6489 89
all 6490
imp 6491 89
imp 1339 6466
all 6493
all 6494
all 6495
all 6496
all 6497
imp 6498 1382
imp 6499 89
imp 6500 89
imp 253 6501
imp 6502 89
imp 6503 89
imp 237 6504
imp 6505 89
imp 6506 89
all 6507
imp 6508 89
imp 6509 89
all 6510
imp 6511 89
imp 6512 89
all 6513
imp 6514 89
imp 6515 89
all 6516
imp 6517 89
imp 6518 4360
imp 6492 6519
all 6520
all 6521
all 6522
all 6523
* 221 330
s 6525
= 174 6436
imp 6527 89
all 6528
imp 6529 89
= 7 6436
imp 6531 89
all 6532
imp 6533 89
imp 6534 89
imp 6530 6535
imp 6536 89
+ 2178 1194
v n30
* 6539 5
+ 6538 6540
* 6539 1
+ 117 6542
= 6541 6543
imp 6544 89
all 6545
imp 6546 89
imp 6547 89
all 6548
imp 6549 89
+ 1208 2901
+ 6551 6540
+ 17 6542
= 6552 6553
imp 6554 89
all 6555
imp 6556 89
imp 6557 89
all 6558
imp 6559 89
imp 6560 89
imp 6550 6561
imp 6562 89
imp 6563 89
imp 6537 6564
imp 6565 89
imp 329 6566
imp 314 6567
imp 298 6568
imp 279 6569
imp 1178 6570
all 6571
all 6572
all 6573
all 6574
all 6575
imp 6576 1274
imp 6577 89
imp 6578 89
imp 253 6579
imp 6580 89
imp 6581 89
imp 237 6582
imp 6583 89
imp 6584 89
all 6585
imp 6586 89
imp 6587 89
all 6588
imp 6589 89
imp 6590 89
all 6591
imp 6592 89
imp 6593 89
all 6594
imp 6595 89
imp 1339 6570
all 6597
all 6598
all 6599
all 6600
all 6601
imp 6602 1382
imp 6603 89
imp 6604 89
imp 253 6605
imp 6606 89
imp 6607 89
imp 237 6608
imp 6609 89
imp 6610 89
all 6611
imp 6612 89
imp 6613 89
all 6614
imp 6615 89
imp 6616 89
all 6617
imp 6618 89
imp 6619 89
all 6620
imp 6621 89
+ 2178 1308
+ 6623 4442
= 6624 4445
imp 6625 89
all 6626
imp 6627 89
imp 6628 89
all 6629
imp 6630 89
+ 667 2901
+ 6632 4442
= 6633 4454
imp 6634 89
all 6635
imp 6636 89
imp 6637 89
all 6638
imp 6639 89
imp 6640 89
imp 6631 6641
imp 6642 89
imp 6643 89
imp 4440 6644
imp 6645 89
imp 6622 6646
imp 6596 6647
all 6648
all 6649
all 6650
all 6651
all 6652
= 174 6539
imp 6654 89
all 6655
imp 6656 89
= 7 6539
imp 6658 89
all 6659
imp 6660 89
imp 6661 89
imp 6657 6662
imp 6663 89
v n31
* 6665 5
+ 1195 6666
* 6665 1
+ 117 6668
= 6667 6669
imp 6670 89
all 6671
imp 6672 89
imp 6673 89
all 6674
imp 6675 89
+ 1210 6666
+ 17 6668
= 6677 6678
imp 6679 89
all 6680
imp 6681 89
imp 6682 89
all 6683
imp 6684 89
imp 6685 89
imp 6676 6686
imp 6687 89
imp 6688 89
imp 6664 6689
imp 6690 89
imp 329 6691
imp 314 6692
imp 298 6693
imp 279 6694
imp 1178 6695
all 6696
all 6697
all 6698
all 6699
all 6700
imp 6701 1274
imp 6702 89
imp 6703 89
imp 253 6704
imp 6705 89
imp 6706 89
imp 237 6707
imp 6708 89
imp 6709 89
all 6710
imp 6711 89
imp 6712 89
all 6713
imp 6714 89
imp 6715 89
all 6716
imp 6717 89
imp 6718 89
all 6719
imp 6720 89
imp 1339 6695
all 6722
all 6723
all 6724
all 6725
all 6726
imp 6727 1382
imp 6728 89
imp 6729 89
imp 253 6730
imp 6731 89
imp 6732 89
imp 237 6733
imp 6734 89
imp 6735 89
all 6736
imp 6737 89
imp 6738 89
all 6739
imp 6740 89
imp 6741 89
all 6742
imp 6743 89
imp 6744 89
all 6745
imp 6746 89
+ 1309 4526
= 6748 4529
imp 6749 89
all 6750
imp 6751 89
imp 6752 89
all 6753
imp 6754 89
+ 1322 4526
= 6756 4539
imp 6757 89
all 6758
imp 6759 89
imp 6760 89
all 6761
imp 6762 89
imp 6763 89
imp 6755 6764
imp 6765 89
imp 6766 89
imp 4523 6767
imp 6768 89
imp 6747 6769
imp 6721 6770
all 6771
all 6772
all 6773
all 6774
all 6775
all 6776
spec 2068 348 3102
spec 6777 51 6778
spec 6653 51 6779
spec 6524 6526 6780
spec 6424 5 6781
spec 6220 1 6782
spec 6030 1988 6783
spec 5866 270 6784
mp 5185 6785 3102
imp 4009 5216
all 6787
all 6788
all 6789
all 6790
all 6791
= 5779 4017
imp 6793 89
all 6794
imp 6795 89
+ 4022 1192
= 132 6797
imp 6798 89
all 6799
imp 6800 89
imp 6801 89
imp 6796 6802
imp 6803 89
= 5642 2516
imp 6805 89
all 6806
imp 6807 89
+ 2521 1418
= 17 6809
imp 6810 89
all 6811
imp 6812 89
imp 6813 89
imp 6808 6814
imp 6815 89
imp 6816 89
imp 6804 6817
imp 6818 89
imp 6819 89
imp 6792 6820
imp 6821 89
imp 6822 89
imp 253 6823
imp 6824 89
imp 6825 89
imp 237 6826
imp 6827 89
imp 6828 89
all 6829
imp 6830 89
imp 6831 89
all 6832
imp 6833 89
imp 6834 89
all 6835
imp 6836 89
imp 6837 89
all 6838
imp 6839 89
* 221 1571
s 6526
s 348
* 221 6843
= 6844 1
+ 330 330
+ 51 6846
+ 51 6847
s 2720
= 1 6849
= 6849 1
+ 6847 51
+ 348 348
+ 51 6853
+ 6854 51
= 6855 1
+ 6846 51
+ 51 6857
+ 6853 51
+ 51 6859
= 6860 238
= 6859 1
+ 51 330
+ 330 6863
+ 348 238
+ 348 1
+ 51 6866
= 6865 6867
+ 1174 8
+ 1174 1
+ 5 6870
= 6869 6871
all 6872
spec 34 330 3102
spec 6873 51 6874
spec 6868 330 6875
+ 330 51
+ 330 6877
+ 348 51
+ 348 6879
= 6880 6866
+ 1 348
= 6866 6882
spec 15 330 3102
spec 6883 51 6884
refl 6878
law 6886
subst 6881 6877 6863 6885 6887
+ 6853 1
+ 348 6866
= 6889 6890
+ 1174 5
+ 6892 1
= 6893 6869
all 6894
spec 23 330 3102
spec 6895 330 6896
spec 6891 51 6897
subst 6862 6878 6864 6888 6898
subst 6862 6864 6847 6876 6899
refl 6858
law 6901
subst 6861 6857 6847 6900 6902
+ 6854 1
+ 51 6889
= 6904 6905
+ 51 5
+ 6907 1
+ 51 8
= 6908 6909
all 6910
spec 23 51 3102
spec 6911 6846 6912
spec 6906 51 6913
subst 6856 6858 6848 6903 6914
s 6847
= 1 6855
+ 6847 0
s 6918
+ 6854 0
s 6920
= 6921 198
add0 6847
law 6923
refl 6919
law 6925
subst 6922 6918 6847 6924 6926
addS 6847 0
law 6928
subst 6856 6919 6916 6927 6929
refl 6852
law 6931
subst 6917 6852 6916 6930 6932
= 6849 198
= 2720 1
s 6846
= 1 6859
+ 6846 0
s 6938
+ 6853 0
s 6940
= 6941 198
add0 6846
law 6943
refl 6939
law 6945
subst 6942 6938 6846 6944 6946
addS 6846 0
law 6948
subst 6862 6939 6936 6947 6949
refl 6857
law 6951
subst 6937 6857 6936 6950 6952
= 2720 198
= 2600 1
* 4068 330
* 4068 348
= 6957 1
* 51 330
+ 6959 6959
* 51 348
+ 6961 6961
= 6962 1
+ 330 6959
+ 348 6961
= 6965 6866
spec 56 330 3102
refl 6964
law 6968
subst 6966 6959 330 6967 6969
+ 1 6961
= 6962 6971
refl 6960
law 6973
subst 6972 6959 330 6967 6974
subst 6963 6964 6846 6970 6975
* 4068 1
+ 55 55
= 6977 6978
* 6907 1
+ 55 59
= 6980 6981
all 6982
spec 80 51 3102
spec 6983 51 6984
spec 6979 330 6985
subst 6958 6960 6846 6976 6986
* 1 348
= 2600 6988
refl 6525
law 6990
subst 6989 221 4068 4089 6991
subst 6955 6956 6846 6987 6992
refl 6526
law 6994
subst 6954 6525 6846 6993 6995
subst 6935 6936 6857 6953 6996
subst 6935 6857 6847 6900 6997
refl 6842
law 6999
subst 6934 6526 6847 6998 7000
subst 6851 6916 6852 6933 7001
subst 6851 6852 6848 6915 7002
subst 6850 6842 6848 7003 7000
* 4068 6863
+ 51 348
* 4068 7006
= 7007 1
+ 6863 6863
+ 7006 7006
= 7010 1
+ 51 6864
+ 348 7006
+ 51 7013
= 7014 238
refl 7012
law 7016
subst 7015 6864 6847 6876 7017
+ 7006 1
= 7019 6867
spec 6911 330 6912
spec 7020 6863 7021
subst 7011 7012 6848 7018 7022
* 51 6863
+ 7024 7024
* 51 7006
+ 7026 7026
= 7027 1
+ 6863 7024
+ 7006 7026
= 7030 7019
= 7026 1
+ 3497 6959
+ 3497 6961
= 7034 1
+ 51 6959
+ 51 6961
= 7037 238
refl 7036
law 7039
subst 7038 6959 330 6967 7040
= 7034 6971
refl 7033
law 7043
subst 7042 3497 51 3789 7044
subst 7035 7036 6863 7041 7045
* 51 238
+ 3497 55
= 7047 7048
* 51 8
+ 239 55
= 7050 7051
all 7052
spec 74 51 3102
spec 7053 51 7054
spec 7049 330 7055
subst 7032 7033 6863 7046 7056
refl 7029
law 7058
subst 7031 7024 6863 7057 7059
+ 1 7026
= 7027 7061
refl 7025
law 7063
subst 7062 7024 6863 7057 7064
subst 7028 7029 7009 7060 7065
spec 6979 6863 6985
subst 7008 7025 7009 7066 7067
subst 7008 7009 6848 7023 7068
* 4068 1571
* 4068 6843
= 7071 6977
= 6843 1
= 1 6879
= 6879 1
+ 330 0
s 7076
+ 348 0
s 7078
= 7079 198
add0 330
law 7081
refl 7077
law 7083
subst 7080 7076 330 7082 7084
addS 330 0
law 7086
subst 7075 7077 1571 7085 7087
refl 6877
law 7089
subst 7074 6877 1571 7088 7090
subst 7073 6877 6863 6885 7091
refl 7070
law 7093
subst 7072 1571 6863 7092 7094
* 1 6843
= 6844 7096
refl 6841
law 7098
subst 7097 221 4068 4089 7099
subst 6845 7070 7005 7095 7100
subst 6845 7005 6848 7069 7101
subst 6845 6848 6842 7004 7102
subst 6840 6841 6842 7103 3102
mp 5698 6786 7104
mp 5628 3102 3102
intro 7106
intro 7107
mp 5630 7105 7108
intro 7109
dne 7110
mp 5587 3102 3102
intro 7112
intro 7113
mp 5614 7111 7114
intro 7115
dne 7116
mp 5587 5601 7117
subst 5577 1988 1988 5579 7118
subst 5506 5536 5536 5569 7119
mp 5480 5567 7120
* 221 289
* 2164 282
+ 7122 7123
* 221 7124
+ 7125 1756
= 7126 5442
imp 7127 89
all 7128
imp 7129 89
imp 7130 89
all 7131
imp 7132 89
+ 7125 1758
= 5465 7134
imp 7135 89
all 7136
imp 7137 89
imp 7138 89
all 7139
imp 7140 89
* 2164 289
+ 2637 7142
* 221 7143
+ 7144 1436
= 5492 7145
imp 7146 89
all 7147
imp 7148 89
imp 7149 89
all 7150
imp 7151 89
+ 7144 1434
= 7153 1449
imp 7154 89
all 7155
imp 7156 89
imp 7157 89
all 7158
imp 7159 89
imp 7160 5499
imp 7152 7161
= 2893 2182
imp 7163 89
all 7164
imp 7165 89
imp 7166 89
all 7167
imp 7168 89
imp 5524 7169
imp 2900 7170
all 7171
* 221 2980
spec 5563 5536 5564
spec 7172 7173 7174
spec 7162 5069 7175
* 51 2892
* 2164 2902
+ 7177 7178
* 2164 254
+ 6192 7180
* 51 7181
+ 6192 2178
* 2164 7183
+ 7182 7184
= 7185 1
+ 254 254
+ 254 7187
+ 254 7188
+ 132 7189
+ 132 7190
+ 132 7191
+ 132 7192
+ 132 7193
+ 132 7194
+ 4504 7180
* 221 7196
= 1 7197
= 7197 1
+ 132 7187
+ 132 7200
+ 132 7201
* 4068 7202
+ 282 282
+ 254 7204
+ 254 7205
+ 254 7206
* 4068 7207
= 7208 1
+ 7202 7202
+ 7207 7207
= 7211 1
+ 7201 7202
+ 132 7213
+ 7206 7207
+ 254 7215
+ 254 1
= 7216 7217
= 7215 1
+ 7200 7202
+ 132 7220
+ 7205 7207
+ 254 7222
= 7223 7217
= 7222 1
+ 7187 7202
+ 132 7226
+ 7204 7207
+ 254 7228
= 7229 7217
= 7228 1
+ 132 7188
+ 132 7232
+ 132 7233
+ 254 7234
+ 282 7204
+ 254 7236
+ 254 7237
+ 254 7238
+ 282 7239
= 7240 1
+ 254 7233
+ 132 7242
+ 282 7238
+ 254 7244
= 7245 7217
= 7244 1
+ 254 7232
+ 132 7248
+ 282 7237
+ 254 7250
= 7251 7217
+ 282 7217
+ 282 1
+ 254 7254
= 7253 7255
+ 289 8
+ 289 1
+ 5 7258
= 7257 7259
all 7260
spec 34 254 3102
spec 7261 132 7262
spec 7256 7188 7263
refl 7249
law 7265
subst 7252 7248 7190 7264 7266
spec 7256 7232 7263
subst 7247 7249 7191 7267 7268
refl 7243
law 7270
subst 7246 7242 7191 7269 7271
spec 7256 7233 7263
subst 7241 7243 7192 7272 7273
+ 254 7202
+ 254 7275
+ 282 7207
+ 282 7277
= 7278 7254
= 7277 1
+ 254 7201
+ 132 7281
+ 282 7206
+ 254 7283
= 7284 7217
= 7283 1
+ 254 7200
+ 132 7287
+ 282 7205
+ 254 7289
= 7290 7217
spec 7256 7187 7263
refl 7288
law 7293
subst 7291 7287 7232 7292 7294
spec 7256 7200 7263
subst 7286 7288 7233 7295 7296
refl 7282
law 7298
subst 7285 7281 7233 7297 7299
spec 7256 7201 7263
subst 7280 7282 7234 7300 7301
refl 7276
law 7303
subst 7279 7275 7234 7302 7304
+ 7204 1
+ 282 7254
= 7306 7307
+ 289 5
+ 7309 1
= 7310 7257
all 7311
spec 23 254 3102
spec 7312 254 7313
spec 7308 7202 7314
subst 7231 7276 7235 7305 7315
subst 7231 7235 7192 7274 7316
refl 7227
law 7318
subst 7230 7226 7192 7317 7319
+ 7205 1
+ 254 7306
= 7321 7322
+ 282 5
+ 7324 1
+ 282 8
= 7325 7326
all 7327
spec 23 132 3102
spec 7328 7187 7329
spec 7323 7202 7330
subst 7225 7227 7193 7320 7331
refl 7221
law 7333
subst 7224 7220 7193 7332 7334
+ 7206 1
+ 254 7321
= 7336 7337
spec 7328 7200 7329
spec 7338 7202 7339
subst 7219 7221 7194 7335 7340
refl 7214
law 7342
subst 7218 7213 7194 7341 7343
+ 7207 1
+ 254 7336
= 7345 7346
spec 7328 7201 7329
spec 7347 7202 7348
subst 7212 7214 7195 7344 7349
* 51 7202
+ 7351 7351
* 51 7207
+ 7353 7353
= 7354 1
+ 7202 7351
+ 7207 7353
= 7357 7345
= 7353 1
* 51 7201
+ 2901 7360
* 51 7206
+ 2178 7362
= 7363 1
+ 132 7360
+ 254 7362
= 7366 7217
= 7362 1
* 51 7200
+ 2901 7369
* 51 7205
+ 2178 7371
= 7372 1
+ 132 7369
+ 254 7371
= 7375 7217
= 7371 1
* 51 7187
+ 2901 7378
* 51 7204
+ 2178 7380
= 7381 1
+ 132 7378
+ 254 7380
= 7384 7217
= 7380 1
+ 2178 2178
+ 6192 6192
= 7388 1
+ 254 2178
+ 282 6192
= 7391 7254
spec 56 254 3102
refl 7390
law 7394
subst 7392 2178 254 7393 7395
+ 1 6192
= 7388 7397
refl 7387
law 7399
subst 7398 2178 254 7393 7400
subst 7389 7390 7187 7396 7401
* 51 7254
+ 6192 55
= 7403 7404
spec 7053 254 7054
spec 7405 254 7406
subst 7386 7387 7187 7402 7407
refl 7383
law 7409
subst 7385 7378 7187 7408 7410
+ 1 7380
= 7381 7412
spec 56 132 3102
refl 7379
law 7415
subst 7413 2901 132 7414 7416
subst 7382 7383 7200 7411 7417
* 51 7217
+ 2178 55
= 7419 7420
spec 7053 132 7054
spec 7421 7187 7422
subst 7377 7379 7200 7418 7423
refl 7374
law 7425
subst 7376 7369 7200 7424 7426
+ 1 7371
= 7372 7428
refl 7370
law 7430
subst 7429 2901 132 7414 7431
subst 7373 7374 7201 7427 7432
spec 7421 7200 7422
subst 7368 7370 7201 7433 7434
refl 7365
law 7436
subst 7367 7360 7201 7435 7437
+ 1 7362
= 7363 7439
refl 7361
law 7441
subst 7440 2901 132 7414 7442
subst 7364 7365 7202 7438 7443
spec 7421 7201 7422
subst 7359 7361 7202 7444 7445
refl 7356
law 7447
subst 7358 7351 7202 7446 7448
+ 1 7353
= 7354 7450
refl 7352
law 7452
subst 7451 7351 7202 7446 7453
subst 7355 7356 7210 7449 7454
spec 6979 7202 6985
subst 7209 7352 7210 7455 7456
subst 7209 7210 7195 7350 7457
* 4068 2980
* 4068 7196
= 7460 6977
= 7196 1
+ 132 132
+ 132 7463
+ 7187 7464
+ 7204 7188
= 7466 1
+ 132 254
+ 132 7468
+ 132 7469
+ 254 7470
+ 254 282
+ 254 7472
+ 254 7473
+ 282 7474
= 7475 1
+ 254 7469
+ 132 7477
+ 282 7473
+ 254 7479
= 7480 7217
= 7479 1
+ 254 7468
+ 132 7483
+ 282 7472
+ 254 7485
= 7486 7217
spec 7256 254 7263
refl 7484
law 7489
subst 7487 7483 7200 7488 7490
spec 7256 7468 7263
subst 7482 7484 7201 7491 7492
refl 7478
law 7494
subst 7481 7477 7201 7493 7495
spec 7256 7469 7263
subst 7476 7478 7202 7496 7497
+ 254 7464
+ 254 7499
+ 282 7188
+ 282 7501
= 7502 7254
= 7501 1
+ 254 7463
+ 132 7505
+ 282 7187
+ 254 7507
= 7508 7217
= 7507 1
+ 254 132
+ 132 7511
+ 282 254
+ 254 7513
= 7514 7217
+ 1 282
= 7254 7516
spec 15 254 3102
spec 7517 132 7518
refl 7512
law 7520
subst 7515 7511 7468 7519 7521
spec 7256 132 7263
subst 7510 7512 7469 7522 7523
refl 7506
law 7525
subst 7509 7505 7469 7524 7526
spec 7256 7463 7263
subst 7504 7506 7470 7527 7528
refl 7500
law 7530
subst 7503 7499 7470 7529 7531
spec 7308 7464 7314
subst 7467 7500 7471 7532 7533
subst 7467 7471 7202 7498 7534
+ 7187 2165
+ 7204 7180
= 7537 7306
= 7180 1
+ 51 4068
* 7540 132
* 7540 254
= 7542 1
* 4068 132
+ 2901 7544
* 4068 254
+ 2178 7546
= 7547 1
+ 132 7544
+ 254 7546
= 7550 7217
= 7546 1
+ 2901 2901
= 7387 1
+ 132 2901
= 7390 7217
refl 7555
law 7557
subst 7556 2901 132 7414 7558
+ 1 2178
= 7387 7560
refl 7553
law 7562
subst 7561 2901 132 7414 7563
subst 7554 7555 7463 7559 7564
spec 6979 132 6985
subst 7552 7553 7463 7565 7566
refl 7549
law 7568
subst 7551 7544 7463 7567 7569
+ 1 7546
= 7547 7571
refl 7545
law 7573
subst 7572 2901 132 7414 7574
subst 7548 7549 7464 7570 7575
* 7540 1
+ 55 6977
= 7577 7578
spec 6983 4068 6984
spec 7579 132 7580
subst 7543 7545 7464 7576 7581
* 1 254
= 7180 7583
= 2164 1
* 7540 51
= 7586 1
* 4068 51
+ 3497 7588
= 7589 1
+ 51 7588
= 7591 238
= 7588 1
+ 3497 3497
= 7594 1
+ 51 3497
= 7596 238
refl 7596
law 7598
subst 7597 3497 51 3789 7599
+ 1 3497
= 7594 7601
refl 7594
law 7603
subst 7602 3497 51 3789 7604
subst 7595 7596 4068 7600 7605
spec 6979 51 6985
subst 7593 7594 4068 7606 7607
refl 7591
law 7609
subst 7592 7588 4068 7608 7610
+ 1 7588
= 7589 7612
refl 7589
law 7614
subst 7613 3497 51 3789 7615
subst 7590 7591 7540 7611 7616
spec 7579 51 7580
subst 7587 7589 7540 7617 7618
= 2164 52
= 343 1
+ 4068 51
+ 4068 1
+ 51 238
= 7623 7624
spec 6911 51 6912
spec 7625 51 7626
s 4068
= 1 7622
= 7622 1
+ 4068 0
s 7631
= 7632 198
add0 4068
law 7634
refl 7632
law 7636
subst 7633 7631 4068 7635 7637
addS 4068 0
law 7639
subst 7630 7632 7628 7638 7640
refl 7622
law 7642
subst 7629 7622 7628 7641 7643
= 343 198
refl 343
law 7646
subst 7645 221 4068 4089 7647
subst 7621 7628 7622 7644 7648
subst 7621 7622 7540 7627 7649
refl 2164
law 7651
subst 7620 343 7540 7650 7652
subst 7585 7586 7540 7619 7653
refl 2165
law 7655
subst 7584 2164 7540 7654 7656
subst 7539 7541 7464 7582 7657
refl 7536
law 7659
subst 7538 2165 7464 7658 7660
+ 1 7180
= 7196 7662
= 4504 1
* 4068 282
= 7665 1
spec 6979 254 6985
subst 7666 7387 7187 7402 7667
* 1 282
= 4504 7669
refl 2979
law 7671
subst 7670 221 4068 4089 7672
subst 7664 7546 7187 7668 7673
refl 2980
law 7675
subst 7663 2979 7187 7674 7676
subst 7462 7536 7465 7661 7677
subst 7462 7465 7202 7535 7678
refl 7459
law 7680
subst 7461 2980 7202 7679 7681
* 1 7196
= 7197 7683
refl 7173
law 7685
subst 7684 221 4068 4089 7686
subst 7199 7459 7203 7682 7687
subst 7199 7203 7195 7458 7688
subst 7198 7173 7195 7689 7686
+ 7470 7234
+ 7474 7239
= 7692 1
+ 7469 7234
+ 132 7694
+ 7473 7239
+ 254 7696
= 7697 7217
= 7696 1
+ 7468 7234
+ 132 7700
+ 7472 7239
+ 254 7702
= 7703 7217
= 7702 1
+ 132 7235
+ 254 7240
= 7707 7217
refl 7706
law 7709
subst 7708 7235 7192 7274 7710
+ 7472 1
= 7712 7255
spec 7328 254 7329
spec 7713 7234 7714
subst 7705 7706 7193 7711 7715
refl 7701
law 7717
subst 7704 7700 7193 7716 7718
+ 7473 1
+ 254 7712
= 7720 7721
spec 7328 7468 7329
spec 7722 7234 7723
subst 7699 7701 7194 7719 7724
refl 7695
law 7726
subst 7698 7694 7194 7725 7727
+ 7474 1
+ 254 7720
= 7729 7730
spec 7328 7469 7329
spec 7731 7234 7732
subst 7693 7695 7195 7728 7733
+ 7470 7178
+ 7474 7184
= 7736 7729
= 7184 1
* 7540 7468
* 7540 7472
= 7740 1
+ 7468 7201
+ 7472 7206
= 7743 1
spec 7713 7201 7714
subst 7744 7282 7234 7300 7745
* 51 7468
* 4068 7468
+ 7747 7748
* 51 7472
* 4068 7472
+ 7750 7751
= 7752 1
+ 7468 7748
+ 7472 7751
= 7755 7712
= 7751 1
+ 7468 7468
+ 7472 7472
= 7759 1
spec 7713 7468 7714
subst 7760 7484 7201 7491 7761
+ 7747 7747
+ 7750 7750
= 7764 1
+ 7468 7747
+ 7472 7750
= 7767 7712
= 7750 1
+ 2901 2178
+ 2178 6192
= 7771 1
+ 132 2178
+ 254 6192
= 7774 7217
refl 7773
law 7776
subst 7775 2178 254 7393 7777
= 7771 7397
refl 7770
law 7780
subst 7779 2901 132 7414 7781
subst 7772 7773 7468 7778 7782
spec 7421 254 7422
subst 7769 7770 7468 7783 7784
refl 7766
law 7786
subst 7768 7747 7468 7785 7787
+ 1 7750
= 7764 7789
refl 7763
law 7791
subst 7790 7747 7468 7785 7792
subst 7765 7766 7758 7788 7793
spec 6979 7468 6985
subst 7757 7763 7758 7794 7795
subst 7757 7758 7201 7762 7796
refl 7754
law 7798
subst 7756 7748 7201 7797 7799
+ 1 7751
= 7752 7801
refl 7749
law 7803
subst 7802 7747 7468 7785 7804
subst 7753 7754 7742 7800 7805
spec 7579 7468 7580
subst 7741 7749 7742 7806 7807
subst 7741 7742 7234 7746 7808
* 7540 2902
* 7540 7183
= 7811 7577
= 7183 1
+ 254 2901
+ 282 2178
= 7815 7254
refl 7814
law 7817
subst 7816 2901 132 7414 7818
= 7183 7560
refl 2902
law 7821
subst 7820 2178 254 7393 7822
subst 7813 7814 7511 7819 7823
subst 7813 7511 7468 7519 7824
refl 7810
law 7826
subst 7812 2902 7468 7825 7827
* 1 7183
= 7184 7829
refl 7178
law 7831
subst 7830 2164 7540 7654 7832
subst 7738 7810 7739 7828 7833
subst 7738 7739 7234 7809 7834
refl 7735
law 7836
subst 7737 7178 7234 7835 7837
+ 1 7184
= 7185 7839
= 7182 1
* 51 7470
* 51 7474
= 7843 1
* 51 7469
+ 2901 7845
* 51 7473
+ 2178 7847
= 7848 1
+ 132 7845
+ 254 7847
= 7851 7217
= 7847 1
+ 2901 7747
+ 2178 7750
= 7855 1
+ 132 7747
+ 254 7750
= 7858 7217
refl 7857
law 7860
subst 7859 7747 7468 7785 7861
= 7855 7789
refl 7854
law 7864
subst 7863 2901 132 7414 7865
subst 7856 7857 7469 7862 7866
spec 7421 7468 7422
subst 7853 7854 7469 7867 7868
refl 7850
law 7870
subst 7852 7845 7469 7869 7871
+ 1 7847
= 7848 7873
refl 7846
law 7875
subst 7874 2901 132 7414 7876
subst 7849 7850 7470 7872 7877
spec 7421 7469 7422
subst 7844 7846 7470 7878 7879
= 7182 55
= 7181 1
+ 254 2165
+ 282 7180
= 7884 7254
refl 7883
law 7886
subst 7885 2165 7464 7658 7887
= 7181 7662
refl 2892
law 7890
subst 7889 2178 254 7393 7891
subst 7882 7883 7499 7888 7892
subst 7882 7499 7470 7529 7893
refl 7177
law 7895
subst 7881 2892 7470 7894 7896
subst 7841 7842 7470 7880 7897
refl 7179
law 7899
subst 7840 7177 7470 7898 7900
subst 7186 7735 7691 7838 7901
subst 7186 7691 7195 7734 7902
subst 7186 7195 7173 7690 7903
* 51 263
+ 7905 7142
* 51 7906
* 51 289
+ 7905 7908
* 2164 7909
+ 7907 7910
+ 7911 1436
= 5570 7912
imp 7913 89
all 7914
imp 7915 89
imp 7916 89
all 7917
imp 7918 89
+ 5463 1756
+ 7908 6192
* 2164 7921
+ 7922 1758
= 7920 7923
imp 7924 89
all 7925
imp 7926 89
imp 7927 89
all 7928
imp 7929 89
+ 223 1756
+ 7908 7123
* 51 7932
+ 7933 1758
= 7931 7934
imp 7935 89
all 7936
imp 7937 89
imp 7938 89
all 7939
imp 7940 89
+ 2901 1434
+ 7907 1436
= 7942 7943
imp 7944 89
all 7945
imp 7946 89
imp 7947 89
all 7948
imp 7949 89
+ 5482 1434
= 7951 1449
imp 7952 89
all 7953
imp 7954 89
imp 7955 89
all 7956
imp 7957 89
+ 7907 17
+ 7959 1436
= 5492 7960
imp 7961 89
all 7962
imp 7963 89
imp 7964 89
all 7965
imp 7966 89
imp 7958 7967
imp 7950 7968
+ 2178 2167
* 51 270
* 2164 263
+ 7971 7972
* 51 7973
+ 7974 2169
= 7970 7975
imp 7976 89
all 7977
imp 7978 89
imp 7979 89
all 7980
imp 7981 89
+ 2178 117
+ 7983 2167
+ 7974 17
+ 7985 2169
= 7984 7986
imp 7987 89
all 7988
imp 7989 89
imp 7990 89
all 7991
imp 7992 89
imp 5524 7993
imp 7982 7994
all 7995
+ 6192 1197
+ 132 1199
= 7997 7998
imp 7999 89
all 8000
imp 8001 89
imp 8002 89
all 8003
imp 8004 89
+ 6192 117
+ 8006 1197
+ 138 1199
= 8007 8008
imp 8009 89
all 8010
imp 8011 89
imp 8012 89
all 8013
imp 8014 89
imp 5552 8015
imp 8005 8016
all 8017
all 8018
+ 254 3614
+ 132 3616
= 8020 8021
imp 8022 89
all 8023
imp 8024 89
imp 8025 89
all 8026
imp 8027 89
+ 117 3614
= 8029 3627
imp 8030 89
all 8031
imp 8032 89
imp 8033 89
all 8034
imp 8035 89
+ 2825 3614
+ 138 3616
= 8037 8038
imp 8039 89
all 8040
imp 8041 89
imp 8042 89
all 8043
imp 8044 89
imp 8036 8045
imp 8028 8046
all 8047
all 8048
all 8049
spec 2840 348 3102
spec 8050 239 8051
spec 8019 7177 8052
spec 7996 5535 8053
spec 7969 7178 8054
+ 117 1756
+ 7932 1758
= 8056 8057
imp 8058 89
all 8059
imp 8060 89
imp 8061 89
all 8062
imp 8063 89
+ 51 1756
+ 51 1758
= 8065 8066
imp 8067 89
all 8068
imp 8069 89
imp 8070 89
all 8071
imp 8072 89
+ 51 1434
+ 51 1436
= 8074 8075
imp 8076 89
all 8077
imp 8078 89
imp 8079 89
all 8080
imp 8081 89
+ 132 1434
= 8083 1449
imp 8084 89
all 8085
imp 8086 89
imp 8087 89
all 8088
imp 8089 89
+ 5602 1436
= 7942 8091
imp 8092 89
all 8093
imp 8094 89
imp 8095 89
all 8096
imp 8097 89
imp 8090 8098
imp 8082 8099
+ 51 2167
+ 51 2169
= 8101 8102
imp 8103 89
all 8104
imp 8105 89
imp 8106 89
all 8107
imp 8108 89
+ 223 2167
+ 5602 2169
= 8110 8111
imp 8112 89
all 8113
imp 8114 89
imp 8115 89
all 8116
imp 8117 89
imp 5524 8118
imp 8109 8119
all 8120
+ 51 1197
= 8122 7998
imp 8123 89
all 8124
imp 8125 89
imp 8126 89
all 8127
imp 8128 89
+ 223 1197
+ 151 1199
= 8130 8131
imp 8132 89
all 8133
imp 8134 89
imp 8135 89
all 8136
imp 8137 89
imp 5552 8138
imp 8129 8139
all 8140
all 8141
+ 2120 3614
+ 151 3616
= 8143 8144
imp 8145 89
all 8146
imp 8147 89
imp 8148 89
all 8149
imp 8150 89
imp 8036 8151
imp 8028 8152
all 8153
all 8154
all 8155
spec 2135 348 3102
spec 8156 51 8157
spec 8142 51 8158
spec 8121 5 8159
spec 8100 2892 8160
= 5570 1449
imp 8162 89
all 8163
imp 8164 89
imp 8165 89
all 8166
imp 8167 89
spec 2145 348 3102
spec 8168 51 8169
mp 8073 8161 8170
+ 7932 1756
= 8172 1759
imp 8173 89
all 8174
imp 8175 89
imp 8176 89
all 8177
imp 8178 89
+ 7906 1434
= 8180 1449
imp 8181 89
all 8182
imp 8183 89
imp 8184 89
all 8185
imp 8186 89
+ 7906 1436
= 5570 8188
imp 8189 89
all 8190
imp 8191 89
imp 8192 89
all 8193
imp 8194 89
imp 8187 8195
spec 5598 2892 5599
spec 8196 5 8197
+ 7921 1756
= 8199 1771
imp 8200 89
all 8201
imp 8202 89
imp 8203 89
all 8204
imp 8205 89
imp 8206 89
imp 8179 8207
imp 8208 89
imp 8209 89
imp 1752 8210
= 256 5091
imp 8212 89
all 8213
imp 8214 89
imp 8215 5122
all 8216
all 8217
all 8218
all 8219
all 8220
* 5130 117
s 8222
= 5620 8223
imp 8224 89
all 8225
imp 8226 89
* 1 8223
+ 8228 1988
= 132 8229
imp 8230 89
all 8231
imp 8232 89
imp 8233 89
imp 8227 8234
imp 8235 89
* 5130 5
s 8237
= 3851 8238
imp 8239 89
all 8240
imp 8241 89
* 1 8238
+ 8243 270
= 17 8244
imp 8245 89
all 8246
imp 8247 89
imp 8248 89
imp 8242 8249
imp 8250 89
imp 8251 89
imp 8236 8252
imp 8253 89
imp 8254 89
imp 8221 8255
imp 8256 89
imp 8257 89
imp 253 8258
imp 8259 89
imp 8260 89
imp 237 8261
imp 8262 89
imp 8263 89
all 8264
imp 8265 89
imp 8266 89
all 8267
imp 8268 89
imp 8269 89
all 8270
imp 8271 89
imp 8272 89
all 8273
imp 8274 89
= 256 5699
imp 8276 89
all 8277
imp 8278 89
imp 8279 5216
all 8280
all 8281
all 8282
all 8283
all 8284
* 5711 117
s 8286
= 5615 8287
imp 8288 89
all 8289
imp 8290 89
* 1 8287
+ 8292 344
= 132 8293
imp 8294 89
all 8295
imp 8296 89
imp 8297 89
imp 8291 8298
imp 8299 89
* 5711 5
s 8301
= 5620 8302
imp 8303 89
all 8304
imp 8305 89
* 1 8302
+ 8307 1988
= 17 8308
imp 8309 89
all 8310
imp 8311 89
imp 8312 89
imp 8306 8313
imp 8314 89
imp 8315 89
imp 8300 8316
imp 8317 89
imp 8318 89
imp 8285 8319
imp 8320 89
imp 8321 89
imp 253 8322
imp 8323 89
imp 8324 89
imp 237 8325
imp 8326 89
imp 8327 89
all 8328
imp 8329 89
imp 8330 89
all 8331
imp 8332 89
imp 8333 89
all 8334
imp 8335 89
imp 8336 89
all 8337
imp 8338 89
= 256 5729
imp 8340 89
all 8341
imp 8342 89
+ 5734 254
= 17 8344
imp 8345 89
all 8346
imp 8347 89
imp 8348 89
imp 8343 8349
imp 8350 89
imp 8351 89
imp 5727 8352
imp 8353 89
imp 8354 89
imp 5710 8355
imp 8356 89
imp 8357 89
imp 253 8358
imp 8359 89
imp 8360 89
imp 237 8361
imp 8362 89
imp 8363 89
all 8364
imp 8365 89
imp 8366 89
all 8367
imp 8368 89
imp 8369 89
all 8370
imp 8371 89
imp 8372 89
all 8373
imp 8374 89
= 281 1418
imp 8376 89
all 8377
imp 8378 89
imp 8379 1427
imp 8380 89
+ 132 1436
= 8180 8382
imp 8383 89
all 8384
imp 8385 89
imp 8386 89
all 8387
imp 8388 89
+ 7909 1434
= 8390 1449
imp 8391 89
all 8392
imp 8393 89
imp 8394 89
all 8395
imp 8396 89
imp 8397 89
imp 8389 8398
imp 8399 89
imp 8400 89
imp 8381 8401
imp 8402 89
imp 8375 8403
imp 8339 8404
= 256 5867
imp 8406 89
all 8407
imp 8408 89
imp 8409 5898
all 8410
all 8411
all 8412
all 8413
all 8414
* 5906 117
s 8416
= 5835 8417
imp 8418 89
all 8419
imp 8420 89
* 1 8417
+ 8422 330
= 132 8423
imp 8424 89
all 8425
imp 8426 89
imp 8427 89
imp 8421 8428
imp 8429 89
* 5906 5
s 8431
= 5615 8432
imp 8433 89
all 8434
imp 8435 89
* 1 8432
+ 8437 344
= 17 8438
imp 8439 89
all 8440
imp 8441 89
imp 8442 89
imp 8436 8443
imp 8444 89
imp 8445 89
imp 8430 8446
imp 8447 89
imp 8448 89
imp 8415 8449
imp 8450 89
imp 8451 89
imp 253 8452
imp 8453 89
imp 8454 89
imp 237 8455
imp 8456 89
imp 8457 89
all 8458
imp 8459 89
imp 8460 89
all 8461
imp 8462 89
imp 8463 89
all 8464
imp 8465 89
imp 8466 89
all 8467
imp 8468 89
= 1347 5909
imp 8470 89
all 8471
imp 8472 89
+ 5914 282
= 132 8474
imp 8475 89
all 8476
imp 8477 89
imp 8478 89
imp 8473 8479
imp 8480 89
= 256 5924
imp 8482 89
all 8483
imp 8484 89
+ 5929 254
= 17 8486
imp 8487 89
all 8488
imp 8489 89
imp 8490 89
imp 8485 8491
imp 8492 89
imp 8493 89
imp 8481 8494
imp 8495 89
imp 8496 89
imp 5904 8497
imp 8498 89
imp 8499 89
imp 253 8500
imp 8501 89
imp 8502 89
imp 237 8503
imp 8504 89
imp 8505 89
all 8506
imp 8507 89
imp 8508 89
all 8509
imp 8510 89
imp 8511 89
all 8512
imp 8513 89
imp 8514 89
all 8515
imp 8516 89
+ 7973 2167
= 8518 2170
imp 8519 89
all 8520
imp 8521 89
imp 8522 89
all 8523
imp 8524 89
+ 7971 7905
+ 8526 2167
= 8527 2182
imp 8528 89
all 8529
imp 8530 89
imp 8531 89
all 8532
imp 8533 89
imp 8534 89
imp 8525 8535
imp 8536 89
imp 8537 89
imp 2162 8538
imp 8539 89
imp 8517 8540
imp 8469 8541
all 8542
= 256 6031
imp 8544 89
all 8545
imp 8546 89
imp 8547 6062
all 8548
all 8549
all 8550
all 8551
all 8552
+ 6843 1
* 6070 117
s 8555
= 8554 8556
imp 8557 89
all 8558
imp 8559 89
* 1 8556
+ 8561 348
= 132 8562
imp 8563 89
all 8564
imp 8565 89
imp 8566 89
imp 8560 8567
imp 8568 89
* 6070 5
s 8570
= 1255 8571
imp 8572 89
all 8573
imp 8574 89
* 1 8571
+ 8576 289
= 17 8577
imp 8578 89
all 8579
imp 8580 89
imp 8581 89
imp 8575 8582
imp 8583 89
imp 8584 89
imp 8569 8585
imp 8586 89
imp 8587 89
imp 8553 8588
imp 8589 89
imp 8590 89
imp 253 8591
imp 8592 89
imp 8593 89
imp 237 8594
imp 8595 89
imp 8596 89
all 8597
imp 8598 89
imp 8599 89
all 8600
imp 8601 89
imp 8602 89
all 8603
imp 8604 89
imp 8605 89
all 8606
imp 8607 89
= 1347 6073
imp 8609 89
all 8610
imp 8611 89
+ 6078 282
= 132 8613
imp 8614 89
all 8615
imp 8616 89
imp 8617 89
imp 8612 8618
imp 8619 89
= 256 6088
imp 8621 89
all 8622
imp 8623 89
+ 6093 254
= 17 8625
imp 8626 89
all 8627
imp 8628 89
imp 8629 89
imp 8624 8630
imp 8631 89
imp 8632 89
imp 8620 8633
imp 8634 89
imp 8635 89
imp 6068 8636
imp 8637 89
imp 8638 89
imp 253 8639
imp 8640 89
imp 8641 89
imp 237 8642
imp 8643 89
imp 8644 89
all 8645
imp 8646 89
imp 8647 89
all 8648
imp 8649 89
imp 8650 89
all 8651
imp 8652 89
imp 8653 89
all 8654
imp 8655 89
* 51 1988
+ 8657 2165
+ 8658 1197
= 8659 1200
imp 8660 89
all 8661
imp 8662 89
imp 8663 89
all 8664
imp 8665 89
+ 8657 2901
+ 8667 1197
= 8668 1212
imp 8669 89
all 8670
imp 8671 89
imp 8672 89
all 8673
imp 8674 89
imp 8675 89
imp 8666 8676
imp 8677 89
imp 8678 89
imp 1190 8679
imp 8680 89
imp 8656 8681
imp 8608 8682
all 8683
all 8684
= 256 6221
imp 8686 89
all 8687
imp 8688 89
imp 8689 6268
all 8690
all 8691
all 8692
all 8693
all 8694
* 6276 117
s 8696
= 1237 8697
imp 8698 89
all 8699
imp 8700 89
* 1 8697
+ 8702 263
= 132 8703
imp 8704 89
all 8705
imp 8706 89
imp 8707 89
imp 8701 8708
imp 8709 89
* 6276 5
s 8711
= 1255 8712
imp 8713 89
all 8714
imp 8715 89
* 1 8712
+ 8717 289
= 17 8718
imp 8719 89
all 8720
imp 8721 89
imp 8722 89
imp 8716 8723
imp 8724 89
imp 8725 89
imp 8710 8726
imp 8727 89
imp 8728 89
imp 8695 8729
imp 8730 89
imp 8731 89
imp 253 8732
imp 8733 89
imp 8734 89
imp 237 8735
imp 8736 89
imp 8737 89
all 8738
imp 8739 89
imp 8740 89
all 8741
imp 8742 89
imp 8743 89
all 8744
imp 8745 89
imp 8746 89
all 8747
imp 8748 89
= 1347 6279
imp 8750 89
all 8751
imp 8752 89
+ 6284 282
= 132 8754
imp 8755 89
all 8756
imp 8757 89
imp 8758 89
imp 8753 8759
imp 8760 89
= 256 6294
imp 8762 89
all 8763
imp 8764 89
+ 6299 254
= 17 8766
imp 8767 89
all 8768
imp 8769 89
imp 8770 89
imp 8765 8771
imp 8772 89
imp 8773 89
imp 8761 8774
imp 8775 89
imp 8776 89
imp 6274 8777
imp 8778 89
imp 8779 89
imp 253 8780
imp 8781 89
imp 8782 89
imp 237 8783
imp 8784 89
imp 8785 89
all 8786
imp 8787 89
imp 8788 89
all 8789
imp 8790 89
imp 8791 89
all 8792
imp 8793 89
imp 8794 89
all 8795
imp 8796 89
imp 8797 6419
imp 8749 8798
all 8799
all 8800
all 8801
spec 6524 6525 6780
spec 8802 254 8803
spec 8685 132 8804
spec 8543 5 8805
spec 8405 1 8806
mp 8275 8807 3102
mp 5185 8808 3102
mp 8209 3102 3102
intro 8810
intro 8811
mp 8211 8809 8812
intro 8813
dne 8814
mp 8179 3102 3102
intro 8816
intro 8817
mp 8208 8815 8818
intro 8819
dne 8820
mp 8179 8198 8821
mp 8064 8171 8822
mp 7941 8055 8823
+ 17 1756
+ 7921 1758
= 8825 8826
imp 8827 89
all 8828
imp 8829 89
imp 8830 89
all 8831
imp 8832 89
+ 2164 1756
+ 2164 1758
= 8834 8835
imp 8836 89
all 8837
imp 8838 89
imp 8839 89
all 8840
imp 8841 89
+ 2164 1434
+ 2164 1436
= 8843 8844
imp 8845 89
all 8846
imp 8847 89
imp 8848 89
all 8849
imp 8850 89
+ 117 1434
= 8852 1449
imp 8853 89
all 8854
imp 8855 89
imp 8856 89
all 8857
imp 8858 89
+ 5463 1436
= 7951 8860
imp 8861 89
all 8862
imp 8863 89
imp 8864 89
all 8865
imp 8866 89
imp 8859 8867
imp 8851 8868
+ 2164 2167
+ 2164 2169
= 8870 8871
imp 8872 89
all 8873
imp 8874 89
imp 8875 89
all 8876
imp 8877 89
+ 5482 2167
+ 5463 2169
= 8879 8880
imp 8881 89
all 8882
imp 8883 89
imp 8884 89
all 8885
imp 8886 89
imp 5524 8887
imp 8878 8888
all 8889
+ 2164 1197
= 8891 7998
imp 8892 89
all 8893
imp 8894 89
imp 8895 89
all 8896
imp 8897 89
+ 5482 1197
= 8899 8131
imp 8900 89
all 8901
imp 8902 89
imp 8903 89
all 8904
imp 8905 89
imp 5552 8906
imp 8898 8907
all 8908
all 8909
spec 8156 2164 8157
spec 8910 2164 8911
spec 8890 1 8912
spec 8869 2902 8913
spec 8168 2164 8169
mp 8842 8914 8915
+ 7909 1436
= 5570 8917
imp 8918 89
all 8919
imp 8920 89
imp 8921 89
all 8922
imp 8923 89
imp 8397 8924
spec 5598 2902 5599
spec 8925 1 8926
mp 8206 3102 3102
intro 8928
intro 8929
mp 8208 8815 8930
intro 8931
dne 8932
mp 8206 8927 8933
mp 8833 8916 8934
mp 7930 8824 8935
subst 7919 5536 5536 5569 8936
subst 5499 7179 7173 7904 8937
mp 7141 7176 8938
* 263 2980
* 221 8940
+ 8941 1756
= 8942 5442
imp 8943 89
all 8944
imp 8945 89
imp 8946 89
all 8947
imp 8948 89
+ 8941 1758
= 7126 8950
imp 8951 89
all 8952
imp 8953 89
imp 8954 89
all 8955
imp 8956 89
* 270 7196
* 221 8958
+ 8959 1436
= 7153 8960
imp 8961 89
all 8962
imp 8963 89
imp 8964 89
all 8965
imp 8966 89
+ 8959 1434
= 8968 1449
imp 8969 89
all 8970
imp 8971 89
imp 8972 89
all 8973
imp 8974 89
imp 8975 7160
imp 8967 8976
* 221 270
+ 8978 7972
* 221 8979
+ 8980 2167
= 8981 2170
imp 8982 89
all 8983
imp 8984 89
imp 8985 89
all 8986
imp 8987 89
= 8981 2182
imp 8989 89
all 8990
imp 8991 89
imp 8992 89
all 8993
imp 8994 89
imp 5524 8995
imp 8988 8996
all 8997
* 221 117
+ 8999 5463
* 282 9000
* 221 9001
spec 5563 7173 5564
spec 8998 9002 9003
spec 8977 5069 9004
+ 7124 1756
+ 8940 1758
= 9006 9007
imp 9008 89
all 9009
imp 9010 89
imp 9011 89
all 9012
imp 9013 89
+ 221 1756
+ 221 1758
= 9015 9016
imp 9017 89
all 9018
imp 9019 89
imp 9020 89
all 9021
imp 9022 89
+ 221 1434
+ 221 1436
= 9024 9025
imp 9026 89
all 9027
imp 9028 89
imp 9029 89
all 9030
imp 9031 89
+ 7143 1434
= 9033 1449
imp 9034 89
all 9035
imp 9036 89
imp 9037 89
all 9038
imp 9039 89
* 221 17
+ 9041 1436
= 7153 9042
imp 9043 89
all 9044
imp 9045 89
imp 9046 89
all 9047
imp 9048 89
imp 9040 9049
imp 9032 9050
+ 221 2167
+ 221 2169
= 9052 9053
imp 9054 89
all 9055
imp 9056 89
imp 9057 89
all 9058
imp 9059 89
+ 8999 2167
+ 9041 2169
= 9061 9062
imp 9063 89
all 9064
imp 9065 89
imp 9066 89
all 9067
imp 9068 89
imp 5524 9069
imp 9060 9070
all 9071
+ 221 1197
= 9073 7998
imp 9074 89
all 9075
imp 9076 89
imp 9077 89
all 9078
imp 9079 89
+ 8999 1197
= 9081 8131
imp 9082 89
all 9083
imp 9084 89
imp 9085 89
all 9086
imp 9087 89
imp 5552 9088
imp 9080 9089
all 9090
all 9091
spec 8156 221 8157
spec 9092 221 9093
spec 9072 2980 9094
spec 9051 9001 9095
spec 8168 221 8169
mp 9023 9096 9097
* 221 3070
* 343 3079
+ 9099 9100
* 221 683
* 343 1708
+ 9102 9103
= 9104 1
* 17 282
* 117 282
+ 9107 9107
+ 9106 9108
+ 9106 9109
+ 9106 9110
+ 2989 5482
* 289 9112
= 1 9113
= 9113 1
+ 117 117
+ 17 9116
+ 17 9117
+ 17 9118
* 282 9119
+ 117 7463
+ 117 9121
+ 117 9122
* 289 9123
= 9124 1
* 282 9118
+ 3079 9126
* 289 9122
+ 1708 9128
= 9129 1
+ 9106 9126
* 117 289
+ 9132 9128
+ 9132 1
= 9133 9134
= 9128 1
* 282 9117
+ 3079 9137
* 289 9121
+ 1708 9139
= 9140 1
+ 9106 9137
+ 9132 9139
= 9143 9134
= 9139 1
* 282 9116
+ 3079 9146
* 289 7463
+ 1708 9148
= 9149 1
+ 9106 9146
+ 9132 9148
= 9152 9134
= 9148 1
+ 3070 3070
+ 683 683
= 9156 1
+ 9107 3070
* 132 289
+ 9159 683
+ 9159 1
= 9160 9161
* 1 289
= 3458 9163
spec 66 282 3102
spec 9164 117 9165
refl 9158
law 9167
subst 9162 3070 9107 9166 9168
+ 1 683
= 9156 9170
refl 9155
law 9172
subst 9171 3070 9107 9166 9173
subst 9157 9158 9108 9169 9174
* 289 133
+ 683 3458
= 9176 9177
* 263 8
+ 671 673
= 9179 9180
all 9181
spec 74 282 3102
spec 9182 117 9183
spec 9178 117 9184
subst 9154 9155 9108 9175 9185
refl 9151
law 9187
subst 9153 9146 9108 9186 9188
+ 1 9148
= 9149 9190
spec 9164 17 9165
refl 9147
law 9193
subst 9191 3079 9106 9192 9194
subst 9150 9151 9109 9189 9195
* 289 118
+ 1708 3458
= 9197 9198
spec 9182 17 9183
spec 9199 9116 9200
subst 9145 9147 9109 9196 9201
refl 9142
law 9203
subst 9144 9137 9109 9202 9204
+ 1 9139
= 9140 9206
refl 9138
law 9208
subst 9207 3079 9106 9192 9209
subst 9141 9142 9110 9205 9210
spec 9199 9117 9200
subst 9136 9138 9110 9211 9212
refl 9131
law 9214
subst 9135 9126 9110 9213 9215
+ 1 9128
= 9129 9217
refl 9127
law 9219
subst 9218 3079 9106 9192 9220
subst 9130 9131 9111 9216 9221
spec 9199 9118 9200
subst 9125 9127 9111 9222 9223
= 9113 3458
= 9112 1
+ 17 17
+ 17 9227
+ 9116 9228
+ 117 9116
+ 7463 9230
= 9231 1
+ 17 1897
+ 17 9233
+ 117 9234
+ 117 132
+ 117 9236
+ 117 9237
+ 132 9238
= 9239 1
+ 117 9233
+ 17 9241
+ 132 9237
+ 117 9243
= 9244 118
= 9243 1
+ 117 1897
+ 17 9247
+ 132 9236
+ 117 9249
= 9250 118
+ 132 118
+ 117 133
= 9252 9253
+ 254 8
+ 5 7217
= 9255 9256
all 9257
spec 34 117 3102
spec 9258 17 9259
spec 9254 117 9260
refl 9248
law 9262
subst 9251 9247 9117 9261 9263
spec 9254 1897 9260
subst 9246 9248 9118 9264 9265
refl 9242
law 9267
subst 9245 9241 9118 9266 9268
spec 9254 9233 9260
subst 9240 9242 9119 9269 9270
+ 117 9228
+ 117 9272
+ 132 9230
+ 132 9274
= 9275 133
= 9274 1
+ 117 9227
+ 17 9278
+ 132 9116
+ 117 9280
= 9281 118
= 9280 1
+ 17 1919
+ 132 117
+ 117 9285
= 9286 118
+ 1 132
= 133 9288
spec 15 117 3102
spec 9289 17 9290
refl 9284
law 9292
subst 9287 1919 1897 9291 9293
spec 9254 17 9260
subst 9283 9284 9233 9294 9295
refl 9279
law 9297
subst 9282 9278 9233 9296 9298
spec 9254 9227 9260
subst 9277 9279 9234 9299 9300
refl 9273
law 9302
subst 9276 9272 9234 9301 9303
+ 7463 1
+ 132 133
= 9305 9306
+ 925 1
= 9308 9255
all 9309
spec 23 117 3102
spec 9310 117 9311
spec 9307 9228 9312
subst 9232 9273 9235 9304 9313
subst 9232 9235 9119 9271 9314
+ 9116 5463
+ 7463 5482
= 9317 9305
= 5482 1
* 7540 17
* 7540 117
= 9321 1
* 4068 17
+ 5602 9323
* 4068 117
+ 223 9325
= 9326 1
+ 17 9323
+ 117 9325
= 9329 118
= 9325 1
+ 5602 5602
+ 223 223
= 9333 1
+ 17 5602
+ 117 223
= 9336 118
spec 56 17 3102
refl 9335
law 9339
subst 9337 5602 17 9338 9340
+ 1 223
= 9333 9342
refl 9332
law 9344
subst 9343 5602 17 9338 9345
subst 9334 9335 9227 9341 9346
spec 6979 17 6985
subst 9331 9332 9227 9347 9348
refl 9328
law 9350
subst 9330 9323 9227 9349 9351
+ 1 9325
= 9326 9353
refl 9324
law 9355
subst 9354 5602 17 9338 9356
subst 9327 9328 9228 9352 9357
spec 7579 17 7580
subst 9322 9324 9228 9358 9359
= 5482 2542
refl 5463
law 9362
subst 9361 2164 7540 7654 9363
subst 9319 9320 9228 9360 9364
refl 9316
law 9366
subst 9318 5463 9228 9365 9367
+ 1 5482
= 9112 9369
= 2989 1
= 7544 1
= 7553 1
= 7555 133
spec 56 117 3102
refl 9336
law 9376
subst 9374 223 117 9375 9377
+ 1 2901
= 7553 9379
refl 9333
law 9381
subst 9380 223 117 9375 9382
subst 9373 9336 9116 9378 9383
spec 6979 117 6985
subst 9372 9333 9116 9384 9385
* 1 132
= 2989 9387
refl 8999
law 9389
subst 9388 221 4068 4089 9390
subst 9371 9325 9116 9386 9391
refl 9000
law 9393
subst 9370 8999 9116 9392 9394
subst 9226 9316 9229 9368 9395
subst 9226 9229 9119 9315 9396
refl 9001
law 9398
subst 9225 9000 9119 9397 9399
subst 9115 9120 9111 9224 9400
subst 9114 9001 9111 9401 9399
+ 9106 9106
+ 9106 9403
+ 9108 9404
+ 9159 9159
+ 9132 9132
+ 9132 9407
+ 9406 9408
= 9409 1
+ 9106 9107
+ 9106 9411
+ 9106 9412
+ 9107 9413
+ 9132 9159
+ 9132 9415
+ 9132 9416
+ 9159 9417
= 9418 1
+ 9107 9412
+ 9106 9420
+ 9159 9416
+ 9132 9422
= 9423 9134
= 9422 1
+ 9107 9411
+ 9106 9426
+ 9159 9415
+ 9132 9428
= 9429 9134
+ 9159 9134
+ 9132 9161
= 9431 9432
* 254 263
+ 9434 8
+ 9434 1
+ 5 9436
= 9435 9437
all 9438
spec 34 9107 3102
spec 9439 9106 9440
spec 9433 9107 9441
refl 9427
law 9443
subst 9430 9426 9109 9442 9444
spec 9433 9411 9441
subst 9425 9427 9110 9445 9446
refl 9421
law 9448
subst 9424 9420 9110 9447 9449
spec 9433 9412 9441
subst 9419 9421 9111 9450 9451
+ 9107 9404
+ 9107 9453
+ 9159 9408
+ 9159 9455
= 9456 9161
= 9455 1
+ 9107 9403
+ 9106 9459
+ 9159 9407
+ 9132 9461
= 9462 9134
= 9461 1
+ 9107 9106
+ 9106 9465
+ 9159 9132
+ 9132 9467
= 9468 9134
+ 1 9159
= 9161 9470
spec 15 9107 3102
spec 9471 9106 9472
refl 9466
law 9474
subst 9469 9465 9411 9473 9475
spec 9433 9106 9441
subst 9464 9466 9412 9476 9477
refl 9460
law 9479
subst 9463 9459 9412 9478 9480
spec 9433 9403 9441
subst 9458 9460 9413 9481 9482
refl 9454
law 9484
subst 9457 9453 9413 9483 9485
+ 9406 1
+ 9159 9161
= 9487 9488
+ 9434 5
+ 9490 1
= 9491 9435
all 9492
spec 23 9107 3102
spec 9493 9107 9494
spec 9489 9404 9495
subst 9410 9454 9414 9486 9496
subst 9410 9414 9111 9452 9497
+ 9108 9100
+ 9406 9103
= 9500 9487
= 9103 1
* 7540 9106
* 7540 9132
= 9504 1
* 51 9106
* 4068 9106
+ 9506 9507
* 51 9132
* 4068 9132
+ 9509 9510
= 9511 1
+ 9106 9507
+ 9132 9510
= 9514 9134
= 9510 1
+ 9506 9506
+ 9509 9509
= 9518 1
+ 9106 9506
+ 9132 9509
= 9521 9134
spec 56 9106 3102
refl 9520
law 9524
subst 9522 9506 9106 9523 9525
+ 1 9509
= 9518 9527
refl 9517
law 9529
subst 9528 9506 9106 9523 9530
subst 9519 9520 9403 9526 9531
spec 6979 9106 6985
subst 9516 9517 9403 9532 9533
refl 9513
law 9535
subst 9515 9507 9403 9534 9536
+ 1 9510
= 9511 9538
refl 9508
law 9540
subst 9539 9506 9106 9523 9541
subst 9512 9513 9404 9537 9542
spec 7579 9106 7580
subst 9505 9508 9404 9543 9544
* 7540 3079
* 7540 1708
= 9547 7577
refl 9546
law 9549
subst 9548 3079 9106 9192 9550
* 1 1708
= 9103 9552
refl 9100
law 9554
subst 9553 343 7540 7650 9555
subst 9502 9546 9503 9551 9556
subst 9502 9503 9404 9545 9557
refl 9499
law 9559
subst 9501 9100 9404 9558 9560
+ 1 9103
= 9104 9562
= 9102 1
* 4068 9107
* 4068 9159
= 9566 1
* 51 9107
+ 9568 9568
* 51 9159
+ 9570 9570
= 9571 1
+ 9107 9568
+ 9159 9570
= 9574 9161
spec 56 9107 3102
refl 9573
law 9577
subst 9575 9568 9107 9576 9578
+ 1 9570
= 9571 9580
refl 9569
law 9582
subst 9581 9568 9107 9576 9583
subst 9572 9573 9108 9579 9584
spec 6979 9107 6985
subst 9567 9569 9108 9585 9586
* 4068 3070
* 4068 683
= 9589 6977
refl 9588
law 9591
subst 9590 3070 9107 9166 9592
* 1 683
= 9102 9594
refl 9099
law 9596
subst 9595 221 4068 4089 9597
subst 9564 9588 9565 9593 9598
subst 9564 9565 9108 9587 9599
refl 9101
law 9601
subst 9563 9099 9108 9600 9602
subst 9105 9499 9405 9561 9603
subst 9105 9405 9111 9498 9604
subst 9105 9111 9001 9402 9605
* 221 2001
* 343 4710
+ 9607 9608
+ 9609 1436
= 5570 9610
imp 9611 89
all 9612
imp 9613 89
imp 9614 89
all 9615
imp 9616 89
* 343 132
+ 2979 9618
* 343 254
+ 4504 9620
= 9621 1
= 1 7196
subst 9623 2980 7202 7679 7676
+ 7187 9618
+ 7204 9620
= 9626 7306
= 9620 1
= 9620 7583
refl 9618
law 9630
subst 9629 343 7540 7650 9631
subst 9628 7541 7464 7582 9632
refl 9625
law 9634
subst 9627 9618 7464 9633 9635
+ 1 9620
= 9621 9637
refl 9619
law 9639
subst 9638 2979 7187 7674 9640
subst 9622 9625 7465 9636 9641
subst 9622 7465 7202 7535 9642
subst 9622 7202 2980 9624 9643
+ 668 1756
* 343 1321
+ 9646 1758
= 9645 9647
imp 9648 89
all 9649
imp 9650 89
imp 9651 89
all 9652
imp 9653 89
+ 7122 1756
* 221 1306
+ 9656 1758
= 9655 9657
imp 9658 89
all 9659
imp 9660 89
imp 9661 89
all 9662
imp 9663 89
+ 2637 1434
+ 9607 1436
= 9665 9666
imp 9667 89
all 9668
imp 9669 89
imp 9670 89
all 9671
imp 9672 89
+ 1307 1434
= 9674 1449
imp 9675 89
all 9676
imp 9677 89
imp 9678 89
all 9679
imp 9680 89
+ 2637 1307
+ 9682 1434
+ 9607 17
+ 9684 1436
= 9683 9685
imp 9686 89
all 9687
imp 9688 89
imp 9689 89
all 9690
imp 9691 89
imp 9681 9692
imp 9673 9693
+ 8978 2167
* 221 5045
+ 9696 2169
= 9695 9697
imp 9698 89
all 9699
imp 9700 89
imp 9701 89
all 9702
imp 9703 89
+ 8978 117
+ 9705 2167
+ 9696 17
+ 9707 2169
= 9706 9708
imp 9709 89
all 9710
imp 9711 89
imp 9712 89
all 9713
imp 9714 89
imp 5524 9715
imp 9704 9716
all 9717
+ 2206 1197
= 9719 7998
imp 9720 89
all 9721
imp 9722 89
imp 9723 89
all 9724
imp 9725 89
+ 2206 117
+ 9727 1197
= 9728 8008
imp 9729 89
all 9730
imp 9731 89
imp 9732 89
all 9733
imp 9734 89
imp 5552 9735
imp 9726 9736
all 9737
all 9738
spec 8050 2979 8051
spec 9739 9099 9740
spec 9718 9618 9741
spec 9694 9100 9742
+ 289 1756
+ 1306 1758
= 9744 9745
imp 9746 89
all 9747
imp 9748 89
imp 9749 89
all 9750
imp 9751 89
+ 263 1434
= 9753 1449
imp 9754 89
all 9755
imp 9756 89
imp 9757 89
all 9758
imp 9759 89
= 9665 9042
imp 9761 89
all 9762
imp 9763 89
imp 9764 89
all 9765
imp 9766 89
imp 9760 9767
imp 9032 9768
spec 9072 254 9094
spec 9769 3070 9770
mp 9023 9771 9097
+ 282 1756
+ 1321 1758
= 9773 9774
imp 9775 89
all 9776
imp 9777 89
imp 9778 89
all 9779
imp 9780 89
imp 9781 89
imp 9752 9782
= 256 4525
imp 9784 89
all 9785
imp 9786 89
+ 2980 4892
= 9788 4895
imp 9789 89
all 9790
imp 9791 89
imp 9792 89
all 9793
imp 9794 89
+ 2990 4892
= 9796 4905
imp 9797 89
all 9798
imp 9799 89
imp 9800 89
all 9801
imp 9802 89
imp 9803 89
imp 9795 9804
imp 9805 89
imp 9806 89
imp 4889 9807
imp 9808 89
imp 329 9809
imp 314 9810
imp 298 9811
imp 279 9812
imp 9787 9813
all 9814
all 9815
all 9816
all 9817
all 9818
s 1179
* 9820 117
s 9821
= 1237 9822
imp 9823 89
all 9824
imp 9825 89
* 1 9822
+ 9827 263
= 132 9828
imp 9829 89
all 9830
imp 9831 89
imp 9832 89
imp 9826 9833
imp 9834 89
* 9820 5
s 9836
= 1255 9837
imp 9838 89
all 9839
imp 9840 89
* 1 9837
+ 9842 289
= 17 9843
imp 9844 89
all 9845
imp 9846 89
imp 9847 89
imp 9841 9848
imp 9849 89
imp 9850 89
imp 9835 9851
imp 9852 89
imp 9853 89
imp 9819 9854
imp 9855 89
imp 9856 89
imp 253 9857
imp 9858 89
imp 9859 89
imp 237 9860
imp 9861 89
imp 9862 89
all 9863
imp 9864 89
imp 9865 89
all 9866
imp 9867 89
imp 9868 89
all 9869
imp 9870 89
imp 9871 89
all 9872
imp 9873 89
imp 1183 2861
all 9875
all 9876
= 3851 4774
imp 9878 89
all 9879
imp 9880 89
+ 4779 270
= 17 9882
imp 9883 89
all 9884
imp 9885 89
imp 9886 89
imp 9881 9887
imp 9888 89
imp 9889 89
imp 9877 9890
imp 9891 89
imp 9892 89
imp 2389 9893
imp 9894 89
imp 9895 89
all 9896
imp 9897 89
imp 9898 89
all 9899
imp 9900 89
imp 3604 2861
all 9902
all 9903
* 5778 5
s 9905
= 5620 9906
imp 9907 89
all 9908
imp 9909 89
* 1 9906
+ 9911 1988
= 17 9912
imp 9913 89
all 9914
imp 9915 89
imp 9916 89
imp 9910 9917
imp 9918 89
imp 9919 89
imp 9904 9920
imp 9921 89
imp 9922 89
imp 2389 9923
imp 9924 89
imp 9925 89
all 9926
imp 9927 89
imp 9928 89
all 9929
imp 9930 89
= 256 4606
imp 9932 89
all 9933
imp 9934 89
+ 2980 4973
= 9936 4976
imp 9937 89
all 9938
imp 9939 89
imp 9940 89
all 9941
imp 9942 89
+ 2990 4973
= 9944 4985
imp 9945 89
all 9946
imp 9947 89
imp 9948 89
all 9949
imp 9950 89
imp 9951 89
imp 9943 9952
imp 9953 89
imp 9954 89
imp 4971 9955
imp 9956 89
imp 329 9957
imp 314 9958
imp 298 9959
imp 279 9960
imp 9935 9961
all 9962
all 9963
all 9964
all 9965
all 9966
s 1196
* 9968 117
s 9969
= 3851 9970
imp 9971 89
all 9972
imp 9973 89
* 1 9970
+ 9975 270
= 132 9976
imp 9977 89
all 9978
imp 9979 89
imp 9980 89
imp 9974 9981
imp 9982 89
* 9968 5
s 9984
= 256 9985
imp 9986 89
all 9987
imp 9988 89
* 1 9985
+ 9990 254
= 17 9991
imp 9992 89
all 9993
imp 9994 89
imp 9995 89
imp 9989 9996
imp 9997 89
imp 9998 89
imp 9983 9999
imp 10000 89
imp 10001 89
imp 9967 10002
imp 10003 89
imp 10004 89
imp 253 10005
imp 10006 89
imp 10007 89
imp 237 10008
imp 10009 89
imp 10010 89
all 10011
imp 10012 89
imp 10013 89
all 10014
imp 10015 89
imp 10016 89
all 10017
imp 10018 89
imp 10019 89
all 10020
imp 10021 89
+ 2001 1436
= 9753 10023
imp 10024 89
all 10025
imp 10026 89
imp 10027 89
all 10028
imp 10029 89
+ 289 1434
* 270 17
+ 10032 1436
= 10031 10033
imp 10034 89
all 10035
imp 10036 89
imp 10037 89
all 10038
imp 10039 89
imp 10040 89
imp 10030 10041
imp 10042 89
imp 10022 10043
imp 8339 10044
imp 9931 10045
imp 3677 2861
all 10047
all 10048
= 5615 9837
imp 10050 89
all 10051
imp 10052 89
+ 9842 344
= 17 10054
imp 10055 89
all 10056
imp 10057 89
imp 10058 89
imp 10053 10059
imp 10060 89
imp 10061 89
imp 10049 10062
imp 10063 89
imp 10064 89
imp 2389 10065
imp 10066 89
imp 10067 89
all 10068
imp 10069 89
imp 10070 89
all 10071
imp 10072 89
= 256 4891
imp 10074 89
all 10075
imp 10076 89
+ 2980 5265
= 10078 5268
imp 10079 89
all 10080
imp 10081 89
imp 10082 89
all 10083
imp 10084 89
+ 2990 5265
= 10086 5277
imp 10087 89
all 10088
imp 10089 89
imp 10090 89
all 10091
imp 10092 89
imp 10093 89
imp 10085 10094
imp 10095 89
imp 10096 89
imp 5263 10097
imp 10098 89
imp 329 10099
imp 314 10100
imp 298 10101
imp 279 10102
imp 10077 10103
all 10104
all 10105
all 10106
all 10107
all 10108
s 3613
* 10110 117
s 10111
= 1347 10112
imp 10113 89
all 10114
imp 10115 89
* 1 10112
+ 10117 282
= 132 10118
imp 10119 89
all 10120
imp 10121 89
imp 10122 89
imp 10116 10123
imp 10124 89
* 10110 5
s 10126
= 256 10127
imp 10128 89
all 10129
imp 10130 89
* 1 10127
+ 10132 254
= 17 10133
imp 10134 89
all 10135
imp 10136 89
imp 10137 89
imp 10131 10138
imp 10139 89
imp 10140 89
imp 10125 10141
imp 10142 89
imp 10143 89
imp 10109 10144
imp 10145 89
imp 10146 89
imp 253 10147
imp 10148 89
imp 10149 89
imp 237 10150
imp 10151 89
imp 10152 89
all 10153
imp 10154 89
imp 10155 89
all 10156
imp 10157 89
imp 10158 89
all 10159
imp 10160 89
imp 10161 89
all 10162
imp 10163 89
+ 270 2167
* 1988 117
+ 10166 2169
= 10165 10167
imp 10168 89
all 10169
imp 10170 89
imp 10171 89
all 10172
imp 10173 89
+ 263 2167
* 1988 17
+ 10176 2169
= 10175 10177
imp 10178 89
all 10179
imp 10180 89
imp 10181 89
all 10182
imp 10183 89
imp 10184 89
imp 10174 10185
imp 10186 89
imp 10164 10187
imp 8469 10188
imp 10073 10189
all 10190
imp 4433 2861
all 10192
all 10193
= 5835 9985
imp 10195 89
all 10196
imp 10197 89
+ 9990 330
= 17 10199
imp 10200 89
all 10201
imp 10202 89
imp 10203 89
imp 10198 10204
imp 10205 89
imp 10206 89
imp 10194 10207
imp 10208 89
imp 10209 89
imp 2389 10210
imp 10211 89
imp 10212 89
all 10213
imp 10214 89
imp 10215 89
all 10216
imp 10217 89
= 256 4972
imp 10219 89
all 10220
imp 10221 89
+ 2980 5345
= 10223 5348
imp 10224 89
all 10225
imp 10226 89
imp 10227 89
all 10228
imp 10229 89
+ 2990 5345
= 10231 5357
imp 10232 89
all 10233
imp 10234 89
imp 10235 89
all 10236
imp 10237 89
imp 10238 89
imp 10230 10239
imp 10240 89
imp 10241 89
imp 5343 10242
imp 10243 89
imp 329 10244
imp 314 10245
imp 298 10246
imp 279 10247
imp 10222 10248
all 10249
all 10250
all 10251
all 10252
all 10253
s 3685
* 10255 117
s 10256
= 1347 10257
imp 10258 89
all 10259
imp 10260 89
* 1 10257
+ 10262 282
= 132 10263
imp 10264 89
all 10265
imp 10266 89
imp 10267 89
imp 10261 10268
imp 10269 89
* 10255 5
s 10271
= 256 10272
imp 10273 89
all 10274
imp 10275 89
* 1 10272
+ 10277 254
= 17 10278
imp 10279 89
all 10280
imp 10281 89
imp 10282 89
imp 10276 10283
imp 10284 89
imp 10285 89
imp 10270 10286
imp 10287 89
imp 10288 89
imp 10254 10289
imp 10290 89
imp 10291 89
imp 253 10292
imp 10293 89
imp 10294 89
imp 237 10295
imp 10296 89
imp 10297 89
all 10298
imp 10299 89
imp 10300 89
all 10301
imp 10302 89
imp 10303 89
all 10304
imp 10305 89
imp 10306 89
all 10307
imp 10308 89
+ 1988 1197
* 344 117
+ 10311 1199
= 10310 10312
imp 10313 89
all 10314
imp 10315 89
imp 10316 89
all 10317
imp 10318 89
* 344 17
+ 10320 1199
= 5537 10321
imp 10322 89
all 10323
imp 10324 89
imp 10325 89
all 10326
imp 10327 89
imp 10328 89
imp 10319 10329
imp 10330 89
imp 10309 10331
imp 8608 10332
imp 10218 10333
all 10334
all 10335
imp 4516 2861
all 10337
all 10338
= 8554 10127
imp 10340 89
all 10341
imp 10342 89
+ 10132 348
= 17 10344
imp 10345 89
all 10346
imp 10347 89
imp 10348 89
imp 10343 10349
imp 10350 89
imp 10351 89
imp 10339 10352
imp 10353 89
imp 10354 89
imp 2389 10355
imp 10356 89
imp 10357 89
all 10358
imp 10359 89
imp 10360 89
all 10361
imp 10362 89
= 256 5264
imp 10364 89
all 10365
imp 10366 89
+ 2980 6239
= 10368 6242
imp 10369 89
all 10370
imp 10371 89
imp 10372 89
all 10373
imp 10374 89
+ 2990 6239
= 10376 6251
imp 10377 89
all 10378
imp 10379 89
imp 10380 89
all 10381
imp 10382 89
imp 10383 89
imp 10375 10384
imp 10385 89
imp 10386 89
imp 6237 10387
imp 10388 89
imp 329 10389
imp 314 10390
imp 298 10391
imp 279 10392
imp 10367 10393
all 10394
all 10395
all 10396
all 10397
all 10398
s 4441
* 10400 117
s 10401
= 1347 10402
imp 10403 89
all 10404
imp 10405 89
* 1 10402
+ 10407 282
= 132 10408
imp 10409 89
all 10410
imp 10411 89
imp 10412 89
imp 10406 10413
imp 10414 89
* 10400 5
s 10416
= 256 10417
imp 10418 89
all 10419
imp 10420 89
* 1 10417
+ 10422 254
= 17 10423
imp 10424 89
all 10425
imp 10426 89
imp 10427 89
imp 10421 10428
imp 10429 89
imp 10430 89
imp 10415 10431
imp 10432 89
imp 10433 89
imp 10399 10434
imp 10435 89
imp 10436 89
imp 253 10437
imp 10438 89
imp 10439 89
imp 237 10440
imp 10441 89
imp 10442 89
all 10443
imp 10444 89
imp 10445 89
all 10446
imp 10447 89
imp 10448 89
all 10449
imp 10450 89
imp 10451 89
all 10452
imp 10453 89
* 330 117
+ 10455 3616
= 8020 10456
imp 10457 89
all 10458
imp 10459 89
imp 10460 89
all 10461
imp 10462 89
+ 132 3614
* 330 17
+ 10465 3616
= 10464 10466
imp 10467 89
all 10468
imp 10469 89
imp 10470 89
all 10471
imp 10472 89
imp 10473 89
imp 10463 10474
imp 10475 89
imp 10454 10476
imp 8749 10477
imp 10363 10478
all 10479
all 10480
all 10481
imp 4598 2861
all 10483
all 10484
= 1255 10272
imp 10486 89
all 10487
imp 10488 89
+ 10277 289
= 17 10490
imp 10491 89
all 10492
imp 10493 89
imp 10494 89
imp 10489 10495
imp 10496 89
imp 10497 89
imp 10485 10498
imp 10499 89
imp 10500 89
imp 2389 10501
imp 10502 89
imp 10503 89
all 10504
imp 10505 89
imp 10506 89
all 10507
imp 10508 89
* 221 5344
= 256 10510
imp 10511 89
all 10512
imp 10513 89
imp 10514 6466
all 10515
all 10516
all 10517
all 10518
all 10519
* 5092 117
s 10521
= 1237 10522
imp 10523 89
all 10524
imp 10525 89
* 1 10522
+ 10527 263
= 132 10528
imp 10529 89
all 10530
imp 10531 89
imp 10532 89
imp 10526 10533
imp 10534 89
* 5092 5
s 10536
= 1255 10537
imp 10538 89
all 10539
imp 10540 89
* 1 10537
+ 10542 289
= 17 10543
imp 10544 89
all 10545
imp 10546 89
imp 10547 89
imp 10541 10548
imp 10549 89
imp 10550 89
imp 10535 10551
imp 10552 89
imp 10553 89
imp 10520 10554
imp 10555 89
imp 10556 89
imp 253 10557
imp 10558 89
imp 10559 89
imp 237 10560
imp 10561 89
imp 10562 89
all 10563
imp 10564 89
imp 10565 89
all 10566
imp 10567 89
imp 10568 89
all 10569
imp 10570 89
imp 10571 89
all 10572
imp 10573 89
= 256 5344
imp 10575 89
all 10576
imp 10577 89
+ 2980 6437
= 10579 6440
imp 10580 89
all 10581
imp 10582 89
imp 10583 89
all 10584
imp 10585 89
+ 2990 6437
= 10587 6449
imp 10588 89
all 10589
imp 10590 89
imp 10591 89
all 10592
imp 10593 89
imp 10594 89
imp 10586 10595
imp 10596 89
imp 10597 89
imp 6435 10598
imp 10599 89
imp 329 10600
imp 314 10601
imp 298 10602
imp 279 10603
imp 10578 10604
all 10605
all 10606
all 10607
all 10608
all 10609
s 4525
* 10611 117
s 10612
= 1347 10613
imp 10614 89
all 10615
imp 10616 89
* 1 10613
+ 10618 282
= 132 10619
imp 10620 89
all 10621
imp 10622 89
imp 10623 89
imp 10617 10624
imp 10625 89
* 10611 5
s 10627
= 256 10628
imp 10629 89
all 10630
imp 10631 89
* 1 10628
+ 10633 254
= 17 10634
imp 10635 89
all 10636
imp 10637 89
imp 10638 89
imp 10632 10639
imp 10640 89
imp 10641 89
imp 10626 10642
imp 10643 89
imp 10644 89
imp 10610 10645
imp 10646 89
imp 10647 89
imp 253 10648
imp 10649 89
imp 10650 89
imp 237 10651
imp 10652 89
imp 10653 89
all 10654
imp 10655 89
imp 10656 89
all 10657
imp 10658 89
imp 10659 89
all 10660
imp 10661 89
imp 10662 89
all 10663
imp 10664 89
+ 254 3686
+ 3070 3688
= 10666 10667
imp 10668 89
all 10669
imp 10670 89
imp 10671 89
all 10672
imp 10673 89
+ 132 3686
+ 3079 3688
= 10675 10676
imp 10677 89
all 10678
imp 10679 89
imp 10680 89
all 10681
imp 10682 89
imp 10683 89
imp 10674 10684
imp 10685 89
imp 10665 10686
imp 10574 10687
imp 10509 10688
all 10689
all 10690
all 10691
all 10692
spec 10693 282 3102
spec 10482 254 10694
spec 10336 132 10695
spec 10191 117 10696
spec 10046 17 10697
mp 9901 10698 3102
mp 8275 10699 3102
mp 9874 10700 3102
mp 9752 3102 3102
intro 10702
intro 10703
mp 9783 10701 10704
intro 10705
dne 10706
mp 9752 9772 10707
mp 9664 9743 10708
+ 343 1756
+ 343 1758
= 10710 10711
imp 10712 89
all 10713
imp 10714 89
imp 10715 89
all 10716
imp 10717 89
+ 343 1434
+ 343 1436
= 10719 10720
imp 10721 89
all 10722
imp 10723 89
imp 10724 89
all 10725
imp 10726 89
= 10031 1449
imp 10728 89
all 10729
imp 10730 89
imp 10731 89
all 10732
imp 10733 89
* 343 17
+ 10735 1436
= 9674 10736
imp 10737 89
all 10738
imp 10739 89
imp 10740 89
all 10741
imp 10742 89
imp 10734 10743
imp 10727 10744
+ 343 2167
+ 343 2169
= 10746 10747
imp 10748 89
all 10749
imp 10750 89
imp 10751 89
all 10752
imp 10753 89
* 343 117
+ 10755 2167
+ 10735 2169
= 10756 10757
imp 10758 89
all 10759
imp 10760 89
imp 10761 89
all 10762
imp 10763 89
imp 5524 10764
imp 10754 10765
all 10766
+ 343 1197
= 10768 7998
imp 10769 89
all 10770
imp 10771 89
imp 10772 89
all 10773
imp 10774 89
+ 10755 1197
= 10776 8131
imp 10777 89
all 10778
imp 10779 89
imp 10780 89
all 10781
imp 10782 89
imp 5552 10783
imp 10775 10784
all 10785
all 10786
spec 8156 343 8157
spec 10787 343 10788
spec 10767 132 10789
spec 10745 3079 10790
spec 8168 343 8169
mp 10718 10791 10792
mp 9781 3102 3102
intro 10794
intro 10795
mp 9783 10701 10796
intro 10797
dne 10798
mp 9781 10793 10799
mp 9654 10709 10800
subst 9617 9619 2980 9644 10801
subst 9040 9101 9001 9606 10802
mp 9014 9098 10803
mp 8957 9005 10804
* 4504 263
* 7122 270
* 1 270
= 10807 10808
= 7122 1
* 282 221
= 1 330
refl 344
law 10813
subst 10812 344 10811 3102 10814
* 289 221
= 1 10816
= 10816 1
* 282 4068
* 289 4068
= 10820 1
* 282 51
+ 10822 10822
* 289 51
+ 10824 10824
= 10825 1
+ 282 10822
+ 289 10824
= 10828 7258
spec 53 282 3102
refl 10827
law 10831
subst 10829 10822 282 10830 10832
+ 1 10824
= 10825 10834
refl 10823
law 10836
subst 10835 10822 282 10830 10837
subst 10826 10827 7204 10833 10838
* 289 238
+ 10824 3458
= 10840 10841
spec 9182 51 9183
spec 10842 51 10843
subst 10821 10823 7204 10839 10844
= 10816 3458
refl 10811
law 10847
subst 10846 221 4068 4089 10848
subst 10818 10819 7204 10845 10849
subst 10817 10811 7204 10850 10848
* 4068 289
= 10852 1
+ 7908 7908
= 10854 1
+ 289 7908
= 10856 7258
spec 56 282 3102
refl 7391
law 10859
subst 10857 6192 282 10858 10860
+ 1 7908
= 10854 10862
refl 7388
law 10864
subst 10863 6192 282 10858 10865
subst 10855 7391 7204 10861 10866
spec 6979 282 6985
subst 10853 7388 7204 10867 10868
= 7122 9163
refl 4504
law 10871
subst 10870 221 4068 4089 10872
subst 10810 7665 7204 10869 10873
subst 10810 7204 10811 10851 10874
subst 10810 10811 344 10815 10875
refl 10806
law 10877
subst 10809 4504 344 10876 10878
* 8978 344
+ 10880 1436
= 5570 10881
imp 10882 89
all 10883
imp 10884 89
imp 10885 89
all 10886
imp 10887 89
* 4504 9000
* 7122 9112
= 10890 1
+ 9107 9108
+ 9107 10892
+ 9106 10893
+ 9106 10894
+ 9106 10895
+ 9106 10896
+ 9106 10897
+ 9106 10898
* 221 9113
= 1 10900
= 10900 1
* 4068 9111
+ 9132 9406
+ 9132 10904
+ 9132 10905
* 4068 10906
= 10907 1
+ 9111 9111
+ 10906 10906
= 10910 1
+ 9110 9111
+ 9106 10912
+ 10905 10906
+ 9132 10914
= 10915 9134
= 10914 1
+ 9109 9111
+ 9106 10918
+ 10904 10906
+ 9132 10920
= 10921 9134
= 10920 1
+ 9108 9111
+ 9106 10924
+ 9406 10906
+ 9132 10926
= 10927 9134
= 10926 1
+ 9106 10892
+ 9106 10930
+ 9106 10931
+ 9107 10932
+ 9159 9406
+ 9132 10934
+ 9132 10935
+ 9132 10936
+ 9159 10937
= 10938 1
+ 9107 10931
+ 9106 10940
+ 9159 10936
+ 9132 10942
= 10943 9134
= 10942 1
+ 9107 10930
+ 9106 10946
+ 9159 10935
+ 9132 10948
= 10949 9134
spec 9433 10892 9441
refl 10947
law 10952
subst 10950 10946 10894 10951 10953
spec 9433 10930 9441
subst 10945 10947 10895 10954 10955
refl 10941
law 10957
subst 10944 10940 10895 10956 10958
spec 9433 10931 9441
subst 10939 10941 10896 10959 10960
+ 9107 9111
+ 9107 10962
+ 9159 10906
+ 9159 10964
= 10965 9161
= 10964 1
+ 9107 9110
+ 9106 10968
+ 9159 10905
+ 9132 10970
= 10971 9134
= 10970 1
+ 9107 9109
+ 9106 10974
+ 9159 10904
+ 9132 10976
= 10977 9134
spec 9433 9108 9441
refl 10975
law 10980
subst 10978 10974 10930 10979 10981
spec 9433 9109 9441
subst 10973 10975 10931 10982 10983
refl 10969
law 10985
subst 10972 10968 10931 10984 10986
spec 9433 9110 9441
subst 10967 10969 10932 10987 10988
refl 10963
law 10990
subst 10966 10962 10932 10989 10991
spec 9489 9111 9495
subst 10929 10963 10933 10992 10993
subst 10929 10933 10896 10961 10994
refl 10925
law 10996
subst 10928 10924 10896 10995 10997
+ 10904 1
+ 9132 9487
= 10999 11000
* 132 263
+ 11002 5
+ 11003 1
+ 11002 8
= 11004 11005
all 11006
spec 23 9106 3102
spec 11007 9108 11008
spec 11001 9111 11009
subst 10923 10925 10897 10998 11010
refl 10919
law 11012
subst 10922 10918 10897 11011 11013
+ 10905 1
+ 9132 10999
= 11015 11016
spec 11007 9109 11008
spec 11017 9111 11018
subst 10917 10919 10898 11014 11019
refl 10913
law 11021
subst 10916 10912 10898 11020 11022
+ 10906 1
+ 9132 11015
= 11024 11025
spec 11007 9110 11008
spec 11026 9111 11027
subst 10911 10913 10899 11023 11028
* 51 9111
+ 11030 11030
* 51 10906
+ 11032 11032
= 11033 1
+ 9111 11030
+ 10906 11032
= 11036 11024
= 11032 1
* 51 9110
+ 9506 11039
* 51 10905
+ 9509 11041
= 11042 1
+ 9106 11039
+ 9132 11041
= 11045 9134
= 11041 1
* 51 9109
+ 9506 11048
* 51 10904
+ 9509 11050
= 11051 1
+ 9106 11048
+ 9132 11050
= 11054 9134
= 11050 1
* 51 9108
+ 9506 11057
* 51 9406
+ 9509 11059
= 11060 1
+ 9106 11057
+ 9132 11059
= 11063 9134
= 11059 1
* 51 9161
+ 9570 55
= 11066 11067
spec 7053 9107 7054
spec 11068 9107 11069
subst 11065 9569 9108 9585 11070
refl 11062
law 11072
subst 11064 11057 9108 11071 11073
+ 1 11059
= 11060 11075
refl 11058
law 11077
subst 11076 9506 9106 9523 11078
subst 11061 11062 9109 11074 11079
* 51 9134
+ 9509 55
= 11081 11082
spec 7053 9106 7054
spec 11083 9108 11084
subst 11056 11058 9109 11080 11085
refl 11053
law 11087
subst 11055 11048 9109 11086 11088
+ 1 11050
= 11051 11090
refl 11049
law 11092
subst 11091 9506 9106 9523 11093
subst 11052 11053 9110 11089 11094
spec 11083 9109 11084
subst 11047 11049 9110 11095 11096
refl 11044
law 11098
subst 11046 11039 9110 11097 11099
+ 1 11041
= 11042 11101
refl 11040
law 11103
subst 11102 9506 9106 9523 11104
subst 11043 11044 9111 11100 11105
spec 11083 9110 11084
subst 11038 11040 9111 11106 11107
refl 11035
law 11109
subst 11037 11030 9111 11108 11110
+ 1 11032
= 11033 11112
refl 11031
law 11114
subst 11113 11030 9111 11108 11115
subst 11034 11035 10909 11111 11116
spec 6979 9111 6985
subst 10908 11031 10909 11117 11118
subst 10908 10909 10899 11029 11119
* 4068 9001
* 4068 9113
= 11122 6977
refl 11121
law 11124
subst 11123 9001 9111 9401 11125
* 1 9113
= 10900 11127
refl 9002
law 11129
subst 11128 221 4068 4089 11130
subst 10902 11121 10903 11126 11131
subst 10902 10903 10899 11120 11132
subst 10901 9002 10899 11133 11130
* 7204 9119
+ 289 289
* 11136 9123
= 11137 1
+ 9120 9120
+ 9124 9124
= 11140 1
+ 9111 9120
+ 10906 9124
= 11143 11024
refl 11142
law 11145
subst 11144 9120 9111 9224 11146
+ 1 9124
= 11140 11148
refl 11139
law 11150
subst 11149 9120 9111 9224 11151
subst 11141 11142 10909 11147 11152
* 11136 1
+ 3458 3458
= 11154 11155
+ 263 5
* 11157 1
+ 673 59
= 11158 11159
all 11160
spec 80 282 3102
spec 11161 282 11162
spec 11156 9119 11163
subst 11138 11139 10909 11153 11164
subst 11138 10909 10899 11029 11165
* 7204 9000
* 11136 9112
= 11168 11154
refl 11167
law 11170
subst 11169 9000 9119 9397 11171
* 1 9112
= 10890 11173
refl 10889
law 11175
subst 11174 4504 7204 10874 11176
subst 10891 11167 11135 11172 11177
subst 10891 11135 10899 11166 11178
subst 10891 10899 9002 11134 11179
+ 2980 1756
+ 1988 1758
= 11181 11182
imp 11183 89
all 11184
imp 11185 89
imp 11186 89
all 11187
imp 11188 89
+ 2637 1756
+ 2637 1758
= 11190 11191
imp 11192 89
all 11193
imp 11194 89
imp 11195 89
all 11196
imp 11197 89
+ 8978 1434
+ 8978 1436
= 11199 11200
imp 11201 89
all 11202
imp 11203 89
imp 11204 89
all 11205
imp 11206 89
+ 7196 1434
= 11208 1449
imp 11209 89
all 11210
imp 11211 89
imp 11212 89
all 11213
imp 11214 89
* 8978 7196
+ 11216 1434
* 8978 17
+ 11218 1436
= 11217 11219
imp 11220 89
all 11221
imp 11222 89
imp 11223 89
all 11224
imp 11225 89
imp 11215 11226
imp 11207 11227
+ 2206 2167
+ 2206 2169
= 11229 11230
imp 11231 89
all 11232
imp 11233 89
imp 11234 89
all 11235
imp 11236 89
* 2206 117
+ 11238 2167
* 2206 17
+ 11240 2169
= 11239 11241
imp 11242 89
all 11243
imp 11244 89
imp 11245 89
all 11246
imp 11247 89
imp 5524 11248
imp 11237 11249
all 11250
* 221 344
+ 11252 1197
= 11253 7998
imp 11254 89
all 11255
imp 11256 89
imp 11257 89
all 11258
imp 11259 89
* 11252 117
+ 11261 1197
= 11262 8131
imp 11263 89
all 11264
imp 11265 89
imp 11266 89
all 11267
imp 11268 89
imp 5552 11269
imp 11260 11270
all 11271
all 11272
spec 8156 4504 8157
spec 11273 4504 11274
spec 11251 9000 11275
spec 11228 263 11276
spec 8168 4504 8169
mp 11198 11277 11278
+ 2990 1756
+ 270 1758
= 11280 11281
imp 11282 89
all 11283
imp 11284 89
imp 11285 89
all 11286
imp 11287 89
imp 11288 89
imp 11189 11289
= 3851 1174
imp 11291 89
all 11292
imp 11293 89
= 1237 1174
imp 11295 89
all 11296
imp 11297 89
imp 11298 89
imp 11294 11299
imp 11300 89
imp 11290 89
imp 11302 89
imp 11301 11303
= 256 10611
imp 11305 89
all 11306
imp 11307 89
imp 11308 9813
all 11309
all 11310
all 11311
all 11312
all 11313
s 9820
* 11315 117
s 11316
= 8554 11317
imp 11318 89
all 11319
imp 11320 89
* 1 11317
+ 11322 348
= 132 11323
imp 11324 89
all 11325
imp 11326 89
imp 11327 89
imp 11321 11328
imp 11329 89
* 11315 5
s 11331
= 5835 11332
imp 11333 89
all 11334
imp 11335 89
* 1 11332
+ 11337 330
= 17 11338
imp 11339 89
all 11340
imp 11341 89
imp 11342 89
imp 11336 11343
imp 11344 89
imp 11345 89
imp 11330 11346
imp 11347 89
imp 11348 89
imp 11314 11349
imp 11350 89
imp 11351 89
imp 253 11352
imp 11353 89
imp 11354 89
imp 237 11355
imp 11356 89
imp 11357 89
all 11358
imp 11359 89
imp 11360 89
all 11361
imp 11362 89
imp 11363 89
all 11364
imp 11365 89
imp 11366 89
all 11367
imp 11368 89
= 1237 9985
imp 11370 89
all 11371
imp 11372 89
+ 9990 263
= 17 11374
imp 11375 89
all 11376
imp 11377 89
imp 11378 89
imp 11373 11379
imp 11380 89
imp 11381 89
imp 9983 11382
imp 11383 89
imp 11384 89
imp 9967 11385
imp 11386 89
imp 11387 89
imp 253 11388
imp 11389 89
imp 11390 89
imp 237 11391
imp 11392 89
imp 11393 89
all 11394
imp 11395 89
imp 11396 89
all 11397
imp 11398 89
imp 11399 89
all 11400
imp 11401 89
imp 11402 89
all 11403
imp 11404 89
s 4606
= 256 11406
imp 11407 89
all 11408
imp 11409 89
imp 11410 9961
all 11411
all 11412
all 11413
all 11414
all 11415
s 9968
* 11417 117
s 11418
= 5659 11419
imp 11420 89
all 11421
imp 11422 89
* 1 11419
+ 11424 1174
= 132 11425
imp 11426 89
all 11427
imp 11428 89
imp 11429 89
imp 11423 11430
imp 11431 89
* 11417 5
s 11433
= 256 11434
imp 11435 89
all 11436
imp 11437 89
* 1 11434
+ 11439 254
= 17 11440
imp 11441 89
all 11442
imp 11443 89
imp 11444 89
imp 11438 11445
imp 11446 89
imp 11447 89
imp 11432 11448
imp 11449 89
imp 11450 89
imp 11416 11451
imp 11452 89
imp 11453 89
imp 253 11454
imp 11455 89
imp 11456 89
imp 237 11457
imp 11458 89
imp 11459 89
all 11460
imp 11461 89
imp 11462 89
all 11463
imp 11464 89
imp 11465 89
all 11466
imp 11467 89
imp 11468 89
all 11469
imp 11470 89
= 5620 1418
imp 11472 89
all 11473
imp 11474 89
imp 11475 1427
imp 11476 89
+ 344 1436
= 11208 11478
imp 11479 89
all 11480
imp 11481 89
imp 11482 89
all 11483
imp 11484 89
+ 6192 2979
+ 11486 1434
= 11487 1449
imp 11488 89
all 11489
imp 11490 89
imp 11491 89
all 11492
imp 11493 89
imp 11494 89
imp 11485 11495
imp 11496 89
imp 11497 89
imp 11477 11498
imp 11499 89
imp 11471 11500
imp 11405 11501
= 5620 10112
imp 11503 89
all 11504
imp 11505 89
+ 10117 1988
= 132 11507
imp 11508 89
all 11509
imp 11510 89
imp 11511 89
imp 11506 11512
imp 11513 89
= 3851 10127
imp 11515 89
all 11516
imp 11517 89
+ 10132 270
= 17 11519
imp 11520 89
all 11521
imp 11522 89
imp 11523 89
imp 11518 11524
imp 11525 89
imp 11526 89
imp 11514 11527
imp 11528 89
imp 11529 89
imp 10109 11530
imp 11531 89
imp 11532 89
imp 253 11533
imp 11534 89
imp 11535 89
imp 237 11536
imp 11537 89
imp 11538 89
all 11539
imp 11540 89
imp 11541 89
all 11542
imp 11543 89
imp 11544 89
all 11545
imp 11546 89
imp 11547 89
all 11548
imp 11549 89
s 4891
= 256 11551
imp 11552 89
all 11553
imp 11554 89
imp 11555 10103
all 11556
all 11557
all 11558
all 11559
all 11560
s 10110
* 11562 117
s 11563
= 1347 11564
imp 11565 89
all 11566
imp 11567 89
* 1 11564
+ 11569 282
= 132 11570
imp 11571 89
all 11572
imp 11573 89
imp 11574 89
imp 11568 11575
imp 11576 89
* 11562 5
s 11578
= 256 11579
imp 11580 89
all 11581
imp 11582 89
* 1 11579
+ 11584 254
= 17 11585
imp 11586 89
all 11587
imp 11588 89
imp 11589 89
imp 11583 11590
imp 11591 89
imp 11592 89
imp 11577 11593
imp 11594 89
imp 11595 89
imp 11561 11596
imp 11597 89
imp 11598 89
imp 253 11599
imp 11600 89
imp 11601 89
imp 237 11602
imp 11603 89
imp 11604 89
all 11605
imp 11606 89
imp 11607 89
all 11608
imp 11609 89
imp 11610 89
all 11611
imp 11612 89
imp 11613 89
all 11614
imp 11615 89
+ 7124 2167
= 11617 2170
imp 11618 89
all 11619
imp 11620 89
imp 11621 89
all 11622
imp 11623 89
+ 7908 4504
+ 11625 2167
= 11626 2182
imp 11627 89
all 11628
imp 11629 89
imp 11630 89
all 11631
imp 11632 89
imp 11633 89
imp 11624 11634
imp 11635 89
imp 11636 89
imp 2162 11637
imp 11638 89
imp 11616 11639
imp 11550 11640
all 11641
= 5615 10257
imp 11643 89
all 11644
imp 11645 89
+ 10262 344
= 132 11647
imp 11648 89
all 11649
imp 11650 89
imp 11651 89
imp 11646 11652
imp 11653 89
imp 11654 10498
imp 11655 89
imp 11656 89
imp 10254 11657
imp 11658 89
imp 11659 89
imp 253 11660
imp 11661 89
imp 11662 89
imp 237 11663
imp 11664 89
imp 11665 89
all 11666
imp 11667 89
imp 11668 89
all 11669
imp 11670 89
imp 11671 89
all 11672
imp 11673 89
imp 11674 89
all 11675
imp 11676 89
s 4972
= 256 11678
imp 11679 89
all 11680
imp 11681 89
imp 11682 10248
all 11683
all 11684
all 11685
all 11686
all 11687
s 10255
* 11689 117
s 11690
= 1347 11691
imp 11692 89
all 11693
imp 11694 89
* 1 11691
+ 11696 282
= 132 11697
imp 11698 89
all 11699
imp 11700 89
imp 11701 89
imp 11695 11702
imp 11703 89
* 11689 5
s 11705
= 256 11706
imp 11707 89
all 11708
imp 11709 89
* 1 11706
+ 11711 254
= 17 11712
imp 11713 89
all 11714
imp 11715 89
imp 11716 89
imp 11710 11717
imp 11718 89
imp 11719 89
imp 11704 11720
imp 11721 89
imp 11722 89
imp 11688 11723
imp 11724 89
imp 11725 89
imp 253 11726
imp 11727 89
imp 11728 89
imp 237 11729
imp 11730 89
imp 11731 89
all 11732
imp 11733 89
imp 11734 89
all 11735
imp 11736 89
imp 11737 89
all 11738
imp 11739 89
imp 11740 89
all 11741
imp 11742 89
+ 2637 2165
+ 11744 1197
= 11745 1200
imp 11746 89
all 11747
imp 11748 89
imp 11749 89
all 11750
imp 11751 89
+ 7905 2989
+ 11753 1197
= 11754 1212
imp 11755 89
all 11756
imp 11757 89
imp 11758 89
all 11759
imp 11760 89
imp 11761 89
imp 11752 11762
imp 11763 89
imp 11764 89
imp 1190 11765
imp 11766 89
imp 11743 11767
imp 11677 11768
all 11769
all 11770
= 1237 10402
imp 11772 89
all 11773
imp 11774 89
+ 10407 263
= 132 11776
imp 11777 89
all 11778
imp 11779 89
imp 11780 89
imp 11775 11781
imp 11782 89
= 1255 10417
imp 11784 89
all 11785
imp 11786 89
+ 10422 289
= 17 11788
imp 11789 89
all 11790
imp 11791 89
imp 11792 89
imp 11787 11793
imp 11794 89
imp 11795 89
imp 11783 11796
imp 11797 89
imp 11798 89
imp 10399 11799
imp 11800 89
imp 11801 89
imp 253 11802
imp 11803 89
imp 11804 89
imp 237 11805
imp 11806 89
imp 11807 89
all 11808
imp 11809 89
imp 11810 89
all 11811
imp 11812 89
imp 11813 89
all 11814
imp 11815 89
imp 11816 89
all 11817
imp 11818 89
s 5264
= 256 11820
imp 11821 89
all 11822
imp 11823 89
imp 11824 10393
all 11825
all 11826
all 11827
all 11828
all 11829
s 10400
* 11831 117
s 11832
= 1347 11833
imp 11834 89
all 11835
imp 11836 89
* 1 11833
+ 11838 282
= 132 11839
imp 11840 89
all 11841
imp 11842 89
imp 11843 89
imp 11837 11844
imp 11845 89
* 11831 5
s 11847
= 256 11848
imp 11849 89
all 11850
imp 11851 89
* 1 11848
+ 11853 254
= 17 11854
imp 11855 89
all 11856
imp 11857 89
imp 11858 89
imp 11852 11859
imp 11860 89
imp 11861 89
imp 11846 11862
imp 11863 89
imp 11864 89
imp 11830 11865
imp 11866 89
imp 11867 89
imp 253 11868
imp 11869 89
imp 11870 89
imp 237 11871
imp 11872 89
imp 11873 89
all 11874
imp 11875 89
imp 11876 89
all 11877
imp 11878 89
imp 11879 89
all 11880
imp 11881 89
imp 11882 89
all 11883
imp 11884 89
+ 2980 3614
= 11886 3617
imp 11887 89
all 11888
imp 11889 89
imp 11890 89
all 11891
imp 11892 89
+ 2990 3614
= 11894 3627
imp 11895 89
all 11896
imp 11897 89
imp 11898 89
all 11899
imp 11900 89
imp 11901 89
imp 11893 11902
imp 11903 89
imp 11904 89
imp 3611 11905
imp 11906 89
imp 11885 11907
imp 11819 11908
all 11909
all 11910
all 11911
imp 1178 10604
all 11913
all 11914
all 11915
all 11916
all 11917
imp 11918 1274
imp 11919 89
imp 11920 89
imp 253 11921
imp 11922 89
imp 11923 89
imp 237 11924
imp 11925 89
imp 11926 89
all 11927
imp 11928 89
imp 11929 89
all 11930
imp 11931 89
imp 11932 89
all 11933
imp 11934 89
imp 11935 89
all 11936
imp 11937 89
imp 1339 10604
all 11939
all 11940
all 11941
all 11942
all 11943
imp 11944 1382
imp 11945 89
imp 11946 89
imp 253 11947
imp 11948 89
imp 11949 89
imp 237 11950
imp 11951 89
imp 11952 89
all 11953
imp 11954 89
imp 11955 89
all 11956
imp 11957 89
imp 11958 89
all 11959
imp 11960 89
imp 11961 89
all 11962
imp 11963 89
+ 2980 3686
= 11965 3689
imp 11966 89
all 11967
imp 11968 89
imp 11969 89
all 11970
imp 11971 89
+ 2990 3686
= 11973 3698
imp 11974 89
all 11975
imp 11976 89
imp 11977 89
all 11978
imp 11979 89
imp 11980 89
imp 11972 11981
imp 11982 89
imp 11983 89
imp 3684 11984
imp 11985 89
imp 11964 11986
imp 11938 11987
all 11988
all 11989
all 11990
all 11991
+ 2979 1194
+ 11993 6540
= 11994 6543
imp 11995 89
all 11996
imp 11997 89
imp 11998 89
all 11999
imp 12000 89
+ 1208 2989
+ 12002 6540
= 12003 6553
imp 12004 89
all 12005
imp 12006 89
imp 12007 89
all 12008
imp 12009 89
imp 12010 89
imp 12001 12011
imp 12012 89
imp 12013 89
imp 6537 12014
imp 12015 89
imp 329 12016
imp 314 12017
imp 298 12018
imp 279 12019
imp 1178 12020
all 12021
all 12022
all 12023
all 12024
all 12025
imp 12026 1274
imp 12027 89
imp 12028 89
imp 253 12029
imp 12030 89
imp 12031 89
imp 237 12032
imp 12033 89
imp 12034 89
all 12035
imp 12036 89
imp 12037 89
all 12038
imp 12039 89
imp 12040 89
all 12041
imp 12042 89
imp 12043 89
all 12044
imp 12045 89
imp 1339 12020
all 12047
all 12048
all 12049
all 12050
all 12051
imp 12052 1382
imp 12053 89
imp 12054 89
imp 253 12055
imp 12056 89
imp 12057 89
imp 237 12058
imp 12059 89
imp 12060 89
all 12061
imp 12062 89
imp 12063 89
all 12064
imp 12065 89
imp 12066 89
all 12067
imp 12068 89
imp 12069 89
all 12070
imp 12071 89
+ 2979 1308
+ 12073 4442
= 12074 4445
imp 12075 89
all 12076
imp 12077 89
imp 12078 89
all 12079
imp 12080 89
+ 667 2989
+ 12082 4442
= 12083 4454
imp 12084 89
all 12085
imp 12086 89
imp 12087 89
all 12088
imp 12089 89
imp 12090 89
imp 12081 12091
imp 12092 89
imp 12093 89
imp 4440 12094
imp 12095 89
imp 12072 12096
imp 12046 12097
all 12098
all 12099
all 12100
all 12101
all 12102
spec 6777 221 6778
spec 12103 51 12104
spec 11992 330 12105
spec 11912 117 12106
spec 11771 17 12107
spec 11642 263 12108
spec 11502 289 12109
mp 9874 12110 3102
mp 11369 12111 3102
mp 11302 3102 3102
intro 12113
intro 12114
mp 11304 12112 12115
intro 12116
dne 12117
mp 11189 3102 3102
intro 12119
intro 12120
mp 11290 12118 12121
intro 12122
dne 12123
mp 11189 11279 12124
subst 10888 10889 9002 11180 12125
subst 8975 10806 5069 10879 12126
mp 8949 10805 12127
mp 7133 8939 12128
mp 5472 7121 12129
mp 5449 3102 12130
= 5604 5452
imp 12132 89
all 12133
imp 12134 89
imp 12135 89
all 12136
imp 12137 89
+ 5603 1758
= 5450 12139
imp 12140 89
all 12141
imp 12142 89
imp 12143 89
all 12144
imp 12145 89
+ 330 1434
+ 5850 1436
= 12147 12148
imp 12149 89
all 12150
imp 12151 89
imp 12152 89
all 12153
imp 12154 89
= 12147 1449
imp 12156 89
all 12157
imp 12158 89
imp 12159 89
all 12160
imp 12161 89
imp 5858 12162
imp 12155 12163
+ 348 2167
= 12165 2170
imp 12166 89
all 12167
imp 12168 89
imp 12169 89
all 12170
imp 12171 89
= 12165 2182
imp 12173 89
all 12174
imp 12175 89
imp 12176 89
all 12177
imp 12178 89
imp 5524 12179
imp 12172 12180
all 12181
spec 5563 270 5564
spec 12182 7051 12183
spec 12164 5079 12184
= 5570 12148
imp 12186 89
all 12187
imp 12188 89
imp 12189 89
all 12190
imp 12191 89
imp 5858 12192
spec 5598 7051 5599
spec 12193 270 12194
mp 5612 3102 3102
intro 12196
intro 12197
mp 5614 7111 12198
intro 12199
dne 12200
mp 5612 12195 12201
mp 12146 12185 12202
* 221 11625
+ 12204 1756
= 12205 5452
imp 12206 89
all 12207
imp 12208 89
imp 12209 89
all 12210
imp 12211 89
+ 12204 1758
= 5604 12213
imp 12214 89
all 12215
imp 12216 89
imp 12217 89
all 12218
imp 12219 89
+ 7905 7122
* 221 12221
+ 12222 1436
= 5851 12223
imp 12224 89
all 12225
imp 12226 89
imp 12227 89
all 12228
imp 12229 89
+ 12222 1434
= 12231 1449
imp 12232 89
all 12233
imp 12234 89
imp 12235 89
all 12236
imp 12237 89
imp 12238 5858
imp 12230 12239
= 2903 2170
imp 12241 89
all 12242
imp 12243 89
imp 12244 89
all 12245
imp 12246 89
imp 5524 2910
imp 12247 12248
all 12249
* 221 2990
spec 5563 7051 5564
spec 12250 12251 12252
spec 12240 5079 12253
* 51 2902
+ 7177 12255
* 51 7183
+ 7182 12257
= 12258 1
+ 132 7202
* 221 11486
= 1 12261
= 12261 1
* 4068 7469
* 4068 7473
= 12265 1
+ 7469 7469
+ 7473 7473
= 12268 1
+ 7468 7469
+ 132 12270
+ 7472 7473
+ 254 12272
= 12273 7217
= 12272 1
spec 7713 7469 7714
subst 12275 7478 7202 7496 12276
refl 12271
law 12278
subst 12274 12270 7202 12277 12279
spec 7722 7469 7723
subst 12269 12271 12260 12280 12281
+ 7845 7845
+ 7847 7847
= 12284 1
+ 7469 7845
+ 7473 7847
= 12287 7720
refl 12286
law 12289
subst 12288 7845 7469 7869 12290
= 12284 7873
refl 12283
law 12293
subst 12292 7845 7469 7869 12294
subst 12285 12286 12267 12291 12295
spec 6979 7469 6985
subst 12266 12283 12267 12296 12297
subst 12266 12267 12260 12282 12298
* 4068 2990
* 4068 11486
= 12301 6977
= 11486 1
+ 254 2989
+ 282 2979
= 12305 7254
= 2979 1
= 2979 7583
refl 2989
law 12309
subst 12308 221 4068 4089 12310
subst 12307 7544 7463 7567 12311
refl 12304
law 12313
subst 12306 2989 7463 12312 12314
+ 1 2979
= 11486 12316
refl 2990
law 12318
subst 12317 2178 254 7393 12319
subst 12303 12304 7505 12315 12320
subst 12303 7505 7469 7524 12321
refl 12300
law 12323
subst 12302 2990 7469 12322 12324
* 1 11486
= 12261 12326
refl 12251
law 12328
subst 12327 221 4068 4089 12329
subst 12263 12300 12264 12325 12330
subst 12263 12264 12260 12299 12331
subst 12262 12251 12260 12332 12329
+ 7470 7468
+ 7474 7472
= 12335 1
+ 7469 7468
+ 132 12337
+ 7473 7472
+ 254 12339
= 12340 7217
= 12339 1
+ 132 7758
+ 254 7759
= 12344 7217
refl 12343
law 12346
subst 12345 7758 7201 7762 12347
spec 7722 7468 7723
subst 12342 12343 7202 12348 12349
refl 12338
law 12351
subst 12341 12337 7202 12350 12352
spec 7731 7468 7732
subst 12336 12338 12260 12353 12354
+ 7470 12255
+ 7474 12257
= 12357 7729
= 12257 1
= 12257 55
refl 12255
law 12361
subst 12360 2902 7468 7825 12362
subst 12359 7747 7468 7785 12363
refl 12356
law 12365
subst 12358 12255 7468 12364 12366
+ 1 12257
= 12258 12368
refl 12256
law 12370
subst 12369 7177 7470 7898 12371
subst 12259 12356 12334 12367 12372
subst 12259 12334 12260 12355 12373
subst 12259 12260 12251 12333 12374
* 51 7909
+ 7907 12376
+ 12377 1436
= 5570 12378
imp 12379 89
all 12380
imp 12381 89
imp 12382 89
all 12383
imp 12384 89
refl 7051
law 12386
+ 5602 1756
* 51 7921
+ 12389 1758
= 12388 12390
imp 12391 89
all 12392
imp 12393 89
imp 12394 89
all 12395
imp 12396 89
+ 223 1434
= 12398 1449
imp 12399 89
all 12400
imp 12401 89
imp 12402 89
all 12403
imp 12404 89
= 5851 7960
imp 12406 89
all 12407
imp 12408 89
imp 12409 89
all 12410
imp 12411 89
imp 12405 12412
imp 7950 12413
spec 7996 55 8053
spec 12414 12255 12415
mp 7941 12416 8823
= 12398 8091
imp 12418 89
all 12419
imp 12420 89
imp 12421 89
all 12422
imp 12423 89
imp 8859 12424
imp 8082 12425
spec 8121 1 8159
spec 12426 2902 12427
mp 8073 12428 8170
mp 8833 12429 8934
mp 12397 12417 12430
subst 12385 7051 7051 12387 12431
subst 5858 12256 12251 12375 12432
mp 12220 12254 12433
* 263 2990
* 221 12435
+ 12436 1756
= 12437 5452
imp 12438 89
all 12439
imp 12440 89
imp 12441 89
all 12442
imp 12443 89
+ 12436 1758
= 12205 12445
imp 12446 89
all 12447
imp 12448 89
imp 12449 89
all 12450
imp 12451 89
* 270 11486
* 221 12453
+ 12454 1436
= 12231 12455
imp 12456 89
all 12457
imp 12458 89
imp 12459 89
all 12460
imp 12461 89
+ 12454 1434
= 12463 1449
imp 12464 89
all 12465
imp 12466 89
imp 12467 89
all 12468
imp 12469 89
imp 12470 12238
imp 12462 12471
+ 7971 2637
* 221 12473
+ 12474 2167
= 12475 2170
imp 12476 89
all 12477
imp 12478 89
imp 12479 89
all 12480
imp 12481 89
= 12475 2182
imp 12483 89
all 12484
imp 12485 89
imp 12486 89
all 12487
imp 12488 89
imp 5524 12489
imp 12482 12490
all 12491
+ 223 9041
* 282 12493
* 221 12494
spec 5563 12251 5564
spec 12492 12495 12496
spec 12472 5079 12497
+ 11625 1756
+ 12435 1758
= 12499 12500
imp 12501 89
all 12502
imp 12503 89
imp 12504 89
all 12505
imp 12506 89
+ 12221 1434
= 12508 1449
imp 12509 89
all 12510
imp 12511 89
imp 12512 89
all 12513
imp 12514 89
= 12231 9042
imp 12516 89
all 12517
imp 12518 89
imp 12519 89
all 12520
imp 12521 89
imp 12515 12522
imp 9032 12523
spec 9072 2990 9094
spec 12524 12494 12525
mp 9023 12526 9097
* 51 3070
* 221 3079
+ 12528 12529
* 51 683
* 221 1708
+ 12531 12532
= 12533 1
+ 2901 8999
* 289 12535
= 1 12536
= 12536 1
* 282 9233
* 289 9237
= 12540 1
* 282 1897
+ 3079 12542
* 289 9236
+ 1708 12544
= 12545 1
+ 9106 12542
+ 9132 12544
= 12548 9134
= 12544 1
+ 3079 3070
+ 1708 683
= 12552 1
+ 9106 3070
+ 9132 683
= 12555 9134
refl 12554
law 12557
subst 12556 3070 9107 9166 12558
= 12552 9170
refl 12551
law 12561
subst 12560 3079 9106 9192 12562
subst 12553 12554 9411 12559 12563
spec 9199 117 9200
subst 12550 12551 9411 12564 12565
refl 12547
law 12567
subst 12549 12542 9411 12566 12568
+ 1 12544
= 12545 12570
refl 12543
law 12572
subst 12571 3079 9106 9192 12573
subst 12546 12547 9412 12569 12574
spec 9199 1897 9200
subst 12541 12543 9412 12575 12576
= 12536 3458
= 12535 1
+ 117 9041
+ 132 8999
= 12581 133
= 8999 1
= 8999 2542
refl 9041
law 12585
subst 12584 221 4068 4089 12586
subst 12583 9323 9227 9349 12587
refl 12580
law 12589
subst 12582 9041 9227 12588 12590
+ 1 8999
= 12535 12592
refl 12493
law 12594
subst 12593 223 117 9375 12595
subst 12579 12580 9278 12591 12596
subst 12579 9278 9233 9296 12597
refl 12494
law 12599
subst 12578 12493 9233 12598 12600
subst 12538 12539 9412 12577 12601
subst 12537 12494 9412 12602 12600
+ 9107 12529
+ 9159 12532
= 12605 9161
= 12532 1
* 4068 3079
* 4068 1708
= 12609 6977
refl 12608
law 12611
subst 12610 3079 9106 9192 12612
= 12532 9552
refl 12529
law 12615
subst 12614 221 4068 4089 12616
subst 12607 12608 9507 12613 12617
subst 12607 9507 9403 9534 12618
refl 12604
law 12620
subst 12606 12529 9403 12619 12621
+ 1 12532
= 12533 12623
= 12531 1
= 12531 55
refl 12528
law 12627
subst 12626 3070 9107 9166 12628
subst 12625 9568 9107 9576 12629
refl 12530
law 12631
subst 12624 12528 9107 12630 12632
subst 12534 12604 9459 12622 12633
subst 12534 9459 9412 9478 12634
subst 12534 9412 12494 12603 12635
* 51 2001
* 221 4710
+ 12637 12638
+ 12639 1436
= 5570 12640
imp 12641 89
all 12642
imp 12643 89
imp 12644 89
all 12645
imp 12646 89
+ 4504 1756
* 221 1321
+ 12649 1758
= 12648 12650
imp 12651 89
all 12652
imp 12653 89
imp 12654 89
all 12655
imp 12656 89
+ 7908 1756
* 51 1306
+ 12659 1758
= 12658 12660
imp 12661 89
all 12662
imp 12663 89
imp 12664 89
all 12665
imp 12666 89
+ 7905 1434
+ 12637 1436
= 12668 12669
imp 12670 89
all 12671
imp 12672 89
imp 12673 89
all 12674
imp 12675 89
+ 7122 1434
= 12677 1449
imp 12678 89
all 12679
imp 12680 89
imp 12681 89
all 12682
imp 12683 89
+ 12637 17
+ 12685 1436
= 12508 12686
imp 12687 89
all 12688
imp 12689 89
imp 12690 89
all 12691
imp 12692 89
imp 12684 12693
imp 12676 12694
+ 7971 2167
* 51 5045
+ 12697 2169
= 12696 12698
imp 12699 89
all 12700
imp 12701 89
imp 12702 89
all 12703
imp 12704 89
+ 7971 117
+ 12706 2167
+ 12697 17
+ 12708 2169
= 12707 12709
imp 12710 89
all 12711
imp 12712 89
imp 12713 89
all 12714
imp 12715 89
imp 5524 12716
imp 12705 12717
all 12718
+ 8657 1197
= 12720 7998
imp 12721 89
all 12722
imp 12723 89
imp 12724 89
all 12725
imp 12726 89
+ 8657 117
+ 12728 1197
= 12729 8008
imp 12730 89
all 12731
imp 12732 89
imp 12733 89
all 12734
imp 12735 89
imp 5552 12736
imp 12727 12737
all 12738
all 12739
spec 8050 2178 8051
spec 12740 12528 12741
spec 12719 2989 12742
spec 12695 12529 12743
= 12668 8091
imp 12745 89
all 12746
imp 12747 89
imp 12748 89
all 12749
imp 12750 89
imp 9760 12751
imp 8082 12752
spec 8121 254 8159
spec 12753 3070 12754
mp 8073 12755 8170
mp 9752 12756 10707
mp 12667 12744 12757
= 12677 9042
imp 12759 89
all 12760
imp 12761 89
imp 12762 89
all 12763
imp 12764 89
imp 10734 12765
imp 9032 12766
spec 9072 132 9094
spec 12767 3079 12768
mp 9023 12769 9097
mp 9781 12770 10799
mp 12657 12758 12771
subst 12647 2990 2990 12319 12772
subst 12515 12530 12494 12636 12773
mp 12507 12527 12774
mp 12452 12498 12775
* 4504 289
* 7122 263
* 1 263
= 12778 12779
refl 12777
law 12781
subst 12780 4504 344 10876 12782
* 8978 1988
+ 12784 1436
= 5570 12785
imp 12786 89
all 12787
imp 12788 89
imp 12789 89
all 12790
imp 12791 89
* 4504 12493
* 7122 12535
= 12794 1
+ 9106 9111
* 221 12536
= 1 12797
= 12797 1
* 4068 9412
* 4068 9416
= 12801 1
+ 9412 9412
+ 9416 9416
= 12804 1
+ 9411 9412
+ 9106 12806
+ 9415 9416
+ 9132 12808
= 12809 9134
= 12808 1
+ 9415 1
= 12812 9432
spec 11007 9107 11008
spec 12813 9412 12814
subst 12811 9421 9111 9450 12815
refl 12807
law 12817
subst 12810 12806 9111 12816 12818
+ 9416 1
+ 9132 12812
= 12820 12821
spec 11007 9411 11008
spec 12822 9412 12823
subst 12805 12807 12796 12819 12824
* 51 9412
+ 12826 12826
* 51 9416
+ 12828 12828
= 12829 1
+ 9412 12826
+ 9416 12828
= 12832 12820
= 12828 1
* 51 9411
+ 9506 12835
* 51 9415
+ 9509 12837
= 12838 1
+ 9106 12835
+ 9132 12837
= 12841 9134
= 12837 1
+ 9506 9568
+ 9509 9570
= 12845 1
+ 9106 9568
+ 9132 9570
= 12848 9134
refl 12847
law 12850
subst 12849 9568 9107 9576 12851
= 12845 9580
refl 12844
law 12854
subst 12853 9506 9106 9523 12855
subst 12846 12847 9411 12852 12856
spec 11083 9107 11084
subst 12843 12844 9411 12857 12858
refl 12840
law 12860
subst 12842 12835 9411 12859 12861
+ 1 12837
= 12838 12863
refl 12836
law 12865
subst 12864 9506 9106 9523 12866
subst 12839 12840 9412 12862 12867
spec 11083 9411 11084
subst 12834 12836 9412 12868 12869
refl 12831
law 12871
subst 12833 12826 9412 12870 12872
+ 1 12828
= 12829 12874
refl 12827
law 12876
subst 12875 12826 9412 12870 12877
subst 12830 12831 12803 12873 12878
spec 6979 9412 6985
subst 12802 12827 12803 12879 12880
subst 12802 12803 12796 12825 12881
* 4068 12494
* 4068 12536
= 12884 6977
refl 12883
law 12886
subst 12885 12494 9412 12602 12887
* 1 12536
= 12797 12889
refl 12495
law 12891
subst 12890 221 4068 4089 12892
subst 12799 12883 12800 12888 12893
subst 12799 12800 12796 12882 12894
subst 12798 12495 12796 12895 12892
* 7204 9233
* 11136 9237
= 12898 1
+ 12539 12539
+ 12540 12540
= 12901 1
+ 9412 12539
+ 9416 12540
= 12904 12820
refl 12903
law 12906
subst 12905 12539 9412 12577 12907
+ 1 12540
= 12901 12909
refl 12900
law 12911
subst 12910 12539 9412 12577 12912
subst 12902 12903 12803 12908 12913
spec 11156 9233 11163
subst 12899 12900 12803 12914 12915
subst 12899 12803 12796 12825 12916
* 7204 12493
* 11136 12535
= 12919 11154
refl 12918
law 12921
subst 12920 12493 9233 12598 12922
* 1 12535
= 12794 12924
refl 12793
law 12926
subst 12925 4504 7204 10874 12927
subst 12795 12918 12897 12923 12928
subst 12795 12897 12796 12917 12929
subst 12795 12796 12495 12896 12930
* 8978 11486
+ 12932 1434
= 12933 11219
imp 12934 89
all 12935
imp 12936 89
imp 12937 89
all 12938
imp 12939 89
imp 11494 12940
imp 11207 12941
spec 11251 12493 11275
spec 12942 289 12943
mp 11198 12944 11278
mp 11288 3102 3102
intro 12946
intro 12947
mp 11290 12118 12948
intro 12949
dne 12950
mp 11288 12945 12951
subst 12792 12793 12495 12931 12952
subst 12470 12777 5079 12783 12953
mp 12444 12776 12954
mp 12212 12434 12955
mp 12138 12203 12956
mp 5459 12131 12957
intro 12958
mp 5462 3102 12959
intro 12960
gen 12961
mp 5187 3102 12962
intro 12963
dne 12964
mp 5439 3102 12965
intro 12966
gen 12967
mp 5190 5414 12968
intro 12969
dne 12970
mp 5090 3102 12971
intro 12972
gen 12973
mp 4813 3102 12974
intro 12975
dne 12976
mp 5067 3102 12977
intro 12978
gen 12979
mp 4816 5042 12980
intro 12981
dne 12982
mp 4721 3102 12983
intro 12984
gen 12985
mp 4426 3102 12986
intro 12987
dne 12988
mp 4697 3102 12989
intro 12990
gen 12991
mp 4429 4676 12992
intro 12993
dne 12994
intro 12995
mp 4201 3102 3102
intro 12997
intro 12998
mp 4203 3102 12999
intro 13000
dne 13001
mp 4201 12996 13002
intro 13003
mp 4199 3102 3102
intro 13005
intro 13006
mp 4203 3102 13007
intro 13008
dne 13009
mp 4199 13004 13010
intro 13011
mp 4204 13012 3102
mp 4333 3102 13013
intro 13014
gen 13015
mp 4206 4312 13016
intro 13017
dne 13018
intro 13019
intro 13020
intro 13021
gen 13022
gen 13023
gen 13024
gen 13025
gen 13026
intro 13027
gen 13028
mp 3284 4168 13029
intro 13030
gen 13031
mp 3101 3106 13032
intro 13033
+ 9285 2100
= 13035 2827
imp 13036 89
all 13037
imp 13038 89
imp 13039 89
all 13040
imp 13041 89
+ 9285 2102
= 2826 13043
imp 13044 89
all 13045
imp 13046 89
imp 13047 89
all 13048
imp 13049 89
+ 282 132
+ 13051 3456
+ 7511 3458
= 13052 13053
imp 13054 89
all 13055
imp 13056 89
imp 13057 89
all 13058
imp 13059 89
+ 7511 3456
+ 17 3458
= 13061 13062
imp 13063 89
all 13064
imp 13065 89
imp 13066 89
all 13067
imp 13068 89
= 13052 13062
imp 13070 89
all 13071
imp 13072 89
imp 13073 89
all 13074
imp 13075 89
imp 13069 13076
imp 13060 13077
+ 289 254
+ 13079 671
= 13080 674
imp 13081 89
all 13082
imp 13083 89
imp 13084 89
all 13085
imp 13086 89
= 2328 686
imp 13088 89
all 13089
imp 13090 89
imp 13091 89
all 13092
imp 13093 89
= 13080 686
imp 13095 89
all 13096
imp 13097 89
imp 13098 89
all 13099
imp 13100 89
imp 13094 13101
imp 13087 13102
all 13103
+ 132 1310
= 13105 1313
imp 13106 89
all 13107
imp 13108 89
imp 13109 89
all 13110
imp 13111 89
+ 117 1310
= 13113 1324
imp 13114 89
all 13115
imp 13116 89
imp 13117 89
all 13118
imp 13119 89
= 13105 1324
imp 13121 89
all 13122
imp 13123 89
imp 13124 89
all 13125
imp 13126 89
imp 13120 13127
imp 13112 13128
all 13129
all 13130
spec 1569 132 3102
spec 13131 140 13132
spec 13104 18 13133
spec 13078 25 13134
+ 282 3456
+ 254 3458
= 13136 13137
imp 13138 89
all 13139
imp 13140 89
imp 13141 89
all 13142
imp 13143 89
+ 282 17
+ 13145 3456
+ 254 17
+ 13147 3458
= 13146 13148
imp 13149 89
all 13150
imp 13151 89
imp 13152 89
all 13153
imp 13154 89
imp 13144 13155
+ 289 671
= 13157 674
imp 13158 89
all 13159
imp 13160 89
imp 13161 89
all 13162
imp 13163 89
+ 289 17
+ 13165 671
+ 1919 673
= 13166 13167
imp 13168 89
all 13169
imp 13170 89
imp 13171 89
all 13172
imp 13173 89
imp 13164 13174
all 13175
+ 138 1310
+ 1919 1312
= 13177 13178
imp 13179 89
all 13180
imp 13181 89
imp 13182 89
all 13183
imp 13184 89
imp 13112 13185
all 13186
all 13187
spec 2823 132 3102
spec 13188 117 13189
spec 13176 17 13190
spec 13156 5 13191
mp 2110 13192 3102
mp 13050 13135 13193
+ 117 3458
= 3467 13195
imp 13196 89
all 13197
imp 13198 89
imp 13199 89
all 13200
imp 13201 89
+ 1895 3456
+ 1897 3458
= 13203 13204
imp 13205 89
all 13206
imp 13207 89
imp 13208 89
all 13209
imp 13210 89
imp 13202 13211
= 2349 674
imp 13213 89
all 13214
imp 13215 89
imp 13216 89
all 13217
imp 13218 89
+ 17 254
+ 13220 671
+ 1897 673
= 13221 13222
imp 13223 89
all 13224
imp 13225 89
imp 13226 89
all 13227
imp 13228 89
imp 13219 13229
all 13230
+ 1895 1310
+ 1897 1312
= 13232 13233
imp 13234 89
all 13235
imp 13236 89
imp 13237 89
all 13238
imp 13239 89
imp 13112 13240
all 13241
all 13242
spec 1914 132 3102
spec 13243 5 13244
spec 13231 1 13245
spec 13212 17 13246
mp 2119 13247 3102
mp 13042 13194 13248
intro 13249
intro 13250
gen 13251
gen 13252
gen 13253
gen 13254
gen 13255
mp 2841 13034 13256
intro 13257
+ 2825 3079
= 13259 13043
imp 13260 89
all 13261
imp 13262 89
spec 13058 5 3102
spec 13261 1 3102
= 13259 1
+ 1539 17
+ 254 3079
+ 13268 117
= 13269 1
+ 1541 17
+ 132 2100
+ 13272 117
= 13273 1
+ 7583 1897
= 1 13035
= 13035 1
+ 1897 7583
+ 9236 2394
= 13279 1
+ 7583 117
+ 17 13281
+ 2394 1
+ 117 13283
+ 2394 118
= 13284 13285
+ 132 8
+ 5 133
= 13287 13288
all 13289
spec 34 17 3102
spec 13290 7583 13291
spec 13286 117 13292
+ 117 7583
+ 17 13294
+ 132 2394
+ 117 13296
= 13297 118
spec 9289 7583 9290
refl 13295
law 13300
subst 13298 13294 13281 13299 13301
+ 9236 1
= 13303 9253
+ 132 5
+ 13305 1
= 13306 13287
all 13307
spec 23 17 3102
spec 13308 117 13309
spec 13304 7583 13310
subst 13280 13295 13282 13302 13311
subst 13280 13282 13275 13293 13312
+ 9236 2100
= 13314 13303
= 2102 7669
spec 66 254 3102
spec 13316 1 13317
refl 1898
law 13319
subst 13315 1540 7583 13318 13320
+ 1 2100
= 13035 13322
refl 2812
law 13324
subst 13323 1919 1897 9291 13325
subst 13277 1898 13278 13321 13326
subst 13277 13278 13275 13313 13327
subst 13276 2812 13275 13328 13325
+ 13281 17
+ 2394 132
+ 13331 117
= 13332 1
+ 7583 1919
+ 2394 9285
= 13335 13283
refl 13334
law 13337
subst 13336 1919 1897 9291 13338
+ 13331 1
+ 2394 133
= 13340 13341
* 17 289
+ 13343 5
+ 13344 1
+ 13343 8
= 13345 13346
all 13347
spec 23 7583 3102
spec 13348 117 13349
spec 13342 17 13350
subst 13333 13334 13275 13339 13351
+ 1 117
= 13273 13353
= 13272 1
= 13272 133
refl 1541
law 13357
subst 13356 1540 7583 13318 13358
subst 13355 13294 13281 13299 13359
refl 13271
law 13361
subst 13354 1541 13281 13360 13362
subst 13274 13330 13275 13352 13363
subst 13274 13275 2812 13329 13364
= 13269 13353
refl 13267
law 13367
subst 13366 1539 1541 3102 13368
subst 13270 13271 2812 13365 13369
* 5 254
+ 13371 1895
= 1 13269
+ 13371 132
+ 13374 17
+ 9106 254
+ 13376 117
= 13377 1
+ 13371 138
+ 9106 2825
+ 9106 1
= 13380 13381
+ 1 254
= 7217 13383
spec 15 132 3102
spec 13384 17 13385
refl 13379
law 13387
subst 13382 138 1895 13386 13388
+ 13376 1
+ 9106 7217
= 13390 13391
+ 9132 5
+ 13393 1
+ 9132 8
= 13394 13395
all 13396
spec 23 13371 3102
spec 13397 132 13398
spec 13392 17 13399
subst 13378 13379 13372 13389 13400
= 13268 1
+ 132 13371
spec 13384 13371 13385
= 13268 7217
spec 13316 5 13317
refl 1539
law 13407
subst 13405 1538 13371 13406 13408
subst 13402 13403 13374 13404 13409
subst 13366 1539 13374 13410 13368
subst 13270 13375 13372 13401 13411
subst 13373 13267 13372 13412 13368
+ 1895 13371
+ 117 254
+ 13415 9106
= 13416 1
+ 17 13374
+ 117 13381
+ 9106 118
= 13419 13420
spec 13290 13371 13291
spec 13421 132 13422
+ 17 13403
+ 254 9106
+ 117 13425
= 13426 118
refl 13424
law 13428
subst 13427 13403 13374 13404 13429
+ 13415 1
+ 117 7217
= 13431 13432
spec 13308 132 13309
spec 13433 13371 13434
subst 13417 13424 13418 13430 13435
subst 13417 13418 13372 13423 13436
+ 13415 3079
= 13438 13431
refl 1896
law 13440
subst 13439 1538 13371 13406 13441
+ 1 3079
= 13259 13443
refl 2811
law 13445
subst 13444 138 1895 13386 13446
subst 13266 1896 13414 13442 13447
subst 13266 13414 13372 13437 13448
subst 13266 13372 13267 13413 13449
subst 13266 13267 2812 13370 13450
mp 2813 13265 13451
intro 13452
mp 13263 13264 13453
intro 13454
mp 13060 3102 13455
intro 13456
gen 13457
mp 1544 3102 13458
intro 13459
dne 13460
mp 13050 3102 13461
intro 13462
gen 13463
mp 1547 3102 13464
intro 13465
dne 13466
intro 13467
gen 13468
gen 13469
gen 13470
gen 13471
mp 2824 13258 13472
intro 13473
imp 2261 89
all 13475
imp 13476 89
imp 13477 89
all 13478
+ 2166 1197
= 13480 1200
imp 13481 89
all 13482
imp 13483 89
imp 13484 89
all 13485
imp 13486 89
+ 2180 1197
= 13488 1212
imp 13489 89
all 13490
imp 13491 89
imp 13492 89
all 13493
imp 13494 89
imp 13495 89
imp 13487 13496
imp 13497 89
imp 13498 89
imp 1190 13499
imp 13500 89
imp 329 13501
imp 314 13502
imp 298 13503
imp 279 13504
imp 1417 13505
all 13506
all 13507
all 13508
all 13509
all 13510
imp 13511 1506
imp 13512 89
imp 13513 89
imp 253 13514
imp 13515 89
imp 13516 89
imp 237 13517
imp 13518 89
imp 13519 89
all 13520
imp 13521 89
imp 13522 89
all 13523
imp 13524 89
imp 13525 89
all 13526
imp 13527 89
imp 13528 89
all 13529
imp 13530 89
imp 13531 89
all 13532
imp 13533 89
imp 13534 89
all 13535
imp 13536 89
= 238 282
imp 13538 89
all 13539
imp 13540 89
+ 2163 1432
+ 13542 3614
= 13543 3617
imp 13544 89
all 13545
imp 13546 89
imp 13547 89
all 13548
imp 13549 89
+ 1445 2179
+ 13551 3614
= 13552 3627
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
imp 3611 13563
imp 13564 89
imp 329 13565
imp 314 13566
imp 298 13567
imp 279 13568
imp 1417 13569
all 13570
all 13571
all 13572
all 13573
all 13574
imp 13575 1506
imp 13576 89
imp 13577 89
imp 253 13578
imp 13579 89
imp 13580 89
imp 237 13581
imp 13582 89
imp 13583 89
all 13584
imp 13585 89
imp 13586 89
all 13587
imp 13588 89
imp 13589 89
all 13590
imp 13591 89
imp 13592 89
all 13593
imp 13594 89
imp 13595 89
all 13596
imp 13597 89
imp 13598 89
all 13599
imp 13600 89
all 13601
imp 13541 13602
= 238 289
imp 13604 89
all 13605
imp 13606 89
+ 1433 3686
= 13608 3689
imp 13609 89
all 13610
imp 13611 89
imp 13612 89
all 13613
imp 13614 89
+ 1447 3686
= 13616 3698
imp 13617 89
all 13618
imp 13619 89
imp 13620 89
all 13621
imp 13622 89
imp 13623 89
imp 13615 13624
imp 13625 89
imp 13626 89
imp 3684 13627
imp 13628 89
imp 329 13629
imp 314 13630
imp 298 13631
imp 279 13632
imp 1417 13633
all 13634
all 13635
all 13636
all 13637
all 13638
imp 13639 1506
imp 13640 89
imp 13641 89
imp 253 13642
imp 13643 89
imp 13644 89
imp 237 13645
imp 13646 89
imp 13647 89
all 13648
imp 13649 89
imp 13650 89
all 13651
imp 13652 89
imp 13653 89
all 13654
imp 13655 89
imp 13656 89
all 13657
imp 13658 89
imp 13659 89
all 13660
imp 13661 89
imp 13662 89
all 13663
imp 13664 89
all 13665
imp 13607 13666
all 13667
spec 1536 132 3102
spec 13668 0 13669
spec 13603 51 13670
mp 655 13671 3102
spec 13537 8999 13672
+ 0 3458
= 3467 13674
imp 13675 89
all 13676
imp 13677 89
imp 13678 89
all 13679
imp 13680 89
+ 117 3456
= 13682 13137
imp 13683 89
all 13684
imp 13685 89
imp 13686 89
all 13687
imp 13688 89
imp 13689 89
imp 13681 13690
imp 13691 89
* 221 1192
= 256 13693
imp 13694 89
all 13695
imp 13696 89
imp 13697 13505
all 13698
all 13699
all 13700
all 13701
all 13702
s 11252
* 13704 117
s 13705
= 1255 13706
imp 13707 89
all 13708
imp 13709 89
* 1 13706
+ 13711 289
= 132 13712
imp 13713 89
all 13714
imp 13715 89
imp 13716 89
imp 13710 13717
imp 13718 89
* 13704 5
s 13720
= 256 13721
imp 13722 89
all 13723
imp 13724 89
* 1 13721
+ 13726 254
= 17 13727
imp 13728 89
all 13729
imp 13730 89
imp 13731 89
imp 13725 13732
imp 13733 89
imp 13734 89
imp 13719 13735
imp 13736 89
imp 13737 89
imp 13703 13738
imp 13739 89
imp 13740 89
imp 253 13741
imp 13742 89
imp 13743 89
imp 237 13744
imp 13745 89
imp 13746 89
all 13747
imp 13748 89
imp 13749 89
all 13750
imp 13751 89
imp 13752 89
all 13753
imp 13754 89
imp 13755 89
all 13756
imp 13757 89
s 13693
= 256 13759
imp 13760 89
all 13761
imp 13762 89
imp 13763 13505
all 13764
all 13765
all 13766
all 13767
all 13768
s 13704
* 13770 117
s 13771
= 3851 13772
imp 13773 89
all 13774
imp 13775 89
* 1 13772
+ 13777 270
= 132 13778
imp 13779 89
all 13780
imp 13781 89
imp 13782 89
imp 13776 13783
imp 13784 89
* 13770 5
s 13786
= 1237 13787
imp 13788 89
all 13789
imp 13790 89
* 1 13787
+ 13792 263
= 17 13793
imp 13794 89
all 13795
imp 13796 89
imp 13797 89
imp 13791 13798
imp 13799 89
imp 13800 89
imp 13785 13801
imp 13802 89
imp 13803 89
imp 13769 13804
imp 13805 89
imp 13806 89
imp 253 13807
imp 13808 89
imp 13809 89
imp 237 13810
imp 13811 89
imp 13812 89
all 13813
imp 13814 89
imp 13815 89
all 13816
imp 13817 89
imp 13818 89
all 13819
imp 13820 89
imp 13821 89
all 13822
imp 13823 89
+ 289 1312
= 13105 13825
imp 13826 89
all 13827
imp 13828 89
imp 13829 89
all 13830
imp 13831 89
+ 17 1310
+ 0 1312
= 13833 13834
imp 13835 89
all 13836
imp 13837 89
imp 13838 89
all 13839
imp 13840 89
imp 13841 89
imp 13832 13842
imp 13843 89
= 4313 13834
imp 13845 89
all 13846
imp 13847 89
imp 13848 89
all 13849
imp 13850 89
= 4322 13825
imp 13852 89
all 13853
imp 13854 89
imp 13855 89
all 13856
imp 13857 89
imp 13858 89
imp 13851 13859
imp 13860 89
imp 13844 13861
imp 13824 13862
imp 13758 13863
= 256 5129
imp 13865 89
all 13866
imp 13867 89
+ 2166 3614
= 13869 3617
imp 13870 89
all 13871
imp 13872 89
imp 13873 89
all 13874
imp 13875 89
+ 2180 3614
= 13877 3627
imp 13878 89
all 13879
imp 13880 89
imp 13881 89
all 13882
imp 13883 89
imp 13884 89
imp 13876 13885
imp 13886 89
imp 13887 89
imp 3611 13888
imp 13889 89
imp 329 13890
imp 314 13891
imp 298 13892
imp 279 13893
imp 13868 13894
all 13895
all 13896
all 13897
all 13898
all 13899
* 6526 117
s 13901
= 1347 13902
imp 13903 89
all 13904
imp 13905 89
* 1 13902
+ 13907 282
= 132 13908
imp 13909 89
all 13910
imp 13911 89
imp 13912 89
imp 13906 13913
imp 13914 89
* 6526 5
s 13916
= 256 13917
imp 13918 89
all 13919
imp 13920 89
* 1 13917
+ 13922 254
= 17 13923
imp 13924 89
all 13925
imp 13926 89
imp 13927 89
imp 13921 13928
imp 13929 89
imp 13930 89
imp 13915 13931
imp 13932 89
imp 13933 89
imp 13900 13934
imp 13935 89
imp 13936 89
imp 253 13937
imp 13938 89
imp 13939 89
imp 237 13940
imp 13941 89
imp 13942 89
all 13943
imp 13944 89
imp 13945 89
all 13946
imp 13947 89
imp 13948 89
all 13949
imp 13950 89
imp 13951 89
all 13952
imp 13953 89
= 256 5130
imp 13955 89
all 13956
imp 13957 89
imp 13958 13894
all 13959
all 13960
all 13961
all 13962
all 13963
* 6842 117
s 13965
= 5620 13966
imp 13967 89
all 13968
imp 13969 89
* 1 13966
+ 13971 1988
= 132 13972
imp 13973 89
all 13974
imp 13975 89
imp 13976 89
imp 13970 13977
imp 13978 89
* 6842 5
s 13980
= 3851 13981
imp 13982 89
all 13983
imp 13984 89
* 1 13981
+ 13986 270
= 17 13987
imp 13988 89
all 13989
imp 13990 89
imp 13991 89
imp 13985 13992
imp 13993 89
imp 13994 89
imp 13979 13995
imp 13996 89
imp 13997 89
imp 13964 13998
imp 13999 89
imp 14000 89
imp 253 14001
imp 14002 89
imp 14003 89
imp 237 14004
imp 14005 89
imp 14006 89
all 14007
imp 14008 89
imp 14009 89
all 14010
imp 14011 89
imp 14012 89
all 14013
imp 14014 89
imp 14015 89
all 14016
imp 14017 89
+ 117 1989
+ 263 1991
= 14019 14020
imp 14021 89
all 14022
imp 14023 89
imp 14024 89
all 14025
imp 14026 89
+ 17 1989
+ 0 1991
= 14028 14029
imp 14030 89
all 14031
imp 14032 89
imp 14033 89
all 14034
imp 14035 89
imp 14036 89
imp 14027 14037
imp 14038 89
= 4677 14029
imp 14040 89
all 14041
imp 14042 89
imp 14043 89
all 14044
imp 14045 89
= 4686 14020
imp 14047 89
all 14048
imp 14049 89
imp 14050 89
all 14051
imp 14052 89
imp 14053 89
imp 14046 14054
imp 14055 89
imp 14039 14056
imp 14018 14057
imp 13954 14058
all 14059
+ 2166 3686
= 14061 3689
imp 14062 89
all 14063
imp 14064 89
imp 14065 89
all 14066
imp 14067 89
+ 2180 3686
= 14069 3698
imp 14070 89
all 14071
imp 14072 89
imp 14073 89
all 14074
imp 14075 89
imp 14076 89
imp 14068 14077
imp 14078 89
imp 14079 89
imp 3684 14080
imp 14081 89
imp 329 14082
imp 314 14083
imp 298 14084
imp 279 14085
imp 4338 14086
all 14087
all 14088
all 14089
all 14090
all 14091
imp 14092 4404
imp 14093 89
imp 14094 89
imp 253 14095
imp 14096 89
imp 14097 89
imp 237 14098
imp 14099 89
imp 14100 89
all 14101
imp 14102 89
imp 14103 89
all 14104
imp 14105 89
imp 14106 89
all 14107
imp 14108 89
imp 14109 89
all 14110
imp 14111 89
= 256 5711
imp 14113 89
all 14114
imp 14115 89
imp 14116 14086
all 14117
all 14118
all 14119
all 14120
all 14121
* 6849 117
s 14123
= 5615 14124
imp 14125 89
all 14126
imp 14127 89
* 1 14124
+ 14129 344
= 132 14130
imp 14131 89
all 14132
imp 14133 89
imp 14134 89
imp 14128 14135
imp 14136 89
* 6849 5
s 14138
= 1255 14139
imp 14140 89
all 14141
imp 14142 89
* 1 14139
+ 14144 289
= 17 14145
imp 14146 89
all 14147
imp 14148 89
imp 14149 89
imp 14143 14150
imp 14151 89
imp 14152 89
imp 14137 14153
imp 14154 89
imp 14155 89
imp 14122 14156
imp 14157 89
imp 14158 89
imp 253 14159
imp 14160 89
imp 14161 89
imp 237 14162
imp 14163 89
imp 14164 89
all 14165
imp 14166 89
imp 14167 89
all 14168
imp 14169 89
imp 14170 89
all 14171
imp 14172 89
imp 14173 89
all 14174
imp 14175 89
+ 117 4698
+ 270 4700
= 14177 14178
imp 14179 89
all 14180
imp 14181 89
imp 14182 89
all 14183
imp 14184 89
+ 17 4698
+ 0 4700
= 14186 14187
imp 14188 89
all 14189
imp 14190 89
imp 14191 89
all 14192
imp 14193 89
imp 14194 89
imp 14185 14195
imp 14196 89
= 4699 14187
imp 14198 89
all 14199
imp 14200 89
imp 14201 89
all 14202
imp 14203 89
+ 132 4698
= 14205 14178
imp 14206 89
all 14207
imp 14208 89
imp 14209 89
all 14210
imp 14211 89
imp 14212 89
imp 14204 14213
imp 14214 89
imp 14197 14215
imp 14176 14216
imp 14112 14217
all 14218
all 14219
= 256 5905
imp 14221 89
all 14222
imp 14223 89
+ 2166 4442
= 14225 4445
imp 14226 89
all 14227
imp 14228 89
imp 14229 89
all 14230
imp 14231 89
+ 2180 4442
= 14233 4454
imp 14234 89
all 14235
imp 14236 89
imp 14237 89
all 14238
imp 14239 89
imp 14240 89
imp 14232 14241
imp 14242 89
imp 14243 89
imp 4440 14244
imp 14245 89
imp 329 14246
imp 314 14247
imp 298 14248
imp 279 14249
imp 14224 14250
all 14251
all 14252
all 14253
all 14254
all 14255
* 221 1174
s 14257
* 14258 117
s 14259
= 1347 14260
imp 14261 89
all 14262
imp 14263 89
* 1 14260
+ 14265 282
= 132 14266
imp 14267 89
all 14268
imp 14269 89
imp 14270 89
imp 14264 14271
imp 14272 89
* 14258 5
s 14274
= 256 14275
imp 14276 89
all 14277
imp 14278 89
* 1 14275
+ 14280 254
= 17 14281
imp 14282 89
all 14283
imp 14284 89
imp 14285 89
imp 14279 14286
imp 14287 89
imp 14288 89
imp 14273 14289
imp 14290 89
imp 14291 89
imp 14256 14292
imp 14293 89
imp 14294 89
imp 253 14295
imp 14296 89
imp 14297 89
imp 237 14298
imp 14299 89
imp 14300 89
all 14301
imp 14302 89
imp 14303 89
all 14304
imp 14305 89
imp 14306 89
all 14307
imp 14308 89
imp 14309 89
all 14310
imp 14311 89
= 256 5906
imp 14313 89
all 14314
imp 14315 89
imp 14316 14250
all 14317
all 14318
all 14319
all 14320
all 14321
s 14258
* 14323 117
s 14324
= 1237 14325
imp 14326 89
all 14327
imp 14328 89
* 1 14325
+ 14330 263
= 132 14331
imp 14332 89
all 14333
imp 14334 89
imp 14335 89
imp 14329 14336
imp 14337 89
* 14323 5
s 14339
= 1255 14340
imp 14341 89
all 14342
imp 14343 89
* 1 14340
+ 14345 289
= 17 14346
imp 14347 89
all 14348
imp 14349 89
imp 14350 89
imp 14344 14351
imp 14352 89
imp 14353 89
imp 14338 14354
imp 14355 89
imp 14356 89
imp 14322 14357
imp 14358 89
imp 14359 89
imp 253 14360
imp 14361 89
imp 14362 89
imp 237 14363
imp 14364 89
imp 14365 89
all 14366
imp 14367 89
imp 14368 89
all 14369
imp 14370 89
imp 14371 89
all 14372
imp 14373 89
imp 14374 89
all 14375
imp 14376 89
+ 117 5043
+ 1988 5046
= 14378 14379
imp 14380 89
all 14381
imp 14382 89
imp 14383 89
all 14384
imp 14385 89
+ 17 5043
+ 0 5046
= 14387 14388
imp 14389 89
all 14390
imp 14391 89
imp 14392 89
all 14393
imp 14394 89
imp 14395 89
imp 14386 14396
imp 14397 89
+ 254 5043
= 14399 14388
imp 14400 89
all 14401
imp 14402 89
imp 14403 89
all 14404
imp 14405 89
+ 132 5043
= 14407 14379
imp 14408 89
all 14409
imp 14410 89
imp 14411 89
all 14412
imp 14413 89
imp 14414 89
imp 14406 14415
imp 14416 89
imp 14398 14417
imp 14377 14418
imp 14312 14419
all 14420
all 14421
all 14422
= 256 6069
imp 14424 89
all 14425
imp 14426 89
+ 2166 4526
= 14428 4529
imp 14429 89
all 14430
imp 14431 89
imp 14432 89
all 14433
imp 14434 89
+ 2180 4526
= 14436 4539
imp 14437 89
all 14438
imp 14439 89
imp 14440 89
all 14441
imp 14442 89
imp 14443 89
imp 14435 14444
imp 14445 89
imp 14446 89
imp 4523 14447
imp 14448 89
imp 329 14449
imp 314 14450
imp 298 14451
imp 279 14452
imp 14427 14453
all 14454
all 14455
all 14456
all 14457
all 14458
* 2262 117
s 14460
= 1347 14461
imp 14462 89
all 14463
imp 14464 89
* 1 14461
+ 14466 282
= 132 14467
imp 14468 89
all 14469
imp 14470 89
imp 14471 89
imp 14465 14472
imp 14473 89
* 2262 5
s 14475
= 256 14476
imp 14477 89
all 14478
imp 14479 89
* 1 14476
+ 14481 254
= 17 14482
imp 14483 89
all 14484
imp 14485 89
imp 14486 89
imp 14480 14487
imp 14488 89
imp 14489 89
imp 14474 14490
imp 14491 89
imp 14492 89
imp 14459 14493
imp 14494 89
imp 14495 89
imp 253 14496
imp 14497 89
imp 14498 89
imp 237 14499
imp 14500 89
imp 14501 89
all 14502
imp 14503 89
imp 14504 89
all 14505
imp 14506 89
imp 14507 89
all 14508
imp 14509 89
imp 14510 89
all 14511
imp 14512 89
= 256 6070
imp 14514 89
all 14515
imp 14516 89
imp 14517 14453
all 14518
all 14519
all 14520
all 14521
all 14522
s 2262
* 14524 117
s 14525
= 1237 14526
imp 14527 89
all 14528
imp 14529 89
* 1 14526
+ 14531 263
= 132 14532
imp 14533 89
all 14534
imp 14535 89
imp 14536 89
imp 14530 14537
imp 14538 89
* 14524 5
s 14540
= 1255 14541
imp 14542 89
all 14543
imp 14544 89
* 1 14541
+ 14546 289
= 17 14547
imp 14548 89
all 14549
imp 14550 89
imp 14551 89
imp 14545 14552
imp 14553 89
imp 14554 89
imp 14539 14555
imp 14556 89
imp 14557 89
imp 14523 14558
imp 14559 89
imp 14560 89
imp 253 14561
imp 14562 89
imp 14563 89
imp 237 14564
imp 14565 89
imp 14566 89
all 14567
imp 14568 89
imp 14569 89
all 14570
imp 14571 89
imp 14572 89
all 14573
imp 14574 89
imp 14575 89
all 14576
imp 14577 89
+ 117 349
+ 282 351
= 14579 14580
imp 14581 89
all 14582
imp 14583 89
imp 14584 89
all 14585
imp 14586 89
+ 17 349
+ 0 351
= 14588 14589
imp 14590 89
all 14591
imp 14592 89
imp 14593 89
all 14594
imp 14595 89
imp 14596 89
imp 14587 14597
imp 14598 89
+ 254 349
= 14600 14589
imp 14601 89
all 14602
imp 14603 89
imp 14604 89
all 14605
imp 14606 89
+ 132 349
= 14608 14580
imp 14609 89
all 14610
imp 14611 89
imp 14612 89
all 14613
imp 14614 89
imp 14615 89
imp 14607 14616
imp 14617 89
imp 14599 14618
imp 14578 14619
imp 14513 14620
all 14621
all 14622
all 14623
all 14624
+ 2166 4607
= 14626 4610
imp 14627 89
all 14628
imp 14629 89
imp 14630 89
all 14631
imp 14632 89
+ 2180 4607
= 14634 4619
imp 14635 89
all 14636
imp 14637 89
imp 14638 89
all 14639
imp 14640 89
imp 14641 89
imp 14633 14642
imp 14643 89
imp 14644 89
imp 4605 14645
imp 14646 89
imp 329 14647
imp 314 14648
imp 298 14649
imp 279 14650
imp 2151 14651
all 14652
all 14653
all 14654
all 14655
all 14656
imp 14657 2241
imp 14658 89
imp 14659 89
imp 253 14660
imp 14661 89
imp 14662 89
imp 237 14663
imp 14664 89
imp 14665 89
all 14666
imp 14667 89
imp 14668 89
all 14669
imp 14670 89
imp 14671 89
all 14672
imp 14673 89
imp 14674 89
all 14675
imp 14676 89
imp 2266 14651
all 14678
all 14679
all 14680
all 14681
all 14682
imp 14683 2307
imp 14684 89
imp 14685 89
imp 253 14686
imp 14687 89
imp 14688 89
imp 237 14689
imp 14690 89
imp 14691 89
all 14692
imp 14693 89
imp 14694 89
all 14695
imp 14696 89
imp 14697 89
all 14698
imp 14699 89
imp 14700 89
all 14701
imp 14702 89
+ 117 5415
+ 282 5418
= 14704 14705
imp 14706 89
all 14707
imp 14708 89
imp 14709 89
all 14710
imp 14711 89
+ 17 5415
+ 0 5418
= 14713 14714
imp 14715 89
all 14716
imp 14717 89
imp 14718 89
all 14719
imp 14720 89
imp 14721 89
imp 14712 14722
imp 14723 89
+ 254 5415
= 14725 14714
imp 14726 89
all 14727
imp 14728 89
imp 14729 89
all 14730
imp 14731 89
+ 132 5415
= 14733 14705
imp 14734 89
all 14735
imp 14736 89
imp 14737 89
all 14738
imp 14739 89
imp 14740 89
imp 14732 14741
imp 14742 89
imp 14724 14743
imp 14703 14744
imp 14677 14745
all 14746
all 14747
all 14748
all 14749
all 14750
spec 2376 282 3102
spec 14751 254 14752
spec 14625 132 14753
spec 14423 117 14754
spec 14220 17 14755
spec 14060 5 14756
spec 13864 1 14757
mp 2261 14758 3102
mp 2327 14759 3102
imp 2845 2569
all 14761
all 14762
imp 14763 2880
imp 14764 89
imp 14765 89
imp 2389 14766
imp 14767 89
imp 14768 89
all 14769
imp 14770 89
imp 14771 89
all 14772
imp 14773 89
imp 4172 2569
all 14775
all 14776
= 1237 1257
imp 14778 89
all 14779
imp 14780 89
+ 1262 263
= 17 14782
imp 14783 89
all 14784
imp 14785 89
imp 14786 89
imp 14781 14787
imp 14788 89
imp 14789 89
imp 14777 14790
imp 14791 89
imp 14792 89
imp 2389 14793
imp 14794 89
imp 14795 89
all 14796
imp 14797 89
imp 14798 89
all 14799
imp 14800 89
imp 13758 13844
imp 14801 14802
imp 334 2569
all 14804
all 14805
= 3851 3032
imp 14807 89
all 14808
imp 14809 89
+ 3037 270
= 17 14811
imp 14812 89
all 14813
imp 14814 89
imp 14815 89
imp 14810 14816
imp 14817 89
imp 14818 89
imp 14806 14819
imp 14820 89
imp 14821 89
imp 2389 14822
imp 14823 89
imp 14824 89
all 14825
imp 14826 89
imp 14827 89
all 14828
imp 14829 89
imp 13954 14039
imp 14830 14831
all 14832
= 174 348
imp 14834 89
all 14835
imp 14836 89
imp 14837 2569
all 14838
all 14839
* 4207 5
s 14841
= 256 14842
imp 14843 89
all 14844
imp 14845 89
* 1 14842
+ 14847 254
= 17 14848
imp 14849 89
all 14850
imp 14851 89
imp 14852 89
imp 14846 14853
imp 14854 89
imp 14855 89
imp 14840 14856
imp 14857 89
imp 14858 89
imp 2389 14859
imp 14860 89
imp 14861 89
all 14862
imp 14863 89
imp 14864 89
all 14865
imp 14866 89
+ 132 4700
= 14177 14868
imp 14869 89
all 14870
imp 14871 89
imp 14872 89
all 14873
imp 14874 89
imp 14875 14195
imp 14876 89
imp 14112 14877
imp 14867 14878
all 14879
all 14880
imp 2604 14250
all 14882
all 14883
all 14884
all 14885
all 14886
imp 14887 2672
imp 14888 89
imp 14889 89
imp 253 14890
imp 14891 89
imp 14892 89
imp 237 14893
imp 14894 89
imp 14895 89
all 14896
imp 14897 89
imp 14898 89
all 14899
imp 14900 89
imp 14901 89
all 14902
imp 14903 89
imp 14904 89
all 14905
imp 14906 89
+ 132 5046
= 14378 14908
imp 14909 89
all 14910
imp 14911 89
imp 14912 89
all 14913
imp 14914 89
imp 14915 14396
imp 14916 89
imp 14907 14917
imp 2599 14918
all 14919
all 14920
all 14921
spec 2718 282 3102
mp 13607 14923 3102
spec 14922 254 14924
spec 14881 132 14925
spec 14833 5 14926
spec 14803 1 14927
mp 14774 14928 3102
mp 2261 14929 3102
mp 2348 14760 14930
mp 2367 3102 14931
intro 14932
gen 14933
mp 13476 3102 14934
intro 14935
dne 14936
mp 13692 3102 14937
intro 14938
gen 14939
mp 13479 13673 14940
intro 14941
dne 14942
intro 14943
intro 14944
intro 14945
gen 14946
gen 14947
gen 14948
gen 14949
gen 14950
mp 2810 13474 14951
intro 14952
= 174 1236
imp 14954 89
all 14955
imp 14956 89
imp 14957 2569
all 14958
all 14959
s 1346
* 14961 5
s 14962
= 256 14963
imp 14964 89
all 14965
imp 14966 89
* 1 14963
+ 14968 254
= 17 14969
imp 14970 89
all 14971
imp 14972 89
imp 14973 89
imp 14967 14974
imp 14975 89
imp 14976 89
imp 14960 14977
imp 14978 89
imp 14979 89
imp 2389 14980
imp 14981 89
imp 14982 89
all 14983
imp 14984 89
imp 14985 89
all 14986
imp 14987 89
= 256 6844
imp 14989 89
all 14990
imp 14991 89
imp 14992 2630
all 14993
all 14994
all 14995
all 14996
all 14997
* 221 1236
s 14999
* 15000 117
s 15001
= 1347 15002
imp 15003 89
all 15004
imp 15005 89
* 1 15002
+ 15007 282
= 132 15008
imp 15009 89
all 15010
imp 15011 89
imp 15012 89
imp 15006 15013
imp 15014 89
* 15000 5
s 15016
= 256 15017
imp 15018 89
all 15019
imp 15020 89
* 1 15017
+ 15022 254
= 17 15023
imp 15024 89
all 15025
imp 15026 89
imp 15027 89
imp 15021 15028
imp 15029 89
imp 15030 89
imp 15015 15031
imp 15032 89
imp 15033 89
imp 14998 15034
imp 15035 89
imp 15036 89
imp 253 15037
imp 15038 89
imp 15039 89
imp 237 15040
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
imp 15051 89
all 15052
imp 15053 89
imp 15054 2711
imp 14988 15055
all 15056
all 15057
all 15058
imp 2716 15059
all 15060
imp 2393 2569
all 15062
all 15063
imp 15064 1819
imp 15065 89
imp 15066 89
imp 2389 15067
imp 15068 89
imp 15069 89
all 15070
imp 15071 89
imp 15072 89
all 15073
imp 15074 89
= 7 348
imp 15076 89
all 15077
imp 15078 89
imp 15079 89
imp 14837 15080
imp 15081 89
+ 2166 5415
+ 117 5418
= 15083 15084
imp 15085 89
all 15086
imp 15087 89
imp 15088 89
all 15089
imp 15090 89
+ 2180 5415
+ 17 5418
= 15092 15093
imp 15094 89
all 15095
imp 15096 89
imp 15097 89
all 15098
imp 15099 89
imp 15100 89
imp 15091 15101
imp 15102 89
imp 15103 89
imp 15082 15104
imp 15105 89
imp 329 15106
imp 314 15107
imp 298 15108
imp 279 15109
imp 3316 15110
all 15111
all 15112
all 15113
all 15114
all 15115
= 1347 3351
imp 15117 89
all 15118
imp 15119 89
+ 3356 282
= 132 15121
imp 15122 89
all 15123
imp 15124 89
imp 15125 89
imp 15120 15126
imp 15127 89
= 256 3366
imp 15129 89
all 15130
imp 15131 89
+ 3371 254
= 17 15133
imp 15134 89
all 15135
imp 15136 89
imp 15137 89
imp 15132 15138
imp 15139 89
imp 15140 89
imp 15128 15141
imp 15142 89
imp 15143 89
imp 15116 15144
imp 15145 89
imp 15146 89
imp 253 15147
imp 15148 89
imp 15149 89
imp 237 15150
imp 15151 89
imp 15152 89
all 15153
imp 15154 89
imp 15155 89
all 15156
imp 15157 89
imp 15158 89
all 15159
imp 15160 89
imp 15161 89
all 15162
imp 15163 89
+ 132 1540
= 1549 15165
imp 15166 89
all 15167
imp 15168 89
imp 15169 89
all 15170
imp 15171 89
+ 17 1538
+ 0 1540
= 15173 15174
imp 15175 89
all 15176
imp 15177 89
imp 15178 89
all 15179
imp 15180 89
imp 15181 89
imp 15172 15182
imp 15183 89
imp 15164 15184
imp 15075 15185
all 15186
all 15187
all 15188
ind 2716
= 13272 2112
imp 15191 89
all 15192
imp 15193 89
imp 15194 89
all 15195
imp 15196 89
imp 15064 2429
imp 15198 89
imp 15199 89
imp 2389 15200
imp 15201 89
imp 15202 89
all 15203
imp 15204 89
imp 15205 89
all 15206
imp 15207 89
imp 15208 2441
spec 2443 343 3102
spec 15209 17 15210
mp 15075 15211 3102
subst 463 17 51 15212 4153
+ 51 2102
= 2700 15214
imp 15215 89
all 15216
imp 15217 89
imp 15218 89
all 15219
imp 15220 89
imp 260 15110
all 15222
all 15223
all 15224
all 15225
all 15226
imp 15227 1822
imp 15228 89
imp 15229 89
imp 253 15230
imp 15231 89
imp 15232 89
imp 237 15233
imp 15234 89
imp 15235 89
all 15236
imp 15237 89
imp 15238 89
all 15239
imp 15240 89
imp 15241 89
all 15242
imp 15243 89
imp 15244 89
all 15245
imp 15246 89
imp 260 2630
all 15248
all 15249
all 15250
all 15251
all 15252
imp 15253 3522
imp 15254 89
imp 15255 89
imp 253 15256
imp 15257 89
imp 15258 89
imp 237 15259
imp 15260 89
imp 15261 89
all 15262
imp 15263 89
imp 15264 89
all 15265
imp 15266 89
imp 15267 89
all 15268
imp 15269 89
imp 15270 89
all 15271
imp 15272 89
imp 15273 3545
+ 2166 1434
= 15275 1437
imp 15276 89
all 15277
imp 15278 89
imp 15279 89
all 15280
imp 15281 89
+ 2180 1434
= 15283 1449
imp 15284 89
all 15285
imp 15286 89
imp 15287 89
all 15288
imp 15289 89
imp 15290 89
imp 15282 15291
imp 15292 89
imp 15293 89
imp 1429 15294
imp 15295 89
imp 329 15296
imp 314 15297
imp 298 15298
imp 279 15299
imp 260 15300
all 15301
all 15302
all 15303
all 15304
all 15305
imp 15306 1822
imp 15307 89
imp 15308 89
imp 253 15309
imp 15310 89
imp 15311 89
imp 237 15312
imp 15313 89
imp 15314 89
all 15315
imp 15316 89
imp 15317 89
all 15318
imp 15319 89
imp 15320 89
all 15321
imp 15322 89
imp 15323 89
all 15324
imp 15325 89
imp 15326 1845
all 15327
+ 2163 1754
+ 15329 2167
= 15330 2170
imp 15331 89
all 15332
imp 15333 89
imp 15334 89
all 15335
imp 15336 89
+ 1767 2179
+ 15338 2167
= 15339 2182
imp 15340 89
all 15341
imp 15342 89
imp 15343 89
all 15344
imp 15345 89
imp 15346 89
imp 15337 15347
imp 15348 89
imp 15349 89
imp 2162 15350
imp 15351 89
imp 329 15352
imp 314 15353
imp 298 15354
imp 279 15355
imp 260 15356
all 15357
all 15358
all 15359
all 15360
all 15361
imp 15362 1822
imp 15363 89
imp 15364 89
imp 253 15365
imp 15366 89
imp 15367 89
imp 237 15368
imp 15369 89
imp 15370 89
all 15371
imp 15372 89
imp 15373 89
all 15374
imp 15375 89
imp 15376 89
all 15377
imp 15378 89
imp 15379 89
all 15380
imp 15381 89
imp 15382 1845
all 15383
all 15384
+ 1755 1197
= 15386 1200
imp 15387 89
all 15388
imp 15389 89
imp 15390 89
all 15391
imp 15392 89
+ 1769 1197
= 15394 1212
imp 15395 89
all 15396
imp 15397 89
imp 15398 89
all 15399
imp 15400 89
imp 15401 89
imp 15393 15402
imp 15403 89
imp 15404 89
imp 1190 15405
imp 15406 89
imp 329 15407
imp 314 15408
imp 298 15409
imp 279 15410
imp 260 15411
all 15412
all 15413
all 15414
all 15415
all 15416
imp 15417 1822
imp 15418 89
imp 15419 89
imp 253 15420
imp 15421 89
imp 15422 89
imp 237 15423
imp 15424 89
imp 15425 89
all 15426
imp 15427 89
imp 15428 89
all 15429
imp 15430 89
imp 15431 89
all 15432
imp 15433 89
imp 15434 89
all 15435
imp 15436 89
imp 15437 1845
all 15438
all 15439
all 15440
spec 1850 117 3102
spec 15441 0 15442
spec 15385 51 15443
spec 15328 5 15444
spec 15274 1 15445
imp 4009 2630
all 15447
all 15448
all 15449
all 15450
all 15451
= 1255 4017
imp 15453 89
all 15454
imp 15455 89
+ 4022 289
= 132 15457
imp 15458 89
all 15459
imp 15460 89
imp 15461 89
imp 15456 15462
imp 15463 89
= 1347 2516
imp 15465 89
all 15466
imp 15467 89
+ 2521 282
= 17 15469
imp 15470 89
all 15471
imp 15472 89
imp 15473 89
imp 15468 15474
imp 15475 89
imp 15476 89
imp 15464 15477
imp 15478 89
imp 15479 89
imp 15452 15480
imp 15481 89
imp 15482 89
imp 253 15483
imp 15484 89
imp 15485 89
imp 237 15486
imp 15487 89
imp 15488 89
all 15489
imp 15490 89
imp 15491 89
all 15492
imp 15493 89
imp 15494 89
all 15495
imp 15496 89
imp 15497 89
all 15498
imp 15499 89
subst 15500 3312 0 4093 3102
mp 15247 15446 15501
mp 1844 15502 3754
intro 15503
dne 15504
subst 488 5 51 15505 3759
= 2700 2112
imp 15507 89
all 15508
imp 15509 89
imp 15510 89
all 15511
imp 15512 89
spec 2145 117 3102
spec 15513 51 15514
subst 15221 51 5 15506 15515
subst 15197 51 17 15213 15516
mp 15172 3102 15517
refl 0
law 15519
mp 1844 15502 4131
intro 15521
dne 15522
subst 4128 1 0 15523 4136
spec 15513 0 15514
subst 2708 0 1 15524 15525
subst 2119 0 0 15520 15526
mp 15181 15518 15527
intro 15528
intro 15529
intro 15530
gen 15531
gen 15532
gen 15533
mp 15189 15190 15534
imp 1976 2569
all 15536
all 15537
= 281 1489
imp 15539 89
all 15540
imp 15541 89
+ 1494 117
= 17 15543
imp 15544 89
all 15545
imp 15546 89
imp 15547 89
imp 15542 15548
imp 15549 89
imp 15550 89
imp 15538 15551
imp 15552 89
imp 15553 89
imp 2389 15554
imp 15555 89
imp 15556 89
all 15557
imp 15558 89
imp 15559 89
all 15560
imp 15561 89
* 1 343
= 117 15563
imp 15564 89
imp 15562 15565
imp 15566 89
imp 15567 89
all 15568
= 174 1238
imp 15570 89
all 15571
imp 15572 89
imp 15573 2569
all 15574
all 15575
= 281 1599
imp 15577 89
all 15578
imp 15579 89
+ 1604 117
= 17 15581
imp 15582 89
all 15583
imp 15584 89
imp 15585 89
imp 15580 15586
imp 15587 89
imp 15588 89
imp 15576 15589
imp 15590 89
imp 15591 89
imp 2389 15592
imp 15593 89
imp 15594 89
all 15595
imp 15596 89
imp 15597 89
all 15598
imp 15599 89
= 281 2866
imp 15601 89
all 15602
imp 15603 89
+ 2871 117
= 17 15605
imp 15606 89
all 15607
imp 15608 89
imp 15609 89
imp 15604 15610
imp 15611 89
imp 15612 89
imp 14763 15613
imp 15614 89
imp 15615 89
imp 2389 15616
imp 15617 89
imp 15618 89
all 15619
imp 15620 89
imp 15621 89
all 15622
imp 15623 89
= 5 15563
imp 15625 89
imp 15624 15626
imp 15627 89
imp 15628 89
all 15629
imp 15630 89
imp 15600 15631
imp 2448 2569
all 15633
all 15634
imp 15635 2484
imp 15636 89
imp 15637 89
imp 2389 15638
imp 15639 89
imp 15640 89
all 15641
imp 15642 89
imp 15643 89
all 15644
imp 15645 89
imp 659 2569
all 15647
all 15648
imp 15649 2530
imp 15650 89
imp 15651 89
imp 2389 15652
imp 15653 89
imp 15654 89
all 15655
imp 15656 89
imp 15657 89
all 15658
imp 15659 89
imp 15660 15626
imp 15661 89
imp 15662 89
all 15663
imp 15664 89
imp 15646 15665
all 15666
spec 2552 343 3102
spec 15667 117 15668
spec 15632 17 15669
mp 14988 15670 3102
= 3467 13137
imp 15672 89
all 15673
imp 15674 89
imp 15675 89
all 15676
imp 15677 89
= 13682 13674
imp 15679 89
all 15680
imp 15681 89
imp 15682 89
all 15683
imp 15684 89
imp 15685 89
imp 15678 15686
imp 15687 89
= 1347 13706
imp 15689 89
all 15690
imp 15691 89
+ 13711 282
= 132 15693
imp 15694 89
all 15695
imp 15696 89
imp 15697 89
imp 15692 15698
imp 15699 89
imp 15700 13735
imp 15701 89
imp 15702 89
imp 13703 15703
imp 15704 89
imp 15705 89
imp 253 15706
imp 15707 89
imp 15708 89
imp 237 15709
imp 15710 89
imp 15711 89
all 15712
imp 15713 89
imp 15714 89
all 15715
imp 15716 89
imp 15717 89
all 15718
imp 15719 89
imp 15720 89
all 15721
imp 15722 89
imp 15723 89
all 15724
imp 15725 89
imp 15726 89
all 15727
imp 1417 13894
all 15729
all 15730
all 15731
all 15732
all 15733
imp 15734 1506
imp 15735 89
imp 15736 89
imp 253 15737
imp 15738 89
imp 15739 89
imp 237 15740
imp 15741 89
imp 15742 89
all 15743
imp 15744 89
imp 15745 89
all 15746
imp 15747 89
imp 15748 89
all 15749
imp 15750 89
imp 15751 89
all 15752
imp 15753 89
imp 15754 89
all 15755
imp 15756 89
imp 15757 89
all 15758
imp 15759 89
+ 13542 3686
= 15761 3689
imp 15762 89
all 15763
imp 15764 89
imp 15765 89
all 15766
imp 15767 89
+ 13551 3686
= 15769 3698
imp 15770 89
all 15771
imp 15772 89
imp 15773 89
all 15774
imp 15775 89
imp 15776 89
imp 15768 15777
imp 15778 89
imp 15779 89
imp 3684 15780
imp 15781 89
imp 329 15782
imp 314 15783
imp 298 15784
imp 279 15785
imp 1417 15786
all 15787
all 15788
all 15789
all 15790
all 15791
imp 15792 1506
imp 15793 89
imp 15794 89
imp 253 15795
imp 15796 89
imp 15797 89
imp 237 15798
imp 15799 89
imp 15800 89
all 15801
imp 15802 89
imp 15803 89
all 15804
imp 15805 89
imp 15806 89
all 15807
imp 15808 89
imp 15809 89
all 15810
imp 15811 89
imp 15812 89
all 15813
imp 15814 89
imp 15815 89
all 15816
imp 15817 89
all 15818
imp 13607 15819
+ 1433 4442
= 15821 4445
imp 15822 89
all 15823
imp 15824 89
imp 15825 89
all 15826
imp 15827 89
+ 1447 4442
= 15829 4454
imp 15830 89
all 15831
imp 15832 89
imp 15833 89
all 15834
imp 15835 89
imp 15836 89
imp 15828 15837
imp 15838 89
imp 15839 89
imp 4440 15840
imp 15841 89
imp 329 15842
imp 314 15843
imp 298 15844
imp 279 15845
imp 1417 15846
all 15847
all 15848
all 15849
all 15850
all 15851
imp 15852 1506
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
imp 15872 89
all 15873
imp 15874 89
imp 15875 89
all 15876
imp 15877 89
all 15878
imp 4508 15879
all 15880
spec 1536 254 3102
spec 15881 0 15882
spec 15820 51 15883
mp 13541 15884 3102
spec 15760 2989 15885
= 2349 2329
imp 15887 89
all 15888
imp 15889 89
imp 15890 89
all 15891
imp 15892 89
= 2357 2338
imp 15894 89
all 15895
imp 15896 89
imp 15897 89
all 15898
imp 15899 89
imp 15900 89
imp 15893 15901
imp 15902 89
= 4313 13825
imp 15904 89
all 15905
imp 15906 89
imp 15907 89
all 15908
imp 15909 89
= 4322 13834
imp 15911 89
all 15912
imp 15913 89
imp 15914 89
all 15915
imp 15916 89
imp 15917 89
imp 15910 15918
imp 15919 89
= 1347 14124
imp 15921 89
all 15922
imp 15923 89
+ 14129 282
= 132 15925
imp 15926 89
all 15927
imp 15928 89
imp 15929 89
imp 15924 15930
imp 15931 89
= 256 14139
imp 15933 89
all 15934
imp 15935 89
+ 14144 254
= 17 15937
imp 15938 89
all 15939
imp 15940 89
imp 15941 89
imp 15936 15942
imp 15943 89
imp 15944 89
imp 15932 15945
imp 15946 89
imp 15947 89
imp 14122 15948
imp 15949 89
imp 15950 89
imp 253 15951
imp 15952 89
imp 15953 89
imp 237 15954
imp 15955 89
imp 15956 89
all 15957
imp 15958 89
imp 15959 89
all 15960
imp 15961 89
imp 15962 89
all 15963
imp 15964 89
imp 15965 89
all 15966
imp 15967 89
imp 15968 89
all 15969
imp 15970 89
imp 15971 89
all 15972
imp 1417 14250
all 15974
all 15975
all 15976
all 15977
all 15978
imp 15979 1506
imp 15980 89
imp 15981 89
imp 253 15982
imp 15983 89
imp 15984 89
imp 237 15985
imp 15986 89
imp 15987 89
all 15988
imp 15989 89
imp 15990 89
all 15991
imp 15992 89
imp 15993 89
all 15994
imp 15995 89
imp 15996 89
all 15997
imp 15998 89
imp 15999 89
all 16000
imp 16001 89
imp 16002 89
all 16003
imp 16004 89
s 4504
+ 13542 4526
= 16007 4529
imp 16008 89
all 16009
imp 16010 89
imp 16011 89
all 16012
imp 16013 89
+ 13551 4526
= 16015 4539
imp 16016 89
all 16017
imp 16018 89
imp 16019 89
all 16020
imp 16021 89
imp 16022 89
imp 16014 16023
imp 16024 89
imp 16025 89
imp 4523 16026
imp 16027 89
imp 329 16028
imp 314 16029
imp 298 16030
imp 279 16031
imp 1417 16032
all 16033
all 16034
all 16035
all 16036
all 16037
imp 16038 1506
imp 16039 89
imp 16040 89
imp 253 16041
imp 16042 89
imp 16043 89
imp 237 16044
imp 16045 89
imp 16046 89
all 16047
imp 16048 89
imp 16049 89
all 16050
imp 16051 89
imp 16052 89
all 16053
imp 16054 89
imp 16055 89
all 16056
imp 16057 89
imp 16058 89
all 16059
imp 16060 89
imp 16061 89
all 16062
imp 16063 89
all 16064
imp 4512 16065
spec 4671 0 4672
spec 16066 51 16067
mp 4508 16068 3102
spec 16005 16006 16069
= 4677 14020
imp 16071 89
all 16072
imp 16073 89
imp 16074 89
all 16075
imp 16076 89
= 4686 14029
imp 16078 89
all 16079
imp 16080 89
imp 16081 89
all 16082
imp 16083 89
imp 16084 89
imp 16077 16085
imp 16086 89
= 4699 14178
imp 16088 89
all 16089
imp 16090 89
imp 16091 89
all 16092
imp 16093 89
= 4709 14187
imp 16095 89
all 16096
imp 16097 89
imp 16098 89
all 16099
imp 16100 89
imp 16101 89
imp 16094 16102
imp 16103 89
+ 10735 4698
= 16105 14178
imp 16106 89
all 16107
imp 16108 89
imp 16109 89
all 16110
imp 16111 89
+ 10735 4700
= 4699 16113
imp 16114 89
all 16115
imp 16116 89
imp 16117 89
all 16118
imp 16119 89
+ 10755 5046
= 5044 16121
imp 16122 89
all 16123
imp 16124 89
imp 16125 89
all 16126
imp 16127 89
+ 10755 5043
+ 17 5046
= 16129 16130
imp 16131 89
all 16132
imp 16133 89
imp 16134 89
all 16135
imp 16136 89
= 5044 16130
imp 16138 89
all 16139
imp 16140 89
imp 16141 89
all 16142
imp 16143 89
imp 16137 16144
imp 16128 16145
= 5068 352
imp 16147 89
all 16148
imp 16149 89
imp 16150 89
all 16151
imp 16152 89
= 14579 364
imp 16154 89
all 16155
imp 16156 89
imp 16157 89
all 16158
imp 16159 89
= 5068 364
imp 16161 89
all 16162
imp 16163 89
imp 16164 89
all 16165
imp 16166 89
imp 16160 16167
imp 16153 16168
all 16169
* 343 1
= 14733 15084
imp 16172 89
all 16173
imp 16174 89
imp 16175 89
all 16176
imp 16177 89
= 14704 15093
imp 16179 89
all 16180
imp 16181 89
imp 16182 89
all 16183
imp 16184 89
= 14733 15093
imp 16186 89
all 16187
imp 16188 89
imp 16189 89
all 16190
imp 16191 89
imp 16185 16192
imp 16178 16193
all 16194
all 16195
spec 1569 270 3102
spec 16196 282 16197
spec 16170 16171 16198
spec 16146 289 16199
* 0 5
+ 16201 5535
* 0 17
* 2164 5
+ 16203 16204
= 16205 1
+ 1 1
+ 1 16207
* 343 5
= 1 16209
= 16209 1
* 7540 5
= 16212 1
* 4068 5
+ 239 16214
= 16215 1
+ 1 6977
+ 5 16214
= 16218 8
= 16214 1
+ 239 239
= 16221 1
+ 1 55
+ 5 239
= 16224 8
spec 56 1 3102
refl 16223
law 16227
subst 16225 55 1 16226 16228
+ 1 239
= 16221 16230
refl 6978
law 16232
subst 16231 55 1 16226 16233
subst 16222 16223 16207 16229 16234
spec 6979 1 6985
subst 16220 6978 16207 16235 16236
refl 16217
law 16238
subst 16219 6977 16207 16237 16239
+ 1 16214
= 16215 16241
refl 7578
law 16243
subst 16242 55 1 16226 16244
subst 16216 16217 16208 16240 16245
spec 7579 1 7580
subst 16213 7578 16208 16246 16247
= 16209 64
refl 16171
law 16250
subst 16249 343 7540 7650 16251
subst 16211 7577 16208 16248 16252
subst 16210 16171 16208 16253 16251
+ 0 16208
spec 3 16208 3102
+ 0 5535
+ 0 16204
= 16258 2
= 16204 1
= 16204 64
refl 5535
law 16262
subst 16261 2164 7540 7654 16263
subst 16260 7577 16208 16248 16264
refl 16257
law 16266
subst 16259 5535 16208 16265 16267
+ 1 16204
= 16205 16269
spec 49 5 3102
refl 16202
law 16272
subst 16270 16201 0 16271 16273
subst 16206 16257 16255 16268 16274
subst 16206 16255 16208 16256 16275
subst 16206 16208 16171 16254 16276
+ 2179 5482
+ 16278 5046
= 14387 16279
imp 16280 89
all 16281
imp 16282 89
imp 16283 89
all 16284
imp 16285 89
refl 282
law 16287
* 0 117
+ 16289 5463
+ 16290 4698
+ 263 4700
= 16291 16292
imp 16293 89
all 16294
imp 16295 89
imp 16296 89
all 16297
imp 16298 89
+ 16278 5043
= 16300 16130
imp 16301 89
all 16302
imp 16303 89
imp 16304 89
all 16305
imp 16306 89
imp 16307 16286
= 14588 352
imp 16309 89
all 16310
imp 16311 89
imp 16312 89
all 16313
imp 16314 89
imp 16160 16315
all 16316
spec 537 270 3102
spec 16317 16202 16318
spec 16308 282 16319
+ 223 16203
+ 16321 4698
+ 289 4700
= 16322 16323
imp 16324 89
all 16325
imp 16326 89
imp 16327 89
all 16328
imp 16329 89
imp 16330 89
imp 16299 16331
= 1255 1988
imp 16333 89
all 16334
imp 16335 89
= 1347 1988
imp 16337 89
all 16338
imp 16339 89
imp 16340 89
imp 16336 16341
imp 16342 89
imp 16332 89
imp 16344 89
imp 16343 16345
= 256 5712
imp 16347 89
all 16348
imp 16349 89
imp 16350 14086
all 16351
all 16352
all 16353
all 16354
all 16355
s 6849
* 16357 117
s 16358
= 5615 16359
imp 16360 89
all 16361
imp 16362 89
* 1 16359
+ 16364 344
= 132 16365
imp 16366 89
all 16367
imp 16368 89
imp 16369 89
imp 16363 16370
imp 16371 89
* 16357 5
s 16373
= 5620 16374
imp 16375 89
all 16376
imp 16377 89
* 1 16374
+ 16379 1988
= 17 16380
imp 16381 89
all 16382
imp 16383 89
imp 16384 89
imp 16378 16385
imp 16386 89
imp 16387 89
imp 16372 16388
imp 16389 89
imp 16390 89
imp 16356 16391
imp 16392 89
imp 16393 89
imp 253 16394
imp 16395 89
imp 16396 89
imp 237 16397
imp 16398 89
imp 16399 89
all 16400
imp 16401 89
imp 16402 89
all 16403
imp 16404 89
imp 16405 89
all 16406
imp 16407 89
imp 16408 89
all 16409
imp 16410 89
= 1255 14325
imp 16412 89
all 16413
imp 16414 89
+ 14330 289
= 132 16416
imp 16417 89
all 16418
imp 16419 89
imp 16420 89
imp 16415 16421
imp 16422 89
= 1347 14340
imp 16424 89
all 16425
imp 16426 89
+ 14345 282
= 17 16428
imp 16429 89
all 16430
imp 16431 89
imp 16432 89
imp 16427 16433
imp 16434 89
imp 16435 89
imp 16423 16436
imp 16437 89
imp 16438 89
imp 14322 16439
imp 16440 89
imp 16441 89
imp 253 16442
imp 16443 89
imp 16444 89
imp 237 16445
imp 16446 89
imp 16447 89
all 16448
imp 16449 89
imp 16450 89
all 16451
imp 16452 89
imp 16453 89
all 16454
imp 16455 89
imp 16456 89
all 16457
imp 16458 89
= 256 5907
imp 16460 89
all 16461
imp 16462 89
imp 16463 14250
all 16464
all 16465
all 16466
all 16467
all 16468
s 14323
* 16470 117
s 16471
= 5835 16472
imp 16473 89
all 16474
imp 16475 89
* 1 16472
+ 16477 330
= 132 16478
imp 16479 89
all 16480
imp 16481 89
imp 16482 89
imp 16476 16483
imp 16484 89
* 16470 5
s 16486
= 256 16487
imp 16488 89
all 16489
imp 16490 89
* 1 16487
+ 16492 254
= 17 16493
imp 16494 89
all 16495
imp 16496 89
imp 16497 89
imp 16491 16498
imp 16499 89
imp 16500 89
imp 16485 16501
imp 16502 89
imp 16503 89
imp 16469 16504
imp 16505 89
imp 16506 89
imp 253 16507
imp 16508 89
imp 16509 89
imp 237 16510
imp 16511 89
imp 16512 89
all 16513
imp 16514 89
imp 16515 89
all 16516
imp 16517 89
imp 16518 89
all 16519
imp 16520 89
imp 16521 89
all 16522
imp 16523 89
= 1237 344
imp 16525 89
all 16526
imp 16527 89
= 7 344
imp 16529 89
all 16530
imp 16531 89
imp 16532 89
imp 16528 16533
imp 16534 89
+ 270 5046
= 16300 16536
imp 16537 89
all 16538
imp 16539 89
imp 16540 89
all 16541
imp 16542 89
+ 2901 16289
+ 16544 5043
= 16545 16130
imp 16546 89
all 16547
imp 16548 89
imp 16549 89
all 16550
imp 16551 89
imp 16552 89
imp 16543 16553
imp 16554 89
imp 16555 89
imp 16535 16556
imp 16557 89
imp 16524 16558
imp 16459 16559
= 256 6071
imp 16561 89
all 16562
imp 16563 89
imp 16564 14453
all 16565
all 16566
all 16567
all 16568
all 16569
s 14524
* 16571 117
s 16572
= 1347 16573
imp 16574 89
all 16575
imp 16576 89
* 1 16573
+ 16578 282
= 132 16579
imp 16580 89
all 16581
imp 16582 89
imp 16583 89
imp 16577 16584
imp 16585 89
* 16571 5
s 16587
= 256 16588
imp 16589 89
all 16590
imp 16591 89
* 1 16588
+ 16593 254
= 17 16594
imp 16595 89
all 16596
imp 16597 89
imp 16598 89
imp 16592 16599
imp 16600 89
imp 16601 89
imp 16586 16602
imp 16603 89
imp 16604 89
imp 16570 16605
imp 16606 89
imp 16607 89
imp 253 16608
imp 16609 89
imp 16610 89
imp 237 16611
imp 16612 89
imp 16613 89
all 16614
imp 16615 89
imp 16616 89
all 16617
imp 16618 89
imp 16619 89
all 16620
imp 16621 89
imp 16622 89
all 16623
imp 16624 89
+ 2166 349
= 16626 352
imp 16627 89
all 16628
imp 16629 89
imp 16630 89
all 16631
imp 16632 89
+ 2180 349
= 16634 364
imp 16635 89
all 16636
imp 16637 89
imp 16638 89
all 16639
imp 16640 89
imp 16641 89
imp 16633 16642
imp 16643 89
imp 16644 89
imp 341 16645
imp 16646 89
imp 16625 16647
imp 14578 16648
all 16649
= 256 6276
imp 16651 89
all 16652
imp 16653 89
imp 16654 14651
all 16655
all 16656
all 16657
all 16658
all 16659
s 13759
* 16661 117
s 16662
= 3851 16663
imp 16664 89
all 16665
imp 16666 89
* 1 16663
+ 16668 270
= 132 16669
imp 16670 89
all 16671
imp 16672 89
imp 16673 89
imp 16667 16674
imp 16675 89
* 16661 5
s 16677
= 1255 16678
imp 16679 89
all 16680
imp 16681 89
* 1 16678
+ 16683 289
= 17 16684
imp 16685 89
all 16686
imp 16687 89
imp 16688 89
imp 16682 16689
imp 16690 89
imp 16691 89
imp 16676 16692
imp 16693 89
imp 16694 89
imp 16660 16695
imp 16696 89
imp 16697 89
imp 253 16698
imp 16699 89
imp 16700 89
imp 237 16701
imp 16702 89
imp 16703 89
all 16704
imp 16705 89
imp 16706 89
all 16707
imp 16708 89
imp 16709 89
all 16710
imp 16711 89
imp 16712 89
all 16713
imp 16714 89
= 256 6277
imp 16716 89
all 16717
imp 16718 89
imp 16719 14651
all 16720
all 16721
all 16722
all 16723
all 16724
s 16661
* 16726 117
s 16727
= 1347 16728
imp 16729 89
all 16730
imp 16731 89
* 1 16728
+ 16733 282
= 132 16734
imp 16735 89
all 16736
imp 16737 89
imp 16738 89
imp 16732 16739
imp 16740 89
* 16726 5
s 16742
= 256 16743
imp 16744 89
all 16745
imp 16746 89
* 1 16743
+ 16748 254
= 17 16749
imp 16750 89
all 16751
imp 16752 89
imp 16753 89
imp 16747 16754
imp 16755 89
imp 16756 89
imp 16741 16757
imp 16758 89
imp 16759 89
imp 16725 16760
imp 16761 89
imp 16762 89
imp 253 16763
imp 16764 89
imp 16765 89
imp 237 16766
imp 16767 89
imp 16768 89
all 16769
imp 16770 89
imp 16771 89
all 16772
imp 16773 89
imp 16774 89
all 16775
imp 16776 89
imp 16777 89
all 16778
imp 16779 89
* 0 282
+ 16781 2165
+ 16782 5415
= 16783 15084
imp 16784 89
all 16785
imp 16786 89
imp 16787 89
all 16788
imp 16789 89
+ 6192 2179
+ 16791 5415
= 16792 15093
imp 16793 89
all 16794
imp 16795 89
imp 16796 89
all 16797
imp 16798 89
imp 16799 89
imp 16790 16800
imp 16801 89
imp 16802 89
imp 15082 16803
imp 16804 89
imp 16780 16805
imp 16715 16806
all 16807
all 16808
+ 2166 4892
= 16810 4895
imp 16811 89
all 16812
imp 16813 89
imp 16814 89
all 16815
imp 16816 89
+ 2180 4892
= 16818 4905
imp 16819 89
all 16820
imp 16821 89
imp 16822 89
all 16823
imp 16824 89
imp 16825 89
imp 16817 16826
imp 16827 89
imp 16828 89
imp 4889 16829
imp 16830 89
imp 329 16831
imp 314 16832
imp 298 16833
imp 279 16834
imp 5096 16835
all 16836
all 16837
all 16838
all 16839
all 16840
= 1237 5133
imp 16842 89
all 16843
imp 16844 89
+ 5138 263
= 132 16846
imp 16847 89
all 16848
imp 16849 89
imp 16850 89
imp 16845 16851
imp 16852 89
= 1255 5148
imp 16854 89
all 16855
imp 16856 89
+ 5153 289
= 17 16858
imp 16859 89
all 16860
imp 16861 89
imp 16862 89
imp 16857 16863
imp 16864 89
imp 16865 89
imp 16853 16866
imp 16867 89
imp 16868 89
imp 16841 16869
imp 16870 89
imp 16871 89
imp 253 16872
imp 16873 89
imp 16874 89
imp 237 16875
imp 16876 89
imp 16877 89
all 16878
imp 16879 89
imp 16880 89
all 16881
imp 16882 89
imp 16883 89
all 16884
imp 16885 89
imp 16886 89
all 16887
imp 16888 89
imp 5635 16835
all 16890
all 16891
all 16892
all 16893
all 16894
= 1347 5645
imp 16896 89
all 16897
imp 16898 89
+ 5650 282
= 132 16900
imp 16901 89
all 16902
imp 16903 89
imp 16904 89
imp 16899 16905
imp 16906 89
= 256 5661
imp 16908 89
all 16909
imp 16910 89
+ 5666 254
= 17 16912
imp 16913 89
all 16914
imp 16915 89
imp 16916 89
imp 16911 16917
imp 16918 89
imp 16919 89
imp 16907 16920
imp 16921 89
imp 16922 89
imp 16895 16923
imp 16924 89
imp 16925 89
imp 253 16926
imp 16927 89
imp 16928 89
imp 237 16929
imp 16930 89
imp 16931 89
all 16932
imp 16933 89
imp 16934 89
all 16935
imp 16936 89
imp 16937 89
all 16938
imp 16939 89
imp 16940 89
all 16941
imp 16942 89
imp 16943 2626
imp 16889 16944
all 16945
all 16946
all 16947
+ 2166 4973
= 16949 4976
imp 16950 89
all 16951
imp 16952 89
imp 16953 89
all 16954
imp 16955 89
+ 2180 4973
= 16957 4985
imp 16958 89
all 16959
imp 16960 89
imp 16961 89
all 16962
imp 16963 89
imp 16964 89
imp 16956 16965
imp 16966 89
imp 16967 89
imp 4971 16968
imp 16969 89
imp 329 16970
imp 314 16971
imp 298 16972
imp 279 16973
imp 1178 16974
all 16975
all 16976
all 16977
all 16978
all 16979
imp 16980 1274
imp 16981 89
imp 16982 89
imp 253 16983
imp 16984 89
imp 16985 89
imp 237 16986
imp 16987 89
imp 16988 89
all 16989
imp 16990 89
imp 16991 89
all 16992
imp 16993 89
imp 16994 89
all 16995
imp 16996 89
imp 16997 89
all 16998
imp 16999 89
imp 1339 16974
all 17001
all 17002
all 17003
all 17004
all 17005
imp 17006 1382
imp 17007 89
imp 17008 89
imp 253 17009
imp 17010 89
imp 17011 89
imp 237 17012
imp 17013 89
imp 17014 89
all 17015
imp 17016 89
imp 17017 89
all 17018
imp 17019 89
imp 17020 89
all 17021
imp 17022 89
imp 17023 89
all 17024
imp 17025 89
imp 17026 15296
imp 17000 17027
all 17028
all 17029
all 17030
all 17031
+ 2163 1194
+ 17033 5265
= 17034 5268
imp 17035 89
all 17036
imp 17037 89
imp 17038 89
all 17039
imp 17040 89
+ 1208 2179
+ 17042 5265
= 17043 5277
imp 17044 89
all 17045
imp 17046 89
imp 17047 89
all 17048
imp 17049 89
imp 17050 89
imp 17041 17051
imp 17052 89
imp 17053 89
imp 5263 17054
imp 17055 89
imp 329 17056
imp 314 17057
imp 298 17058
imp 279 17059
imp 1178 17060
all 17061
all 17062
all 17063
all 17064
all 17065
imp 17066 1274
imp 17067 89
imp 17068 89
imp 253 17069
imp 17070 89
imp 17071 89
imp 237 17072
imp 17073 89
imp 17074 89
all 17075
imp 17076 89
imp 17077 89
all 17078
imp 17079 89
imp 17080 89
all 17081
imp 17082 89
imp 17083 89
all 17084
imp 17085 89
imp 1339 17060
all 17087
all 17088
all 17089
all 17090
all 17091
imp 17092 1382
imp 17093 89
imp 17094 89
imp 253 17095
imp 17096 89
imp 17097 89
imp 237 17098
imp 17099 89
imp 17100 89
all 17101
imp 17102 89
imp 17103 89
all 17104
imp 17105 89
imp 17106 89
all 17107
imp 17108 89
imp 17109 89
all 17110
imp 17111 89
+ 2163 1308
+ 17113 2167
= 17114 2170
imp 17115 89
all 17116
imp 17117 89
imp 17118 89
all 17119
imp 17120 89
+ 667 2179
+ 17122 2167
= 17123 2182
imp 17124 89
all 17125
imp 17126 89
imp 17127 89
all 17128
imp 17129 89
imp 17130 89
imp 17121 17131
imp 17132 89
imp 17133 89
imp 2162 17134
imp 17135 89
imp 17112 17136
imp 17086 17137
all 17138
all 17139
all 17140
all 17141
all 17142
+ 1195 5345
= 17144 5348
imp 17145 89
all 17146
imp 17147 89
imp 17148 89
all 17149
imp 17150 89
+ 1210 5345
= 17152 5357
imp 17153 89
all 17154
imp 17155 89
imp 17156 89
all 17157
imp 17158 89
imp 17159 89
imp 17151 17160
imp 17161 89
imp 17162 89
imp 5343 17163
imp 17164 89
imp 329 17165
imp 314 17166
imp 298 17167
imp 279 17168
imp 1178 17169
all 17170
all 17171
all 17172
all 17173
all 17174
imp 17175 1274
imp 17176 89
imp 17177 89
imp 253 17178
imp 17179 89
imp 17180 89
imp 237 17181
imp 17182 89
imp 17183 89
all 17184
imp 17185 89
imp 17186 89
all 17187
imp 17188 89
imp 17189 89
all 17190
imp 17191 89
imp 17192 89
all 17193
imp 17194 89
imp 1339 17169
all 17196
all 17197
all 17198
all 17199
all 17200
imp 17201 1382
imp 17202 89
imp 17203 89
imp 253 17204
imp 17205 89
imp 17206 89
imp 237 17207
imp 17208 89
imp 17209 89
all 17210
imp 17211 89
imp 17212 89
all 17213
imp 17214 89
imp 17215 89
all 17216
imp 17217 89
imp 17218 89
all 17219
imp 17220 89
+ 1309 1197
= 17222 1200
imp 17223 89
all 17224
imp 17225 89
imp 17226 89
all 17227
imp 17228 89
+ 1322 1197
= 17230 1212
imp 17231 89
all 17232
imp 17233 89
imp 17234 89
all 17235
imp 17236 89
imp 17237 89
imp 17229 17238
imp 17239 89
imp 17240 89
imp 1190 17241
imp 17242 89
imp 17221 17243
imp 17195 17244
all 17245
all 17246
all 17247
all 17248
all 17249
all 17250
spec 2068 270 3102
spec 17251 0 17252
spec 17143 51 17253
spec 17032 2638 17254
spec 16948 5 17255
spec 16809 1 17256
spec 16650 282 17257
spec 16560 254 17258
mp 15968 17259 3102
imp 4009 14250
all 17261
all 17262
all 17263
all 17264
all 17265
= 5835 4017
imp 17267 89
all 17268
imp 17269 89
+ 4022 330
= 132 17271
imp 17272 89
all 17273
imp 17274 89
imp 17275 89
imp 17270 17276
imp 17277 89
= 5615 2516
imp 17279 89
all 17280
imp 17281 89
+ 2521 344
= 17 17283
imp 17284 89
all 17285
imp 17286 89
imp 17287 89
imp 17282 17288
imp 17289 89
imp 17290 89
imp 17278 17291
imp 17292 89
imp 17293 89
imp 17266 17294
imp 17295 89
imp 17296 89
imp 253 17297
imp 17298 89
imp 17299 89
imp 237 17300
imp 17301 89
imp 17302 89
all 17303
imp 17304 89
imp 17305 89
all 17306
imp 17307 89
imp 17308 89
all 17309
imp 17310 89
imp 17311 89
all 17312
imp 17313 89
* 221 1238
= 17315 1
+ 263 263
+ 51 17317
+ 51 17318
s 8978
s 17320
= 1 17321
= 17321 1
+ 17318 51
+ 270 270
+ 51 17325
+ 17326 51
= 17327 1
+ 17317 51
+ 51 17329
+ 17325 51
+ 51 17331
= 17332 238
= 17331 1
+ 51 263
+ 263 17335
+ 270 238
+ 270 1
+ 51 17338
= 17337 17339
+ 1988 8
+ 1988 1
+ 5 17342
= 17341 17343
all 17344
spec 34 263 3102
spec 17345 51 17346
spec 17340 263 17347
+ 263 51
+ 263 17349
+ 270 51
+ 270 17351
= 17352 17338
+ 1 270
= 17338 17354
spec 15 263 3102
spec 17355 51 17356
refl 17350
law 17358
subst 17353 17349 17335 17357 17359
+ 17325 1
+ 270 17338
= 17361 17362
+ 1988 5
+ 17364 1
= 17365 17341
all 17366
spec 23 263 3102
spec 17367 263 17368
spec 17363 51 17369
subst 17334 17350 17336 17360 17370
subst 17334 17336 17318 17348 17371
refl 17330
law 17373
subst 17333 17329 17318 17372 17374
+ 17326 1
+ 51 17361
= 17376 17377
spec 6911 17317 6912
spec 17378 51 17379
subst 17328 17330 17319 17375 17380
s 17318
= 1 17327
+ 17318 0
s 17384
+ 17326 0
s 17386
= 17387 198
add0 17318
law 17389
refl 17385
law 17391
subst 17388 17384 17318 17390 17392
addS 17318 0
law 17394
subst 17328 17385 17382 17393 17395
refl 17324
law 17397
subst 17383 17324 17382 17396 17398
= 17321 198
= 17320 1
s 17317
= 1 17331
+ 17317 0
s 17404
+ 17325 0
s 17406
= 17407 198
add0 17317
law 17409
refl 17405
law 17411
subst 17408 17404 17317 17410 17412
addS 17317 0
law 17414
subst 17334 17405 17402 17413 17415
refl 17329
law 17417
subst 17403 17329 17402 17416 17418
= 17320 198
= 8978 1
* 4068 263
* 4068 270
= 17423 1
+ 7905 7905
+ 7971 7971
= 17426 1
+ 263 7905
+ 270 7971
= 17429 17338
spec 56 263 3102
refl 17428
law 17432
subst 17430 7905 263 17431 17433
+ 1 7971
= 17426 17435
refl 17425
law 17437
subst 17436 7905 263 17431 17438
subst 17427 17428 17317 17434 17439
spec 6979 263 6985
subst 17424 17425 17317 17440 17441
= 8978 10808
refl 2637
law 17444
subst 17443 221 4068 4089 17445
subst 17421 17422 17317 17442 17446
refl 2638
law 17448
subst 17420 2637 17317 17447 17449
subst 17401 17402 17329 17419 17450
subst 17401 17329 17318 17372 17451
refl 2731
law 17453
subst 17400 2638 17318 17452 17454
subst 17323 17382 17324 17399 17455
subst 17323 17324 17319 17381 17456
subst 17322 2731 17319 17457 17454
* 4068 17335
+ 51 270
* 4068 17460
= 17461 1
+ 17335 17335
+ 17460 17460
= 17464 1
+ 51 17336
+ 270 17460
+ 51 17467
= 17468 238
refl 17466
law 17470
subst 17469 17336 17318 17348 17471
+ 17460 1
= 17473 17339
spec 6911 263 6912
spec 17474 17335 17475
subst 17465 17466 17319 17472 17476
* 51 17335
+ 17478 17478
* 51 17460
+ 17480 17480
= 17481 1
+ 17335 17478
+ 17460 17480
= 17484 17473
= 17480 1
+ 3497 7905
+ 3497 7971
= 17488 1
+ 51 7905
+ 51 7971
= 17491 238
refl 17490
law 17493
subst 17492 7905 263 17431 17494
= 17488 17435
refl 17487
law 17497
subst 17496 3497 51 3789 17498
subst 17489 17490 17335 17495 17499
spec 7049 263 7055
subst 17486 17487 17335 17500 17501
refl 17483
law 17503
subst 17485 17478 17335 17502 17504
+ 1 17480
= 17481 17506
refl 17479
law 17508
subst 17507 17478 17335 17502 17509
subst 17482 17483 17463 17505 17510
spec 6979 17335 6985
subst 17462 17479 17463 17511 17512
subst 17462 17463 17319 17477 17513
* 4068 1236
* 4068 1238
= 17516 6977
= 1238 1
= 1 17351
= 17351 1
+ 263 0
s 17521
+ 270 0
s 17523
= 17524 198
add0 263
law 17526
refl 17522
law 17528
subst 17525 17521 263 17527 17529
addS 263 0
law 17531
subst 17520 17522 1236 17530 17532
refl 17349
law 17534
subst 17519 17349 1236 17533 17535
subst 17518 17349 17335 17357 17536
refl 17515
law 17538
subst 17517 1236 17335 17537 17539
* 1 1238
= 17315 17541
refl 14999
law 17543
subst 17542 221 4068 4089 17544
subst 17316 17515 17459 17540 17545
subst 17316 17459 17319 17514 17546
subst 17316 17319 2731 17458 17547
subst 17314 14999 2731 17548 3102
mp 16411 17260 17549
mp 16344 3102 3102
intro 17551
intro 17552
mp 16346 17550 17553
intro 17554
dne 17555
mp 16299 3102 3102
intro 17557
intro 17558
mp 16332 17556 17559
intro 17560
dne 17561
mp 16299 16320 17562
subst 16286 282 282 16288 17563
subst 16144 16202 16171 16277 17564
mp 16120 16200 17565
* 132 343
= 1 263
refl 289
law 17569
subst 17568 289 17567 3102 17570
* 254 343
= 1 17572
= 17572 1
* 132 7540
* 254 7540
= 17576 1
* 132 4068
+ 3499 17578
* 254 4068
+ 3500 17580
= 17581 1
+ 132 17578
+ 254 17580
= 17584 7217
= 17580 1
+ 3499 3499
+ 3500 3500
= 17588 1
+ 132 3499
+ 254 3500
= 17591 7217
spec 53 132 3102
refl 17590
law 17594
subst 17592 3499 132 17593 17595
+ 1 3500
= 17588 17597
refl 17587
law 17599
subst 17598 3499 132 17593 17600
subst 17589 17590 7463 17596 17601
* 254 238
+ 3500 1540
= 17603 17604
* 282 8
+ 2100 2102
= 17606 17607
all 17608
spec 74 132 3102
spec 17609 51 17610
spec 17605 51 17611
subst 17586 17587 7463 17602 17612
refl 17583
law 17614
subst 17585 17578 7463 17613 17615
+ 1 17580
= 17581 17617
refl 17579
law 17619
subst 17618 3499 132 17593 17620
subst 17582 17583 7464 17616 17621
spec 17605 4068 17611
subst 17577 17579 7464 17622 17623
= 17572 1540
refl 17567
law 17626
subst 17625 343 7540 7650 17627
subst 17574 17575 7464 17624 17628
subst 17573 17567 7464 17629 17627
subst 9628 7464 17567 17630 9633
subst 9628 17567 289 17571 17631
+ 1307 5046
= 14387 17633
imp 17634 89
all 17635
imp 17636 89
imp 17637 89
all 17638
imp 17639 89
+ 282 4700
= 14186 17641
imp 17642 89
all 17643
imp 17644 89
imp 17645 89
all 17646
imp 17647 89
+ 343 4698
+ 343 4700
= 17649 17650
imp 17651 89
all 17652
imp 17653 89
imp 17654 89
all 17655
imp 17656 89
+ 343 5043
+ 343 5046
= 17658 17659
imp 17660 89
all 17661
imp 17662 89
imp 17663 89
all 17664
imp 17665 89
= 14378 16130
imp 17667 89
all 17668
imp 17669 89
imp 17670 89
all 17671
imp 17672 89
+ 10735 5046
= 16129 17674
imp 17675 89
all 17676
imp 17677 89
imp 17678 89
all 17679
imp 17680 89
imp 17673 17681
imp 17666 17682
+ 343 349
+ 343 351
= 17684 17685
imp 17686 89
all 17687
imp 17688 89
imp 17689 89
all 17690
imp 17691 89
+ 10755 349
+ 10735 351
= 17693 17694
imp 17695 89
all 17696
imp 17697 89
imp 17698 89
all 17699
imp 17700 89
imp 16160 17701
imp 17692 17702
all 17703
+ 343 5415
+ 132 5418
= 17705 17706
imp 17707 89
all 17708
imp 17709 89
imp 17710 89
all 17711
imp 17712 89
+ 10755 5415
+ 151 5418
= 17714 17715
imp 17716 89
all 17717
imp 17718 89
imp 17719 89
all 17720
imp 17721 89
imp 16185 17722
imp 17713 17723
all 17724
all 17725
+ 254 1756
+ 132 1758
= 17727 17728
imp 17729 89
all 17730
imp 17731 89
imp 17732 89
all 17733
imp 17734 89
= 8056 1771
imp 17736 89
all 17737
imp 17738 89
imp 17739 89
all 17740
imp 17741 89
+ 2120 1756
+ 151 1758
= 17743 17744
imp 17745 89
all 17746
imp 17747 89
imp 17748 89
all 17749
imp 17750 89
imp 17742 17751
imp 17735 17752
all 17753
all 17754
all 17755
spec 2135 270 3102
spec 17756 343 17757
spec 17726 343 17758
spec 17704 1 17759
spec 17683 132 17760
= 14387 16130
imp 17762 89
all 17763
imp 17764 89
imp 17765 89
all 17766
imp 17767 89
spec 2145 270 3102
spec 17768 343 17769
mp 17657 17761 17770
= 14177 14187
imp 17772 89
all 17773
imp 17774 89
imp 17775 89
all 17776
imp 17777 89
imp 17648 89
imp 17778 17779
+ 254 4698
= 17781 17641
imp 17782 89
all 17783
imp 17784 89
imp 17785 89
all 17786
imp 17787 89
= 14205 14187
imp 17789 89
all 17790
imp 17791 89
imp 17792 89
all 17793
imp 17794 89
imp 17795 89
imp 17788 17796
imp 17797 89
= 1237 4372
imp 17799 89
all 17800
imp 17801 89
+ 4377 263
= 132 17803
imp 17804 89
all 17805
imp 17806 89
imp 17807 89
imp 17802 17808
imp 17809 89
= 1255 4387
imp 17811 89
all 17812
imp 17813 89
+ 4392 289
= 17 17815
imp 17816 89
all 17817
imp 17818 89
imp 17819 89
imp 17814 17820
imp 17821 89
imp 17822 89
imp 17810 17823
imp 17824 89
imp 17825 89
imp 14092 17826
imp 17827 89
imp 17828 89
imp 253 17829
imp 17830 89
imp 17831 89
imp 237 17832
imp 17833 89
imp 17834 89
all 17835
imp 17836 89
imp 17837 89
all 17838
imp 17839 89
imp 17840 89
all 17841
imp 17842 89
imp 17843 89
all 17844
imp 17845 89
= 3851 14260
imp 17847 89
all 17848
imp 17849 89
+ 14265 270
= 132 17851
imp 17852 89
all 17853
imp 17854 89
imp 17855 89
imp 17850 17856
imp 17857 89
imp 17858 14289
imp 17859 89
imp 17860 89
imp 14256 17861
imp 17862 89
imp 17863 89
imp 253 17864
imp 17865 89
imp 17866 89
imp 237 17867
imp 17868 89
imp 17869 89
all 17870
imp 17871 89
imp 17872 89
all 17873
imp 17874 89
imp 17875 89
all 17876
imp 17877 89
imp 17878 89
all 17879
imp 17880 89
+ 282 5043
+ 289 5046
= 17882 17883
imp 17884 89
all 17885
imp 17886 89
imp 17887 89
all 17888
imp 17889 89
imp 17890 14396
imp 17891 89
= 14407 14388
imp 17893 89
all 17894
imp 17895 89
imp 17896 89
all 17897
imp 17898 89
= 14378 17883
imp 17900 89
all 17901
imp 17902 89
imp 17903 89
all 17904
imp 17905 89
imp 17906 89
imp 17899 17907
imp 17908 89
imp 17892 17909
imp 16459 17910
imp 17881 17911
+ 263 351
= 14579 17913
imp 17914 89
all 17915
imp 17916 89
imp 17917 89
all 17918
imp 17919 89
imp 17920 14597
imp 17921 89
= 14608 17913
imp 17923 89
all 17924
imp 17925 89
imp 17926 89
all 17927
imp 17928 89
imp 17929 89
imp 14607 17930
imp 17931 89
imp 17922 17932
imp 14578 17933
imp 14513 17934
all 17935
= 256 6275
imp 17937 89
all 17938
imp 17939 89
imp 17940 14651
all 17941
all 17942
all 17943
all 17944
all 17945
* 13759 117
s 17947
= 1347 17948
imp 17949 89
all 17950
imp 17951 89
* 1 17948
+ 17953 282
= 132 17954
imp 17955 89
all 17956
imp 17957 89
imp 17958 89
imp 17952 17959
imp 17960 89
* 13759 5
s 17962
= 256 17963
imp 17964 89
all 17965
imp 17966 89
* 1 17963
+ 17968 254
= 17 17969
imp 17970 89
all 17971
imp 17972 89
imp 17973 89
imp 17967 17974
imp 17975 89
imp 17976 89
imp 17961 17977
imp 17978 89
imp 17979 89
imp 17946 17980
imp 17981 89
imp 17982 89
imp 253 17983
imp 17984 89
imp 17985 89
imp 237 17986
imp 17987 89
imp 17988 89
all 17989
imp 17990 89
imp 17991 89
all 17992
imp 17993 89
imp 17994 89
all 17995
imp 17996 89
imp 17997 89
all 17998
imp 17999 89
+ 270 5418
= 14704 18001
imp 18002 89
all 18003
imp 18004 89
imp 18005 89
all 18006
imp 18007 89
imp 18008 14722
imp 18009 89
+ 282 5415
= 18011 14714
imp 18012 89
all 18013
imp 18014 89
imp 18015 89
all 18016
imp 18017 89
= 14733 18001
imp 18019 89
all 18020
imp 18021 89
imp 18022 89
all 18023
imp 18024 89
imp 18025 89
imp 18018 18026
imp 18027 89
imp 18010 18028
imp 16715 18029
imp 18000 18030
all 18031
all 18032
imp 8215 16835
all 18034
all 18035
all 18036
all 18037
all 18038
= 1347 8223
imp 18040 89
all 18041
imp 18042 89
+ 8228 282
= 132 18044
imp 18045 89
all 18046
imp 18047 89
imp 18048 89
imp 18043 18049
imp 18050 89
= 256 8238
imp 18052 89
all 18053
imp 18054 89
+ 8243 254
= 17 18056
imp 18057 89
all 18058
imp 18059 89
imp 18060 89
imp 18055 18061
imp 18062 89
imp 18063 89
imp 18051 18064
imp 18065 89
imp 18066 89
imp 18039 18067
imp 18068 89
imp 18069 89
imp 253 18070
imp 18071 89
imp 18072 89
imp 237 18073
imp 18074 89
imp 18075 89
all 18076
imp 18077 89
imp 18078 89
all 18079
imp 18080 89
imp 18081 89
all 18082
imp 18083 89
imp 18084 89
all 18085
imp 18086 89
= 8056 11182
imp 18088 89
all 18089
imp 18090 89
imp 18091 89
all 18092
imp 18093 89
+ 0 1758
= 8825 18095
imp 18096 89
all 18097
imp 18098 89
imp 18099 89
all 18100
imp 18101 89
imp 18102 89
imp 18094 18103
imp 18104 89
= 17727 18095
imp 18106 89
all 18107
imp 18108 89
imp 18109 89
all 18110
imp 18111 89
+ 132 1756
= 18113 11182
imp 18114 89
all 18115
imp 18116 89
imp 18117 89
all 18118
imp 18119 89
imp 18120 89
imp 18112 18121
imp 18122 89
imp 18105 18123
imp 16889 18124
imp 18087 18125
all 18126
all 18127
all 18128
imp 8279 16974
all 18130
all 18131
all 18132
all 18133
all 18134
= 1347 8287
imp 18136 89
all 18137
imp 18138 89
+ 8292 282
= 132 18140
imp 18141 89
all 18142
imp 18143 89
imp 18144 89
imp 18139 18145
imp 18146 89
= 256 8302
imp 18148 89
all 18149
imp 18150 89
+ 8307 254
= 17 18152
imp 18153 89
all 18154
imp 18155 89
imp 18156 89
imp 18151 18157
imp 18158 89
imp 18159 89
imp 18147 18160
imp 18161 89
imp 18162 89
imp 18135 18163
imp 18164 89
imp 18165 89
imp 253 18166
imp 18167 89
imp 18168 89
imp 237 18169
imp 18170 89
imp 18171 89
all 18172
imp 18173 89
imp 18174 89
all 18175
imp 18176 89
imp 18177 89
all 18178
imp 18179 89
imp 18180 89
all 18181
imp 18182 89
imp 5704 16974
all 18184
all 18185
all 18186
all 18187
all 18188
= 1237 5714
imp 18190 89
all 18191
imp 18192 89
+ 5719 263
= 132 18194
imp 18195 89
all 18196
imp 18197 89
imp 18198 89
imp 18193 18199
imp 18200 89
= 1255 5729
imp 18202 89
all 18203
imp 18204 89
+ 5734 289
= 17 18206
imp 18207 89
all 18208
imp 18209 89
imp 18210 89
imp 18205 18211
imp 18212 89
imp 18213 89
imp 18201 18214
imp 18215 89
imp 18216 89
imp 18189 18217
imp 18218 89
imp 18219 89
imp 253 18220
imp 18221 89
imp 18222 89
imp 237 18223
imp 18224 89
imp 18225 89
all 18226
imp 18227 89
imp 18228 89
all 18229
imp 18230 89
imp 18231 89
all 18232
imp 18233 89
imp 18234 89
all 18235
imp 18236 89
+ 282 1436
= 8852 18238
imp 18239 89
all 18240
imp 18241 89
imp 18242 89
all 18243
imp 18244 89
+ 0 1436
= 5570 18246
imp 18247 89
all 18248
imp 18249 89
imp 18250 89
all 18251
imp 18252 89
imp 18253 89
imp 18245 18254
imp 18255 89
+ 254 1434
= 18257 18246
imp 18258 89
all 18259
imp 18260 89
imp 18261 89
all 18262
imp 18263 89
= 8083 18238
imp 18265 89
all 18266
imp 18267 89
imp 18268 89
all 18269
imp 18270 89
imp 18271 89
imp 18264 18272
imp 18273 89
imp 18256 18274
imp 18237 18275
imp 18183 18276
all 18277
all 18278
all 18279
all 18280
+ 2166 5265
= 18282 5268
imp 18283 89
all 18284
imp 18285 89
imp 18286 89
all 18287
imp 18288 89
+ 2180 5265
= 18290 5277
imp 18291 89
all 18292
imp 18293 89
imp 18294 89
all 18295
imp 18296 89
imp 18297 89
imp 18289 18298
imp 18299 89
imp 18300 89
imp 5263 18301
imp 18302 89
imp 329 18303
imp 314 18304
imp 298 18305
imp 279 18306
imp 2151 18307
all 18308
all 18309
all 18310
all 18311
all 18312
imp 18313 2241
imp 18314 89
imp 18315 89
imp 253 18316
imp 18317 89
imp 18318 89
imp 237 18319
imp 18320 89
imp 18321 89
all 18322
imp 18323 89
imp 18324 89
all 18325
imp 18326 89
imp 18327 89
all 18328
imp 18329 89
imp 18330 89
all 18331
imp 18332 89
imp 2266 18307
all 18334
all 18335
all 18336
all 18337
all 18338
imp 18339 2307
imp 18340 89
imp 18341 89
imp 253 18342
imp 18343 89
imp 18344 89
imp 237 18345
imp 18346 89
imp 18347 89
all 18348
imp 18349 89
imp 18350 89
all 18351
imp 18352 89
imp 18353 89
all 18354
imp 18355 89
imp 18356 89
all 18357
imp 18358 89
+ 282 2169
= 5517 18360
imp 18361 89
all 18362
imp 18363 89
imp 18364 89
all 18365
imp 18366 89
+ 0 2169
= 5589 18368
imp 18369 89
all 18370
imp 18371 89
imp 18372 89
all 18373
imp 18374 89
imp 18375 89
imp 18367 18376
imp 18377 89
+ 254 2167
= 18379 18368
imp 18380 89
all 18381
imp 18382 89
imp 18383 89
all 18384
imp 18385 89
+ 132 2167
= 18387 18360
imp 18388 89
all 18389
imp 18390 89
imp 18391 89
all 18392
imp 18393 89
imp 18394 89
imp 18386 18395
imp 18396 89
imp 18378 18397
imp 18359 18398
imp 18333 18399
all 18400
all 18401
all 18402
all 18403
all 18404
spec 2376 270 3102
spec 18405 263 18406
spec 18281 132 18407
spec 18129 5 18408
spec 18033 1 18409
spec 17936 117 18410
spec 17912 17 18411
mp 17846 18412 3102
mp 15968 18413 3102
= 1255 14842
imp 18415 89
all 18416
imp 18417 89
+ 14847 289
= 17 18419
imp 18420 89
all 18421
imp 18422 89
imp 18423 89
imp 18418 18424
imp 18425 89
imp 18426 89
imp 14840 18427
imp 18428 89
imp 18429 89
imp 2389 18430
imp 18431 89
imp 18432 89
all 18433
imp 18434 89
imp 18435 89
all 18436
imp 18437 89
imp 1745 2569
all 18439
all 18440
* 1571 5
s 18442
= 1237 18443
imp 18444 89
all 18445
imp 18446 89
* 1 18443
+ 18448 263
= 17 18449
imp 18450 89
all 18451
imp 18452 89
imp 18453 89
imp 18447 18454
imp 18455 89
imp 18456 89
imp 18441 18457
imp 18458 89
imp 18459 89
imp 2389 18460
imp 18461 89
imp 18462 89
all 18463
imp 18464 89
imp 18465 89
all 18466
imp 18467 89
imp 17881 17892
imp 18468 18469
imp 1422 2569
all 18471
all 18472
* 6843 5
s 18474
= 3851 18475
imp 18476 89
all 18477
imp 18478 89
* 1 18475
+ 18480 270
= 17 18481
imp 18482 89
all 18483
imp 18484 89
imp 18485 89
imp 18479 18486
imp 18487 89
imp 18488 89
imp 18473 18489
imp 18490 89
imp 18491 89
imp 2389 18492
imp 18493 89
imp 18494 89
all 18495
imp 18496 89
imp 18497 89
all 18498
imp 18499 89
imp 14513 17922
imp 18500 18501
all 18502
imp 2155 2569
all 18504
all 18505
* 1335 5
s 18507
= 256 18508
imp 18509 89
all 18510
imp 18511 89
* 1 18508
+ 18513 254
= 17 18514
imp 18515 89
all 18516
imp 18517 89
imp 18518 89
imp 18512 18519
imp 18520 89
imp 18521 89
imp 18506 18522
imp 18523 89
imp 18524 89
imp 2389 18525
imp 18526 89
imp 18527 89
all 18528
imp 18529 89
imp 18530 89
all 18531
imp 18532 89
= 14704 17706
imp 18534 89
all 18535
imp 18536 89
imp 18537 89
all 18538
imp 18539 89
imp 18540 14722
imp 18541 89
imp 18000 18542
imp 18533 18543
all 18544
all 18545
spec 18546 132 3102
spec 18503 117 18547
spec 18470 17 18548
mp 18438 18549 3102
mp 17846 18550 3102
mp 17798 18414 18551
mp 17648 3102 3102
intro 18553
intro 18554
mp 17780 18552 18555
intro 18556
dne 18557
mp 17648 17771 18558
subst 17640 16171 16171 16251 18559
subst 16137 9618 289 17632 18560
mp 16112 17566 18561
mp 16094 3102 18562
+ 117 4700
= 4709 18564
imp 18565 89
all 18566
imp 18567 89
imp 18568 89
all 18569
imp 18570 89
= 5055 14908
imp 18572 89
all 18573
imp 18574 89
imp 18575 89
all 18576
imp 18577 89
= 14407 16130
imp 18579 89
all 18580
imp 18581 89
imp 18582 89
all 18583
imp 18584 89
= 5055 16130
imp 18586 89
all 18587
imp 18588 89
imp 18589 89
all 18590
imp 18591 89
imp 18585 18592
imp 18578 18593
= 5078 352
imp 18595 89
all 18596
imp 18597 89
imp 18598 89
all 18599
imp 18600 89
= 5078 364
imp 18602 89
all 18603
imp 18604 89
imp 18605 89
all 18606
imp 18607 89
imp 16160 18608
imp 18601 18609
all 18610
spec 16196 254 16197
spec 18611 5 18612
spec 18594 0 18613
+ 239 48
+ 5602 16201
= 18616 1
+ 5 0
add0 5
law 18619
+ 5 48
+ 17 16201
= 18622 25
spec 49 1 3102
refl 18621
law 18625
subst 18623 48 0 18624 18626
+ 1 16201
= 18616 18628
spec 56 5 3102
refl 18615
law 18631
subst 18629 239 5 18630 18632
subst 18617 18621 18618 18627 18633
subst 18617 18618 5 18620 18634
+ 16544 5046
= 14387 18636
imp 18637 89
all 18638
imp 18639 89
imp 18640 89
all 18641
imp 18642 89
refl 254
law 18644
imp 16552 18643
spec 16317 18615 16318
spec 18646 254 18647
mp 16330 3102 3102
intro 18649
intro 18650
mp 16332 17556 18651
intro 18652
dne 18653
mp 16330 18648 18654
subst 18643 254 254 18645 18655
subst 18592 18615 5 18635 18656
mp 18571 18614 18657
mp 17778 3102 3102
intro 18659
intro 18660
mp 17780 18552 18661
intro 18662
dne 18663
mp 17778 18658 18664
mp 16101 18563 18665
intro 18666
mp 16104 3102 18667
intro 18668
gen 18669
mp 15970 3102 18670
intro 18671
dne 18672
mp 16087 3102 18673
intro 18674
gen 18675
mp 15973 16070 18676
intro 18677
dne 18678
mp 15920 3102 18679
intro 18680
gen 18681
mp 15725 3102 18682
intro 18683
dne 18684
mp 15903 3102 18685
intro 18686
gen 18687
mp 15728 15886 18688
intro 18689
dne 18690
intro 18691
mp 15564 3102 3102
intro 18693
intro 18694
mp 15566 3102 18695
intro 18696
dne 18697
mp 15564 18692 18698
intro 18699
mp 15562 3102 3102
intro 18701
intro 18702
mp 15566 3102 18703
intro 18704
dne 18705
mp 15562 18700 18706
intro 18707
mp 15567 18708 3102
mp 15688 3102 18709
intro 18710
gen 18711
mp 15569 15671 18712
intro 18713
dne 18714
intro 18715
intro 18716
gen 18717
gen 18718
gen 18719
intro 18720
gen 18721
mp 15061 15535 18722
intro 18723
gen 18724
mp 2719 14953 18725
intro 18726
* 5 270
s 18728
+ 18729 1
= 18730 2399
imp 18731 89
all 18732
imp 18733 89
+ 2404 18728
= 132 18735
imp 18736 89
all 18737
imp 18738 89
imp 18739 89
imp 18734 18740
imp 18741 89
imp 787 18742
imp 1298 18743
all 18744
all 18745
= 281 2574
imp 18747 89
all 18748
imp 18749 89
+ 2579 117
= 17 18751
imp 18752 89
all 18753
imp 18754 89
imp 18755 89
imp 18750 18756
imp 18757 89
imp 18758 89
imp 18746 18759
imp 18760 89
imp 18761 89
imp 2389 18762
imp 18763 89
imp 18764 89
all 18765
imp 18766 89
imp 18767 89
all 18768
imp 18769 89
= 17 9387
imp 18771 89
imp 18770 18772
imp 18773 89
imp 18774 89
all 18775
imp 18776 89
* 5 1988
s 18778
+ 18779 1
= 18780 2399
imp 18781 89
all 18782
imp 18783 89
+ 2404 18778
= 132 18785
imp 18786 89
all 18787
imp 18788 89
imp 18789 89
imp 18784 18790
imp 18791 89
imp 787 18792
imp 1976 18793
all 18794
all 18795
imp 18796 15551
imp 18797 89
imp 18798 89
imp 2389 18799
imp 18800 89
imp 18801 89
all 18802
imp 18803 89
imp 18804 89
all 18805
imp 18806 89
= 117 7583
imp 18808 89
imp 18807 18809
imp 18810 89
imp 18811 89
all 18812
imp 18813 89
* 255 17
s 18815
= 7 18816
imp 18817 89
all 18818
imp 18819 89
* 1 18816
+ 18821 5
= 117 18822
imp 18823 89
all 18824
imp 18825 89
imp 18826 89
imp 18820 18827
imp 18828 89
imp 18829 89
all 18830
= 254 780
imp 18832 89
all 18833
imp 18834 89
imp 18835 89
imp 769 18836
imp 18837 89
imp 18838 89
all 18839
imp 18840 89
all 18841
spec 797 5 3102
spec 18842 1 18843
spec 795 117 18844
* 5 344
s 18846
+ 18847 1
= 18848 2399
imp 18849 89
all 18850
imp 18851 89
+ 2404 18846
= 132 18853
imp 18854 89
all 18855
imp 18856 89
imp 18857 89
imp 18852 18858
imp 18859 89
imp 787 18860
imp 2845 18861
all 18862
all 18863
imp 18864 15613
imp 18865 89
imp 18866 89
imp 2389 18867
imp 18868 89
imp 18869 89
all 18870
imp 18871 89
imp 18872 89
all 18873
imp 18874 89
= 132 7669
imp 18876 89
imp 18875 18877
imp 18878 89
imp 18879 89
all 18880
imp 18881 89
spec 18880 1 3102
= 132 2382
imp 18884 89
all 18885
imp 18886 89
imp 18887 89
imp 2381 18888
imp 18889 89
= 282 780
imp 18891 89
all 18892
imp 18893 89
imp 18894 89
imp 769 18895
imp 18896 89
= 282 18735
imp 18898 89
all 18899
imp 18900 89
imp 18901 89
imp 18734 18902
imp 18903 89
imp 18897 18904
imp 1298 18905
all 18906
all 18907
= 174 2574
imp 18909 89
all 18910
imp 18911 89
+ 2579 17
= 132 18913
imp 18914 89
all 18915
imp 18916 89
imp 18917 89
imp 18912 18918
imp 18919 89
imp 18920 89
imp 18908 18921
imp 18922 89
imp 18923 89
imp 18890 18924
imp 18925 89
imp 18926 89
all 18927
imp 18928 89
spec 18805 17 3102
s 5602
= 222 18931
imp 18932 89
all 18933
imp 18934 89
* 1 18931
+ 18936 51
= 117 18937
imp 18938 89
all 18939
imp 18940 89
imp 18941 89
imp 18935 18942
imp 18943 89
* 2397 132
s 18945
= 2498 18946
imp 18947 89
all 18948
imp 18949 89
* 1 18946
+ 18951 2496
= 254 18952
imp 18953 89
all 18954
imp 18955 89
imp 18956 89
imp 18950 18957
imp 18958 89
imp 1163 18959
imp 659 18960
all 18961
all 18962
imp 18963 18830
imp 18964 89
imp 18965 89
imp 18944 18966
imp 18967 89
spec 18927 5 3102
mp 18944 3102 3102
= 174 1254
imp 18971 89
all 18972
imp 18973 89
= 281 1236
imp 18975 89
all 18976
imp 18977 89
= 7 838
imp 18979 89
all 18980
imp 18981 89
* 1 838
+ 18983 5
= 282 18984
imp 18985 89
all 18986
imp 18987 89
imp 18988 89
imp 18982 18989
imp 18990 89
s 280
* 18992 254
s 18993
= 18730 18994
imp 18995 89
all 18996
imp 18997 89
* 1 18994
+ 18999 18728
= 282 19000
imp 19001 89
all 19002
imp 19003 89
imp 19004 89
imp 18998 19005
imp 19006 89
imp 18991 19007
imp 18978 19008
* 2397 282
s 19010
= 18780 19011
imp 19012 89
all 19013
imp 19014 89
* 1 19011
+ 19016 18778
= 289 19017
imp 19018 89
all 19019
imp 19020 89
imp 19021 89
imp 19015 19022
imp 19023 89
imp 972 19024
imp 15573 19025
all 19026
spec 19027 5 3102
spec 19009 1 19028
= 7258 1254
imp 19030 89
all 19031
imp 19032 89
+ 263 1
= 19034 5
imp 19035 89
all 19036
imp 19037 89
= 281 5
imp 19039 89
all 19040
imp 19041 89
imp 19038 19042
imp 1692 19043
= 262 17
imp 19045 89
all 19046
imp 19047 89
= 262 5
imp 19049 89
all 19050
imp 19051 89
imp 113 19052
imp 19048 19053
all 19054
spec 130 6 3102
spec 19055 282 19056
spec 19044 1346 19057
mp 659 19058 3102
spec 107 282 3102
mp 19033 19059 19060
mp 18974 19029 19061
mp 1163 19062 3102
intro 19063
intro 19064
gen 19065
gen 19066
mp 18963 3102 19067
mp 18829 19068 3102
intro 19069
mp 18965 18970 19070
intro 19071
mp 18968 18969 19072
intro 19073
mp 18929 18930 19074
intro 19075
mp 18807 3102 19076
* 299 17
s 19078
= 2396 19079
imp 19080 89
all 19081
imp 19082 89
* 1 19079
+ 19084 2394
= 117 19085
imp 19086 89
all 19087
imp 19088 89
imp 19089 89
imp 19083 19090
imp 19091 89
= 262 19079
imp 19093 89
all 19094
imp 19095 89
+ 19084 132
= 117 19097
imp 19098 89
all 19099
imp 19100 89
imp 19101 89
imp 19096 19102
imp 19103 89
* 14961 117
s 19105
= 256 19106
imp 19107 89
all 19108
imp 19109 89
* 1 19106
+ 19111 254
= 132 19112
imp 19113 89
all 19114
imp 19115 89
imp 19116 89
imp 19110 19117
imp 19118 89
= 7 19106
imp 19120 89
all 19121
imp 19122 89
+ 19111 5
= 132 19124
imp 19125 89
all 19126
imp 19127 89
imp 19128 89
imp 19123 19129
imp 19130 89
= 132 1
imp 19131 19132
imp 19119 19133
* 1582 132
s 19135
= 174 19136
imp 19137 89
all 19138
imp 19139 89
* 1 19136
+ 19141 17
= 254 19142
imp 19143 89
all 19144
imp 19145 89
imp 19146 89
imp 19140 19147
imp 19148 89
= 7 19136
imp 19150 89
all 19151
imp 19152 89
+ 19141 5
= 254 19154
imp 19155 89
all 19156
imp 19157 89
imp 19158 89
imp 19153 19159
imp 19160 89
imp 19161 109
imp 19149 19162
all 19163
= 174 838
imp 19165 89
all 19166
imp 19167 89
+ 18983 17
= 282 19169
imp 19170 89
all 19171
imp 19172 89
imp 19173 89
imp 19168 19174
imp 19175 89
imp 18991 109
imp 19176 19177
all 19178
all 19179
= 289 912
imp 19181 89
all 19182
imp 19183 89
imp 19184 89
imp 910 19185
imp 19186 89
= 289 1036
imp 19188 89
all 19189
imp 19190 89
imp 19191 89
imp 1035 19192
imp 19193 89
imp 19194 109
imp 19187 19195
all 19196
all 19197
all 19198
spec 1049 17 3102
spec 19199 5 19200
spec 19180 261 19201
spec 19164 117 19202
spec 19134 7583 19203
mp 19104 19204 3102
= 256 255
imp 19206 89
all 19207
imp 19208 89
= 1347 1346
imp 19210 89
all 19211
imp 19212 89
* 1346 117
s 19214
= 7 19215
imp 19216 89
all 19217
imp 19218 89
* 1 19215
+ 19220 5
= 132 19221
imp 19222 89
all 19223
imp 19224 89
imp 19225 89
imp 19219 19226
imp 19227 89
= 2451 19106
imp 19229 89
all 19230
imp 19231 89
+ 19111 2449
= 132 19233
imp 19234 89
all 19235
imp 19236 89
imp 19237 89
imp 19232 19238
imp 19239 89
imp 19228 19240
imp 19213 19241
imp 18974 18960
all 19243
spec 19244 132 3102
spec 19242 1 19245
spec 97 261 3102
mp 19209 19246 19247
mp 18829 19248 3102
mp 19092 19205 19249
mp 18808 19077 19250
intro 19251
mp 18811 18883 19252
intro 19253
mp 18882 3102 19254
intro 19255
gen 19256
mp 18831 18845 19257
intro 19258
dne 19259
intro 19260
mp 2483 3102 3102
intro 19262
intro 19263
mp 2485 3102 19264
intro 19265
dne 19266
mp 2483 19261 19267
intro 19268
mp 2467 3102 3102
intro 19270
intro 19271
mp 2485 3102 19272
intro 19273
dne 19274
mp 2467 19269 19275
intro 19276
mp 2486 3102 3102
intro 19278
intro 19279
mp 2488 3102 19280
intro 19281
dne 19282
mp 2486 19277 19283
intro 19284
mp 2389 3102 3102
intro 19286
intro 19287
mp 2488 3102 19288
intro 19289
dne 19290
mp 2389 19285 19291
intro 19292
mp 2489 19293 3102
mp 18814 3102 19294
intro 19295
gen 19296
mp 2491 3102 19297
intro 19298
dne 19299
mp 18777 3102 19300
intro 19301
gen 19302
mp 2494 3102 19303
intro 19304
dne 19305
intro 19306
gen 19307
gen 19308
gen 19309
mp 2553 18727 19310
intro 19311
= 262 18931
imp 19313 89
all 19314
imp 19315 89
+ 18936 132
= 117 19317
imp 19318 89
all 19319
imp 19320 89
imp 19321 89
imp 19316 19322
imp 19323 89
= 7 18931
imp 19325 89
all 19326
imp 19327 89
+ 18936 5
= 117 19329
imp 19330 89
all 19331
imp 19332 89
imp 19333 89
imp 19328 19334
imp 19335 89
= 117 1
imp 19336 19337
imp 19324 19338
= 174 224
imp 19340 89
all 19341
imp 19342 89
+ 229 17
= 132 19344
imp 19345 89
all 19346
imp 19347 89
imp 19348 89
imp 19343 19349
imp 19350 89
= 7 224
imp 19352 89
all 19353
imp 19354 89
+ 229 5
= 132 19356
imp 19357 89
all 19358
imp 19359 89
imp 19360 89
imp 19355 19361
imp 19362 89
imp 19363 109
imp 19351 19364
all 19365
= 282 912
imp 19367 89
all 19368
imp 19369 89
imp 19370 89
imp 910 19371
imp 19372 89
= 282 1036
imp 19374 89
all 19375
imp 19376 89
imp 19377 89
imp 1035 19378
imp 19379 89
imp 19380 109
imp 19373 19381
all 19382
all 19383
all 19384
spec 1049 5 3102
spec 19385 1 19386
spec 1047 0 19387
spec 19366 17 19388
spec 19339 51 19389
mp 2428 19390 3102
mp 2389 19391 3102
intro 19392
mp 2428 3102 3102
intro 19394
intro 19395
mp 2430 3102 19396
intro 19397
dne 19398
mp 2428 19393 19399
intro 19400
mp 2416 3102 3102
intro 19402
intro 19403
mp 2430 3102 19404
intro 19405
dne 19406
mp 2416 19401 19407
intro 19408
mp 2431 3102 3102
intro 19410
intro 19411
mp 2433 3102 19412
intro 19413
dne 19414
mp 2431 19409 19415
intro 19416
mp 2433 3102 19288
intro 19418
dne 19419
mp 2389 19417 19420
intro 19421
mp 2434 19422 3102
mp 3543 3102 19423
intro 19424
gen 19425
mp 2436 3102 19426
intro 19427
dne 19428
mp 1843 3102 19429
intro 19430
gen 19431
mp 2439 3102 19432
intro 19433
dne 19434
intro 19435
gen 19436
gen 19437
mp 2444 19312 19438
intro 19439
+ 10735 671
= 19441 2338
imp 19442 89
all 19443
imp 19444 89
imp 19445 89
all 19446
imp 19447 89
+ 10735 673
= 2349 19449
imp 19450 89
all 19451
imp 19452 89
imp 19453 89
all 19454
imp 19455 89
+ 10755 1312
= 4313 19457
imp 19458 89
all 19459
imp 19460 89
imp 19461 89
all 19462
imp 19463 89
+ 10755 1310
= 19465 1324
imp 19466 89
all 19467
imp 19468 89
imp 19469 89
all 19470
imp 19471 89
= 4313 1324
imp 19473 89
all 19474
imp 19475 89
imp 19476 89
all 19477
imp 19478 89
imp 19472 19479
imp 19464 19480
= 4677 2015
imp 19482 89
all 19483
imp 19484 89
imp 19485 89
all 19486
imp 19487 89
= 14019 2023
imp 19489 89
all 19490
imp 19491 89
imp 19492 89
all 19493
imp 19494 89
= 4677 2023
imp 19496 89
all 19497
imp 19498 89
imp 19499 89
all 19500
imp 19501 89
imp 19495 19502
imp 19488 19503
all 19504
= 14205 18564
imp 19506 89
all 19507
imp 19508 89
imp 19509 89
all 19510
imp 19511 89
+ 17 4700
= 14177 19513
imp 19514 89
all 19515
imp 19516 89
imp 19517 89
all 19518
imp 19519 89
= 14205 19513
imp 19521 89
all 19522
imp 19523 89
imp 19524 89
all 19525
imp 19526 89
imp 19520 19527
imp 19512 19528
all 19529
all 19530
spec 1569 282 3102
spec 19531 117 19532
spec 19505 16171 19533
spec 19481 0 19534
+ 16278 1312
= 13833 19536
imp 19537 89
all 19538
imp 19539 89
imp 19540 89
all 19541
imp 19542 89
+ 16290 671
+ 254 673
= 19544 19545
imp 19546 89
all 19547
imp 19548 89
imp 19549 89
all 19550
imp 19551 89
+ 16278 1310
= 19553 1324
imp 19554 89
all 19555
imp 19556 89
imp 19557 89
all 19558
imp 19559 89
imp 19560 19543
= 14028 2015
imp 19562 89
all 19563
imp 19564 89
imp 19565 89
all 19566
imp 19567 89
imp 19495 19568
all 19569
spec 537 282 3102
spec 19570 16202 19571
spec 19561 117 19572
+ 16321 671
+ 132 673
= 19574 19575
imp 19576 89
all 19577
imp 19578 89
imp 19579 89
all 19580
imp 19581 89
imp 19582 89
imp 19552 19583
= 262 289
imp 19585 89
all 19586
imp 19587 89
= 281 289
imp 19589 89
all 19590
imp 19591 89
imp 19592 89
imp 19588 19593
imp 19594 89
imp 19584 89
imp 19596 89
imp 19595 19597
= 1347 13721
imp 19599 89
all 19600
imp 19601 89
+ 13726 282
= 17 19603
imp 19604 89
all 19605
imp 19606 89
imp 19607 89
imp 19602 19608
imp 19609 89
imp 19610 89
imp 13719 19611
imp 19612 89
imp 19613 89
imp 13703 19614
imp 19615 89
imp 19616 89
imp 253 19617
imp 19618 89
imp 19619 89
imp 237 19620
imp 19621 89
imp 19622 89
all 19623
imp 19624 89
imp 19625 89
all 19626
imp 19627 89
imp 19628 89
all 19629
imp 19630 89
imp 19631 89
all 19632
imp 19633 89
= 256 13787
imp 19635 89
all 19636
imp 19637 89
+ 13792 254
= 17 19639
imp 19640 89
all 19641
imp 19642 89
imp 19643 89
imp 19638 19644
imp 19645 89
imp 19646 89
imp 13785 19647
imp 19648 89
imp 19649 89
imp 13769 19650
imp 19651 89
imp 19652 89
imp 253 19653
imp 19654 89
imp 19655 89
imp 237 19656
imp 19657 89
imp 19658 89
all 19659
imp 19660 89
imp 19661 89
all 19662
imp 19663 89
imp 19664 89
all 19665
imp 19666 89
imp 19667 89
all 19668
imp 19669 89
= 256 263
imp 19671 89
all 19672
imp 19673 89
imp 19674 1303
imp 19675 89
+ 282 1312
= 19553 19677
imp 19678 89
all 19679
imp 19680 89
imp 19681 89
all 19682
imp 19683 89
+ 16544 1310
= 19685 1324
imp 19686 89
all 19687
imp 19688 89
imp 19689 89
all 19690
imp 19691 89
imp 19692 89
imp 19684 19693
imp 19694 89
imp 19695 89
imp 19676 19696
imp 19697 89
imp 19670 19698
imp 19634 19699
= 1237 13902
imp 19701 89
all 19702
imp 19703 89
+ 13907 263
= 132 19705
imp 19706 89
all 19707
imp 19708 89
imp 19709 89
imp 19704 19710
imp 19711 89
= 1255 13917
imp 19713 89
all 19714
imp 19715 89
+ 13922 289
= 17 19717
imp 19718 89
all 19719
imp 19720 89
imp 19721 89
imp 19716 19722
imp 19723 89
imp 19724 89
imp 19712 19725
imp 19726 89
imp 19727 89
imp 13900 19728
imp 19729 89
imp 19730 89
imp 253 19731
imp 19732 89
imp 19733 89
imp 237 19734
imp 19735 89
imp 19736 89
all 19737
imp 19738 89
imp 19739 89
all 19740
imp 19741 89
imp 19742 89
all 19743
imp 19744 89
imp 19745 89
all 19746
imp 19747 89
= 1347 13966
imp 19749 89
all 19750
imp 19751 89
+ 13971 282
= 132 19753
imp 19754 89
all 19755
imp 19756 89
imp 19757 89
imp 19752 19758
imp 19759 89
= 256 13981
imp 19761 89
all 19762
imp 19763 89
+ 13986 254
= 17 19765
imp 19766 89
all 19767
imp 19768 89
imp 19769 89
imp 19764 19770
imp 19771 89
imp 19772 89
imp 19760 19773
imp 19774 89
imp 19775 89
imp 13964 19776
imp 19777 89
imp 19778 89
imp 253 19779
imp 19780 89
imp 19781 89
imp 237 19782
imp 19783 89
imp 19784 89
all 19785
imp 19786 89
imp 19787 89
all 19788
imp 19789 89
imp 19790 89
all 19791
imp 19792 89
imp 19793 89
all 19794
imp 19795 89
+ 2166 1989
= 19797 2015
imp 19798 89
all 19799
imp 19800 89
imp 19801 89
all 19802
imp 19803 89
+ 2180 1989
= 19805 2023
imp 19806 89
all 19807
imp 19808 89
imp 19809 89
all 19810
imp 19811 89
imp 19812 89
imp 19804 19813
imp 19814 89
imp 19815 89
imp 1983 19816
imp 19817 89
imp 19796 19818
imp 19748 19819
all 19820
= 3851 4372
imp 19822 89
all 19823
imp 19824 89
+ 4377 270
= 132 19826
imp 19827 89
all 19828
imp 19829 89
imp 19830 89
imp 19825 19831
imp 19832 89
imp 19833 17823
imp 19834 89
imp 19835 89
imp 14092 19836
imp 19837 89
imp 19838 89
imp 253 19839
imp 19840 89
imp 19841 89
imp 237 19842
imp 19843 89
imp 19844 89
all 19845
imp 19846 89
imp 19847 89
all 19848
imp 19849 89
imp 19850 89
all 19851
imp 19852 89
imp 19853 89
all 19854
imp 19855 89
= 7 1988
imp 19857 89
all 19858
imp 19859 89
imp 19860 89
imp 2845 19861
imp 19862 89
+ 16782 4698
= 19864 18564
imp 19865 89
all 19866
imp 19867 89
imp 19868 89
all 19869
imp 19870 89
+ 16791 4698
= 19872 19513
imp 19873 89
all 19874
imp 19875 89
imp 19876 89
all 19877
imp 19878 89
imp 19879 89
imp 19871 19880
imp 19881 89
imp 19882 89
imp 19863 19883
imp 19884 89
imp 15968 19885
imp 19856 19886
all 19887
all 19888
= 1237 14260
imp 19890 89
all 19891
imp 19892 89
+ 14265 263
= 132 19894
imp 19895 89
all 19896
imp 19897 89
imp 19898 89
imp 19893 19899
imp 19900 89
= 1255 14275
imp 19902 89
all 19903
imp 19904 89
+ 14280 289
= 17 19906
imp 19907 89
all 19908
imp 19909 89
imp 19910 89
imp 19905 19911
imp 19912 89
imp 19913 89
imp 19901 19914
imp 19915 89
imp 19916 89
imp 14256 19917
imp 19918 89
imp 19919 89
imp 253 19920
imp 19921 89
imp 19922 89
imp 237 19923
imp 19924 89
imp 19925 89
all 19926
imp 19927 89
imp 19928 89
all 19929
imp 19930 89
imp 19931 89
all 19932
imp 19933 89
imp 19934 89
all 19935
imp 19936 89
= 1347 14325
imp 19938 89
all 19939
imp 19940 89
+ 14330 282
= 132 19942
imp 19943 89
all 19944
imp 19945 89
imp 19946 89
imp 19941 19947
imp 19948 89
= 256 14340
imp 19950 89
all 19951
imp 19952 89
+ 14345 254
= 17 19954
imp 19955 89
all 19956
imp 19957 89
imp 19958 89
imp 19953 19959
imp 19960 89
imp 19961 89
imp 19949 19962
imp 19963 89
imp 19964 89
imp 14322 19965
imp 19966 89
imp 19967 89
imp 253 19968
imp 19969 89
imp 19970 89
imp 237 19971
imp 19972 89
imp 19973 89
all 19974
imp 19975 89
imp 19976 89
all 19977
imp 19978 89
imp 19979 89
all 19980
imp 19981 89
imp 19982 89
all 19983
imp 19984 89
imp 4172 16533
imp 19986 89
+ 2166 5043
+ 117 5046
= 19988 19989
imp 19990 89
all 19991
imp 19992 89
imp 19993 89
all 19994
imp 19995 89
+ 2180 5043
= 19997 16130
imp 19998 89
all 19999
imp 20000 89
imp 20001 89
all 20002
imp 20003 89
imp 20004 89
imp 19996 20005
imp 20006 89
imp 20007 89
imp 19987 20008
imp 20009 89
imp 19985 20010
imp 19937 20011
all 20012
all 20013
all 20014
imp 1178 14453
all 20016
all 20017
all 20018
all 20019
all 20020
imp 20021 1274
imp 20022 89
imp 20023 89
imp 253 20024
imp 20025 89
imp 20026 89
imp 237 20027
imp 20028 89
imp 20029 89
all 20030
imp 20031 89
imp 20032 89
all 20033
imp 20034 89
imp 20035 89
all 20036
imp 20037 89
imp 20038 89
all 20039
imp 20040 89
imp 1339 14453
all 20042
all 20043
all 20044
all 20045
all 20046
imp 20047 1382
imp 20048 89
imp 20049 89
imp 253 20050
imp 20051 89
imp 20052 89
imp 237 20053
imp 20054 89
imp 20055 89
all 20056
imp 20057 89
imp 20058 89
all 20059
imp 20060 89
imp 20061 89
all 20062
imp 20063 89
imp 20064 89
all 20065
imp 20066 89
imp 20067 16647
imp 20041 20068
all 20069
all 20070
all 20071
all 20072
+ 17033 4607
= 20074 4610
imp 20075 89
all 20076
imp 20077 89
imp 20078 89
all 20079
imp 20080 89
+ 17042 4607
= 20082 4619
imp 20083 89
all 20084
imp 20085 89
imp 20086 89
all 20087
imp 20088 89
imp 20089 89
imp 20081 20090
imp 20091 89
imp 20092 89
imp 4605 20093
imp 20094 89
imp 329 20095
imp 314 20096
imp 298 20097
imp 279 20098
imp 1178 20099
all 20100
all 20101
all 20102
all 20103
all 20104
imp 20105 1274
imp 20106 89
imp 20107 89
imp 253 20108
imp 20109 89
imp 20110 89
imp 237 20111
imp 20112 89
imp 20113 89
all 20114
imp 20115 89
imp 20116 89
all 20117
imp 20118 89
imp 20119 89
all 20120
imp 20121 89
imp 20122 89
all 20123
imp 20124 89
imp 1339 20099
all 20126
all 20127
all 20128
all 20129
all 20130
imp 20131 1382
imp 20132 89
imp 20133 89
imp 253 20134
imp 20135 89
imp 20136 89
imp 237 20137
imp 20138 89
imp 20139 89
all 20140
imp 20141 89
imp 20142 89
all 20143
imp 20144 89
imp 20145 89
all 20146
imp 20147 89
imp 20148 89
all 20149
imp 20150 89
+ 17113 5415
= 20152 15084
imp 20153 89
all 20154
imp 20155 89
imp 20156 89
all 20157
imp 20158 89
+ 17122 5415
= 20160 15093
imp 20161 89
all 20162
imp 20163 89
imp 20164 89
all 20165
imp 20166 89
imp 20167 89
imp 20159 20168
imp 20169 89
imp 20170 89
imp 15082 20171
imp 20172 89
imp 20151 20173
imp 20125 20174
all 20175
all 20176
all 20177
all 20178
all 20179
+ 1195 4892
= 20181 4895
imp 20182 89
all 20183
imp 20184 89
imp 20185 89
all 20186
imp 20187 89
+ 1210 4892
= 20189 4905
imp 20190 89
all 20191
imp 20192 89
imp 20193 89
all 20194
imp 20195 89
imp 20196 89
imp 20188 20197
imp 20198 89
imp 20199 89
imp 4889 20200
imp 20201 89
imp 329 20202
imp 314 20203
imp 298 20204
imp 279 20205
imp 1178 20206
all 20207
all 20208
all 20209
all 20210
all 20211
imp 20212 1274
imp 20213 89
imp 20214 89
imp 253 20215
imp 20216 89
imp 20217 89
imp 237 20218
imp 20219 89
imp 20220 89
all 20221
imp 20222 89
imp 20223 89
all 20224
imp 20225 89
imp 20226 89
all 20227
imp 20228 89
imp 20229 89
all 20230
imp 20231 89
imp 1339 20206
all 20233
all 20234
all 20235
all 20236
all 20237
imp 20238 1382
imp 20239 89
imp 20240 89
imp 253 20241
imp 20242 89
imp 20243 89
imp 237 20244
imp 20245 89
imp 20246 89
all 20247
imp 20248 89
imp 20249 89
all 20250
imp 20251 89
imp 20252 89
all 20253
imp 20254 89
imp 20255 89
all 20256
imp 20257 89
+ 1309 1756
= 20259 1759
imp 20260 89
all 20261
imp 20262 89
imp 20263 89
all 20264
imp 20265 89
+ 1322 1756
= 20267 1771
imp 20268 89
all 20269
imp 20270 89
imp 20271 89
all 20272
imp 20273 89
imp 20274 89
imp 20266 20275
imp 20276 89
imp 20277 89
imp 1752 20278
imp 20279 89
imp 20258 20280
imp 20232 20281
all 20282
all 20283
all 20284
all 20285
all 20286
all 20287
spec 2068 282 3102
spec 20288 0 20289
spec 20180 51 20290
spec 20073 2979 20291
spec 20015 5 20292
spec 19889 1 20293
spec 19821 117 20294
spec 19700 17 20295
mp 2261 20296 3102
mp 2327 20297 3102
mp 19596 3102 3102
intro 20299
intro 20300
mp 19598 20298 20301
intro 20302
dne 20303
mp 19552 3102 3102
intro 20305
intro 20306
mp 19584 20304 20307
intro 20308
dne 20309
mp 19552 19573 20310
subst 19543 117 117 4103 20311
subst 19479 16202 16171 16277 20312
mp 19456 19535 20313
* 343 0
= 20315 1
* 7540 0
mul0 7540
law 20318
= 20315 4072
refl 20315
law 20321
subst 20320 343 7540 7650 20322
subst 20316 20317 0 20319 20323
+ 20315 1312
= 13833 20325
imp 20326 89
all 20327
imp 20328 89
imp 20329 89
all 20330
imp 20331 89
+ 343 671
+ 343 673
= 20333 20334
imp 20335 89
all 20336
imp 20337 89
imp 20338 89
all 20339
imp 20340 89
+ 343 1310
+ 343 1312
= 20342 20343
imp 20344 89
all 20345
imp 20346 89
imp 20347 89
all 20348
imp 20349 89
+ 10735 1312
= 19465 20351
imp 20352 89
all 20353
imp 20354 89
imp 20355 89
all 20356
imp 20357 89
imp 13120 20358
imp 20350 20359
+ 343 1989
+ 343 1991
= 20361 20362
imp 20363 89
all 20364
imp 20365 89
imp 20366 89
all 20367
imp 20368 89
+ 10755 1989
+ 10735 1991
= 20370 20371
imp 20372 89
all 20373
imp 20374 89
imp 20375 89
all 20376
imp 20377 89
imp 19495 20378
imp 20369 20379
all 20380
= 17649 14868
imp 20382 89
all 20383
imp 20384 89
imp 20385 89
all 20386
imp 20387 89
+ 10755 4698
+ 151 4700
= 20389 20390
imp 20391 89
all 20392
imp 20393 89
imp 20394 89
all 20395
imp 20396 89
imp 19520 20397
imp 20388 20398
all 20399
all 20400
= 14399 14908
imp 20402 89
all 20403
imp 20404 89
imp 20405 89
all 20406
imp 20407 89
+ 2120 5043
+ 151 5046
= 20409 20410
imp 20411 89
all 20412
imp 20413 89
imp 20414 89
all 20415
imp 20416 89
imp 17673 20417
imp 20408 20418
all 20419
all 20420
all 20421
spec 2135 282 3102
spec 20422 343 20423
spec 20401 343 20424
spec 20381 1 20425
spec 20360 0 20426
= 13833 1324
imp 20428 89
all 20429
imp 20430 89
imp 20431 89
all 20432
imp 20433 89
spec 2145 282 3102
spec 20434 343 20435
mp 20341 20427 20436
mp 2345 3102 3102
intro 20438
intro 20439
mp 2347 3102 20440
intro 20441
dne 20442
mp 2345 20437 20443
subst 20332 16171 16171 16251 20444
subst 19472 20315 0 20324 20445
mp 19448 20314 20446
mp 2356 3102 20447
= 2357 674
imp 20449 89
all 20450
imp 20451 89
imp 20452 89
all 20453
imp 20454 89
= 4322 1712
imp 20456 89
all 20457
imp 20458 89
imp 20459 89
all 20460
imp 20461 89
= 4322 1324
imp 20463 89
all 20464
imp 20465 89
imp 20466 89
all 20467
imp 20468 89
imp 13127 20469
imp 20462 20470
= 4686 2015
imp 20472 89
all 20473
imp 20474 89
imp 20475 89
all 20476
imp 20477 89
= 4686 2023
imp 20479 89
all 20480
imp 20481 89
imp 20482 89
all 20483
imp 20484 89
imp 19495 20485
imp 20478 20486
all 20487
spec 19531 17 19532
spec 20488 5 20489
spec 20471 132 20490
+ 16544 1312
= 13833 20492
imp 20493 89
all 20494
imp 20495 89
imp 20496 89
all 20497
imp 20498 89
imp 19692 20499
spec 19570 18615 19571
spec 20500 17 20501
mp 19582 3102 3102
intro 20503
intro 20504
mp 19584 20304 20505
intro 20506
dne 20507
mp 19582 20502 20508
subst 20499 17 17 4153 20509
subst 20469 18615 5 18635 20510
mp 20455 20491 20511
mp 2336 3102 3102
intro 20513
intro 20514
mp 2347 3102 20515
intro 20516
dne 20517
mp 2336 20512 20518
mp 2364 20448 20519
intro 20520
intro 20521
intro 20522
intro 20523
gen 20524
gen 20525
gen 20526
gen 20527
gen 20528
gen 20529
gen 20530
mp 2377 19440 20531
intro 20532
* 17 0
+ 5 20534
+ 5 70
= 20535 20536
imp 20537 89
all 20538
imp 20539 89
spec 2142 0 3102
* 5 0
+ 1 20542
= 20543 20543
spec 20538 0 3102
refl 20543
law 20546
mp 20544 20545 20547
intro 20548
mp 20540 20541 20549
intro 20550
gen 20551
gen 20552
mp 2146 20533 20553
intro 20554
+ 598 2100
= 20556 2122
imp 20557 89
all 20558
imp 20559 89
imp 20560 89
all 20561
imp 20562 89
+ 598 2102
= 2121 20564
imp 20565 89
all 20566
imp 20567 89
imp 20568 89
all 20569
imp 20570 89
* 282 132
+ 20572 3456
* 254 132
+ 20574 3458
= 20573 20575
imp 20576 89
all 20577
imp 20578 89
imp 20579 89
all 20580
imp 20581 89
+ 20574 3456
= 20583 13062
imp 20584 89
all 20585
imp 20586 89
imp 20587 89
all 20588
imp 20589 89
= 20573 13062
imp 20591 89
all 20592
imp 20593 89
imp 20594 89
all 20595
imp 20596 89
imp 20590 20597
imp 20582 20598
+ 667 671
= 20600 674
imp 20601 89
all 20602
imp 20603 89
imp 20604 89
all 20605
imp 20606 89
= 20600 686
imp 20608 89
all 20609
imp 20610 89
imp 20611 89
all 20612
imp 20613 89
imp 13094 20614
imp 20607 20615
all 20616
spec 13131 153 13132
spec 20617 69 20618
spec 20599 70 20619
+ 3079 3456
* 254 17
+ 20622 3458
= 20621 20623
imp 20624 89
all 20625
imp 20626 89
imp 20627 89
all 20628
imp 20629 89
imp 13144 20630
* 289 17
+ 20632 671
+ 544 673
= 20633 20634
imp 20635 89
all 20636
imp 20637 89
imp 20638 89
all 20639
imp 20640 89
imp 13164 20641
all 20642
+ 151 1310
+ 544 1312
= 20644 20645
imp 20646 89
all 20647
imp 20648 89
imp 20649 89
all 20650
imp 20651 89
imp 13112 20652
all 20653
all 20654
spec 2082 132 3102
spec 20655 117 20656
spec 20643 17 20657
spec 20631 5 20658
mp 2110 20659 3102
mp 20571 20620 20660
+ 2084 3456
+ 2086 3458
= 20662 20663
imp 20664 89
all 20665
imp 20666 89
imp 20667 89
all 20668
imp 20669 89
imp 13202 20670
* 17 254
+ 20672 671
+ 2086 673
= 20673 20674
imp 20675 89
all 20676
imp 20677 89
imp 20678 89
all 20679
imp 20680 89
imp 13219 20681
all 20682
+ 2084 1310
+ 2086 1312
= 20684 20685
imp 20686 89
all 20687
imp 20688 89
imp 20689 89
all 20690
imp 20691 89
imp 13112 20692
all 20693
all 20694
spec 2098 132 3102
spec 20695 5 20696
spec 20683 1 20697
spec 20671 17 20698
mp 2119 20699 3102
mp 20563 20661 20700
intro 20701
intro 20702
gen 20703
gen 20704
gen 20705
gen 20706
gen 20707
mp 2136 20555 20708
intro 20709
* 117 254
+ 20711 2100
* 117 132
+ 20713 2102
= 20712 20714
imp 20715 89
all 20716
imp 20717 89
imp 20718 89
all 20719
imp 20720 89
* 132 282
+ 20722 3456
* 132 254
+ 20724 3458
= 20723 20725
imp 20726 89
all 20727
imp 20728 89
imp 20729 89
all 20730
imp 20731 89
* 282 544
+ 20711 20733
= 20734 20714
imp 20735 89
all 20736
imp 20737 89
spec 20730 69 3102
* 254 69
+ 2084 20740
* 254 70
+ 2086 20742
= 20741 20743
spec 20736 70 3102
= 20734 1
* 17 1539
* 117 13268
= 20748 1
* 17 1541
* 117 13272
= 20751 1
* 1 20672
+ 20753 2086
* 282 153
+ 20713 20755
= 1 20756
= 20756 1
+ 2086 20753
+ 20713 1
+ 1 20713
= 20760 20761
spec 15 2086 3102
spec 20762 20753 20763
= 20756 20760
= 20755 1
* 1 17
* 254 20767
* 5 117
* 282 20769
= 20770 1
* 1 20622
* 5 3070
= 20773 59
spec 13316 17 13317
refl 20772
law 20776
subst 20774 20622 20672 20775 20777
* 7583 17
* 2394 1
* 5 2102
= 20780 20781
spec 86 1 3102
spec 85 254 20783
spec 20782 17 20784
* 1540 17
* 2100 117
= 20787 2542
refl 20786
law 20789
subst 20788 1540 7583 13318 20790
= 1 20787
* 2100 1
* 282 59
= 20793 20794
* 3456 1
* 289 59
= 20796 20797
all 20798
spec 86 254 3102
spec 20799 1 20800
spec 20795 17 20801
subst 20792 20786 20768 20802 20790
subst 20771 20786 20779 20791 20803
subst 20771 20779 20772 20785 20804
subst 20771 20772 20753 20778 20805
= 20755 2102
= 469 2542
spec 66 17 3102
spec 20808 1 20809
refl 20742
law 20811
subst 20807 70 20767 20810 20812
subst 20766 20768 20753 20806 20813
refl 20743
law 20815
subst 20765 20742 20753 20814 20816
subst 20758 20759 20754 20764 20817
subst 20757 20743 20754 20818 20816
* 17 13281
* 117 13331
= 20821 1
* 17 7583
+ 20823 2086
* 117 2394
+ 20825 20713
= 20826 20761
= 20825 1
* 20767 254
* 20769 1
* 5 469
= 20830 20831
spec 85 17 20783
spec 20832 254 20833
* 70 254
* 153 282
= 20836 7669
refl 20835
law 20838
subst 20837 70 20767 20810 20839
= 1 20836
* 153 1
* 117 59
= 20842 20843
* 515 1
* 132 59
= 20845 20846
all 20847
spec 86 17 3102
spec 20848 1 20849
spec 20844 254 20850
subst 20841 20835 20823 20851 20839
subst 20828 20835 20829 20840 20852
subst 20828 20829 20753 20834 20853
refl 20824
law 20855
subst 20827 20823 20753 20854 20856
* 117 13283
+ 20825 469
= 20858 20859
* 132 8
+ 515 517
= 20861 20862
all 20863
spec 74 17 3102
spec 20864 7583 20865
spec 20860 117 20866
subst 20822 20824 20754 20857 20867
= 20751 469
refl 20750
law 20870
subst 20869 1541 13281 13360 20871
subst 20752 20820 20754 20868 20872
subst 20752 20754 20743 20819 20873
= 20748 469
refl 20747
law 20876
subst 20875 1539 1541 3102 20877
subst 20749 20750 20743 20874 20878
* 5 20672
+ 20880 2084
= 1 20748
* 17 13374
* 117 13376
= 20884 1
* 17 13371
+ 20886 2084
* 117 9106
+ 20888 20711
+ 1 20711
= 20889 20890
= 20888 1
* 5 17
* 20893 254
* 2086 1
* 17 469
= 20895 20896
all 20844
spec 86 5 3102
spec 20898 17 20899
spec 20897 254 20900
* 69 254
* 544 282
= 20903 7669
spec 20808 5 20809
refl 20902
law 20906
subst 20904 69 20893 20905 20907
= 1 20903
* 544 1
* 117 70
= 20910 20911
spec 20848 5 20849
spec 20912 254 20913
subst 20909 20902 20886 20914 20907
subst 20892 20902 20894 20908 20915
subst 20892 20894 20880 20901 20916
refl 20887
law 20918
subst 20891 20886 20880 20917 20919
* 117 13381
+ 20888 469
= 20921 20922
spec 20864 13371 20865
spec 20923 132 20924
subst 20885 20887 20881 20920 20925
subst 20875 1539 13374 13410 20877
subst 20749 20883 20881 20926 20927
subst 20882 20747 20881 20928 20877
+ 2084 20880
+ 20711 1
= 20931 20890
spec 15 2084 3102
spec 20932 20880 20933
= 20734 20931
= 20733 1
* 254 20893
* 282 2086
= 20938 1
* 5 20622
* 17 3070
= 20941 70
refl 20940
law 20943
subst 20942 20622 20672 20775 20944
* 13371 17
* 9106 1
* 17 2102
= 20947 20948
spec 20898 254 20899
spec 20949 17 20950
* 1538 17
* 3079 117
= 20953 2542
refl 20952
law 20955
subst 20954 1538 13371 13406 20956
= 1 20953
* 3079 1
* 282 70
= 20959 20960
spec 20799 5 20800
spec 20961 17 20962
subst 20958 20952 20937 20963 20956
subst 20939 20952 20946 20957 20964
subst 20939 20946 20940 20951 20965
subst 20939 20940 20880 20945 20966
= 20733 2102
refl 20740
law 20969
subst 20968 69 20893 20905 20970
subst 20936 20937 20880 20967 20971
refl 20741
law 20973
subst 20935 20740 20880 20972 20974
subst 20746 20930 20881 20934 20975
subst 20746 20881 20747 20929 20976
subst 20746 20747 20743 20879 20977
mp 20744 20745 20978
intro 20979
mp 20738 20739 20980
intro 20981
mp 20732 3102 20982
intro 20983
gen 20984
mp 1544 3102 20985
intro 20986
dne 20987
mp 20721 3102 20988
intro 20989
gen 20990
mp 1547 3102 20991
intro 20992
dne 20993
intro 20994
gen 20995
gen 20996
gen 20997
gen 20998
mp 2099 20710 20999
intro 21000
+ 2120 20733
= 21002 20564
imp 21003 89
all 21004
imp 21005 89
spec 20580 69 3102
+ 151 20740
+ 544 20742
= 21008 21009
spec 21004 70 3102
= 21002 1
* 1539 17
* 13268 117
= 21014 1
* 1541 17
* 13272 117
= 21017 1
+ 598 20755
= 1 21019
= 21019 1
+ 1 20755
= 21019 21022
= 517 9387
spec 66 117 3102
spec 21024 17 21025
refl 21009
law 21027
subst 21023 544 2086 21026 21028
subst 21021 20743 20759 20817 21029
subst 21021 20759 20754 20764 21030
subst 21020 21009 20754 21031 21028
* 13281 17
* 13331 117
= 21034 1
+ 20779 544
* 2394 117
+ 21037 598
= 21038 1
+ 20753 544
* 5 9107
+ 21041 598
+ 21041 1
= 21042 21043
refl 21040
law 21045
subst 21044 544 2086 21026 21046
+ 1 598
= 21038 21048
= 21037 1
subst 21050 20772 20753 20778 20785
refl 21036
law 21052
subst 21049 20779 20753 21051 21053
subst 21039 21040 20754 21047 21054
* 13331 1
+ 20780 517
= 21056 21057
* 13344 1
* 13343 1
+ 21060 59
= 21059 21061
all 21062
spec 80 7583 3102
spec 21063 117 21064
spec 21058 17 21065
subst 21035 21036 20754 21055 21066
= 21017 2542
refl 21016
law 21069
subst 21068 1541 13281 13360 21070
subst 21018 21033 20754 21067 21071
subst 21018 20754 21009 21032 21072
= 21014 2542
refl 21013
law 21075
subst 21074 1539 1541 3102 21076
subst 21015 21016 21009 21073 21077
= 1 21014
* 13374 17
* 13376 117
= 21081 1
+ 20946 151
* 9106 117
+ 21084 2120
= 21085 1
+ 20880 151
* 17 9107
+ 21088 2120
+ 21088 1
= 21089 21090
= 1540 7583
spec 66 132 3102
spec 21092 17 21093
refl 21087
law 21095
subst 21091 151 2084 21094 21096
+ 1 2120
= 21085 21098
= 21084 1
subst 21100 20940 20880 20945 20951
refl 21083
law 21102
subst 21099 20946 20880 21101 21103
subst 21086 21087 20881 21097 21104
* 13376 1
+ 20947 1540
= 21106 21107
* 13393 1
* 9132 1
+ 21110 59
= 21109 21111
all 21112
spec 80 13371 3102
spec 21113 132 21114
spec 21108 17 21115
subst 21082 21083 20881 21105 21116
subst 21074 1539 13374 13410 21076
subst 21015 21080 20881 21117 21118
subst 21079 21013 20881 21119 21076
+ 1 20733
= 21002 21121
refl 21008
law 21123
subst 21122 151 2084 21094 21124
subst 21012 20741 20930 20975 21125
subst 21012 20930 20881 20934 21126
subst 21012 20881 21013 21120 21127
subst 21012 21013 21009 21078 21128
mp 21010 21011 21129
intro 21130
mp 21006 21007 21131
intro 21132
mp 20582 3102 21133
intro 21134
gen 21135
mp 1544 3102 21136
intro 21137
dne 21138
mp 20571 3102 21139
intro 21140
gen 21141
mp 1547 3102 21142
intro 21143
dne 21144
intro 21145
gen 21146
gen 21147
gen 21148
gen 21149
mp 2083 21001 21150
intro 21151
= 256 1192
imp 21153 89
all 21154
imp 21155 89
* 3613 254
* 343 1196
* 21158 132
+ 21157 21159
+ 21160 3686
= 21161 3689
imp 21162 89
all 21163
imp 21164 89
imp 21165 89
all 21166
imp 21167 89
* 1196 254
* 3613 132
+ 21169 21170
+ 21171 3686
= 21172 3698
imp 21173 89
all 21174
imp 21175 89
imp 21176 89
all 21177
imp 21178 89
imp 21179 89
imp 21168 21180
imp 21181 89
imp 21182 89
imp 3684 21183
imp 21184 89
imp 329 21185
imp 314 21186
imp 298 21187
imp 279 21188
imp 21156 21189
all 21190
all 21191
all 21192
all 21193
all 21194
* 4207 117
s 21196
= 1347 21197
imp 21198 89
all 21199
imp 21200 89
* 1 21197
+ 21202 282
= 132 21203
imp 21204 89
all 21205
imp 21206 89
imp 21207 89
imp 21201 21208
imp 21209 89
imp 21210 14856
imp 21211 89
imp 21212 89
imp 21195 21213
imp 21214 89
imp 21215 89
imp 253 21216
imp 21217 89
imp 21218 89
imp 237 21219
imp 21220 89
imp 21221 89
all 21222
imp 21223 89
imp 21224 89
all 21225
imp 21226 89
imp 21227 89
all 21228
imp 21229 89
imp 21230 89
all 21231
imp 21232 89
= 262 1988
imp 21234 89
all 21235
imp 21236 89
= 281 1988
imp 21238 89
all 21239
imp 21240 89
imp 21241 89
imp 21237 21242
imp 21243 89
* 343 270
* 21245 17
+ 10166 21246
+ 21247 4698
+ 254 4700
= 21248 21249
imp 21250 89
all 21251
imp 21252 89
imp 21253 89
all 21254
imp 21255 89
* 270 117
+ 21257 10176
+ 21258 4698
= 21259 14868
imp 21260 89
all 21261
imp 21262 89
imp 21263 89
all 21264
imp 21265 89
imp 21266 89
imp 21256 21267
imp 21268 89
imp 21269 89
imp 21244 21270
imp 21271 89
imp 21272 89
imp 21233 21273
imp 21274 89
imp 21275 89
all 21276
imp 21277 89
imp 21278 89
all 21279
* 343 1179
* 21281 132
+ 21169 21282
+ 21283 3614
= 21284 3617
imp 21285 89
all 21286
imp 21287 89
imp 21288 89
all 21289
imp 21290 89
* 1196 132
+ 1191 21292
+ 21293 3614
= 21294 3627
imp 21295 89
all 21296
imp 21297 89
imp 21298 89
all 21299
imp 21300 89
imp 21301 89
imp 21291 21302
imp 21303 89
imp 21304 89
imp 3611 21305
imp 21306 89
imp 329 21307
imp 314 21308
imp 298 21309
imp 279 21310
imp 3213 21311
all 21312
all 21313
all 21314
all 21315
all 21316
= 1255 3222
imp 21318 89
all 21319
imp 21320 89
+ 3227 289
= 132 21322
imp 21323 89
all 21324
imp 21325 89
imp 21326 89
imp 21321 21327
imp 21328 89
imp 21329 3251
imp 21330 89
imp 21331 89
imp 21317 21332
imp 21333 89
imp 21334 89
imp 253 21335
imp 21336 89
imp 21337 89
imp 237 21338
imp 21339 89
imp 21340 89
all 21341
imp 21342 89
imp 21343 89
all 21344
imp 21345 89
imp 21346 89
all 21347
imp 21348 89
imp 21349 89
all 21350
imp 21351 89
= 256 1179
imp 21353 89
all 21354
imp 21355 89
* 3685 254
* 343 3613
* 21358 132
+ 21357 21359
+ 21360 4442
= 21361 4445
imp 21362 89
all 21363
imp 21364 89
imp 21365 89
all 21366
imp 21367 89
* 3685 132
+ 21157 21369
+ 21370 4442
= 21371 4454
imp 21372 89
all 21373
imp 21374 89
imp 21375 89
all 21376
imp 21377 89
imp 21378 89
imp 21368 21379
imp 21380 89
imp 21381 89
imp 4440 21382
imp 21383 89
imp 329 21384
imp 314 21385
imp 298 21386
imp 279 21387
imp 21356 21388
all 21389
all 21390
all 21391
all 21392
all 21393
* 1571 117
s 21395
= 1347 21396
imp 21397 89
all 21398
imp 21399 89
* 1 21396
+ 21401 282
= 132 21402
imp 21403 89
all 21404
imp 21405 89
imp 21406 89
imp 21400 21407
imp 21408 89
= 256 18443
imp 21410 89
all 21411
imp 21412 89
+ 18448 254
= 17 21414
imp 21415 89
all 21416
imp 21417 89
imp 21418 89
imp 21413 21419
imp 21420 89
imp 21421 89
imp 21409 21422
imp 21423 89
imp 21424 89
imp 21394 21425
imp 21426 89
imp 21427 89
imp 253 21428
imp 21429 89
imp 21430 89
imp 237 21431
imp 21432 89
imp 21433 89
all 21434
imp 21435 89
imp 21436 89
all 21437
imp 21438 89
imp 21439 89
all 21440
imp 21441 89
imp 21442 89
all 21443
imp 21444 89
= 256 344
imp 21446 89
all 21447
imp 21448 89
= 281 344
imp 21450 89
all 21451
imp 21452 89
imp 21453 89
imp 21449 21454
imp 21455 89
* 343 1988
* 21457 17
+ 10311 21458
+ 21459 5043
+ 282 5046
= 21460 21461
imp 21462 89
all 21463
imp 21464 89
imp 21465 89
all 21466
imp 21467 89
+ 10166 10320
+ 21469 5043
= 21470 14908
imp 21471 89
all 21472
imp 21473 89
imp 21474 89
all 21475
imp 21476 89
imp 21477 89
imp 21468 21478
imp 21479 89
imp 21480 89
imp 21456 21481
imp 21482 89
imp 21483 89
imp 21445 21484
imp 21485 89
imp 21486 89
all 21487
imp 21488 89
imp 21489 89
all 21490
imp 21491 89
imp 21352 21492
= 256 5778
imp 21494 89
all 21495
imp 21496 89
imp 21497 21189
all 21498
all 21499
all 21500
all 21501
all 21502
s 4207
* 21504 117
s 21505
= 1347 21506
imp 21507 89
all 21508
imp 21509 89
* 1 21506
+ 21511 282
= 132 21512
imp 21513 89
all 21514
imp 21515 89
imp 21516 89
imp 21510 21517
imp 21518 89
* 21504 5
s 21520
= 256 21521
imp 21522 89
all 21523
imp 21524 89
* 1 21521
+ 21526 254
= 17 21527
imp 21528 89
all 21529
imp 21530 89
imp 21531 89
imp 21525 21532
imp 21533 89
imp 21534 89
imp 21519 21535
imp 21536 89
imp 21537 89
imp 21503 21538
imp 21539 89
imp 21540 89
imp 253 21541
imp 21542 89
imp 21543 89
imp 237 21544
imp 21545 89
imp 21546 89
all 21547
imp 21548 89
imp 21549 89
all 21550
imp 21551 89
imp 21552 89
all 21553
imp 21554 89
imp 21555 89
all 21556
imp 21557 89
= 256 1196
imp 21559 89
all 21560
imp 21561 89
* 4441 254
* 343 3685
* 21564 132
+ 21563 21565
+ 21566 4526
= 21567 4529
imp 21568 89
all 21569
imp 21570 89
imp 21571 89
all 21572
imp 21573 89
* 4441 132
+ 21357 21575
+ 21576 4526
= 21577 4539
imp 21578 89
all 21579
imp 21580 89
imp 21581 89
all 21582
imp 21583 89
imp 21584 89
imp 21574 21585
imp 21586 89
imp 21587 89
imp 4523 21588
imp 21589 89
imp 329 21590
imp 314 21591
imp 298 21592
imp 279 21593
imp 21562 21594
all 21595
all 21596
all 21597
all 21598
all 21599
* 6843 117
s 21601
= 1347 21602
imp 21603 89
all 21604
imp 21605 89
* 1 21602
+ 21607 282
= 132 21608
imp 21609 89
all 21610
imp 21611 89
imp 21612 89
imp 21606 21613
imp 21614 89
= 256 18475
imp 21616 89
all 21617
imp 21618 89
+ 18480 254
= 17 21620
imp 21621 89
all 21622
imp 21623 89
imp 21624 89
imp 21619 21625
imp 21626 89
imp 21627 89
imp 21615 21628
imp 21629 89
imp 21630 89
imp 21600 21631
imp 21632 89
imp 21633 89
imp 253 21634
imp 21635 89
imp 21636 89
imp 237 21637
imp 21638 89
imp 21639 89
all 21640
imp 21641 89
imp 21642 89
all 21643
imp 21644 89
imp 21645 89
all 21646
imp 21647 89
imp 21648 89
all 21649
imp 21650 89
= 262 330
imp 21652 89
all 21653
imp 21654 89
= 281 330
imp 21656 89
all 21657
imp 21658 89
imp 21659 89
imp 21655 21660
imp 21661 89
* 345 17
+ 10455 21663
+ 21664 349
+ 254 351
= 21665 21666
imp 21667 89
all 21668
imp 21669 89
imp 21670 89
all 21671
imp 21672 89
+ 10311 10465
+ 21674 349
+ 132 351
= 21675 21676
imp 21677 89
all 21678
imp 21679 89
imp 21680 89
all 21681
imp 21682 89
imp 21683 89
imp 21673 21684
imp 21685 89
imp 21686 89
imp 21662 21687
imp 21688 89
imp 21689 89
imp 21651 21690
imp 21691 89
imp 21692 89
all 21693
imp 21694 89
imp 21695 89
all 21696
imp 21697 89
imp 21558 21698
all 21699
imp 1575 21388
all 21701
all 21702
all 21703
all 21704
all 21705
imp 21706 1616
imp 21707 89
imp 21708 89
imp 253 21709
imp 21710 89
imp 21711 89
imp 237 21712
imp 21713 89
imp 21714 89
all 21715
imp 21716 89
imp 21717 89
all 21718
imp 21719 89
imp 21720 89
all 21721
imp 21722 89
imp 21723 89
all 21724
imp 21725 89
* 4525 254
* 343 4441
* 21728 132
+ 21727 21729
+ 21730 4607
= 21731 4610
imp 21732 89
all 21733
imp 21734 89
imp 21735 89
all 21736
imp 21737 89
* 4525 132
+ 21563 21739
+ 21740 4607
= 21741 4619
imp 21742 89
all 21743
imp 21744 89
imp 21745 89
all 21746
imp 21747 89
imp 21748 89
imp 21738 21749
imp 21750 89
imp 21751 89
imp 4605 21752
imp 21753 89
imp 329 21754
imp 314 21755
imp 298 21756
imp 279 21757
imp 1178 21758
all 21759
all 21760
all 21761
all 21762
all 21763
imp 21764 1664
imp 21765 89
imp 21766 89
imp 253 21767
imp 21768 89
imp 21769 89
imp 237 21770
imp 21771 89
imp 21772 89
all 21773
imp 21774 89
imp 21775 89
all 21776
imp 21777 89
imp 21778 89
all 21779
imp 21780 89
imp 21781 89
all 21782
imp 21783 89
= 262 348
imp 21785 89
all 21786
imp 21787 89
= 281 348
imp 21789 89
all 21790
imp 21791 89
imp 21792 89
imp 21788 21793
imp 21794 89
* 348 117
* 343 330
* 21797 17
+ 21796 21798
+ 21799 5415
+ 254 5418
= 21800 21801
imp 21802 89
all 21803
imp 21804 89
imp 21805 89
all 21806
imp 21807 89
* 348 17
+ 10455 21809
+ 21810 5415
= 21811 17706
imp 21812 89
all 21813
imp 21814 89
imp 21815 89
all 21816
imp 21817 89
imp 21818 89
imp 21808 21819
imp 21820 89
imp 21821 89
imp 21795 21822
imp 21823 89
imp 21824 89
imp 21784 21825
imp 21826 89
imp 21827 89
all 21828
imp 21829 89
imp 21830 89
all 21831
imp 21832 89
imp 21726 21833
all 21834
all 21835
+ 21563 1432
+ 21837 4526
= 21838 4529
imp 21839 89
all 21840
imp 21841 89
imp 21842 89
all 21843
imp 21844 89
+ 1445 21575
+ 21846 4526
= 21847 4539
imp 21848 89
all 21849
imp 21850 89
imp 21851 89
all 21852
imp 21853 89
imp 21854 89
imp 21845 21855
imp 21856 89
imp 21857 89
imp 4523 21858
imp 21859 89
imp 329 21860
imp 314 21861
imp 298 21862
imp 279 21863
imp 1575 21864
all 21865
all 21866
all 21867
all 21868
all 21869
imp 21870 1616
imp 21871 89
imp 21872 89
imp 253 21873
imp 21874 89
imp 21875 89
imp 237 21876
imp 21877 89
imp 21878 89
all 21879
imp 21880 89
imp 21881 89
all 21882
imp 21883 89
imp 21884 89
all 21885
imp 21886 89
imp 21887 89
all 21888
imp 21889 89
* 4606 254
+ 21891 1194
+ 21892 4892
= 21893 4895
imp 21894 89
all 21895
imp 21896 89
imp 21897 89
all 21898
imp 21899 89
* 4606 132
+ 1208 21901
+ 21902 4892
= 21903 4905
imp 21904 89
all 21905
imp 21906 89
imp 21907 89
all 21908
imp 21909 89
imp 21910 89
imp 21900 21911
imp 21912 89
imp 21913 89
imp 4889 21914
imp 21915 89
imp 329 21916
imp 314 21917
imp 298 21918
imp 279 21919
imp 1178 21920
all 21921
all 21922
all 21923
all 21924
all 21925
imp 21926 1664
imp 21927 89
imp 21928 89
imp 253 21929
imp 21930 89
imp 21931 89
imp 237 21932
imp 21933 89
imp 21934 89
all 21935
imp 21936 89
imp 21937 89
all 21938
imp 21939 89
imp 21940 89
all 21941
imp 21942 89
imp 21943 89
all 21944
imp 21945 89
= 262 1174
imp 21947 89
all 21948
imp 21949 89
= 281 1174
imp 21951 89
all 21952
imp 21953 89
imp 21954 89
imp 21950 21955
imp 21956 89
* 1174 117
+ 21958 1697
+ 21959 1756
+ 254 1758
= 21960 21961
imp 21962 89
all 21963
imp 21964 89
imp 21965 89
all 21966
imp 21967 89
* 1174 17
+ 1708 21969
+ 21970 1756
= 21971 17728
imp 21972 89
all 21973
imp 21974 89
imp 21975 89
all 21976
imp 21977 89
imp 21978 89
imp 21968 21979
imp 21980 89
imp 21981 89
imp 21957 21982
imp 21983 89
imp 21984 89
imp 21946 21985
imp 21986 89
imp 21987 89
all 21988
imp 21989 89
imp 21990 89
all 21991
imp 21992 89
imp 21890 21993
all 21994
all 21995
all 21996
imp 1575 4636
all 21998
all 21999
all 22000
all 22001
all 22002
imp 22003 1616
imp 22004 89
imp 22005 89
imp 253 22006
imp 22007 89
imp 22008 89
imp 237 22009
imp 22010 89
imp 22011 89
all 22012
imp 22013 89
imp 22014 89
all 22015
imp 22016 89
imp 22017 89
all 22018
imp 22019 89
imp 22020 89
all 22021
imp 22022 89
+ 1195 4973
= 22024 4976
imp 22025 89
all 22026
imp 22027 89
imp 22028 89
all 22029
imp 22030 89
+ 1210 4973
= 22032 4985
imp 22033 89
all 22034
imp 22035 89
imp 22036 89
all 22037
imp 22038 89
imp 22039 89
imp 22031 22040
imp 22041 89
imp 22042 89
imp 4971 22043
imp 22044 89
imp 329 22045
imp 314 22046
imp 298 22047
imp 279 22048
imp 1178 22049
all 22050
all 22051
all 22052
all 22053
all 22054
imp 22055 1664
imp 22056 89
imp 22057 89
imp 253 22058
imp 22059 89
imp 22060 89
imp 237 22061
imp 22062 89
imp 22063 89
all 22064
imp 22065 89
imp 22066 89
all 22067
imp 22068 89
imp 22069 89
all 22070
imp 22071 89
imp 22072 89
all 22073
imp 22074 89
= 262 1418
imp 22076 89
all 22077
imp 22078 89
imp 8379 89
imp 22079 22080
imp 22081 89
+ 1698 1434
+ 254 1436
= 22083 22084
imp 22085 89
all 22086
imp 22087 89
imp 22088 89
all 22089
imp 22090 89
+ 1710 1434
= 22092 8382
imp 22093 89
all 22094
imp 22095 89
imp 22096 89
all 22097
imp 22098 89
imp 22099 89
imp 22091 22100
imp 22101 89
imp 22102 89
imp 22082 22103
imp 22104 89
imp 22105 89
imp 22075 22106
imp 22107 89
imp 22108 89
all 22109
imp 22110 89
imp 22111 89
all 22112
imp 22113 89
imp 22023 22114
all 22115
all 22116
all 22117
all 22118
spec 1740 289 3102
spec 22119 282 22120
spec 21997 254 22121
spec 21836 132 22122
spec 21700 5 22123
spec 21493 1 22124
mp 1402 22125 3102
imp 1976 89
imp 1969 22127
imp 22128 89
* 1985 254
+ 2001 22130
+ 22131 1989
= 22132 2004
imp 22133 89
all 22134
imp 22135 89
imp 22136 89
all 22137
imp 22138 89
* 263 282
+ 22140 4710
+ 22141 1989
= 22142 2015
imp 22143 89
all 22144
imp 22145 89
imp 22146 89
all 22147
imp 22148 89
imp 22149 89
imp 22139 22150
imp 22151 89
imp 22152 89
imp 22129 22153
imp 22154 89
* 21245 282
+ 5045 22156
+ 22157 4698
= 22158 21249
imp 22159 89
all 22160
imp 22161 89
imp 22162 89
all 22163
imp 22164 89
+ 1984 5056
+ 22166 4698
= 22167 14868
imp 22168 89
all 22169
imp 22170 89
imp 22171 89
all 22172
imp 22173 89
imp 22174 89
imp 22165 22175
imp 22176 89
imp 22177 89
imp 21244 22178
imp 22179 89
mp 21244 3102 3102
* 21457 289
+ 10320 22182
+ 22183 5043
= 22184 21461
imp 22185 89
all 22186
imp 22187 89
imp 22188 89
all 22189
imp 22190 89
+ 10176 5079
+ 22192 5043
+ 254 5046
= 22193 22194
imp 22195 89
all 22196
imp 22197 89
imp 22198 89
all 22199
imp 22200 89
imp 22201 89
imp 22191 22202
imp 22203 89
= 1 282
= 254 5
imp 19132 89
imp 22206 22207
= 5620 21197
imp 22209 89
all 22210
imp 22211 89
+ 21202 1988
= 132 22213
imp 22214 89
all 22215
imp 22216 89
imp 22217 89
imp 22212 22218
imp 22219 89
= 3851 14842
imp 22221 89
all 22222
imp 22223 89
+ 14847 270
= 17 22225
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
imp 21195 22236
imp 22237 89
imp 22238 89
imp 253 22239
imp 22240 89
imp 22241 89
imp 237 22242
imp 22243 89
imp 22244 89
all 22245
imp 22246 89
imp 22247 89
all 22248
imp 22249 89
imp 22250 89
all 22251
imp 22252 89
imp 22253 89
all 22254
imp 22255 89
= 5615 21396
imp 22257 89
all 22258
imp 22259 89
+ 21401 344
= 132 22261
imp 22262 89
all 22263
imp 22264 89
imp 22265 89
imp 22260 22266
imp 22267 89
= 5620 18443
imp 22269 89
all 22270
imp 22271 89
+ 18448 1988
= 17 22273
imp 22274 89
all 22275
imp 22276 89
imp 22277 89
imp 22272 22278
imp 22279 89
imp 22280 89
imp 22268 22281
imp 22282 89
imp 22283 89
imp 21394 22284
imp 22285 89
imp 22286 89
imp 253 22287
imp 22288 89
imp 22289 89
imp 237 22290
imp 22291 89
imp 22292 89
all 22293
imp 22294 89
imp 22295 89
all 22296
imp 22297 89
imp 22298 89
all 22299
imp 22300 89
imp 22301 89
all 22302
imp 22303 89
= 1255 21396
imp 22305 89
all 22306
imp 22307 89
+ 21401 289
= 132 22309
imp 22310 89
all 22311
imp 22312 89
imp 22313 89
imp 22308 22314
imp 22315 89
imp 22316 21422
imp 22317 89
imp 22318 89
imp 21394 22319
imp 22320 89
imp 22321 89
imp 253 22322
imp 22323 89
imp 22324 89
imp 237 22325
imp 22326 89
imp 22327 89
all 22328
imp 22329 89
imp 22330 89
all 22331
imp 22332 89
imp 22333 89
all 22334
imp 22335 89
imp 22336 89
all 22337
imp 22338 89
= 282 17
= 254 1
imp 22341 89
imp 22340 22342
imp 22343 89
imp 22339 22344
imp 22304 22345
= 5835 21602
imp 22347 89
all 22348
imp 22349 89
+ 21607 330
= 132 22351
imp 22352 89
all 22353
imp 22354 89
imp 22355 89
imp 22350 22356
imp 22357 89
= 5615 18475
imp 22359 89
all 22360
imp 22361 89
+ 18480 344
= 17 22363
imp 22364 89
all 22365
imp 22366 89
imp 22367 89
imp 22362 22368
imp 22369 89
imp 22370 89
imp 22358 22371
imp 22372 89
imp 22373 89
imp 21600 22374
imp 22375 89
imp 22376 89
imp 253 22377
imp 22378 89
imp 22379 89
imp 237 22380
imp 22381 89
imp 22382 89
all 22383
imp 22384 89
imp 22385 89
all 22386
imp 22387 89
imp 22388 89
all 22389
imp 22390 89
imp 22391 89
all 22392
imp 22393 89
= 289 5
= 282 1
imp 22396 89
imp 22395 22397
imp 22398 89
imp 21651 22399
imp 22394 22400
all 22401
= 256 3613
imp 22403 89
all 22404
imp 22405 89
imp 22406 21758
all 22407
all 22408
all 22409
all 22410
all 22411
* 1335 117
s 22413
= 8554 22414
imp 22415 89
all 22416
imp 22417 89
* 1 22414
+ 22419 348
= 132 22420
imp 22421 89
all 22422
imp 22423 89
imp 22424 89
imp 22418 22425
imp 22426 89
= 1255 18508
imp 22428 89
all 22429
imp 22430 89
+ 18513 289
= 17 22432
imp 22433 89
all 22434
imp 22435 89
imp 22436 89
imp 22431 22437
imp 22438 89
imp 22439 89
imp 22427 22440
imp 22441 89
imp 22442 89
imp 22412 22443
imp 22444 89
imp 22445 89
imp 253 22446
imp 22447 89
imp 22448 89
imp 237 22449
imp 22450 89
imp 22451 89
all 22452
imp 22453 89
imp 22454 89
all 22455
imp 22456 89
imp 22457 89
all 22458
imp 22459 89
imp 22460 89
all 22461
imp 22462 89
= 1347 22414
imp 22464 89
all 22465
imp 22466 89
+ 22419 282
= 132 22468
imp 22469 89
all 22470
imp 22471 89
imp 22472 89
imp 22467 22473
imp 22474 89
imp 22475 18522
imp 22476 89
imp 22477 89
imp 22412 22478
imp 22479 89
imp 22480 89
imp 253 22481
imp 22482 89
imp 22483 89
imp 237 22484
imp 22485 89
imp 22486 89
all 22487
imp 22488 89
imp 22489 89
all 22490
imp 22491 89
imp 22492 89
all 22493
imp 22494 89
imp 22495 89
all 22496
imp 22497 89
= 263 5
imp 22499 615
imp 22500 89
imp 22498 22501
imp 22463 22502
all 22503
all 22504
* 343 4525
* 22506 132
+ 21891 22507
+ 22508 4892
= 22509 4895
imp 22510 89
all 22511
imp 22512 89
imp 22513 89
all 22514
imp 22515 89
+ 21727 21901
+ 22517 4892
= 22518 4905
imp 22519 89
all 22520
imp 22521 89
imp 22522 89
all 22523
imp 22524 89
imp 22525 89
imp 22516 22526
imp 22527 89
imp 22528 89
imp 4889 22529
imp 22530 89
imp 329 22531
imp 314 22532
imp 298 22533
imp 279 22534
imp 4725 22535
all 22536
all 22537
all 22538
all 22539
all 22540
= 1237 4759
imp 22542 89
all 22543
imp 22544 89
+ 4764 263
= 132 22546
imp 22547 89
all 22548
imp 22549 89
imp 22550 89
imp 22545 22551
imp 22552 89
= 1255 4774
imp 22554 89
all 22555
imp 22556 89
+ 4779 289
= 17 22558
imp 22559 89
all 22560
imp 22561 89
imp 22562 89
imp 22557 22563
imp 22564 89
imp 22565 89
imp 22553 22566
imp 22567 89
imp 22568 89
imp 22541 22569
imp 22570 89
imp 22571 89
imp 253 22572
imp 22573 89
imp 22574 89
imp 237 22575
imp 22576 89
imp 22577 89
all 22578
imp 22579 89
imp 22580 89
all 22581
imp 22582 89
imp 22583 89
all 22584
imp 22585 89
imp 22586 89
all 22587
imp 22588 89
imp 22541 4791
imp 22590 89
imp 22591 89
imp 253 22592
imp 22593 89
imp 22594 89
imp 237 22595
imp 22596 89
imp 22597 89
all 22598
imp 22599 89
imp 22600 89
all 22601
imp 22602 89
imp 22603 89
all 22604
imp 22605 89
imp 22606 89
all 22607
imp 22608 89
imp 22609 617
imp 22589 22610
all 22611
all 22612
all 22613
* 4891 254
* 343 4606
* 22616 132
+ 22615 22617
+ 22618 4973
= 22619 4976
imp 22620 89
all 22621
imp 22622 89
imp 22623 89
all 22624
imp 22625 89
* 4891 132
+ 21891 22627
+ 22628 4973
= 22629 4985
imp 22630 89
all 22631
imp 22632 89
imp 22633 89
all 22634
imp 22635 89
imp 22636 89
imp 22626 22637
imp 22638 89
imp 22639 89
imp 4971 22640
imp 22641 89
imp 329 22642
imp 314 22643
imp 298 22644
imp 279 22645
imp 1178 22646
all 22647
all 22648
all 22649
all 22650
all 22651
imp 22652 1274
imp 22653 89
imp 22654 89
imp 253 22655
imp 22656 89
imp 22657 89
imp 237 22658
imp 22659 89
imp 22660 89
all 22661
imp 22662 89
imp 22663 89
all 22664
imp 22665 89
imp 22666 89
all 22667
imp 22668 89
imp 22669 89
all 22670
imp 22671 89
imp 22652 1664
imp 22673 89
imp 22674 89
imp 253 22675
imp 22676 89
imp 22677 89
imp 237 22678
imp 22679 89
imp 22680 89
all 22681
imp 22682 89
imp 22683 89
all 22684
imp 22685 89
imp 22686 89
all 22687
imp 22688 89
imp 22689 89
all 22690
imp 22691 89
imp 22692 617
imp 22672 22693
all 22694
all 22695
all 22696
all 22697
* 4972 254
+ 22699 1194
+ 22700 5265
= 22701 5268
imp 22702 89
all 22703
imp 22704 89
imp 22705 89
all 22706
imp 22707 89
* 4972 132
+ 1208 22709
+ 22710 5265
= 22711 5277
imp 22712 89
all 22713
imp 22714 89
imp 22715 89
all 22716
imp 22717 89
imp 22718 89
imp 22708 22719
imp 22720 89
imp 22721 89
imp 5263 22722
imp 22723 89
imp 329 22724
imp 314 22725
imp 298 22726
imp 279 22727
imp 1178 22728
all 22729
all 22730
all 22731
all 22732
all 22733
imp 22734 1274
imp 22735 89
imp 22736 89
imp 253 22737
imp 22738 89
imp 22739 89
imp 237 22740
imp 22741 89
imp 22742 89
all 22743
imp 22744 89
imp 22745 89
all 22746
imp 22747 89
imp 22748 89
all 22749
imp 22750 89
imp 22751 89
all 22752
imp 22753 89
imp 22734 1664
imp 22755 89
imp 22756 89
imp 253 22757
imp 22758 89
imp 22759 89
imp 237 22760
imp 22761 89
imp 22762 89
all 22763
imp 22764 89
imp 22765 89
all 22766
imp 22767 89
imp 22768 89
all 22769
imp 22770 89
imp 22771 89
all 22772
imp 22773 89
imp 22774 617
imp 22754 22775
all 22776
all 22777
all 22778
all 22779
all 22780
imp 17175 1664
imp 22782 89
imp 22783 89
imp 253 22784
imp 22785 89
imp 22786 89
imp 237 22787
imp 22788 89
imp 22789 89
all 22790
imp 22791 89
imp 22792 89
all 22793
imp 22794 89
imp 22795 89
all 22796
imp 22797 89
imp 22798 89
all 22799
imp 22800 89
imp 22801 617
imp 17195 22802
all 22803
all 22804
all 22805
all 22806
all 22807
all 22808
spec 2055 270 3102
spec 22809 263 22810
spec 22781 289 22811
spec 22698 282 22812
spec 22614 254 22813
spec 22505 132 22814
spec 22402 5 22815
spec 22346 1 22816
mp 22256 22817 3102
mp 21233 22818 3102
mp 22206 3102 3102
intro 22820
intro 22821
mp 22208 22819 22822
intro 22823
dne 22824
subst 22205 254 5 22825 18645
* 344 132
+ 22827 21458
+ 22828 5043
= 22829 21461
imp 22830 89
all 22831
imp 22832 89
imp 22833 89
all 22834
imp 22835 89
* 1988 132
+ 22837 10320
+ 22838 5043
= 22839 22194
imp 22840 89
all 22841
imp 22842 89
imp 22843 89
all 22844
imp 22845 89
imp 22846 89
imp 22836 22847
imp 22848 89
mp 19132 3102 3102
intro 22850
intro 22851
mp 22208 22819 22852
intro 22853
dne 22854
subst 3765 132 1 22855 3782
subst 22849 1 132 22856 3102
subst 22204 5 254 22826 22857
mp 22177 22181 22858
intro 22859
intro 22860
mp 21269 3102 3102
intro 22862
intro 22863
mp 21271 3102 22864
intro 22865
dne 22866
mp 21269 22861 22867
intro 22868
intro 22181
intro 22870
mp 21271 3102 22871
intro 22872
dne 22873
mp 21244 22869 22874
intro 22875
mp 21272 3102 3102
intro 22877
intro 22878
mp 21274 3102 22879
intro 22880
dne 22881
mp 21272 22876 22882
intro 22883
mp 21233 3102 3102
intro 22885
intro 22886
mp 21274 3102 22887
intro 22888
dne 22889
mp 21233 22884 22890
intro 22891
mp 21275 22892 3102
mp 22180 3102 22893
intro 22894
gen 22895
mp 21277 3102 22896
intro 22897
dne 22898
mp 22155 3102 22899
intro 22900
gen 22901
mp 21280 22126 22902
intro 22903
dne 22904
intro 22905
intro 22906
gen 22907
gen 22908
gen 22909
gen 22910
gen 22911
gen 22912
gen 22913
gen 22914
mp 2069 21152 22915
intro 22916
= 1237 1350
imp 22918 89
all 22919
imp 22920 89
+ 1355 263
= 132 22922
imp 22923 89
all 22924
imp 22925 89
imp 22926 89
imp 22921 22927
imp 22928 89
= 1255 1365
imp 22930 89
all 22931
imp 22932 89
+ 1370 289
= 17 22934
imp 22935 89
all 22936
imp 22937 89
imp 22938 89
imp 22933 22939
imp 22940 89
imp 22941 89
imp 22929 22942
imp 22943 89
imp 22944 89
imp 1345 22945
imp 22946 89
imp 22947 89
imp 253 22948
imp 22949 89
imp 22950 89
imp 237 22951
imp 22952 89
imp 22953 89
all 22954
imp 22955 89
imp 22956 89
all 22957
imp 22958 89
imp 22959 89
all 22960
imp 22961 89
imp 22962 89
all 22963
imp 22964 89
imp 1402 617
imp 22965 22966
all 22967
all 22968
all 22969
all 22970
imp 2052 22971
all 22972
* 343 1418
* 22974 132
+ 1208 22975
+ 22976 2167
= 22977 2170
imp 22978 89
all 22979
imp 22980 89
imp 22981 89
all 22982
imp 22983 89
* 1192 132
+ 1430 22985
+ 22986 2167
= 22987 2182
imp 22988 89
all 22989
imp 22990 89
imp 22991 89
all 22992
imp 22993 89
imp 22994 89
imp 22984 22995
imp 22996 89
imp 22997 89
imp 2162 22998
imp 22999 89
imp 329 23000
imp 314 23001
imp 298 23002
imp 279 23003
imp 260 23004
all 23005
all 23006
all 23007
all 23008
all 23009
imp 23010 3824
imp 23011 89
imp 23012 89
imp 253 23013
imp 23014 89
imp 23015 89
imp 237 23016
imp 23017 89
imp 23018 89
all 23019
imp 23020 89
imp 23021 89
all 23022
imp 23023 89
imp 23024 89
all 23025
imp 23026 89
imp 23027 89
all 23028
imp 23029 89
imp 23010 1822
imp 23031 89
imp 23032 89
imp 253 23033
imp 23034 89
imp 23035 89
imp 237 23036
imp 23037 89
imp 23038 89
all 23039
imp 23040 89
imp 23041 89
all 23042
imp 23043 89
imp 23044 89
all 23045
imp 23046 89
imp 23047 89
all 23048
imp 23049 89
imp 23050 617
imp 23030 23051
all 23052
all 23053
all 23054
all 23055
ind 2052
imp 260 1229
all 23058
all 23059
all 23060
all 23061
all 23062
imp 23063 3522
imp 23064 89
imp 23065 89
imp 253 23066
imp 23067 89
imp 23068 89
imp 237 23069
imp 23070 89
imp 23071 89
all 23072
imp 23073 89
imp 23074 89
all 23075
imp 23076 89
imp 23077 89
all 23078
imp 23079 89
imp 23080 89
all 23081
imp 23082 89
imp 23083 3545
imp 260 21311
all 23085
all 23086
all 23087
all 23088
all 23089
imp 23090 1822
imp 23091 89
imp 23092 89
imp 253 23093
imp 23094 89
imp 23095 89
imp 237 23096
imp 23097 89
imp 23098 89
all 23099
imp 23100 89
imp 23101 89
all 23102
imp 23103 89
imp 23104 89
all 23105
imp 23106 89
imp 23107 89
all 23108
imp 23109 89
imp 23110 1845
all 23111
+ 21157 1754
+ 23113 3686
= 23114 3689
imp 23115 89
all 23116
imp 23117 89
imp 23118 89
all 23119
imp 23120 89
+ 1767 21170
+ 23122 3686
= 23123 3698
imp 23124 89
all 23125
imp 23126 89
imp 23127 89
all 23128
imp 23129 89
imp 23130 89
imp 23121 23131
imp 23132 89
imp 23133 89
imp 3684 23134
imp 23135 89
imp 329 23136
imp 314 23137
imp 298 23138
imp 279 23139
imp 260 23140
all 23141
all 23142
all 23143
all 23144
all 23145
imp 23146 1822
imp 23147 89
imp 23148 89
imp 253 23149
imp 23150 89
imp 23151 89
imp 237 23152
imp 23153 89
imp 23154 89
all 23155
imp 23156 89
imp 23157 89
all 23158
imp 23159 89
imp 23160 89
all 23161
imp 23162 89
imp 23163 89
all 23164
imp 23165 89
imp 23166 1845
all 23167
all 23168
+ 1755 4442
= 23170 4445
imp 23171 89
all 23172
imp 23173 89
imp 23174 89
all 23175
imp 23176 89
+ 1769 4442
= 23178 4454
imp 23179 89
all 23180
imp 23181 89
imp 23182 89
all 23183
imp 23184 89
imp 23185 89
imp 23177 23186
imp 23187 89
imp 23188 89
imp 4440 23189
imp 23190 89
imp 329 23191
imp 314 23192
imp 298 23193
imp 279 23194
imp 260 23195
all 23196
all 23197
all 23198
all 23199
all 23200
imp 23201 1822
imp 23202 89
imp 23203 89
imp 253 23204
imp 23205 89
imp 23206 89
imp 237 23207
imp 23208 89
imp 23209 89
all 23210
imp 23211 89
imp 23212 89
all 23213
imp 23214 89
imp 23215 89
all 23216
imp 23217 89
imp 23218 89
all 23219
imp 23220 89
imp 23221 1845
all 23222
all 23223
all 23224
spec 1850 282 3102
spec 23225 254 23226
spec 23169 132 23227
spec 23112 5 23228
spec 23084 1 23229
mp 23050 23230 3102
mp 1844 23231 3754
intro 23232
dne 23233
subst 488 5 51 23234 3759
imp 23063 3866
imp 23236 89
imp 23237 89
imp 253 23238
imp 23239 89
imp 23240 89
imp 237 23241
imp 23242 89
imp 23243 89
all 23244
imp 23245 89
imp 23246 89
all 23247
imp 23248 89
imp 23249 89
all 23250
imp 23251 89
imp 23252 89
all 23253
imp 23254 89
imp 23255 3889
spec 23112 117 23228
spec 23256 17 23257
mp 23030 23258 3102
mp 3803 23259 4098
intro 23260
dne 23261
subst 19132 51 5 23235 23262
mp 613 3102 23263
mp 1844 23231 4131
intro 23265
dne 23266
subst 4128 1 0 23267 4136
mp 3803 23259 4148
intro 23269
dne 23270
subst 19337 0 1 23268 23271
mp 614 23264 23272
intro 23273
intro 23274
intro 23275
gen 23276
gen 23277
gen 23278
gen 23279
mp 23056 23057 23280
imp 4009 89
imp 16340 23282
imp 23283 89
= 21248 16323
imp 23285 89
all 23286
imp 23287 89
imp 23288 89
all 23289
imp 23290 89
= 21259 17641
imp 23292 89
all 23293
imp 23294 89
imp 23295 89
all 23296
imp 23297 89
imp 23298 89
imp 23291 23299
imp 23300 89
imp 23301 89
imp 23284 23302
imp 23303 89
imp 23304 89
imp 21233 23305
imp 23306 89
imp 23307 89
all 23308
imp 23309 89
imp 23310 89
all 23311
= 3851 3222
imp 23313 89
all 23314
imp 23315 89
+ 3227 270
= 132 23317
imp 23318 89
all 23319
imp 23320 89
imp 23321 89
imp 23316 23322
imp 23323 89
imp 23324 3251
imp 23325 89
imp 23326 89
imp 21317 23327
imp 23328 89
imp 23329 89
imp 253 23330
imp 23331 89
imp 23332 89
imp 237 23333
imp 23334 89
imp 23335 89
all 23336
imp 23337 89
imp 23338 89
all 23339
imp 23340 89
imp 23341 89
all 23342
imp 23343 89
imp 23344 89
all 23345
imp 23346 89
= 1255 344
imp 23348 89
all 23349
imp 23350 89
imp 23351 21454
imp 23352 89
+ 263 5046
= 21460 23354
imp 23355 89
all 23356
imp 23357 89
imp 23358 89
all 23359
imp 23360 89
imp 23361 21478
imp 23362 89
imp 23363 89
imp 23353 23364
imp 23365 89
imp 23366 89
imp 21445 23367
imp 23368 89
imp 23369 89
all 23370
imp 23371 89
imp 23372 89
all 23373
imp 23374 89
imp 23347 23375
spec 21700 117 22123
spec 23376 17 23377
mp 22965 23378 3102
= 132 17
imp 613 89
imp 23380 23381
imp 23382 89
= 254 117
imp 23380 89
imp 23384 23385
imp 23386 89
= 1347 330
imp 23388 89
all 23389
imp 23390 89
imp 1417 89
imp 23391 23392
imp 23393 89
+ 289 351
= 21665 23395
imp 23396 89
all 23397
imp 23398 89
imp 23399 89
all 23400
imp 23401 89
= 21675 14580
imp 23403 89
all 23404
imp 23405 89
imp 23406 89
all 23407
imp 23408 89
imp 23409 89
imp 23402 23410
imp 23411 89
imp 23412 89
imp 23394 23413
imp 23414 89
imp 23415 89
imp 21651 23416
imp 23417 89
imp 23418 89
all 23419
imp 23420 89
imp 23421 89
all 23422
= 1237 21506
imp 23424 89
all 23425
imp 23426 89
+ 21511 263
= 132 23428
imp 23429 89
all 23430
imp 23431 89
imp 23432 89
imp 23427 23433
imp 23434 89
= 1255 21521
imp 23436 89
all 23437
imp 23438 89
+ 21526 289
= 17 23440
imp 23441 89
all 23442
imp 23443 89
imp 23444 89
imp 23439 23445
imp 23446 89
imp 23447 89
imp 23435 23448
imp 23449 89
imp 23450 89
imp 21503 23451
imp 23452 89
imp 23453 89
imp 253 23454
imp 23455 89
imp 23456 89
imp 237 23457
imp 23458 89
imp 23459 89
all 23460
imp 23461 89
imp 23462 89
all 23463
imp 23464 89
imp 23465 89
all 23466
imp 23467 89
imp 23468 89
all 23469
imp 23470 89
= 256 9820
imp 23472 89
all 23473
imp 23474 89
imp 23475 21388
all 23476
all 23477
all 23478
all 23479
all 23480
s 1571
* 23482 117
s 23483
= 3851 23484
imp 23485 89
all 23486
imp 23487 89
* 1 23484
+ 23489 270
= 132 23490
imp 23491 89
all 23492
imp 23493 89
imp 23494 89
imp 23488 23495
imp 23496 89
* 23482 5
s 23498
= 256 23499
imp 23500 89
all 23501
imp 23502 89
* 1 23499
+ 23504 254
= 17 23505
imp 23506 89
all 23507
imp 23508 89
imp 23509 89
imp 23503 23510
imp 23511 89
imp 23512 89
imp 23497 23513
imp 23514 89
imp 23515 89
imp 23481 23516
imp 23517 89
imp 23518 89
imp 253 23519
imp 23520 89
imp 23521 89
imp 237 23522
imp 23523 89
imp 23524 89
all 23525
imp 23526 89
imp 23527 89
all 23528
imp 23529 89
imp 23530 89
all 23531
imp 23532 89
imp 23533 89
all 23534
imp 23535 89
= 1255 348
imp 23537 89
all 23538
imp 23539 89
imp 23540 21793
imp 23541 89
+ 263 5418
= 21800 23543
imp 23544 89
all 23545
imp 23546 89
imp 23547 89
all 23548
imp 23549 89
imp 23550 21819
imp 23551 89
imp 23552 89
imp 23542 23553
imp 23554 89
imp 23555 89
imp 22498 23556
imp 23557 89
imp 23558 89
all 23559
imp 23560 89
imp 23561 89
all 23562
imp 23563 89
imp 23536 23564
= 256 9968
imp 23566 89
all 23567
imp 23568 89
imp 23569 21594
all 23570
all 23571
all 23572
all 23573
all 23574
s 6843
* 23576 117
s 23577
= 1347 23578
imp 23579 89
all 23580
imp 23581 89
* 1 23578
+ 23583 282
= 132 23584
imp 23585 89
all 23586
imp 23587 89
imp 23588 89
imp 23582 23589
imp 23590 89
* 23576 5
s 23592
= 256 23593
imp 23594 89
all 23595
imp 23596 89
* 1 23593
+ 23598 254
= 17 23599
imp 23600 89
all 23601
imp 23602 89
imp 23603 89
imp 23597 23604
imp 23605 89
imp 23606 89
imp 23591 23607
imp 23608 89
imp 23609 89
imp 23575 23610
imp 23611 89
imp 23612 89
imp 253 23613
imp 23614 89
imp 23615 89
imp 237 23616
imp 23617 89
imp 23618 89
all 23619
imp 23620 89
imp 23621 89
all 23622
imp 23623 89
imp 23624 89
all 23625
imp 23626 89
imp 23627 89
all 23628
imp 23629 89
* 1753 17
+ 21958 23631
+ 23632 1756
= 23633 21961
imp 23634 89
all 23635
imp 23636 89
imp 23637 89
all 23638
imp 23639 89
+ 21796 21969
+ 23641 1756
= 23642 17728
imp 23643 89
all 23644
imp 23645 89
imp 23646 89
all 23647
imp 23648 89
imp 23649 89
imp 23640 23650
imp 23651 89
imp 23652 89
imp 21957 23653
imp 23654 89
imp 23655 89
imp 22609 23656
imp 23657 89
imp 23658 89
all 23659
imp 23660 89
imp 23661 89
all 23662
imp 23663 89
imp 23630 23664
all 23665
imp 1575 21758
all 23667
all 23668
all 23669
all 23670
all 23671
imp 23672 1616
imp 23673 89
imp 23674 89
imp 253 23675
imp 23676 89
imp 23677 89
imp 237 23678
imp 23679 89
imp 23680 89
all 23681
imp 23682 89
imp 23683 89
all 23684
imp 23685 89
imp 23686 89
all 23687
imp 23688 89
imp 23689 89
all 23690
imp 23691 89
* 1418 117
* 1431 17
+ 23693 23694
+ 23695 1434
= 23696 22084
imp 23697 89
all 23698
imp 23699 89
imp 23700 89
all 23701
imp 23702 89
* 1418 17
+ 21958 23704
+ 23705 1434
= 23706 8382
imp 23707 89
all 23708
imp 23709 89
imp 23710 89
all 23711
imp 23712 89
imp 23713 89
imp 23703 23714
imp 23715 89
imp 23716 89
imp 22082 23717
imp 23718 89
imp 23719 89
imp 22692 23720
imp 23721 89
imp 23722 89
all 23723
imp 23724 89
imp 23725 89
all 23726
imp 23727 89
imp 23692 23728
all 23729
all 23730
+ 21891 1432
+ 23732 4892
= 23733 4895
imp 23734 89
all 23735
imp 23736 89
imp 23737 89
all 23738
imp 23739 89
+ 1445 21901
+ 23741 4892
= 23742 4905
imp 23743 89
all 23744
imp 23745 89
imp 23746 89
all 23747
imp 23748 89
imp 23749 89
imp 23740 23750
imp 23751 89
imp 23752 89
imp 4889 23753
imp 23754 89
imp 329 23755
imp 314 23756
imp 298 23757
imp 279 23758
imp 1575 23759
all 23760
all 23761
all 23762
all 23763
all 23764
imp 23765 1616
imp 23766 89
imp 23767 89
imp 253 23768
imp 23769 89
imp 23770 89
imp 237 23771
imp 23772 89
imp 23773 89
all 23774
imp 23775 89
imp 23776 89
all 23777
imp 23778 89
imp 23779 89
all 23780
imp 23781 89
imp 23782 89
all 23783
imp 23784 89
= 262 1192
imp 23786 89
all 23787
imp 23788 89
= 281 1192
imp 23790 89
all 23791
imp 23792 89
imp 23793 89
imp 23789 23794
imp 23795 89
* 1192 117
+ 23797 1697
+ 23798 2167
+ 254 2169
= 23799 23800
imp 23801 89
all 23802
imp 23803 89
imp 23804 89
all 23805
imp 23806 89
* 1192 17
+ 1708 23808
+ 23809 2167
+ 132 2169
= 23810 23811
imp 23812 89
all 23813
imp 23814 89
imp 23815 89
all 23816
imp 23817 89
imp 23818 89
imp 23807 23819
imp 23820 89
imp 23821 89
imp 23796 23822
imp 23823 89
imp 23824 89
imp 22774 23825
imp 23826 89
imp 23827 89
all 23828
imp 23829 89
imp 23830 89
all 23831
imp 23832 89
imp 23785 23833
all 23834
all 23835
all 23836
imp 1575 5002
all 23838
all 23839
all 23840
all 23841
all 23842
imp 23843 1616
imp 23844 89
imp 23845 89
imp 253 23846
imp 23847 89
imp 23848 89
imp 237 23849
imp 23850 89
imp 23851 89
all 23852
imp 23853 89
imp 23854 89
all 23855
imp 23856 89
imp 23857 89
all 23858
imp 23859 89
imp 23860 89
all 23861
imp 23862 89
= 262 1179
imp 23864 89
all 23865
imp 23866 89
= 281 1179
imp 23868 89
all 23869
imp 23870 89
imp 23871 89
imp 23867 23872
imp 23873 89
+ 1698 1197
+ 254 1199
= 23875 23876
imp 23877 89
all 23878
imp 23879 89
imp 23880 89
all 23881
imp 23882 89
+ 1710 1197
= 23884 7998
imp 23885 89
all 23886
imp 23887 89
imp 23888 89
all 23889
imp 23890 89
imp 23891 89
imp 23883 23892
imp 23893 89
imp 23894 89
imp 23874 23895
imp 23896 89
imp 23897 89
imp 22801 23898
imp 23899 89
imp 23900 89
all 23901
imp 23902 89
imp 23903 89
all 23904
imp 23905 89
imp 23863 23906
all 23907
all 23908
all 23909
all 23910
spec 1740 270 3102
spec 23911 263 23912
spec 23837 289 23913
spec 23731 282 23914
spec 23666 117 23915
spec 23565 17 23916
mp 23471 23917 3102
= 282 132
imp 23384 89
imp 23919 23920
imp 23921 89
= 289 254
imp 23919 89
imp 23923 23924
imp 23925 89
= 350 23395
imp 23927 89
all 23928
imp 23929 89
imp 23930 89
all 23931
imp 23932 89
= 363 14580
imp 23934 89
all 23935
imp 23936 89
imp 23937 89
all 23938
imp 23939 89
imp 23940 89
imp 23933 23941
imp 23942 89
+ 270 351
= 350 23944
imp 23945 89
all 23946
imp 23947 89
imp 23948 89
all 23949
imp 23950 89
= 363 17913
imp 23952 89
all 23953
imp 23954 89
imp 23955 89
all 23956
imp 23957 89
imp 23958 89
imp 23951 23959
imp 23960 89
= 1237 330
imp 23962 89
all 23963
imp 23964 89
= 1255 330
imp 23966 89
all 23967
imp 23968 89
imp 23969 89
imp 23965 23970
imp 23971 89
= 3851 348
imp 23973 89
all 23974
imp 23975 89
= 1237 348
imp 23977 89
all 23978
imp 23979 89
imp 23980 89
imp 23976 23981
imp 23982 89
imp 23540 15080
imp 23984 89
* 348 282
* 21797 254
+ 23986 23987
+ 23988 5415
+ 1988 5418
= 23989 23990
imp 23991 89
all 23992
imp 23993 89
imp 23994 89
all 23995
imp 23996 89
* 330 282
+ 23998 1767
+ 23999 5415
= 24000 18001
imp 24001 89
all 24002
imp 24003 89
imp 24004 89
all 24005
imp 24006 89
imp 24007 89
imp 23997 24008
imp 24009 89
= 23989 23543
imp 24011 89
all 24012
imp 24013 89
imp 24014 89
all 24015
imp 24016 89
= 24000 15093
imp 24018 89
all 24019
imp 24020 89
imp 24021 89
all 24022
imp 24023 89
imp 24024 89
imp 24017 24025
imp 24026 89
= 263 282
= 289 1
imp 24029 89
imp 24028 24030
imp 24031 89
imp 24027 24032
imp 24010 24033
imp 23985 24034
imp 23983 24035
imp 11294 89
imp 5624 24037
imp 24038 89
* 1174 289
* 1753 282
+ 24040 24041
+ 24042 1756
= 24043 5605
imp 24044 89
all 24045
imp 24046 89
imp 24047 89
all 24048
imp 24049 89
* 348 289
* 1174 282
+ 24051 24052
+ 24053 1756
= 24054 11182
imp 24055 89
all 24056
imp 24057 89
imp 24058 89
all 24059
imp 24060 89
imp 24061 89
imp 24050 24062
imp 24063 89
= 24043 1759
imp 24065 89
all 24066
imp 24067 89
imp 24068 89
all 24069
imp 24070 89
= 24054 1771
imp 24072 89
all 24073
imp 24074 89
imp 24075 89
all 24076
imp 24077 89
imp 24078 89
imp 24071 24079
imp 24080 89
= 270 5
= 263 1
imp 24083 89
imp 24082 24084
imp 24085 89
imp 24081 24086
imp 24064 24087
imp 1752 24088
imp 24039 24089
all 24090
= 5615 1418
imp 24092 89
all 24093
imp 24094 89
imp 24095 22080
imp 24096 89
* 1418 263
* 1431 289
+ 24098 24099
+ 24100 1434
+ 330 1436
= 24101 24102
imp 24103 89
all 24104
imp 24105 89
imp 24106 89
all 24107
imp 24108 89
* 1174 263
* 1418 289
+ 24110 24111
+ 24112 1434
= 24113 8382
imp 24114 89
all 24115
imp 24116 89
imp 24117 89
all 24118
imp 24119 89
imp 24120 89
imp 24109 24121
imp 24122 89
= 24101 1437
imp 24124 89
all 24125
imp 24126 89
imp 24127 89
all 24128
imp 24129 89
= 24113 1449
imp 24131 89
all 24132
imp 24133 89
imp 24134 89
all 24135
imp 24136 89
imp 24137 89
imp 24130 24138
imp 24139 89
= 1988 5
imp 24141 615
imp 24142 89
imp 24140 24143
imp 24123 24144
imp 1429 24145
imp 24097 24146
all 24147
all 24148
* 1192 270
* 22974 263
+ 24150 24151
+ 24152 2167
= 24153 23800
imp 24154 89
all 24155
imp 24156 89
imp 24157 89
all 24158
imp 24159 89
* 1418 270
* 1192 263
+ 24161 24162
+ 24163 2167
= 24164 23811
imp 24165 89
all 24166
imp 24167 89
imp 24168 89
all 24169
imp 24170 89
imp 24171 89
imp 24160 24172
imp 24173 89
= 24153 2170
imp 24175 89
all 24176
imp 24177 89
imp 24178 89
all 24179
imp 24180 89
= 24164 2182
imp 24182 89
all 24183
imp 24184 89
imp 24185 89
all 24186
imp 24187 89
imp 24188 89
imp 24181 24189
imp 24190 89
imp 24191 617
imp 24174 24192
imp 2162 24193
imp 23796 24194
all 24195
all 24196
all 24197
* 1179 1988
* 1193 282
+ 24199 24200
+ 24201 1197
= 24202 23876
imp 24203 89
all 24204
imp 24205 89
imp 24206 89
all 24207
imp 24208 89
* 1192 1988
* 1179 282
+ 24210 24211
+ 24212 1197
= 24213 7998
imp 24214 89
all 24215
imp 24216 89
imp 24217 89
all 24218
imp 24219 89
imp 24220 89
imp 24209 24221
imp 24222 89
= 24202 1200
imp 24224 89
all 24225
imp 24226 89
imp 24227 89
all 24228
imp 24229 89
= 24213 1212
imp 24231 89
all 24232
imp 24233 89
imp 24234 89
all 24235
imp 24236 89
imp 24237 89
imp 24230 24238
imp 24239 89
imp 24240 617
imp 24223 24241
imp 1190 24242
imp 23874 24243
all 24244
all 24245
all 24246
all 24247
= 262 1196
imp 24249 89
all 24250
imp 24251 89
= 281 1196
imp 24253 89
all 24254
imp 24255 89
imp 24256 89
imp 24252 24257
imp 24258 89
* 1196 289
* 21281 282
+ 24260 24261
+ 24262 3614
+ 254 3616
= 24263 24264
imp 24265 89
all 24266
imp 24267 89
imp 24268 89
all 24269
imp 24270 89
* 1179 289
* 1196 282
+ 24272 24273
+ 24274 3614
= 24275 8021
imp 24276 89
all 24277
imp 24278 89
imp 24279 89
all 24280
imp 24281 89
imp 24282 89
imp 24271 24283
imp 24284 89
= 24263 3617
imp 24286 89
all 24287
imp 24288 89
imp 24289 89
all 24290
imp 24291 89
= 24275 3627
imp 24293 89
all 24294
imp 24295 89
imp 24296 89
all 24297
imp 24298 89
imp 24299 89
imp 24292 24300
imp 24301 89
imp 24302 617
imp 24285 24303
imp 3611 24304
imp 24259 24305
all 24306
all 24307
all 24308
all 24309
all 24310
= 262 3613
imp 24312 89
all 24313
imp 24314 89
= 281 3613
imp 24316 89
all 24317
imp 24318 89
imp 24319 89
imp 24315 24320
imp 24321 89
* 3613 289
+ 24323 1986
+ 24324 3686
+ 254 3688
= 24325 24326
imp 24327 89
all 24328
imp 24329 89
imp 24330 89
all 24331
imp 24332 89
* 3613 282
+ 2000 24334
+ 24335 3686
+ 132 3688
= 24336 24337
imp 24338 89
all 24339
imp 24340 89
imp 24341 89
all 24342
imp 24343 89
imp 24344 89
imp 24333 24345
imp 24346 89
= 24325 3689
imp 24348 89
all 24349
imp 24350 89
imp 24351 89
all 24352
imp 24353 89
= 24336 3698
imp 24355 89
all 24356
imp 24357 89
imp 24358 89
all 24359
imp 24360 89
imp 24361 89
imp 24354 24362
imp 24363 89
imp 24364 617
imp 24347 24365
imp 3684 24366
imp 24322 24367
all 24368
all 24369
all 24370
all 24371
all 24372
all 24373
= 262 3685
imp 24375 89
all 24376
imp 24377 89
= 281 3685
imp 24379 89
all 24380
imp 24381 89
imp 24382 89
imp 24378 24383
imp 24384 89
+ 1987 4442
+ 254 4444
= 24386 24387
imp 24388 89
all 24389
imp 24390 89
imp 24391 89
all 24392
imp 24393 89
+ 2002 4442
+ 132 4444
= 24395 24396
imp 24397 89
all 24398
imp 24399 89
imp 24400 89
all 24401
imp 24402 89
imp 24403 89
imp 24394 24404
imp 24405 89
= 24386 4445
imp 24407 89
all 24408
imp 24409 89
imp 24410 89
all 24411
imp 24412 89
= 24395 4454
imp 24414 89
all 24415
imp 24416 89
imp 24417 89
all 24418
imp 24419 89
imp 24420 89
imp 24413 24421
imp 24422 89
imp 24423 617
imp 24406 24424
imp 4440 24425
imp 24385 24426
all 24427
all 24428
all 24429
all 24430
all 24431
all 24432
all 24433
spec 2045 344 3102
spec 24434 1988 24435
spec 24374 270 24436
spec 24311 117 24437
spec 24248 17 24438
spec 24198 289 24439
spec 24149 282 24440
spec 24091 254 24441
spec 24036 132 24442
mp 23972 24443 3102
mp 23394 24444 3102
mp 23961 24445 3102
+ 21809 23987
+ 24447 5415
= 24448 23543
imp 24449 89
all 24450
imp 24451 89
imp 24452 89
all 24453
imp 24454 89
+ 10465 1767
+ 24456 5415
+ 289 5418
= 24457 24458
imp 24459 89
all 24460
imp 24461 89
imp 24462 89
all 24463
imp 24464 89
imp 24465 89
imp 24455 24466
imp 24467 89
= 1237 21602
imp 24469 89
all 24470
imp 24471 89
+ 21607 263
= 132 24473
imp 24474 89
all 24475
imp 24476 89
imp 24477 89
imp 24472 24478
imp 24479 89
= 1255 18475
imp 24481 89
all 24482
imp 24483 89
+ 18480 289
= 17 24485
imp 24486 89
all 24487
imp 24488 89
imp 24489 89
imp 24484 24490
imp 24491 89
imp 24492 89
imp 24480 24493
imp 24494 89
imp 24495 89
imp 21600 24496
imp 24497 89
imp 24498 89
imp 253 24499
imp 24500 89
imp 24501 89
imp 237 24502
imp 24503 89
imp 24504 89
all 24505
imp 24506 89
imp 24507 89
all 24508
imp 24509 89
imp 24510 89
all 24511
imp 24512 89
imp 24513 89
all 24514
imp 24515 89
= 3851 22414
imp 24517 89
all 24518
imp 24519 89
+ 22419 270
= 132 24521
imp 24522 89
all 24523
imp 24524 89
imp 24525 89
imp 24520 24526
imp 24527 89
= 1237 18508
imp 24529 89
all 24530
imp 24531 89
+ 18513 263
= 17 24533
imp 24534 89
all 24535
imp 24536 89
imp 24537 89
imp 24532 24538
imp 24539 89
imp 24540 89
imp 24528 24541
imp 24542 89
imp 24543 89
imp 22412 24544
imp 24545 89
imp 24546 89
imp 253 24547
imp 24548 89
imp 24549 89
imp 237 24550
imp 24551 89
imp 24552 89
all 24553
imp 24554 89
imp 24555 89
all 24556
imp 24557 89
imp 24558 89
all 24559
imp 24560 89
imp 24561 89
all 24562
imp 24563 89
= 1255 22414
imp 24565 89
all 24566
imp 24567 89
+ 22419 289
= 132 24569
imp 24570 89
all 24571
imp 24572 89
imp 24573 89
imp 24568 24574
imp 24575 89
imp 24576 18522
imp 24577 89
imp 24578 89
imp 22412 24579
imp 24580 89
imp 24581 89
imp 253 24582
imp 24583 89
imp 24584 89
imp 237 24585
imp 24586 89
imp 24587 89
all 24588
imp 24589 89
imp 24590 89
all 24591
imp 24592 89
imp 24593 89
all 24594
imp 24595 89
imp 24596 89
all 24597
imp 24598 89
imp 19337 89
imp 23380 24600
imp 24601 89
imp 24599 24602
imp 24564 24603
= 5620 4759
imp 24605 89
all 24606
imp 24607 89
+ 4764 1988
= 132 24609
imp 24610 89
all 24611
imp 24612 89
imp 24613 89
imp 24608 24614
imp 24615 89
imp 24616 9890
imp 24617 89
imp 24618 89
imp 22541 24619
imp 24620 89
imp 24621 89
imp 253 24622
imp 24623 89
imp 24624 89
imp 237 24625
imp 24626 89
imp 24627 89
all 24628
imp 24629 89
imp 24630 89
all 24631
imp 24632 89
imp 24633 89
all 24634
imp 24635 89
imp 24636 89
all 24637
imp 24638 89
imp 22208 89
imp 22609 24640
imp 24639 24641
all 24642
= 256 4441
imp 24644 89
all 24645
imp 24646 89
imp 24647 22646
all 24648
all 24649
all 24650
all 24651
all 24652
* 5778 117
s 24654
= 5615 24655
imp 24656 89
all 24657
imp 24658 89
* 1 24655
+ 24660 344
= 132 24661
imp 24662 89
all 24663
imp 24664 89
imp 24665 89
imp 24659 24666
imp 24667 89
= 1255 9906
imp 24669 89
all 24670
imp 24671 89
+ 9911 289
= 17 24673
imp 24674 89
all 24675
imp 24676 89
imp 24677 89
imp 24672 24678
imp 24679 89
imp 24680 89
imp 24668 24681
imp 24682 89
imp 24683 89
imp 24653 24684
imp 24685 89
imp 24686 89
imp 253 24687
imp 24688 89
imp 24689 89
imp 237 24690
imp 24691 89
imp 24692 89
all 24693
imp 24694 89
imp 24695 89
all 24696
imp 24697 89
imp 24698 89
all 24699
imp 24700 89
imp 24701 89
all 24702
imp 24703 89
= 1347 24655
imp 24705 89
all 24706
imp 24707 89
+ 24660 282
= 132 24709
imp 24710 89
all 24711
imp 24712 89
imp 24713 89
imp 24708 24714
imp 24715 89
= 256 9906
imp 24717 89
all 24718
imp 24719 89
+ 9911 254
= 17 24721
imp 24722 89
all 24723
imp 24724 89
imp 24725 89
imp 24720 24726
imp 24727 89
imp 24728 89
imp 24716 24729
imp 24730 89
imp 24731 89
imp 24653 24732
imp 24733 89
imp 24734 89
imp 253 24735
imp 24736 89
imp 24737 89
imp 237 24738
imp 24739 89
imp 24740 89
all 24741
imp 24742 89
imp 24743 89
all 24744
imp 24745 89
imp 24746 89
all 24747
imp 24748 89
imp 24749 89
all 24750
imp 24751 89
= 282 5
imp 24753 615
imp 24754 89
imp 24752 24755
imp 24704 24756
all 24757
all 24758
* 343 4891
* 24760 132
+ 22699 24761
+ 24762 5265
= 24763 5268
imp 24764 89
all 24765
imp 24766 89
imp 24767 89
all 24768
imp 24769 89
+ 22615 22709
+ 24771 5265
= 24772 5277
imp 24773 89
all 24774
imp 24775 89
imp 24776 89
all 24777
imp 24778 89
imp 24779 89
imp 24770 24780
imp 24781 89
imp 24782 89
imp 5263 24783
imp 24784 89
imp 329 24785
imp 314 24786
imp 298 24787
imp 279 24788
imp 9787 24789
all 24790
all 24791
all 24792
all 24793
all 24794
imp 24795 9854
imp 24796 89
imp 24797 89
imp 253 24798
imp 24799 89
imp 24800 89
imp 237 24801
imp 24802 89
imp 24803 89
all 24804
imp 24805 89
imp 24806 89
all 24807
imp 24808 89
imp 24809 89
all 24810
imp 24811 89
imp 24812 89
all 24813
imp 24814 89
= 1347 9822
imp 24816 89
all 24817
imp 24818 89
+ 9827 282
= 132 24820
imp 24821 89
all 24822
imp 24823 89
imp 24824 89
imp 24819 24825
imp 24826 89
= 256 9837
imp 24828 89
all 24829
imp 24830 89
+ 9842 254
= 17 24832
imp 24833 89
all 24834
imp 24835 89
imp 24836 89
imp 24831 24837
imp 24838 89
imp 24839 89
imp 24827 24840
imp 24841 89
imp 24842 89
imp 24795 24843
imp 24844 89
imp 24845 89
imp 253 24846
imp 24847 89
imp 24848 89
imp 237 24849
imp 24850 89
imp 24851 89
all 24852
imp 24853 89
imp 24854 89
all 24855
imp 24856 89
imp 24857 89
all 24858
imp 24859 89
imp 24860 89
all 24861
imp 24862 89
imp 24863 617
imp 24815 24864
all 24865
all 24866
all 24867
spec 24868 117 3102
spec 24759 17 24869
spec 24643 5 24870
spec 24604 1 24871
mp 24516 24872 3102
mp 21651 24873 3102
mp 613 3102 3102
intro 24875
intro 24876
mp 616 24874 24877
intro 24878
dne 24879
subst 3800 117 5 24880 4103
* 348 132
+ 24882 21798
+ 24883 5415
= 24884 23543
imp 24885 89
all 24886
imp 24887 89
imp 24888 89
all 24889
imp 24890 89
+ 361 21809
+ 24892 5415
= 24893 24458
imp 24894 89
all 24895
imp 24896 89
imp 24897 89
all 24898
imp 24899 89
imp 24900 89
imp 24891 24901
imp 24902 89
mp 614 3102 3102
intro 24904
intro 24905
mp 616 24874 24906
intro 24907
dne 24908
subst 463 17 1 24909 4153
subst 24903 1 17 24910 3102
subst 24468 5 117 24881 24911
mp 23943 24446 24912
intro 24913
mp 23412 3102 3102
intro 24915
intro 24916
mp 23414 3102 24917
intro 24918
dne 24919
mp 23412 24914 24920
intro 24921
mp 23394 3102 3102
intro 24923
intro 24924
mp 23414 3102 24925
intro 24926
dne 24927
mp 23394 24922 24928
intro 24929
mp 23415 3102 3102
intro 24931
intro 24932
mp 23417 3102 24933
intro 24934
dne 24935
mp 23415 24930 24936
intro 24937
mp 21651 3102 3102
intro 24939
intro 24940
mp 23417 3102 24941
intro 24942
dne 24943
mp 21651 24938 24944
intro 24945
mp 23418 24946 3102
mp 23926 3102 24947
intro 24948
gen 24949
mp 23420 3102 24950
intro 24951
dne 24952
mp 23922 3102 24953
intro 24954
gen 24955
mp 23423 23918 24956
intro 24957
dne 24958
intro 24959
mp 23301 3102 3102
intro 24961
intro 24962
mp 23303 3102 24963
intro 24964
dne 24965
mp 23301 24960 24966
intro 24967
mp 23284 3102 3102
intro 24969
intro 24970
mp 23303 3102 24971
intro 24972
dne 24973
mp 23284 24968 24974
intro 24975
mp 23304 3102 3102
intro 24977
intro 24978
mp 23306 3102 24979
intro 24980
dne 24981
mp 23304 24976 24982
intro 24983
mp 23306 3102 22887
intro 24985
dne 24986
mp 21233 24984 24987
intro 24988
mp 23307 24989 3102
mp 23387 3102 24990
intro 24991
gen 24992
mp 23309 3102 24993
intro 24994
dne 24995
mp 23383 3102 24996
intro 24997
gen 24998
mp 23312 23379 24999
intro 25000
dne 25001
intro 25002
intro 25003
gen 25004
gen 25005
gen 25006
gen 25007
intro 25008
gen 25009
mp 22973 23281 25010
gen 25011
gen 25012
gen 25013
mp 2056 22917 25014
intro 25015
+ 254 1989
= 25017 2015
imp 25018 89
all 25019
imp 25020 89
imp 25021 89
all 25022
imp 25023 89
+ 282 4698
= 25025 19513
imp 25026 89
all 25027
imp 25028 89
imp 25029 89
all 25030
imp 25031 89
imp 19860 19132
imp 4009 25033
imp 25032 25034
imp 16532 109
imp 4172 25036
imp 17673 25037
all 25038
spec 1960 263 3102
spec 25039 117 25040
spec 25035 5 25041
+ 1987 1991
= 25017 25043
imp 25044 89
all 25045
imp 25046 89
imp 25047 89
all 25048
imp 25049 89
* 1988 263
* 21245 289
+ 25051 25052
+ 25053 4700
= 25025 25054
imp 25055 89
all 25056
imp 25057 89
imp 25058 89
all 25059
imp 25060 89
+ 25053 4698
= 25062 19513
imp 25063 89
all 25064
imp 25065 89
imp 25066 89
all 25067
imp 25068 89
imp 25069 25032
imp 25061 25070
+ 289 5043
= 25072 19989
imp 25073 89
all 25074
imp 25075 89
imp 25076 89
all 25077
imp 25078 89
= 25072 16130
imp 25080 89
all 25081
imp 25082 89
imp 25083 89
all 25084
imp 25085 89
imp 17673 25086
imp 25079 25087
all 25088
= 14608 352
imp 25090 89
all 25091
imp 25092 89
imp 25093 89
all 25094
imp 25095 89
= 14608 364
imp 25097 89
all 25098
imp 25099 89
imp 25100 89
all 25101
imp 25102 89
imp 16160 25103
imp 25096 25104
all 25105
all 25106
spec 1569 263 3102
spec 25107 117 25108
spec 25089 670 25109
spec 25071 5 25110
= 14186 25054
imp 25112 89
all 25113
imp 25114 89
imp 25115 89
all 25116
imp 25117 89
imp 25069 25118
= 14387 19989
imp 25120 89
all 25121
imp 25122 89
imp 25123 89
all 25124
imp 25125 89
imp 17673 25126
all 25127
spec 537 263 3102
spec 25128 670 25129
spec 25119 117 25130
mp 1999 3102 3102
intro 25132
intro 25133
mp 2013 3102 25134
intro 25135
dne 25136
mp 1999 25131 25137
mp 25050 25111 25138
mp 2022 3102 3102
intro 25140
intro 25141
mp 2032 3102 25142
intro 25143
dne 25144
mp 2022 25139 25145
mp 25024 25042 25146
mp 1965 3102 3102
intro 25148
intro 25149
mp 1971 3102 25150
intro 25151
dne 25152
mp 1965 25147 25153
mp 1976 3102 3102
intro 25155
intro 25156
mp 1982 3102 25157
intro 25158
dne 25159
mp 1976 25154 25160
mp 613 3102 25161
+ 132 1989
= 25163 2023
imp 25164 89
all 25165
imp 25166 89
imp 25167 89
all 25168
imp 25169 89
= 17781 19513
imp 25171 89
all 25172
imp 25173 89
imp 25174 89
all 25175
imp 25176 89
imp 19860 19337
imp 21237 25178
imp 25177 25179
spec 25039 17 25040
spec 25180 1 25181
+ 2002 1991
= 25163 25183
imp 25184 89
all 25185
imp 25186 89
imp 25187 89
all 25188
imp 25189 89
* 270 263
+ 25191 5045
+ 25192 4700
= 17781 25193
imp 25194 89
all 25195
imp 25196 89
imp 25197 89
all 25198
imp 25199 89
+ 25192 4698
= 25201 19513
imp 25202 89
all 25203
imp 25204 89
imp 25205 89
all 25206
imp 25207 89
imp 25208 25177
imp 25200 25209
= 17882 19989
imp 25211 89
all 25212
imp 25213 89
imp 25214 89
all 25215
imp 25216 89
= 17882 16130
imp 25218 89
all 25219
imp 25220 89
imp 25221 89
all 25222
imp 25223 89
imp 17673 25224
imp 25217 25225
all 25226
spec 25107 17 25108
spec 25227 684 25228
spec 25210 1 25229
= 14186 25193
imp 25231 89
all 25232
imp 25233 89
imp 25234 89
all 25235
imp 25236 89
imp 25208 25237
spec 25128 684 25129
spec 25238 17 25239
mp 2011 3102 3102
intro 25241
intro 25242
mp 2013 3102 25243
intro 25244
dne 25245
mp 2011 25240 25246
mp 25190 25230 25247
mp 2030 3102 3102
intro 25249
intro 25250
mp 2032 3102 25251
intro 25252
dne 25253
mp 2030 25248 25254
mp 25170 25182 25255
mp 1969 3102 3102
intro 25257
intro 25258
mp 1971 3102 25259
intro 25260
dne 25261
mp 1969 25256 25262
mp 1980 3102 3102
intro 25264
intro 25265
mp 1982 3102 25266
intro 25267
dne 25268
mp 1980 25263 25269
mp 614 25162 25270
intro 25271
intro 25272
intro 25273
intro 25274
intro 25275
gen 25276
gen 25277
gen 25278
gen 25279
gen 25280
gen 25281
gen 25282
gen 25283
gen 25284
mp 2046 25016 25285
intro 25286
imp 745 614
imp 126 25288
spec 219 5 3102
spec 25289 1 25290
+ 5 132
= 281 25292
imp 25293 89
all 25294
imp 25295 89
imp 25296 126
imp 1564 25297
+ 5 254
= 174 25299
imp 25300 89
all 25301
imp 25302 89
imp 25303 113
imp 2119 25304
all 25305
spec 1954 17 3102
spec 25306 5 25307
spec 25298 1 25308
mp 525 25309 3102
= 118 1946
imp 25311 89
all 25312
imp 25313 89
= 281 132
imp 25315 89
all 25316
imp 25317 89
imp 1054 19042
imp 25318 25319
spec 19055 17 19056
spec 25320 42 25321
mp 1156 25322 3102
= 25 42
spec 25312 1 3102
= 118 13353
spec 15 17 3102
spec 25326 1 25327
mp 25324 25325 25328
intro 25329
mp 25314 25323 25330
mp 1950 25310 25331
mp 113 25291 25332
= 7 1897
imp 25334 89
all 25335
imp 25336 89
= 174 25292
imp 25338 89
all 25339
imp 25340 89
imp 25341 113
imp 1557 25342
spec 25306 1 25307
spec 25343 5 25344
= 15173 15165
imp 25346 89
all 25347
imp 25348 89
imp 25349 89
all 25350
imp 25351 89
imp 1564 25352
+ 117 2102
= 2700 25354
imp 25355 89
all 25356
imp 25357 89
imp 25358 89
all 25359
imp 25360 89
imp 2119 25361
all 25362
spec 537 17 3102
spec 25363 5 25364
spec 25353 1 25365
mp 525 25366 3102
mp 534 25345 25367
= 118 1897
imp 25369 89
all 25370
imp 25371 89
= 174 132
imp 25373 89
all 25374
imp 25375 89
imp 1054 191
imp 25376 25377
+ 5 17
= 281 17
imp 25380 89
all 25381
imp 25382 89
imp 113 19042
imp 25383 25384
all 25385
spec 130 198 3102
spec 25386 17 25387
spec 25378 25379 25388
mp 447 25389 3102
= 18 25379
spec 25370 5 3102
spec 25326 5 25327
mp 25391 25392 25393
intro 25394
mp 25372 25390 25395
mp 25337 25368 25396
mp 209 25333 25397
intro 25398
intro 25399
intro 25400
gen 25401
gen 25402
gen 25403
mp 1961 25287 25404
intro 25405
= 174 17
imp 25407 89
all 25408
imp 25409 89
spec 186 5 3102
+ 1946 1
= 25412 17
imp 25413 89
all 25414
imp 25415 89
= 281 1895
imp 25417 89
all 25418
imp 25419 89
+ 1895 1
= 25421 5
imp 25422 89
all 25423
imp 25424 89
imp 25425 19042
imp 25420 25426
spec 19055 42 19056
spec 25427 5 25428
mp 1950 25429 3102
imp 191 25425
imp 1557 25431
+ 13220 1
= 25433 5
imp 25434 89
all 25435
imp 25436 89
imp 191 25437
imp 2119 25438
all 25439
spec 1944 17 3102
spec 25440 1 25441
spec 25432 5 25442
mp 534 25443 25367
imp 753 447
spec 573 5 3102
spec 25445 1 25446
mp 205 25447 3102
mp 497 25444 25448
mp 25416 25430 25449
mp 25410 25411 25450
intro 25451
dne 25452
intro 25453
intro 25454
gen 25455
gen 25456
gen 25457
mp 1955 25406 25458
intro 25459
= 25 173
imp 25461 89
all 25462
imp 25463 89
= 118 280
imp 25465 89
all 25466
imp 25467 89
imp 19042 126
imp 25468 25469
= 133 17
imp 25471 89
all 25472
imp 25473 89
imp 113 1054
imp 25474 25475
all 25476
spec 130 5 3102
spec 25477 6 25478
spec 25470 1 25479
spec 107 5 3102
mp 25464 25480 25481
mp 191 25482 3102
= 13303 17
imp 25484 89
all 25485
imp 25486 89
= 164 17
imp 25488 89
all 25489
imp 25490 89
= 13303 140
imp 25492 89
all 25493
imp 25494 89
+ 7468 1
= 25496 138
imp 25497 89
all 25498
imp 25499 89
= 139 5
imp 25501 89
all 25502
imp 25503 89
= 25496 5
imp 25505 89
all 25506
imp 25507 89
imp 25504 25508
imp 25500 25509
= 7712 17
imp 25511 89
all 25512
imp 25513 89
= 7712 5
imp 25515 89
all 25516
imp 25517 89
imp 113 25518
imp 25514 25519
all 25520
spec 130 1897 3102
spec 25521 25 25522
spec 25510 5 25523
= 118 117
imp 25525 89
all 25526
imp 25527 89
= 133 132
imp 25529 89
all 25530
imp 25531 89
= 7217 5
imp 25533 89
all 25534
imp 25535 89
= 25496 13305
imp 25537 89
all 25538
imp 25539 89
imp 25536 25540
imp 25532 25541
= 7217 254
imp 25543 89
all 25544
imp 25545 89
+ 13147 1
= 25547 925
imp 25548 89
all 25549
imp 25550 89
imp 113 25551
imp 25546 25552
all 25553
= 7254 117
imp 25555 89
all 25556
imp 25557 89
+ 13145 1
= 25559 140
imp 25560 89
all 25561
imp 25562 89
imp 113 25563
imp 25558 25564
all 25565
all 25566
spec 149 17 3102
spec 25567 17 25568
spec 25554 117 25569
spec 25542 1 25570
spec 97 17 3102
mp 25528 25571 25572
= 517 5
imp 25574 89
all 25575
imp 25576 89
= 1540 5
imp 25578 89
all 25579
imp 25580 89
imp 197 25536
imp 25581 25582
spec 1858 117 3102
spec 25583 1 25584
+ 138 1540
= 1539 25586
imp 25587 89
all 25588
imp 25589 89
imp 25590 89
all 25591
imp 25592 89
imp 25593 25577
imp 25577 25593
imp 25595 89
imp 25594 25596
+ 13147 2102
= 2101 25598
imp 25599 89
all 25600
imp 25601 89
imp 25602 89
all 25603
imp 25604 89
imp 25605 25581
imp 25581 25605
imp 25607 89
imp 25606 25608
imp 25609 89
+ 1919 3458
= 13682 25611
imp 25612 89
all 25613
imp 25614 89
imp 25615 89
all 25616
imp 25617 89
= 2102 5
imp 25619 89
all 25620
imp 25621 89
imp 25618 25622
imp 25622 25618
imp 25624 89
imp 25623 25625
imp 25626 89
all 25627
spec 1934 117 3102
spec 25628 17 25629
spec 25610 1 25630
mp 25594 3102 3102
intro 25632
intro 25633
mp 25597 25631 25634
intro 25635
dne 25636
= 2101 2112
imp 25638 89
all 25639
imp 25640 89
imp 25641 89
all 25642
imp 25643 89
= 1 140
refl 25
law 25646
subst 25645 25 5 3102 25647
subst 25644 5 25 25648 3102
mp 25593 25637 25649
mp 25577 25585 25650
mp 197 25651 3102
mp 1054 25573 25652
mp 25495 25524 25653
= 140 1
imp 25655 25504
spec 115 25 3102
spec 25656 5 25657
mp 110 25658 3102
mp 25491 25654 25659
intro 25660
imp 19052 24600
spec 194 17 3102
spec 25662 5 25663
mp 25383 25664 3102
+ 17 0
+ 117 0
= 25667 1
= 25667 118
subst 4128 1 0 3102 4136
refl 25666
law 25671
subst 25669 0 1 25670 25672
subst 25668 25 5 3102 25673
= 1 25667
add0 17
law 25676
subst 25675 25666 17 25677 25672
subst 19337 25666 5 25674 25678
mp 37 25665 25679
intro 25680
mp 197 25661 25681
mp 25487 3102 25682
intro 25683
gen 25684
mp 112 25483 25685
intro 25686
dne 25687
intro 25688
intro 25689
gen 25690
gen 25691
gen 25692
mp 1945 25460 25693
intro 25694
+ 0 517
= 526 25696
imp 25697 89
all 25698
imp 25699 89
imp 25700 89
all 25701
imp 25702 89
imp 15181 25577
spec 1893 17 3102
spec 25704 1 25705
+ 1919 515
+ 25667 517
= 25707 25708
imp 25709 89
all 25710
imp 25711 89
imp 25712 89
all 25713
imp 25714 89
+ 1897 1538
+ 25666 1540
= 25716 25717
imp 25718 89
all 25719
imp 25720 89
imp 25721 89
all 25722
imp 25723 89
= 1549 15174
imp 25725 89
all 25726
imp 25727 89
imp 25728 89
all 25729
imp 25730 89
imp 25724 25731
+ 1895 2100
+ 1897 2102
= 25733 25734
imp 25735 89
all 25736
imp 25737 89
imp 25738 89
all 25739
imp 25740 89
= 13272 25354
imp 25742 89
all 25743
imp 25744 89
imp 25745 89
all 25746
imp 25747 89
imp 25741 25748
all 25749
imp 13211 13202
all 25751
all 25752
spec 1909 17 3102
spec 25753 1 25754
spec 25750 0 25755
spec 25732 5 25756
+ 9285 1538
= 25758 1550
imp 25759 89
all 25760
imp 25761 89
imp 25762 89
all 25763
imp 25764 89
= 1 25666
refl 18618
law 25767
subst 25766 18618 5 18620 25768
refl 8
law 25770
spec 25353 8 25365
mp 1927 25772 3102
subst 25352 8 8 25771 25773
subst 25765 5 18618 25769 25774
mp 25715 25757 25775
mp 25703 25706 25776
intro 25777
mp 1928 3102 25778
= 25707 527
imp 25780 89
all 25781
imp 25782 89
imp 25783 89
all 25784
imp 25785 89
+ 9285 1540
= 15173 25787
imp 25788 89
all 25789
imp 25790 89
imp 25791 89
all 25792
imp 25793 89
imp 25765 25794
spec 25363 8 25364
spec 25795 5 25796
+ 132 0
+ 25798 1540
= 15173 25799
imp 25800 89
all 25801
imp 25802 89
imp 25803 89
all 25804
imp 25805 89
imp 25731 25724
imp 25748 25741
all 25808
all 13212
all 25810
spec 1914 17 3102
spec 25811 1 25812
spec 25809 0 25813
spec 25807 5 25814
imp 25577 15181
spec 1917 17 3102
spec 25816 1 25817
mp 1873 25818 3102
mp 25703 25815 25819
subst 25806 8 8 25771 25820
subst 25765 18618 5 18620 25821
mp 25786 25797 25822
intro 25823
mp 1929 25779 25824
intro 25825
gen 25826
gen 25827
gen 25828
mp 1935 25695 25829
intro 25830
= 516 25696
imp 25832 89
all 25833
imp 25834 89
imp 25835 89
all 25836
imp 25837 89
* 117 0
+ 17 25839
= 25840 1884
imp 25841 89
all 25842
imp 25843 89
spec 25836 0 3102
+ 0 70
= 20535 25846
spec 25842 1 3102
= 25840 1
= 153 1
+ 0 153
= 1 25851
= 25851 1
+ 0 20767
spec 3 20767 3102
= 25851 2
refl 25846
law 25857
subst 25856 70 20767 20810 25858
subst 25853 25854 20767 25855 25859
subst 25852 25846 20767 25860 25858
subst 25850 20767 25846 25861 20810
= 1 153
refl 70
law 25864
subst 25863 70 5 3102 25865
subst 614 70 25846 25862 25866
= 25840 25
mul0 17
law 25869
refl 20535
law 25871
subst 25868 20534 0 25870 25872
subst 25849 18618 5 18620 25873
subst 25849 5 25846 25867 25874
mp 25847 25848 25875
intro 25876
mp 25844 25845 25877
intro 25878
mp 25838 3102 25879
intro 25880
gen 25881
mp 1854 3102 25882
intro 25883
dne 25884
intro 25885
gen 25886
gen 25887
mp 1918 25831 25888
intro 25889
+ 13415 2100
+ 9236 2102
= 25891 25892
imp 25893 89
all 25894
imp 25895 89
imp 25896 89
all 25897
imp 25898 89
+ 132 282
+ 25900 3456
+ 7468 3458
= 25901 25902
imp 25903 89
all 25904
imp 25905 89
imp 25906 89
all 25907
imp 25908 89
= 13438 25892
imp 25910 89
all 25911
imp 25912 89
spec 25907 5 3102
spec 25911 1 3102
= 13438 1
+ 17 1539
+ 117 13268
= 25918 1
+ 17 1541
+ 117 13272
= 25921 1
= 1 13314
= 13314 1
subst 25924 13278 13275 13313 13321
subst 25923 1898 13275 25925 13320
= 25921 118
refl 25920
law 25928
subst 25927 1541 13281 13360 25929
subst 25922 13282 13275 13293 25930
subst 25922 13275 1898 25926 25931
= 25918 118
refl 25917
law 25934
subst 25933 1539 1541 3102 25935
subst 25919 25920 1898 25932 25936
= 1 25918
subst 25933 1539 13374 13410 25935
subst 25919 13418 13372 13423 25939
subst 25938 25917 13372 25940 25935
subst 25916 13414 13372 13437 13442
subst 25916 13372 25917 25941 25942
subst 25916 25917 1898 25937 25943
mp 1899 25915 25944
intro 25945
mp 25913 25914 25946
intro 25947
mp 25909 3102 25948
intro 25949
gen 25950
mp 1544 3102 25951
intro 25952
dne 25953
mp 25899 3102 25954
intro 25955
gen 25956
mp 1547 3102 25957
intro 25958
dne 25959
intro 25960
gen 25961
gen 25962
gen 25963
gen 25964
mp 1915 25890 25965
intro 25966
= 13268 2103
imp 25968 89
all 25969
imp 25970 89
spec 13142 5 3102
spec 25969 1 3102
= 25917 25920
+ 1 13268
+ 1 13272
= 25975 25976
= 13268 13272
imp 25977 25978
+ 282 1708
+ 1 25980
= 25981 13
= 25980 5
imp 25982 25983
all 25984
spec 46 1539 3102
spec 25985 1541 25986
spec 25979 17 25987
= 1 25921
subst 25989 25920 13275 25931 25929
subst 25924 13275 25920 25990 25925
subst 25916 1898 25920 25991 3102
= 1 13438
subst 25993 1896 13372 25942 13441
subst 25919 13372 1896 25994 25940
subst 25919 1896 25920 25992 25995
mp 25974 25988 25996
mp 1542 25973 25997
intro 25998
mp 25971 25972 25999
intro 26000
mp 13144 3102 26001
intro 26002
gen 26003
mp 1901 3102 26004
intro 26005
dne 26006
mp 2110 3102 26007
intro 26008
gen 26009
mp 1904 3102 26010
intro 26011
dne 26012
intro 26013
gen 26014
gen 26015
gen 26016
gen 26017
mp 1910 25967 26018
intro 26019
= 517 117
imp 26021 89
all 26022
imp 26023 89
+ 117 151
= 517 26025
imp 26026 89
all 26027
imp 26028 89
= 517 151
imp 26030 89
all 26031
imp 26032 89
= 1540 13305
imp 26034 89
all 26035
imp 26036 89
= 1540 132
imp 26038 89
all 26039
imp 26040 89
imp 26037 26041
imp 25581 26042
= 2102 18
imp 26044 89
all 26045
imp 26046 89
= 2102 17
imp 26048 89
all 26049
imp 26050 89
imp 26047 26051
imp 25622 26052
all 26053
spec 1882 117 3102
spec 26054 17 26055
spec 26043 153 26056
= 153 153
spec 26031 5 3102
refl 153
law 26060
mp 26058 26059 26061
intro 26062
mp 26033 26057 26063
= 469 639
spec 26027 1 3102
= 515 1
= 1 26025
refl 639
law 26069
subst 26068 639 1884 3102 26070
+ 0 515
= 1 26072
= 26072 1
+ 0 2542
spec 3 2542 3102
= 26072 2
spec 21024 1 21025
refl 1884
law 26079
subst 26077 469 2542 26078 26080
subst 26074 26075 2542 26076 26081
subst 26073 1884 2542 26082 26080
subst 26067 2542 1884 26083 26078
subst 26067 1884 639 26071 26084
mp 26065 26066 26085
intro 26086
mp 26029 26064 26087
mp 26024 3102 26088
intro 26089
gen 26090
mp 1887 3102 26091
intro 26092
dne 26093
mp 723 3102 26094
intro 26095
gen 26096
mp 1890 3102 26097
intro 26098
dne 26099
intro 26100
gen 26101
gen 26102
mp 1894 26020 26103
intro 26104
= 469 25379
imp 26106 89
all 26107
imp 26108 89
= 517 17
imp 26110 89
all 26111
imp 26112 89
= 517 18
imp 26114 89
all 26115
imp 26116 89
imp 26117 25577
imp 26113 26118
= 1540 17
imp 26120 89
all 26121
imp 26122 89
= 1540 18
imp 26124 89
all 26125
imp 26126 89
imp 26127 25581
imp 26123 26128
all 26129
spec 1877 17 3102
spec 26130 1 26131
spec 26119 5 26132
mp 1873 26133 3102
spec 15 5 3102
spec 25324 1 26135
subst 25577 8 13 26136 3102
mp 26109 26134 26137
intro 26138
intro 26139
gen 26140
gen 26141
gen 26142
mp 1883 26105 26143
intro 26144
= 517 1919
imp 26146 89
all 26147
= 1540 117
imp 26149 89
all 26150
imp 26151 89
+ 9285 1
= 26153 132
imp 26154 89
all 26155
imp 26156 89
subst 463 17 0 3102 4153
spec 92 132 3102
subst 25622 0 17 26158 26159
intro 26160
= 118 0
imp 26162 89
all 26163
imp 26164 89
spec 1864 17 3102
+ 0 132
= 13303 26167
imp 26168 89
all 26169
imp 26170 89
+ 0 5
= 13306 26172
imp 26173 89
all 26174
imp 26175 89
= 133 0
imp 26177 89
all 26178
imp 26179 89
imp 26176 26180
= 9308 18
imp 26182 89
all 26183
imp 26184 89
= 7217 17
imp 26186 89
all 26187
imp 26188 89
imp 26185 26189
all 26190
spec 171 17 3102
spec 26191 0 26192
spec 26181 117 26193
= 26153 26167
imp 26195 89
all 26196
imp 26197 89
= 13303 9285
imp 26199 89
all 26200
imp 26201 89
= 25496 7511
imp 26203 89
all 26204
imp 26205 89
+ 7511 1
= 26207 5
imp 26208 89
all 26209
imp 26210 89
imp 26211 25508
imp 26206 26212
+ 0 117
spec 25521 1919 25522
spec 26213 26214 26215
= 1897 1919
= 9236 1
imp 26218 25508
spec 115 1897 3102
spec 26219 1919 26220
= 1 9285
refl 1919
law 26223
subst 26222 1919 1897 9291 26224
mp 26217 26221 26225
mp 26202 26216 26226
= 133 26167
imp 26228 89
all 26229
imp 26230 89
= 26207 254
imp 26232 89
all 26233
imp 26234 89
imp 25536 26211
imp 26235 26236
+ 7513 1
= 26238 17
imp 26239 89
all 26240
imp 26241 89
= 26238 5
imp 26243 89
all 26244
imp 26245 89
imp 113 26246
imp 26242 26247
all 26248
spec 130 1919 3102
spec 26249 117 26250
spec 26237 26214 26251
mp 26157 26252 3102
= 117 26214
imp 19132 25536
spec 115 117 3102
spec 26255 26214 26256
= 1 26167
spec 3 117 3102
refl 26214
law 26260
subst 26258 26214 117 26259 26261
mp 26254 26257 26262
mp 26231 26253 26263
mp 26198 26227 26264
mp 26171 26194 26265
mp 26165 26166 26266
mp 462 26161 26267
intro 26268
+ 1538 1
= 26270 132
imp 26271 89
all 26272
imp 26273 89
= 26153 1538
imp 26275 89
all 26276
imp 26277 89
= 26207 3079
imp 26279 89
all 26280
imp 26281 89
+ 3079 1
= 26283 5
imp 26284 89
all 26285
imp 26286 89
imp 26287 26211
imp 26282 26288
spec 26249 517 26250
spec 26289 117 26290
= 1919 517
= 9285 1
imp 26293 26211
spec 115 1919 3102
spec 26294 517 26295
= 1 1538
refl 517
law 26298
subst 26297 517 1919 3102 26299
mp 26292 26296 26300
mp 26278 26291 26301
+ 20622 1
= 26303 132
imp 26304 89
all 26305
imp 26306 89
= 26270 20622
imp 26308 89
all 26309
imp 26310 89
= 26283 3070
imp 26312 89
all 26313
imp 26314 89
+ 3070 1
= 26316 5
imp 26317 89
all 26318
imp 26319 89
imp 26320 26287
imp 26315 26321
+ 1708 1
= 26323 17
imp 26324 89
all 26325
imp 26326 89
= 26323 5
imp 26328 89
all 26329
imp 26330 89
imp 113 26331
imp 26327 26332
all 26333
spec 130 517 3102
spec 26334 515 26335
spec 26322 117 26336
= 7254 282
imp 26338 89
all 26339
imp 26340 89
= 26283 2100
imp 26342 89
all 26343
imp 26344 89
imp 113 26345
imp 26341 26346
= 7258 289
imp 26348 89
all 26349
imp 26350 89
+ 20632 1
= 26352 3456
imp 26353 89
all 26354
imp 26355 89
imp 113 26356
imp 26351 26357
all 26358
= 19034 117
imp 26360 89
all 26361
imp 26362 89
+ 1709 1
= 26364 153
imp 26365 89
all 26366
imp 26367 89
imp 113 26368
imp 26363 26369
all 26370
all 26371
spec 162 132 3102
spec 26372 132 26373
spec 26359 1 26374
spec 26347 5 26375
spec 97 132 3102
mp 25546 26376 26377
imp 753 745
spec 211 5 3102
spec 26379 1 26380
mp 205 26381 3102
mp 209 26378 26382
mp 26311 26337 26383
= 515 117
= 20622 1
imp 26386 26320
spec 115 515 3102
spec 26387 117 26388
mp 26385 26389 3102
mp 26307 26384 26390
mp 26274 26302 26391
mp 26157 26269 26392
mp 26152 3102 26393
intro 26394
= 2102 132
imp 26396 89
all 26397
imp 26398 89
spec 26397 1 3102
= 15165 9285
= 13322 9288
= 2100 132
imp 26402 26403
+ 1 20632
= 26405 13
= 20632 5
imp 26406 26407
all 26408
spec 46 1540 3102
spec 26409 117 26410
spec 26404 132 26411
= 2101 1
+ 20622 1540
+ 3070 2100
= 26415 1
* 254 25
* 282 140
= 26418 1
= 26418 2102
refl 26417
law 26421
subst 26420 25 5 3102 26422
subst 26419 1538 9285 3102 26423
= 1 26418
* 282 118
+ 3070 2102
= 26426 26427
* 289 8
+ 3456 3458
= 26429 26430
all 26431
spec 74 254 3102
spec 26432 17 26433
spec 26428 1 26434
subst 26425 26417 26414 26435 26422
subst 26416 26417 9285 26424 26436
= 2101 13322
= 1 3070
refl 20622
law 26440
subst 26439 20622 132 3102 26441
refl 15165
law 26443
subst 26438 132 20622 26442 26444
subst 26413 26414 9285 26437 26445
mp 26401 26412 26446
mp 26149 26400 26447
intro 26448
mp 26399 3102 26449
intro 26450
gen 26451
mp 112 3102 26452
intro 26453
dne 26454
mp 26152 3102 26455
intro 26456
mp 205 26395 26457
intro 26458
dne 26459
mp 26152 3102 26460
intro 26461
gen 26462
mp 26148 3102 26463
intro 26464
dne 26465
mp 26113 3102 26466
intro 26467
gen 26468
mp 722 3102 26469
intro 26470
dne 26471
intro 26472
intro 26473
gen 26474
gen 26475
gen 26476
mp 1878 26145 26477
intro 26478
spec 219 1 3102
spec 218 0 26480
mp 1863 26481 3102
spec 102 1 3102
mp 102 26482 26483
intro 26484
gen 26485
mp 1865 26479 26486
intro 26487
+ 153 1
= 26489 17
imp 26490 89
all 26491
imp 26492 89
= 118 153
imp 26494 89
all 26495
imp 26496 89
= 133 151
imp 26498 89
all 26499
imp 26500 89
= 152 5
imp 26502 89
all 26503
imp 26504 89
imp 26505 1054
imp 26501 26506
imp 113 25536
imp 26189 26508
all 26509
spec 130 17 3102
spec 26510 70 26511
spec 26507 5 26512
= 133 515
imp 26514 89
all 26515
imp 26516 89
imp 418 26517
spec 740 17 3102
spec 26518 1 26519
imp 4124 89
imp 26521 418
imp 102 26522
spec 215 0 3102
spec 26523 1 26524
mp 102 26525 26483
subst 196 0 1 3102 15520
mp 196 3102 26527
intro 26528
mp 26521 26526 26529
mp 418 26520 26530
mp 26497 26513 26531
imp 25850 26505
spec 115 70 3102
spec 26533 5 26534
mp 1852 26535 3102
mp 26493 26532 26536
intro 26537
= 153 469
subst 26539 1 0 3102 25865
subst 25850 20534 0 25870 26540
subst 614 70 0 26541 25866
mp 487 3102 26542
intro 26543
mp 197 26538 26544
mp 122 3102 26545
intro 26546
gen 26547
mp 1854 3102 26548
intro 26549
dne 26550
intro 26551
intro 26552
gen 26553
gen 26554
mp 1859 26488 26555
intro 26556
imp 487 89
imp 3543 26558
imp 26559 89
imp 3803 89
= 117 0
imp 26562 89
imp 3887 26563
imp 26564 89
= 254 51
= 132 0
imp 26567 89
imp 26566 26568
imp 26569 89
s 2901
= 1255 26571
imp 26572 89
all 26573
imp 26574 89
* 1 26571
+ 26576 289
= 254 26577
imp 26578 89
all 26579
imp 26580 89
imp 26581 89
imp 26575 26582
imp 26583 89
= 7 26571
imp 26585 89
all 26586
imp 26587 89
+ 26576 5
= 254 26589
imp 26590 89
all 26591
imp 26592 89
imp 26593 89
imp 26588 26594
imp 26595 89
imp 26596 22396
imp 26584 26597
s 2178
= 174 26599
imp 26600 89
all 26601
imp 26602 89
* 1 26599
+ 26604 17
= 282 26605
imp 26606 89
all 26607
imp 26608 89
imp 26609 89
imp 26603 26610
imp 26611 89
= 7 26599
imp 26613 89
all 26614
imp 26615 89
+ 26604 5
= 282 26617
imp 26618 89
all 26619
imp 26620 89
imp 26621 89
imp 26616 26622
imp 26623 89
imp 26624 109
imp 26612 26625
all 26626
* 280 282
s 26628
= 174 26629
imp 26630 89
all 26631
imp 26632 89
* 1 26629
+ 26634 17
= 289 26635
imp 26636 89
all 26637
imp 26638 89
imp 26639 89
imp 26633 26640
imp 26641 89
= 7 26629
imp 26643 89
all 26644
imp 26645 89
+ 26634 5
= 289 26647
imp 26648 89
all 26649
imp 26650 89
imp 26651 89
imp 26646 26652
imp 26653 89
imp 26654 109
imp 26642 26655
all 26656
all 26657
= 263 912
imp 26659 89
all 26660
imp 26661 89
imp 26662 89
imp 910 26663
imp 26664 89
= 263 1036
imp 26666 89
all 26667
imp 26668 89
imp 26669 89
imp 1035 26670
imp 26671 89
imp 26672 109
imp 26665 26673
all 26674
all 26675
all 26676
spec 1049 117 3102
spec 26677 17 26678
spec 26658 0 26679
spec 26627 254 26680
spec 26598 51 26681
mp 1806 26682 3102
mp 237 26683 3102
mp 26566 3102 26684
= 1347 18931
imp 26686 89
all 26687
imp 26688 89
+ 18936 282
= 117 26690
imp 26691 89
all 26692
imp 26693 89
imp 26694 89
imp 26689 26695
imp 26696 89
imp 19336 22341
imp 26697 26698
spec 19366 132 19388
spec 26699 0 26700
mp 1818 26701 3102
mp 253 26702 3102
mp 26567 26685 26703
intro 26704
intro 26705
mp 1818 3102 3102
intro 26707
intro 26708
mp 1820 3102 26709
intro 26710
dne 26711
mp 1818 26706 26712
intro 26713
mp 1806 3102 3102
intro 26715
intro 26716
mp 1820 3102 26717
intro 26718
dne 26719
mp 1806 26714 26720
intro 26721
mp 1821 3102 3102
intro 26723
intro 26724
mp 1823 3102 26725
intro 26726
dne 26727
mp 1821 26722 26728
intro 26729
mp 1794 3102 3102
intro 26731
intro 26732
mp 1823 3102 26733
intro 26734
dne 26735
mp 1794 26730 26736
intro 26737
mp 1824 3102 3102
intro 26739
intro 26740
mp 1826 3102 26741
intro 26742
dne 26743
mp 1824 26738 26744
intro 26745
mp 253 3102 3102
intro 26747
intro 26748
mp 1826 3102 26749
intro 26750
dne 26751
mp 253 26746 26752
intro 26753
mp 1827 3102 3102
intro 26755
intro 26756
mp 1829 3102 26757
intro 26758
dne 26759
mp 1827 26754 26760
intro 26761
mp 237 3102 3102
intro 26763
intro 26764
mp 1829 3102 26765
intro 26766
dne 26767
mp 237 26762 26768
intro 26769
mp 1830 26770 3102
mp 26570 3102 26771
intro 26772
gen 26773
mp 1832 3102 26774
intro 26775
dne 26776
mp 26565 3102 26777
intro 26778
gen 26779
mp 1835 3102 26780
intro 26781
dne 26782
mp 26561 3102 26783
intro 26784
gen 26785
mp 1838 3102 26786
intro 26787
dne 26788
mp 26560 3102 26789
intro 26790
gen 26791
mp 1841 3102 26792
intro 26793
dne 26794
intro 26795
gen 26796
gen 26797
gen 26798
gen 26799
gen 26800
mp 1851 26557 26801
intro 26802
imp 2978 21311
all 26804
all 26805
all 26806
all 26807
all 26808
imp 26809 3049
imp 26810 89
imp 26811 89
imp 253 26812
imp 26813 89
imp 26814 89
imp 237 26815
imp 26816 89
imp 26817 89
all 26818
imp 26819 89
imp 26820 89
all 26821
imp 26822 89
imp 26823 89
all 26824
imp 26825 89
imp 26826 89
all 26827
imp 26828 89
= 256 270
imp 26830 89
all 26831
imp 26832 89
imp 1965 89
imp 26833 26834
imp 26835 89
* 1985 17
+ 21257 26837
+ 26838 1989
+ 282 1991
= 26839 26840
imp 26841 89
all 26842
imp 26843 89
imp 26844 89
all 26845
imp 26846 89
+ 1696 10032
+ 26848 1989
= 26849 1992
imp 26850 89
all 26851
imp 26852 89
imp 26853 89
all 26854
imp 26855 89
imp 26856 89
imp 26847 26857
imp 26858 89
imp 26859 89
imp 26836 26860
imp 26861 89
imp 26862 89
imp 26829 26863
imp 26864 89
imp 26865 89
all 26866
imp 26867 89
imp 26868 89
all 26869
imp 26870 89
imp 23312 89
= 1347 344
imp 26873 89
all 26874
imp 26875 89
imp 26876 89
imp 23351 26877
imp 26878 89
= 21470 17883
imp 26880 89
all 26881
imp 26882 89
imp 26883 89
all 26884
imp 26885 89
imp 26886 89
imp 23361 26887
imp 26888 89
imp 26889 89
imp 26879 26890
imp 26891 89
imp 26892 89
imp 21445 26893
imp 26894 89
imp 26895 89
all 26896
imp 26897 89
imp 26898 89
all 26899
imp 26900 89
= 21665 23944
imp 26902 89
all 26903
imp 26904 89
imp 26905 89
all 26906
imp 26907 89
= 21675 17913
imp 26909 89
all 26910
imp 26911 89
imp 26912 89
all 26913
imp 26914 89
imp 26915 89
imp 26908 26916
imp 26917 89
imp 26918 89
imp 23972 26919
imp 26920 89
imp 26921 89
imp 21651 26922
imp 26923 89
imp 26924 89
all 26925
imp 26926 89
imp 26927 89
all 26928
imp 26929 89
* 1236 132
s 26931
= 7 26932
imp 26933 89
all 26934
imp 26935 89
* 1 26932
+ 26937 5
= 254 26938
imp 26939 89
all 26940
imp 26941 89
imp 26942 89
imp 26936 26943
imp 26944 89
imp 26945 89
all 26946
= 7 835
imp 26948 89
all 26949
imp 26950 89
* 1 835
+ 26952 5
= 282 26953
imp 26954 89
all 26955
imp 26956 89
imp 26957 89
imp 26951 26958
imp 26959 89
imp 26960 89
all 26961
imp 26962 89
= 289 780
imp 26964 89
all 26965
imp 26966 89
imp 26967 89
imp 769 26968
imp 26969 89
imp 26970 89
all 26971
imp 26972 89
all 26973
spec 797 117 3102
spec 26974 17 26975
spec 26963 282 26976
= 21800 23990
imp 26978 89
all 26979
imp 26980 89
imp 26981 89
all 26982
imp 26983 89
= 21811 18001
imp 26985 89
all 26986
imp 26987 89
imp 26988 89
all 26989
imp 26990 89
imp 26991 89
imp 26984 26992
imp 26993 89
imp 26994 89
imp 23983 26995
imp 26996 89
imp 26997 89
imp 22498 26998
imp 26999 89
imp 27000 89
all 27001
imp 27002 89
imp 27003 89
all 27004
imp 27005 89
= 7 1240
imp 27007 89
all 27008
imp 27009 89
+ 1245 5
= 132 27011
imp 27012 89
all 27013
imp 27014 89
imp 27015 89
imp 27010 27016
imp 27017 89
imp 27018 89
all 27019
imp 1163 89
all 27021
imp 27022 89
imp 18897 89
all 27024
imp 27025 89
all 27026
spec 797 17 3102
spec 27027 5 27028
spec 27023 289 27029
= 23633 5605
imp 27031 89
all 27032
imp 27033 89
imp 27034 89
all 27035
imp 27036 89
= 23642 11182
imp 27038 89
all 27039
imp 27040 89
imp 27041 89
all 27042
imp 27043 89
imp 27044 89
imp 27037 27045
imp 27046 89
imp 27047 89
imp 24039 27048
imp 27049 89
imp 27050 89
imp 22609 27051
imp 27052 89
imp 27053 89
all 27054
imp 27055 89
imp 27056 89
all 27057
imp 27058 89
= 24884 23990
imp 27060 89
all 27061
imp 27062 89
imp 27063 89
all 27064
imp 27065 89
= 24893 18001
imp 27067 89
all 27068
imp 27069 89
imp 27070 89
all 27071
imp 27072 89
imp 27073 89
imp 27066 27074
imp 27075 89
imp 27076 89
imp 23983 27077
imp 27078 89
imp 27079 89
imp 24599 27080
imp 27081 89
imp 27082 89
all 27083
imp 27084 89
spec 27057 5 3102
spec 27083 1 3102
= 270 230
imp 27088 89
all 27089
imp 27090 89
imp 27091 89
imp 228 27092
imp 27093 89
= 1174 272
imp 27095 89
all 27096
imp 27097 89
imp 27098 89
imp 269 27099
imp 27100 89
= 1174 307
imp 27102 89
all 27103
imp 27104 89
imp 27105 89
imp 305 27106
imp 27107 89
imp 27108 21385
imp 298 27109
imp 27101 27110
imp 21356 27111
all 27112
all 27113
all 27114
all 27115
all 27116
= 256 21396
imp 27118 89
all 27119
imp 27120 89
+ 21401 254
= 270 27122
imp 27123 89
all 27124
imp 27125 89
imp 27126 89
imp 27121 27127
imp 27128 89
= 262 18443
imp 27130 89
all 27131
imp 27132 89
+ 18448 132
= 17 27134
imp 27135 89
all 27136
imp 27137 89
imp 27138 89
imp 27133 27139
imp 27140 89
imp 27141 89
imp 27129 27142
imp 27143 89
imp 27144 89
imp 27117 27145
imp 27146 89
imp 27147 89
imp 253 27148
imp 27149 89
imp 27150 89
imp 27094 27151
imp 27152 89
imp 27153 89
all 27154
imp 27155 89
imp 27156 89
all 27157
imp 27158 89
imp 27159 89
all 27160
imp 27161 89
spec 21649 254 3102
s 7908
= 222 27164
imp 27165 89
all 27166
imp 27167 89
* 1 27164
+ 27169 51
= 263 27170
imp 27171 89
all 27172
imp 27173 89
imp 27174 89
imp 27168 27175
imp 27176 89
* 255 330
s 27178
= 262 27179
imp 27180 89
all 27181
imp 27182 89
* 1 27179
+ 27184 132
= 348 27185
imp 27186 89
all 27187
imp 27188 89
imp 27189 89
imp 27183 27190
imp 27191 89
* 299 330
s 27193
= 174 27194
imp 27195 89
all 27196
imp 27197 89
* 1 27194
+ 27199 17
= 348 27200
imp 27201 89
all 27202
imp 27203 89
imp 27204 89
imp 27198 27205
imp 27206 89
imp 27207 21186
imp 298 27208
imp 27192 27209
imp 21156 27210
all 27211
all 27212
all 27213
all 27214
all 27215
* 4207 289
s 27217
= 262 27218
imp 27219 89
all 27220
imp 27221 89
* 1 27218
+ 27223 132
= 263 27224
imp 27225 89
all 27226
imp 27227 89
imp 27228 89
imp 27222 27229
imp 27230 89
= 281 14842
imp 27232 89
all 27233
imp 27234 89
+ 14847 117
= 17 27236
imp 27237 89
all 27238
imp 27239 89
imp 27240 89
imp 27235 27241
imp 27242 89
imp 27243 89
imp 27231 27244
imp 27245 89
imp 27246 89
imp 27216 27247
imp 27248 89
imp 27249 89
imp 253 27250
imp 27251 89
imp 27252 89
imp 27177 27253
imp 27254 89
imp 27255 89
all 27256
imp 27257 89
imp 27258 89
all 27259
imp 27260 89
spec 27160 132 3102
s 6192
= 222 27263
imp 27264 89
all 27265
imp 27266 89
* 1 27263
+ 27268 51
= 289 27269
imp 27270 89
all 27271
imp 27272 89
imp 27273 89
imp 27267 27274
imp 27275 89
= 254 246
imp 27277 89
all 27278
imp 27279 89
imp 27280 89
imp 244 27281
imp 27282 89
* 255 344
s 27284
= 262 27285
imp 27286 89
all 27287
imp 27288 89
* 1 27285
+ 27290 132
= 330 27291
imp 27292 89
all 27293
imp 27294 89
imp 27295 89
imp 27289 27296
imp 27297 89
= 1988 291
imp 27299 89
all 27300
imp 27301 89
imp 27302 89
imp 288 27303
imp 27304 89
* 299 344
s 27306
= 174 27307
imp 27308 89
all 27309
imp 27310 89
* 1 27307
+ 27312 17
= 330 27313
imp 27314 89
all 27315
imp 27316 89
imp 27317 89
imp 27311 27318
imp 27319 89
= 1988 322
imp 27321 89
all 27322
imp 27323 89
imp 27324 89
imp 320 27325
imp 27326 89
imp 27327 21307
imp 27320 27328
imp 27305 27329
imp 27298 27330
imp 2978 27331
all 27332
all 27333
all 27334
all 27335
all 27336
* 3015 282
s 27338
= 281 27339
imp 27340 89
all 27341
imp 27342 89
* 1 27339
+ 27344 117
= 289 27345
imp 27346 89
all 27347
imp 27348 89
imp 27349 89
imp 27343 27350
imp 27351 89
= 174 3032
imp 27353 89
all 27354
imp 27355 89
+ 3037 17
= 254 27357
imp 27358 89
all 27359
imp 27360 89
imp 27361 89
imp 27356 27362
imp 27363 89
imp 27364 89
imp 27352 27365
imp 27366 89
imp 27367 89
imp 27337 27368
imp 27369 89
imp 27370 89
imp 27283 27371
imp 27372 89
imp 27373 89
imp 27276 27374
imp 27375 89
imp 27376 89
all 27377
imp 27378 89
spec 27259 117 3102
= 222 26599
imp 27381 89
all 27382
imp 27383 89
+ 26604 51
= 282 27385
imp 27386 89
all 27387
imp 27388 89
imp 27389 89
imp 27384 27390
imp 27391 89
= 238 224
imp 27393 89
all 27394
imp 27395 89
+ 229 0
= 132 27397
imp 27398 89
all 27399
imp 27400 89
imp 27401 89
imp 27396 27402
imp 27403 89
* 255 1988
s 27405
= 262 27406
imp 27407 89
all 27408
imp 27409 89
* 1 27406
+ 27411 132
= 344 27412
imp 27413 89
all 27414
imp 27415 89
imp 27416 89
imp 27410 27417
imp 27418 89
= 281 265
imp 27420 89
all 27421
imp 27422 89
+ 271 117
= 270 27424
imp 27425 89
all 27426
imp 27427 89
imp 27428 89
imp 27423 27429
imp 27430 89
* 299 1988
s 27432
= 174 27433
imp 27434 89
all 27435
imp 27436 89
* 1 27433
+ 27438 17
= 344 27439
imp 27440 89
all 27441
imp 27442 89
imp 27443 89
imp 27437 27444
imp 27445 89
= 7 301
imp 27447 89
all 27448
imp 27449 89
+ 306 5
= 270 27451
imp 27452 89
all 27453
imp 27454 89
imp 27455 89
imp 27450 27456
imp 27457 89
imp 27458 1225
imp 27446 27459
imp 27431 27460
imp 27419 27461
imp 1178 27462
all 27463
all 27464
all 27465
all 27466
all 27467
* 1238 254
s 27469
= 174 27470
imp 27471 89
all 27472
imp 27473 89
* 1 27470
+ 27475 17
= 282 27476
imp 27477 89
all 27478
imp 27479 89
imp 27480 89
imp 27474 27481
imp 27482 89
imp 27483 27019
imp 27484 89
imp 27485 89
imp 27468 27486
imp 27487 89
imp 27488 89
imp 27404 27489
imp 27490 89
imp 27491 89
imp 27392 27492
imp 27493 89
spec 27377 17 3102
mp 27392 3102 3102
mp 27404 3102 3102
= 1347 3142
imp 27498 89
all 27499
imp 27500 89
* 1346 344
s 27502
= 256 27503
imp 27504 89
all 27505
imp 27506 89
* 1 27503
+ 27508 254
= 330 27509
imp 27510 89
all 27511
imp 27512 89
imp 27513 89
imp 27507 27514
imp 27515 89
* 1346 270
s 27517
= 262 27518
imp 27519 89
all 27520
imp 27521 89
* 1 27518
+ 27523 132
= 1988 27524
imp 27525 89
all 27526
imp 27527 89
imp 27528 89
imp 27522 27529
imp 27530 89
* 14961 344
s 27532
= 281 27533
imp 27534 89
all 27535
imp 27536 89
* 1 27533
+ 27538 117
= 330 27539
imp 27540 89
all 27541
imp 27542 89
imp 27543 89
imp 27537 27544
imp 27545 89
* 14961 270
s 27547
= 7 27548
imp 27549 89
all 27550
imp 27551 89
* 1 27548
+ 27553 5
= 1988 27554
imp 27555 89
all 27556
imp 27557 89
imp 27558 89
imp 27552 27559
imp 27560 89
imp 24256 3609
imp 27562 89
* 21281 254
+ 24273 27564
+ 27565 3614
= 27566 8021
imp 27567 89
all 27568
imp 27569 89
imp 27570 89
all 27571
imp 27572 89
+ 24211 21169
+ 27574 3614
= 27575 3627
imp 27576 89
all 27577
imp 27578 89
imp 27579 89
all 27580
imp 27581 89
imp 27582 89
imp 27573 27583
imp 27584 89
imp 27585 89
imp 27563 27586
imp 27587 89
imp 27561 27588
imp 27546 27589
imp 27531 27590
imp 27516 27591
imp 27501 27592
= 1255 5778
imp 27594 89
all 27595
imp 27596 89
* 1254 330
s 27598
= 1347 27599
imp 27600 89
all 27601
imp 27602 89
* 1 27599
+ 27604 282
= 348 27605
imp 27606 89
all 27607
imp 27608 89
imp 27609 89
imp 27603 27610
imp 27611 89
* 1254 1988
s 27613
= 256 27614
imp 27615 89
all 27616
imp 27617 89
* 1 27614
+ 27619 254
= 344 27620
imp 27621 89
all 27622
imp 27623 89
imp 27624 89
imp 27618 27625
imp 27626 89
* 1582 330
s 27628
= 174 27629
imp 27630 89
all 27631
imp 27632 89
* 1 27629
+ 27634 17
= 348 27635
imp 27636 89
all 27637
imp 27638 89
imp 27639 89
imp 27633 27640
imp 27641 89
* 1582 1988
s 27643
= 7 27644
imp 27645 89
all 27646
imp 27647 89
* 1 27644
+ 27649 5
= 344 27650
imp 27651 89
all 27652
imp 27653 89
imp 27654 89
imp 27648 27655
imp 27656 89
* 21158 282
+ 24323 27658
+ 27659 3686
= 27660 3689
imp 27661 89
all 27662
imp 27663 89
imp 27664 89
all 27665
imp 27666 89
+ 24260 24334
+ 27668 3686
= 27669 3698
imp 27670 89
all 27671
imp 27672 89
imp 27673 89
all 27674
imp 27675 89
imp 27676 89
imp 27667 27677
imp 27678 89
imp 27679 89
imp 3684 27680
imp 27681 89
imp 27657 27682
imp 27642 27683
imp 27627 27684
imp 27612 27685
imp 27597 27686
all 27687
= 1237 9820
imp 27689 89
all 27690
imp 27691 89
* 1236 348
s 27693
= 1255 27694
imp 27695 89
all 27696
imp 27697 89
* 1 27694
+ 27699 289
= 1174 27700
imp 27701 89
all 27702
imp 27703 89
imp 27704 89
imp 27698 27705
imp 27706 89
* 1236 344
s 27708
= 281 27709
imp 27710 89
all 27711
imp 27712 89
* 1 27709
+ 27714 117
= 330 27715
imp 27716 89
all 27717
imp 27718 89
imp 27719 89
imp 27713 27720
imp 27721 89
* 3114 348
s 27723
= 174 27724
imp 27725 89
all 27726
imp 27727 89
* 1 27724
+ 27729 17
= 1174 27730
imp 27731 89
all 27732
imp 27733 89
imp 27734 89
imp 27728 27735
imp 27736 89
* 3114 344
s 27738
= 7 27739
imp 27740 89
all 27741
imp 27742 89
* 1 27739
+ 27744 5
= 330 27745
imp 27746 89
all 27747
imp 27748 89
imp 27749 89
imp 27743 27750
imp 27751 89
* 3685 263
+ 27753 21359
+ 27754 4442
= 27755 4445
imp 27756 89
all 27757
imp 27758 89
imp 27759 89
all 27760
imp 27761 89
* 3613 263
+ 27763 21369
+ 27764 4442
= 27765 4454
imp 27766 89
all 27767
imp 27768 89
imp 27769 89
all 27770
imp 27771 89
imp 27772 89
imp 27762 27773
imp 27774 89
imp 27775 89
imp 4440 27776
imp 27777 89
imp 27752 27778
imp 27737 27779
imp 27722 27780
imp 27707 27781
imp 27692 27782
all 27783
all 27784
= 3851 9968
imp 27786 89
all 27787
imp 27788 89
* 1238 1174
s 27790
= 262 27791
imp 27792 89
all 27793
imp 27794 89
* 1 27791
+ 27796 132
= 1418 27797
imp 27798 89
all 27799
imp 27800 89
imp 27801 89
imp 27795 27802
imp 27803 89
* 1238 330
s 27805
= 281 27806
imp 27807 89
all 27808
imp 27809 89
* 1 27806
+ 27811 117
= 348 27812
imp 27813 89
all 27814
imp 27815 89
imp 27816 89
imp 27810 27817
imp 27818 89
* 1348 1174
s 27820
= 174 27821
imp 27822 89
all 27823
imp 27824 89
* 1 27821
+ 27826 17
= 1418 27827
imp 27828 89
all 27829
imp 27830 89
imp 27831 89
imp 27825 27832
imp 27833 89
* 1348 330
s 27835
= 7 27836
imp 27837 89
all 27838
imp 27839 89
* 1 27836
+ 27841 5
= 348 27842
imp 27843 89
all 27844
imp 27845 89
imp 27846 89
imp 27840 27847
imp 27848 89
imp 27849 21590
imp 27834 27850
imp 27819 27851
imp 27804 27852
imp 27789 27853
all 27854
all 27855
all 27856
= 256 10110
imp 27858 89
all 27859
imp 27860 89
* 255 1418
s 27862
= 262 27863
imp 27864 89
all 27865
imp 27866 89
* 1 27863
+ 27868 132
= 1192 27869
imp 27870 89
all 27871
imp 27872 89
imp 27873 89
imp 27867 27874
imp 27875 89
* 255 348
s 27877
= 281 27878
imp 27879 89
all 27880
imp 27881 89
* 1 27878
+ 27883 117
= 1174 27884
imp 27885 89
all 27886
imp 27887 89
imp 27888 89
imp 27882 27889
imp 27890 89
* 299 1418
s 27892
= 174 27893
imp 27894 89
all 27895
imp 27896 89
* 1 27893
+ 27898 17
= 1192 27899
imp 27900 89
all 27901
imp 27902 89
imp 27903 89
imp 27897 27904
imp 27905 89
* 299 348
s 27907
= 7 27908
imp 27909 89
all 27910
imp 27911 89
* 1 27908
+ 27913 5
= 1174 27914
imp 27915 89
all 27916
imp 27917 89
imp 27918 89
imp 27912 27919
imp 27920 89
imp 27921 21754
imp 27906 27922
imp 27891 27923
imp 27876 27924
imp 27861 27925
all 27926
all 27927
all 27928
all 27929
spec 27930 132 3102
spec 27857 117 27931
spec 27785 17 27932
spec 27688 5 27933
spec 27593 1 27934
= 6870 1335
imp 27936 89
all 27937
imp 27938 89
= 1347 1418
imp 27940 89
all 27941
imp 27942 89
+ 1418 1
= 27944 5
imp 27945 89
all 27946
imp 27947 89
= 1347 5
imp 27949 89
all 27950
imp 27951 89
imp 27948 27952
imp 27943 27953
= 1255 17
imp 27955 89
all 27956
imp 27957 89
= 1255 5
imp 27959 89
all 27960
imp 27961 89
imp 113 27962
imp 27958 27963
all 27964
spec 130 261 3102
spec 27965 348 27966
spec 27954 6843 27967
mp 1178 27968 3102
spec 107 348 3102
mp 27939 27969 27970
mp 1339 27935 27971
mp 27419 27972 3102
mp 27431 27973 3102
mp 27446 27974 3102
mp 27458 27975 3102
intro 27976
intro 27977
intro 27978
intro 27979
intro 27980
gen 27981
gen 27982
gen 27983
gen 27984
gen 27985
mp 27468 3102 27986
mp 27483 3102 3102
mp 27018 27988 3102
intro 27989
mp 27485 27987 27990
intro 27991
mp 27488 27497 27992
intro 27993
mp 27491 27496 27994
intro 27995
mp 27494 27495 27996
intro 27997
mp 27379 27380 27998
intro 27999
mp 27261 27262 28000
intro 28001
mp 27162 27163 28002
intro 28003
mp 21651 3102 28004
= 1255 1350
imp 28006 89
all 28007
imp 28008 89
+ 1355 289
= 132 28010
imp 28011 89
all 28012
imp 28013 89
imp 28014 89
imp 28009 28015
imp 28016 89
* 1348 254
s 28018
= 1237 28019
imp 28020 89
all 28021
imp 28022 89
* 1 28019
+ 28024 263
= 282 28025
imp 28026 89
all 28027
imp 28028 89
imp 28029 89
imp 28023 28030
imp 28031 89
= 3851 1238
imp 28033 89
all 28034
imp 28035 89
= 5620 3015
imp 28037 89
all 28038
imp 28039 89
* 3015 132
s 28041
= 174 28042
imp 28043 89
all 28044
imp 28045 89
* 1 28042
+ 28047 17
= 254 28048
imp 28049 89
all 28050
imp 28051 89
imp 28052 89
imp 28046 28053
imp 28054 89
* 3220 282
s 28056
= 3851 28057
imp 28058 89
all 28059
imp 28060 89
* 1 28057
+ 28062 270
= 289 28063
imp 28064 89
all 28065
imp 28066 89
imp 28067 89
imp 28061 28068
imp 28069 89
* 3220 132
s 28071
= 7 28072
imp 28073 89
all 28074
imp 28075 89
* 1 28072
+ 28077 5
= 254 28078
imp 28079 89
all 28080
imp 28081 89
imp 28082 89
imp 28076 28083
imp 28084 89
imp 23976 15080
imp 28086 89
* 21797 117
+ 24882 28088
+ 28089 5415
= 28090 23990
imp 28091 89
all 28092
imp 28093 89
imp 28094 89
all 28095
imp 28096 89
+ 361 21796
+ 28098 5415
= 28099 15093
imp 28100 89
all 28101
imp 28102 89
imp 28103 89
all 28104
imp 28105 89
imp 28106 89
imp 28097 28107
imp 28108 89
imp 28109 89
imp 28087 28110
imp 28111 89
imp 28085 28112
imp 28070 28113
imp 28055 28114
imp 27352 28115
imp 28040 28116
= 5615 4207
imp 28118 89
all 28119
imp 28120 89
* 4207 254
s 28122
= 281 28123
imp 28124 89
all 28125
imp 28126 89
* 1 28123
+ 28128 117
= 282 28129
imp 28130 89
all 28131
imp 28132 89
imp 28133 89
imp 28127 28134
imp 28135 89
* 21504 289
s 28137
= 174 28138
imp 28139 89
all 28140
imp 28141 89
* 1 28138
+ 28143 17
= 263 28144
imp 28145 89
all 28146
imp 28147 89
imp 28148 89
imp 28142 28149
imp 28150 89
* 21504 254
s 28152
= 7 28153
imp 28154 89
all 28155
imp 28156 89
* 1 28153
+ 28158 5
= 282 28159
imp 28160 89
all 28161
imp 28162 89
imp 28163 89
imp 28157 28164
imp 28165 89
imp 28166 1784
imp 28151 28167
imp 28136 28168
imp 27231 28169
imp 28121 28170
all 28171
= 5835 1571
imp 28173 89
all 28174
imp 28175 89
* 1571 263
s 28177
= 256 28178
imp 28179 89
all 28180
imp 28181 89
* 1 28178
+ 28183 254
= 270 28184
imp 28185 89
all 28186
imp 28187 89
imp 28188 89
imp 28182 28189
imp 28190 89
* 1571 282
s 28192
= 281 28193
imp 28194 89
all 28195
imp 28196 89
* 1 28193
+ 28198 117
= 289 28199
imp 28200 89
all 28201
imp 28202 89
imp 28203 89
imp 28197 28204
imp 28205 89
* 23482 263
s 28207
= 174 28208
imp 28209 89
all 28210
imp 28211 89
* 1 28208
+ 28213 17
= 270 28214
imp 28215 89
all 28216
imp 28217 89
imp 28218 89
imp 28212 28219
imp 28220 89
* 23482 282
s 28222
= 7 28223
imp 28224 89
all 28225
imp 28226 89
* 1 28223
+ 28228 5
= 289 28229
imp 28230 89
all 28231
imp 28232 89
imp 28233 89
imp 28227 28234
imp 28235 89
* 1418 282
+ 28237 1432
+ 28238 1434
= 28239 1437
imp 28240 89
all 28241
imp 28242 89
imp 28243 89
all 28244
imp 28245 89
+ 24052 1446
+ 28247 1434
= 28248 1449
imp 28249 89
all 28250
imp 28251 89
imp 28252 89
all 28253
imp 28254 89
imp 28255 89
imp 28246 28256
imp 28257 89
imp 28258 89
imp 1429 28259
imp 28260 89
imp 28236 28261
imp 28221 28262
imp 28206 28263
imp 28191 28264
imp 28176 28265
all 28266
all 28267
= 8554 6843
imp 28269 89
all 28270
imp 28271 89
* 6843 270
s 28273
= 262 28274
imp 28275 89
all 28276
imp 28277 89
* 1 28274
+ 28279 132
= 1988 28280
imp 28281 89
all 28282
imp 28283 89
imp 28284 89
imp 28278 28285
imp 28286 89
* 6843 289
s 28288
= 281 28289
imp 28290 89
all 28291
imp 28292 89
* 1 28289
+ 28294 117
= 263 28295
imp 28296 89
all 28297
imp 28298 89
imp 28299 89
imp 28293 28300
imp 28301 89
* 23576 270
s 28303
= 174 28304
imp 28305 89
all 28306
imp 28307 89
* 1 28304
+ 28309 17
= 1988 28310
imp 28311 89
all 28312
imp 28313 89
imp 28314 89
imp 28308 28315
imp 28316 89
* 23576 289
s 28318
= 7 28319
imp 28320 89
all 28321
imp 28322 89
* 1 28319
+ 28324 5
= 263 28325
imp 28326 89
all 28327
imp 28328 89
imp 28329 89
imp 28323 28330
imp 28331 89
imp 28332 23000
imp 28317 28333
imp 28302 28334
imp 28287 28335
imp 28272 28336
all 28337
all 28338
all 28339
imp 1339 27462
all 28341
all 28342
all 28343
all 28344
spec 28345 263 3102
spec 28340 5 28346
spec 28268 1 28347
spec 28172 289 28348
spec 28117 282 28349
spec 97 1236 3102
mp 28036 28350 28351
mp 27483 28352 3102
mp 27018 28353 3102
mp 28032 28354 3102
mp 28017 28355 3102
mp 26921 28005 28356
intro 28357
mp 26924 27087 28358
intro 28359
mp 27085 27086 28360
intro 28361
mp 27059 3102 28362
intro 28363
gen 28364
mp 27020 27030 28365
intro 28366
dne 28367
mp 27006 3102 28368
intro 28369
gen 28370
mp 26947 26977 28371
intro 28372
dne 28373
intro 28374
mp 1612 3102 3102
intro 28376
intro 28377
mp 1614 3102 28378
intro 28379
dne 28380
mp 1612 28375 28381
intro 28382
mp 1597 3102 3102
intro 28384
intro 28385
mp 1614 3102 28386
intro 28387
dne 28388
mp 1597 28383 28389
intro 28390
mp 1615 3102 3102
intro 28392
intro 28393
mp 1617 3102 28394
intro 28395
dne 28396
mp 1615 28391 28397
intro 28398
mp 1581 3102 3102
intro 28400
intro 28401
mp 1617 3102 28402
intro 28403
dne 28404
mp 1581 28399 28405
intro 28406
mp 1618 3102 3102
intro 28408
intro 28409
mp 1620 3102 28410
intro 28411
dne 28412
mp 1618 28407 28413
intro 28414
mp 1620 3102 26749
intro 28416
dne 28417
mp 253 28415 28418
intro 28419
mp 1621 3102 3102
intro 28421
intro 28422
mp 1623 3102 28423
intro 28424
dne 28425
mp 1621 28420 28426
intro 28427
mp 1623 3102 26765
intro 28429
dne 28430
mp 237 28428 28431
intro 28432
mp 1624 28433 3102
mp 26930 3102 28434
intro 28435
gen 28436
mp 1626 3102 28437
intro 28438
dne 28439
mp 26901 3102 28440
intro 28441
gen 28442
mp 1629 3102 28443
intro 28444
dne 28445
mp 26872 3102 28446
intro 28447
gen 28448
mp 1632 3102 28449
intro 28450
dne 28451
mp 26871 3102 28452
intro 28453
gen 28454
mp 1635 3102 28455
intro 28456
dne 28457
intro 28458
gen 28459
gen 28460
gen 28461
gen 28462
gen 28463
gen 28464
mp 1741 26803 28465
intro 28466
= 2101 25354
imp 28468 89
all 28469
imp 28470 89
imp 28471 89
all 28472
imp 28473 89
+ 132 3458
= 13136 28475
imp 28476 89
all 28477
imp 28478 89
imp 28479 89
all 28480
imp 28481 89
= 3457 28475
imp 28483 89
all 28484
imp 28485 89
imp 28486 89
all 28487
= 13157 19545
imp 28489 89
all 28490
imp 28491 89
imp 28492 89
all 28493
imp 28494 89
+ 263 1310
= 28496 19677
imp 28497 89
all 28498
imp 28499 89
imp 28500 89
all 28501
imp 28502 89
* 263 138
+ 289 28504
= 28505 19545
imp 28506 89
all 28507
imp 28508 89
spec 28501 140 3102
* 289 140
+ 282 28511
* 289 25
+ 132 28513
= 28512 28514
spec 28507 25 3102
= 28505 1
+ 25980 3456
+ 289 1321
+ 28519 1709
= 28520 1
+ 254 20632
+ 28522 3456
+ 282 1696
+ 28524 1709
= 28525 1
+ 3457 20632
+ 282 1709
+ 28528 1696
= 28529 1
+ 28475 20632
+ 2349 1696
= 28532 1
+ 13343 132
+ 9163 28534
* 263 140
+ 254 28536
= 1 28537
= 28537 1
+ 9163 13343
+ 132 28540
* 117 263
+ 2496 28542
+ 254 28543
= 28544 1
+ 132 13343
+ 9163 28546
+ 254 28542
+ 2496 28548
+ 2496 1
= 28549 28550
spec 13384 13343 13385
refl 28547
law 28553
subst 28551 28546 28534 28552 28554
+ 254 28550
+ 2496 7217
= 28556 28557
+ 5 7254
= 7326 28559
all 28560
spec 34 132 3102
spec 28561 9163 28562
spec 28558 13343 28563
subst 28545 28547 28535 28555 28564
= 28537 7217
= 28536 1
* 289 42
* 263 1946
= 28569 1
+ 3458 20632
+ 671 1696
= 28572 1
+ 9163 20632
+ 2496 1696
= 28575 28550
= 673 12779
spec 66 289 3102
spec 28577 17 28578
refl 28574
law 28580
subst 28576 20632 13343 28579 28581
+ 1 1696
= 28572 28583
spec 28577 1 28578
refl 28571
law 28586
subst 28584 3458 9163 28585 28587
subst 28573 28574 28540 28582 28588
* 270 8
+ 1310 1312
= 28590 28591
all 28592
spec 74 289 3102
spec 28593 1 28594
spec 9181 17 28595
subst 28570 28571 28540 28589 28596
= 28536 673
refl 28513
law 28599
subst 28598 25 42 25328 28600
subst 28567 28568 28540 28597 28601
refl 28514
law 28603
subst 28566 28513 28540 28602 28604
subst 28539 28541 28535 28565 28605
subst 28538 28514 28535 28606 28604
+ 9163 132
+ 28608 13343
+ 2496 254
+ 28610 28542
= 28611 1
+ 28610 1
= 28613 28557
* 17 270
+ 28615 5
+ 28616 1
+ 28615 8
= 28617 28618
all 28619
spec 23 9163 3102
spec 28620 132 28621
spec 28614 13343 28622
subst 28612 28547 28535 28555 28623
+ 28608 20632
+ 28610 1696
= 28626 28613
refl 28625
law 28628
subst 28627 20632 13343 28579 28629
= 28532 28583
= 2349 1
+ 132 9163
spec 13384 9163 13385
= 2349 7217
refl 28475
law 28636
subst 28635 3458 9163 28585 28637
subst 28632 28633 28608 28634 28638
refl 28531
law 28640
subst 28631 28475 28608 28639 28641
subst 28533 28625 28609 28630 28642
subst 28533 28609 28535 28624 28643
subst 28533 28535 28514 28607 28644
= 28529 28583
refl 28527
law 28647
subst 28646 3457 28475 3102 28648
subst 28530 28531 28514 28645 28649
+ 13343 254
+ 2449 28651
= 1 28529
+ 2449 254
+ 28654 13343
* 17 263
+ 28656 282
+ 28657 28542
= 28658 1
+ 254 13343
+ 2449 28660
+ 282 28542
+ 28656 28662
+ 28656 1
= 28663 28664
spec 7517 13343 7518
refl 28661
law 28667
subst 28665 28660 28651 28666 28668
+ 28657 1
+ 28656 7254
= 28670 28671
* 117 270
+ 28673 5
+ 28674 1
+ 28673 8
= 28675 28676
all 28677
spec 23 2449 3102
spec 28678 254 28679
spec 28672 13343 28680
subst 28659 28661 28652 28669 28681
+ 28654 20632
+ 28657 1696
= 28684 28670
refl 28683
law 28686
subst 28685 20632 13343 28579 28687
= 28528 1
+ 254 2449
spec 7517 2449 7518
= 28528 7254
spec 28577 5 28578
refl 3457
law 28694
subst 28692 3456 2449 28693 28695
subst 28689 28690 28654 28691 28696
subst 28646 3457 28654 28697 28648
subst 28530 28683 28655 28688 28698
subst 28530 28655 28652 28682 28699
subst 28653 28527 28652 28700 28648
+ 28651 2449
+ 28542 282
+ 28703 28656
= 28704 1
+ 13343 28654
+ 28542 28664
+ 28542 1
+ 28656 28708
= 28707 28709
* 132 270
+ 28711 8
+ 28711 1
+ 5 28713
= 28712 28714
all 28715
spec 34 13343 3102
spec 28716 2449 28717
spec 28710 254 28718
+ 13343 28690
+ 282 28656
+ 28542 28721
= 28722 28708
refl 28720
law 28724
subst 28723 28690 28654 28691 28725
+ 28703 1
+ 28542 7254
= 28727 28728
+ 28711 5
+ 28730 1
= 28731 28712
all 28732
spec 23 13343 3102
spec 28733 254 28734
spec 28729 2449 28735
subst 28705 28720 28706 28726 28736
subst 28705 28706 28652 28719 28737
+ 28651 3456
+ 28703 1709
= 28740 28727
refl 28739
law 28742
subst 28741 3456 2449 28693 28743
+ 1 1709
= 28525 28745
= 28524 1
= 28524 7254
refl 28522
law 28749
subst 28748 20632 13343 28579 28750
subst 28747 28660 28651 28666 28751
refl 28523
law 28753
subst 28746 28522 28651 28752 28754
subst 28526 28739 28702 28744 28755
subst 28526 28702 28652 28738 28756
subst 28526 28652 28527 28701 28757
subst 28526 28527 28514 28650 28758
= 28520 28745
refl 28518
law 28761
subst 28760 25980 28522 3102 28762
subst 28521 28523 28514 28759 28763
+ 9132 282
+ 2449 28765
= 1 28520
+ 28765 2449
+ 11002 289
+ 28769 28656
= 28770 1
+ 2449 282
+ 9132 28772
+ 11002 28664
+ 11002 1
+ 28656 28775
= 28774 28776
* 254 270
+ 28778 8
+ 28778 1
+ 5 28780
= 28779 28781
all 28782
spec 34 9132 3102
spec 28783 2449 28784
spec 28777 282 28785
+ 282 2449
+ 9132 28787
+ 289 28656
+ 11002 28789
= 28790 28775
+ 1 289
= 7258 28792
spec 15 282 3102
spec 28793 2449 28794
refl 28788
law 28796
subst 28791 28787 28772 28795 28797
+ 28769 1
+ 11002 7258
= 28799 28800
+ 28778 5
+ 28802 1
= 28803 28779
all 28804
spec 23 9132 3102
spec 28805 282 28806
spec 28801 2449 28807
subst 28771 28788 28773 28798 28808
subst 28771 28773 28766 28786 28809
+ 28765 3456
+ 28769 1709
= 28812 28799
refl 28811
law 28814
subst 28813 3456 2449 28693 28815
= 28519 1
+ 282 9132
spec 28793 9132 28794
= 28519 7258
spec 28577 117 28578
refl 25980
law 28822
subst 28820 1708 9132 28821 28823
subst 28817 28818 28765 28819 28824
subst 28760 25980 28765 28825 28762
subst 28521 28811 28768 28816 28826
subst 28521 28768 28766 28810 28827
subst 28767 28518 28766 28828 28762
+ 2449 9132
+ 282 28830
+ 28656 11002
+ 289 28832
= 28833 1
+ 2449 28818
+ 289 11002
+ 28656 28836
= 28837 28664
refl 28835
law 28839
subst 28838 28818 28765 28819 28840
+ 289 28664
+ 28656 7258
= 28842 28843
+ 263 8
+ 5 19034
= 28845 28846
all 28847
spec 34 282 3102
spec 28848 2449 28849
spec 28844 9132 28850
subst 28834 28835 28766 28841 28851
= 28505 7258
= 28504 1
* 289 1946
* 263 1895
= 28856 1
+ 3456 1708
+ 1709 1321
= 28859 1
+ 2449 1708
+ 28656 1321
= 28862 28664
refl 28861
law 28864
subst 28863 1708 9132 28821 28865
+ 1 1321
= 28859 28867
refl 28858
law 28869
subst 28868 3456 2449 28693 28870
subst 28860 28861 28830 28866 28871
* 263 25
+ 1709 673
= 28873 28874
spec 28593 5 28594
spec 28875 117 28876
subst 28857 28858 28830 28872 28877
= 28504 673
spec 9289 5 9290
refl 28511
law 28881
subst 28879 140 1946 28880 28882
subst 28854 28855 28830 28878 28883
refl 28512
law 28885
subst 28853 28511 28830 28884 28886
subst 28517 28831 28766 28852 28887
subst 28517 28766 28518 28829 28888
subst 28517 28518 28514 28764 28889
mp 28515 28516 28890
intro 28891
mp 28509 28510 28892
intro 28893
mp 28503 3102 28894
intro 28895
gen 28896
mp 28485 3102 28897
intro 28898
dne 28899
mp 28495 3102 28900
intro 28901
gen 28902
mp 28488 3102 28903
intro 28904
dne 28905
mp 28482 3102 28906
intro 28907
gen 28908
mp 1544 3102 28909
intro 28910
dne 28911
mp 28474 3102 28912
intro 28913
gen 28914
mp 1547 3102 28915
intro 28916
dne 28917
intro 28918
intro 28919
gen 28920
gen 28921
gen 28922
gen 28923
mp 1570 28467 28924
intro 28925
imp 1636 89
all 28927
imp 28928 89
imp 28929 89
all 28930
imp 28931 89
imp 1532 28932
all 28933
imp 1842 89
all 28935
imp 28936 89
imp 28937 89
all 28938
imp 28939 89
ind 1532
* 21797 132
+ 1767 28942
+ 28943 5415
= 28944 15084
imp 28945 89
all 28946
imp 28947 89
imp 28948 89
all 28949
imp 28950 89
+ 342 24882
+ 28952 5415
= 28953 15093
imp 28954 89
all 28955
imp 28956 89
imp 28957 89
all 28958
imp 28959 89
imp 28960 89
imp 28951 28961
imp 28962 89
imp 28963 89
imp 15082 28964
imp 28965 89
imp 329 28966
imp 314 28967
imp 298 28968
imp 279 28969
imp 260 28970
all 28971
all 28972
all 28973
all 28974
all 28975
imp 237 1819
imp 28977 89
imp 28978 89
imp 28976 28979
imp 28980 89
imp 28981 89
imp 253 28982
imp 28983 89
imp 28984 89
imp 237 28985
imp 28986 89
imp 28987 89
all 28988
imp 28989 89
imp 28990 89
all 28991
imp 28992 89
imp 28993 89
all 28994
imp 28995 89
imp 28996 89
all 28997
imp 28998 89
imp 28999 89
all 29000
imp 29001 89
spec 28938 51 3102
spec 29000 0 3102
+ 1767 346
+ 29005 5415
= 29006 15084
imp 29007 89
all 29008
imp 29009 89
imp 29010 89
all 29011
imp 29012 89
+ 360 24882
+ 29014 5415
= 29015 15093
imp 29016 89
all 29017
imp 29018 89
imp 29019 89
all 29020
imp 29021 89
imp 29022 89
imp 29013 29023
imp 29024 89
imp 29025 89
imp 15082 29026
imp 29027 89
imp 329 29028
imp 314 29029
imp 298 29030
imp 279 29031
imp 260 29032
all 29033
all 29034
all 29035
all 29036
all 29037
imp 29038 391
imp 29039 89
imp 29040 89
imp 253 29041
imp 29042 89
imp 29043 89
imp 237 29044
imp 29045 89
imp 29046 89
all 29047
imp 29048 89
imp 29049 89
all 29050
imp 29051 89
imp 29052 89
all 29053
imp 29054 89
imp 29055 89
all 29056
imp 29057 89
+ 347 1756
= 29059 1759
imp 29060 89
all 29061
imp 29062 89
imp 29063 89
all 29064
imp 29065 89
+ 362 1756
= 29067 1771
imp 29068 89
all 29069
imp 29070 89
imp 29071 89
all 29072
imp 29073 89
imp 29074 89
imp 29066 29075
imp 29076 89
imp 29077 89
imp 1752 29078
imp 29079 89
imp 329 29080
imp 314 29081
imp 298 29082
imp 279 29083
imp 260 29084
all 29085
all 29086
all 29087
all 29088
all 29089
imp 29090 391
imp 29091 89
imp 29092 89
imp 253 29093
imp 29094 89
imp 29095 89
imp 237 29096
imp 29097 89
imp 29098 89
all 29099
imp 29100 89
imp 29101 89
all 29102
imp 29103 89
imp 29104 89
all 29105
imp 29106 89
imp 29107 89
all 29108
imp 29109 89
all 29110
spec 413 17 3102
spec 29111 5 29112
spec 29058 1 29113
mp 411 29004 29114
intro 29115
mp 29002 29003 29116
intro 29117
mp 28940 28941 29118
= 256 6843
imp 29120 89
all 29121
imp 29122 89
imp 29123 23004
all 29124
all 29125
all 29126
all 29127
all 29128
* 3114 117
s 29130
= 1347 29131
imp 29132 89
all 29133
imp 29134 89
* 1 29131
+ 29136 282
= 132 29137
imp 29138 89
all 29139
imp 29140 89
imp 29141 89
imp 29135 29142
imp 29143 89
= 256 3116
imp 29145 89
all 29146
imp 29147 89
+ 3121 254
= 17 29149
imp 29150 89
all 29151
imp 29152 89
imp 29153 89
imp 29148 29154
imp 29155 89
imp 29156 89
imp 29144 29157
imp 29158 89
imp 29159 89
imp 29129 29160
imp 29161 89
imp 29162 89
imp 253 29163
imp 29164 89
imp 29165 89
imp 237 29166
imp 29167 89
imp 29168 89
all 29169
imp 29170 89
imp 29171 89
all 29172
imp 29173 89
imp 29174 89
all 29175
imp 29176 89
imp 29177 89
all 29178
imp 29179 89
imp 29180 89
all 29181
imp 29182 89
imp 29183 89
all 29184
imp 29185 89
imp 1402 89
all 29187
imp 29188 89
imp 29189 89
all 29190
imp 29191 89
imp 2059 89
all 29193
imp 29194 89
imp 29195 89
all 29196
* 1985 132
+ 2001 29198
+ 29199 1989
= 29200 2015
imp 29201 89
all 29202
imp 29203 89
imp 29204 89
all 29205
imp 29206 89
* 270 132
+ 22140 29208
+ 29209 1989
= 29210 2023
imp 29211 89
all 29212
imp 29213 89
imp 29214 89
all 29215
imp 29216 89
imp 29217 89
imp 29207 29218
imp 29219 89
imp 29220 89
imp 1983 29221
imp 29222 89
imp 29223 89
all 29224
imp 29225 89
imp 29226 89
all 29227
imp 29228 89
imp 13607 29229
* 1988 254
* 21245 132
+ 29231 29232
+ 29233 4698
= 29234 18564
imp 29235 89
all 29236
imp 29237 89
imp 29238 89
all 29239
imp 29240 89
+ 4710 22837
+ 29242 4698
= 29243 19513
imp 29244 89
all 29245
imp 29246 89
imp 29247 89
all 29248
imp 29249 89
imp 29250 89
imp 29241 29251
imp 29252 89
imp 29253 89
imp 19863 29254
imp 29255 89
imp 29256 89
all 29257
imp 29258 89
imp 29259 89
all 29260
imp 29261 89
imp 4508 29262
all 29263
+ 360 669
+ 29265 5043
= 29266 19989
imp 29267 89
all 29268
imp 29269 89
imp 29270 89
all 29271
imp 29272 89
+ 682 22827
+ 29274 5043
= 29275 16130
imp 29276 89
all 29277
imp 29278 89
imp 29279 89
all 29280
imp 29281 89
imp 29282 89
imp 29273 29283
imp 29284 89
imp 29285 89
imp 19987 29286
imp 29287 89
imp 29288 89
all 29289
imp 29290 89
imp 29291 89
all 29292
imp 29293 89
imp 4512 29294
all 29295
all 29296
+ 670 349
= 29298 352
imp 29299 89
all 29300
imp 29301 89
imp 29302 89
all 29303
imp 29304 89
+ 684 349
= 29306 364
imp 29307 89
all 29308
imp 29309 89
imp 29310 89
all 29311
imp 29312 89
imp 29313 89
imp 29305 29314
imp 29315 89
imp 29316 89
imp 341 29317
imp 29318 89
imp 29319 89
all 29320
imp 29321 89
imp 29322 89
all 29323
imp 29324 89
imp 4594 29325
all 29326
all 29327
all 29328
spec 710 254 3102
spec 29329 132 29330
spec 29297 117 29331
spec 29264 5 29332
spec 29230 1 29333
mp 13541 29334 3102
imp 21317 3254
imp 29336 89
imp 29337 89
imp 253 29338
imp 29339 89
imp 29340 89
imp 237 29341
imp 29342 89
imp 29343 89
all 29344
imp 29345 89
imp 29346 89
all 29347
imp 29348 89
imp 29349 89
all 29350
imp 29351 89
imp 29352 89
all 29353
imp 29354 89
imp 29355 89
all 29356
imp 29357 89
imp 29358 89
all 29359
imp 29360 89
imp 21558 89
all 29362
imp 29363 89
imp 29364 89
all 29365
imp 29366 89
imp 21352 89
all 29368
imp 29369 89
spec 29365 5 3102
spec 29368 1 3102
= 3851 3017
imp 29373 89
all 29374
imp 29375 89
+ 3022 270
= 132 29377
imp 29378 89
all 29379
imp 29380 89
imp 29381 89
imp 29376 29382
imp 29383 89
= 1237 3032
imp 29385 89
all 29386
imp 29387 89
+ 3037 263
= 17 29389
imp 29390 89
all 29391
imp 29392 89
imp 29393 89
imp 29388 29394
imp 29395 89
imp 29396 89
imp 29384 29397
imp 29398 89
imp 29399 89
imp 26809 29400
imp 29401 89
imp 29402 89
imp 253 29403
imp 29404 89
imp 29405 89
imp 237 29406
imp 29407 89
imp 29408 89
all 29409
imp 29410 89
imp 29411 89
all 29412
imp 29413 89
imp 29414 89
all 29415
imp 29416 89
imp 29417 89
all 29418
imp 29419 89
imp 1969 1981
imp 29421 89
= 22142 2023
imp 29423 89
all 29424
imp 29425 89
imp 29426 89
all 29427
imp 29428 89
imp 29429 89
imp 22139 29430
imp 29431 89
imp 29432 21352
imp 29422 29433
imp 29420 29434
= 22158 18564
imp 29436 89
all 29437
imp 29438 89
imp 29439 89
all 29440
imp 29441 89
= 22167 19513
imp 29443 89
all 29444
imp 29445 89
imp 29446 89
all 29447
imp 29448 89
imp 29449 89
imp 29442 29450
imp 29451 89
imp 29452 21558
imp 19863 29453
imp 22256 29454
all 29455
= 1255 18443
imp 29457 89
all 29458
imp 29459 89
+ 18448 289
= 17 29461
imp 29462 89
all 29463
imp 29464 89
imp 29465 89
imp 29460 29466
imp 29467 89
imp 29468 89
imp 22268 29469
imp 29470 89
imp 29471 89
imp 21394 29472
imp 29473 89
imp 29474 89
imp 253 29475
imp 29476 89
imp 29477 89
imp 237 29478
imp 29479 89
imp 29480 89
all 29481
imp 29482 89
imp 29483 89
all 29484
imp 29485 89
imp 29486 89
all 29487
imp 29488 89
imp 29489 89
all 29490
imp 29491 89
* 21457 132
+ 5069 29493
+ 29494 5043
= 29495 19989
imp 29496 89
all 29497
imp 29498 89
imp 29499 89
all 29500
imp 29501 89
+ 25051 22827
+ 29503 5043
= 29504 16130
imp 29505 89
all 29506
imp 29507 89
imp 29508 89
all 29509
imp 29510 89
imp 29511 89
imp 29502 29512
imp 29513 89
= 1347 23484
imp 29515 89
all 29516
imp 29517 89
+ 23489 282
= 132 29519
imp 29520 89
all 29521
imp 29522 89
imp 29523 89
imp 29518 29524
imp 29525 89
imp 29526 23513
imp 29527 89
imp 29528 89
imp 23481 29529
imp 29530 89
imp 29531 89
imp 253 29532
imp 29533 89
imp 29534 89
imp 237 29535
imp 29536 89
imp 29537 89
all 29538
imp 29539 89
imp 29540 89
all 29541
imp 29542 89
imp 29543 89
all 29544
imp 29545 89
imp 29546 89
all 29547
imp 29548 89
imp 29514 29549
imp 19987 29550
imp 29492 29551
all 29552
all 29553
imp 374 23630
imp 341 29555
imp 24516 29556
all 29557
all 29558
all 29559
imp 21764 1274
imp 29561 89
imp 29562 89
imp 253 29563
imp 29564 89
imp 29565 89
imp 237 29566
imp 29567 89
imp 29568 89
all 29569
imp 29570 89
imp 29571 89
all 29572
imp 29573 89
imp 29574 89
all 29575
imp 29576 89
imp 29577 89
all 29578
imp 29579 89
imp 1339 21758
all 29581
all 29582
all 29583
all 29584
all 29585
imp 29586 1382
imp 29587 89
imp 29588 89
imp 253 29589
imp 29590 89
imp 29591 89
imp 237 29592
imp 29593 89
imp 29594 89
all 29595
imp 29596 89
imp 29597 89
all 29598
imp 29599 89
imp 29600 89
all 29601
imp 29602 89
imp 29603 89
all 29604
imp 29605 89
imp 28963 29606
imp 15082 29607
imp 29580 29608
all 29609
all 29610
all 29611
all 29612
imp 21926 1274
imp 29614 89
imp 29615 89
imp 253 29616
imp 29617 89
imp 29618 89
imp 237 29619
imp 29620 89
imp 29621 89
all 29622
imp 29623 89
imp 29624 89
all 29625
imp 29626 89
imp 29627 89
all 29628
imp 29629 89
imp 29630 89
all 29631
imp 29632 89
+ 1445 1308
+ 29634 1756
= 29635 1759
imp 29636 89
all 29637
imp 29638 89
imp 29639 89
all 29640
imp 29641 89
+ 667 1768
+ 29643 1756
= 29644 1771
imp 29645 89
all 29646
imp 29647 89
imp 29648 89
all 29649
imp 29650 89
imp 29651 89
imp 29642 29652
imp 29653 89
imp 1339 21920
all 29655
all 29656
all 29657
all 29658
all 29659
imp 29660 1382
imp 29661 89
imp 29662 89
imp 253 29663
imp 29664 89
imp 29665 89
imp 237 29666
imp 29667 89
imp 29668 89
all 29669
imp 29670 89
imp 29671 89
all 29672
imp 29673 89
imp 29674 89
all 29675
imp 29676 89
imp 29677 89
all 29678
imp 29679 89
imp 29654 29680
imp 1752 29681
imp 29633 29682
all 29683
all 29684
all 29685
all 29686
all 29687
imp 22055 1274
imp 29689 89
imp 29690 89
imp 253 29691
imp 29692 89
imp 29693 89
imp 237 29694
imp 29695 89
imp 29696 89
all 29697
imp 29698 89
imp 29699 89
all 29700
imp 29701 89
imp 29702 89
all 29703
imp 29704 89
imp 29705 89
all 29706
imp 29707 89
+ 1309 1434
= 29709 1437
imp 29710 89
all 29711
imp 29712 89
imp 29713 89
all 29714
imp 29715 89
+ 1322 1434
= 29717 1449
imp 29718 89
all 29719
imp 29720 89
imp 29721 89
all 29722
imp 29723 89
imp 29724 89
imp 29716 29725
imp 29726 89
imp 1339 22049
all 29728
all 29729
all 29730
all 29731
all 29732
imp 29733 1382
imp 29734 89
imp 29735 89
imp 253 29736
imp 29737 89
imp 29738 89
imp 237 29739
imp 29740 89
imp 29741 89
all 29742
imp 29743 89
imp 29744 89
all 29745
imp 29746 89
imp 29747 89
all 29748
imp 29749 89
imp 29750 89
all 29751
imp 29752 89
imp 29727 29753
imp 1429 29754
imp 29708 29755
all 29756
all 29757
all 29758
all 29759
all 29760
all 29761
spec 1412 289 3102
spec 29762 282 29763
spec 29688 254 29764
spec 29613 132 29765
spec 29560 117 29766
spec 29554 17 29767
spec 29456 5 29768
spec 29435 1 29769
mp 1294 29770 3102
mp 1305 29771 3102
mp 1334 29772 3102
mp 1402 29372 29773
intro 29774
mp 29370 29371 29775
intro 29776
intro 29777
mp 1334 3102 3102
intro 29779
intro 29780
mp 2058 3102 29781
intro 29782
dne 29783
mp 1334 29778 29784
intro 29785
mp 1305 3102 3102
intro 29787
intro 29788
mp 2058 3102 29789
intro 29790
dne 29791
mp 1305 29786 29792
intro 29793
mp 2059 29794 3102
mp 29367 3102 29795
intro 29796
gen 29797
mp 29194 3102 29798
intro 29799
dne 29800
mp 29361 3102 29801
intro 29802
gen 29803
mp 29197 29335 29804
intro 29805
dne 29806
mp 29192 3102 29807
intro 29808
gen 29809
mp 1528 3102 29810
intro 29811
dne 29812
mp 29186 3102 29813
intro 29814
gen 29815
mp 1531 3102 29816
intro 29817
dne 29818
intro 29819
gen 29820
mp 28934 29119 29821
intro 29822
gen 29823
gen 29824
gen 29825
mp 1537 28926 29826
intro 29827
= 1347 3237
imp 29829 89
all 29830
imp 29831 89
+ 3242 282
= 17 29833
imp 29834 89
all 29835
imp 29836 89
imp 29837 89
imp 29832 29838
imp 29839 89
imp 29840 89
imp 21329 29841
imp 29842 89
imp 29843 89
imp 21317 29844
imp 29845 89
imp 29846 89
imp 253 29847
imp 29848 89
imp 29849 89
imp 237 29850
imp 29851 89
imp 29852 89
all 29853
imp 29854 89
imp 29855 89
all 29856
imp 29857 89
imp 29858 89
all 29859
imp 29860 89
imp 29861 89
all 29862
imp 29863 89
= 1237 23499
imp 29865 89
all 29866
imp 29867 89
+ 23504 263
= 17 29869
imp 29870 89
all 29871
imp 29872 89
imp 29873 89
imp 29868 29874
imp 29875 89
imp 29876 89
imp 23497 29877
imp 29878 89
imp 29879 89
imp 23481 29880
imp 29881 89
imp 29882 89
imp 253 29883
imp 29884 89
imp 29885 89
imp 237 29886
imp 29887 89
imp 29888 89
all 29889
imp 29890 89
imp 29891 89
all 29892
imp 29893 89
imp 29894 89
all 29895
imp 29896 89
imp 29897 89
all 29898
imp 29899 89
= 5620 23578
imp 29901 89
all 29902
imp 29903 89
+ 23583 1988
= 132 29905
imp 29906 89
all 29907
imp 29908 89
imp 29909 89
imp 29904 29910
imp 29911 89
= 3851 23593
imp 29913 89
all 29914
imp 29915 89
+ 23598 270
= 17 29917
imp 29918 89
all 29919
imp 29920 89
imp 29921 89
imp 29916 29922
imp 29923 89
imp 29924 89
imp 29912 29925
imp 29926 89
imp 29927 89
imp 23575 29928
imp 29929 89
imp 29930 89
imp 253 29931
imp 29932 89
imp 29933 89
imp 237 29934
imp 29935 89
imp 29936 89
all 29937
imp 29938 89
imp 29939 89
all 29940
imp 29941 89
imp 29942 89
all 29943
imp 29944 89
imp 29945 89
all 29946
imp 29947 89
= 1237 21521
imp 29949 89
all 29950
imp 29951 89
+ 21526 263
= 17 29953
imp 29954 89
all 29955
imp 29956 89
imp 29957 89
imp 29952 29958
imp 29959 89
= 174 6843
imp 29961 89
all 29962
imp 29963 89
imp 29964 1117
all 29965
all 29966
imp 29967 89
imp 29960 29968
imp 29969 89
imp 29970 89
all 29971
imp 29972 89
imp 29973 89
all 29974
= 281 23499
imp 29976 89
all 29977
imp 29978 89
+ 23504 117
= 17 29980
imp 29981 89
all 29982
imp 29983 89
imp 29984 89
imp 29979 29985
imp 29986 89
= 174 1335
imp 29988 89
all 29989
imp 29990 89
imp 1148 787
imp 29991 29992
all 29993
all 29994
imp 29995 89
imp 29987 29996
imp 29997 89
imp 29998 89
all 29999
imp 30000 89
imp 30001 89
all 30002
imp 30003 89
* 173 270
s 30005
= 7 30006
imp 30007 89
all 30008
imp 30009 89
* 1 30006
+ 30011 5
= 1988 30012
imp 30013 89
all 30014
imp 30015 89
imp 30016 89
imp 30010 30017
imp 30018 89
imp 30019 787
imp 1101 30020
all 30021
all 30022
imp 30023 89
imp 1097 30024
imp 30025 89
imp 30026 89
all 30027
imp 30028 89
imp 30029 89
all 30030
imp 30031 89
all 30032
= 344 1109
imp 30034 89
all 30035
imp 30036 89
imp 30037 89
imp 1107 30038
imp 30039 89
imp 30040 787
imp 1101 30041
all 30042
all 30043
imp 30044 89
imp 1097 30045
imp 30046 89
imp 30047 89
all 30048
imp 30049 89
imp 30050 89
all 30051
imp 30052 89
all 30053
all 30054
spec 1132 117 3102
spec 30055 17 30056
spec 30033 1236 30057
spec 30004 254 30058
imp 27861 21758
all 30060
all 30061
all 30062
all 30063
all 30064
s 1335
* 30066 117
s 30067
= 5615 30068
imp 30069 89
all 30070
imp 30071 89
* 1 30068
+ 30073 344
= 132 30074
imp 30075 89
all 30076
imp 30077 89
imp 30078 89
imp 30072 30079
imp 30080 89
* 30066 5
s 30082
= 5620 30083
imp 30084 89
all 30085
imp 30086 89
* 1 30083
+ 30088 1988
= 17 30089
imp 30090 89
all 30091
imp 30092 89
imp 30093 89
imp 30087 30094
imp 30095 89
imp 30096 89
imp 30081 30097
imp 30098 89
imp 30099 89
imp 30065 30100
imp 30101 89
imp 30102 89
imp 253 30103
imp 30104 89
imp 30105 89
imp 237 30106
imp 30107 89
imp 30108 89
all 30109
imp 30110 89
imp 30111 89
all 30112
imp 30113 89
imp 30114 89
all 30115
imp 30116 89
imp 30117 89
all 30118
imp 30119 89
= 256 10255
imp 30121 89
all 30122
imp 30123 89
imp 30124 22535
all 30125
all 30126
all 30127
all 30128
all 30129
s 3142
* 30131 117
s 30132
= 5835 30133
imp 30134 89
all 30135
imp 30136 89
* 1 30133
+ 30138 330
= 132 30139
imp 30140 89
all 30141
imp 30142 89
imp 30143 89
imp 30137 30144
imp 30145 89
* 30131 5
s 30147
= 5615 30148
imp 30149 89
all 30150
imp 30151 89
* 1 30148
+ 30153 344
= 17 30154
imp 30155 89
all 30156
imp 30157 89
imp 30158 89
imp 30152 30159
imp 30160 89
imp 30161 89
imp 30146 30162
imp 30163 89
imp 30164 89
imp 30130 30165
imp 30166 89
imp 30167 89
imp 253 30168
imp 30169 89
imp 30170 89
imp 237 30171
imp 30172 89
imp 30173 89
all 30174
imp 30175 89
imp 30176 89
all 30177
imp 30178 89
imp 30179 89
all 30180
imp 30181 89
imp 30182 89
all 30183
imp 30184 89
= 174 3142
imp 30186 89
all 30187
imp 30188 89
imp 30189 1117
all 30190
all 30191
imp 30192 89
imp 29924 30193
imp 30194 89
imp 30195 89
all 30196
imp 30197 89
imp 30198 89
all 30199
= 281 30083
imp 30201 89
all 30202
imp 30203 89
+ 30088 117
= 17 30205
imp 30206 89
all 30207
imp 30208 89
imp 30209 89
imp 30204 30210
imp 30211 89
= 174 5778
imp 30213 89
all 30214
imp 30215 89
imp 30216 29992
all 30217
all 30218
imp 30219 89
imp 30212 30220
imp 30221 89
imp 30222 89
all 30223
imp 30224 89
imp 30225 89
all 30226
imp 30227 89
spec 30033 3015 30057
spec 30228 282 30229
= 256 10400
imp 30231 89
all 30232
imp 30233 89
imp 30234 22646
all 30235
all 30236
all 30237
all 30238
all 30239
s 5778
* 30241 117
s 30242
= 8554 30243
imp 30244 89
all 30245
imp 30246 89
* 1 30243
+ 30248 348
= 132 30249
imp 30250 89
all 30251
imp 30252 89
imp 30253 89
imp 30247 30254
imp 30255 89
* 30241 5
s 30257
= 5835 30258
imp 30259 89
all 30260
imp 30261 89
* 1 30258
+ 30263 330
= 17 30264
imp 30265 89
all 30266
imp 30267 89
imp 30268 89
imp 30262 30269
imp 30270 89
imp 30271 89
imp 30256 30272
imp 30273 89
imp 30274 89
imp 30240 30275
imp 30276 89
imp 30277 89
imp 253 30278
imp 30279 89
imp 30280 89
imp 237 30281
imp 30282 89
imp 30283 89
all 30284
imp 30285 89
imp 30286 89
all 30287
imp 30288 89
imp 30289 89
all 30290
imp 30291 89
imp 30292 89
all 30293
imp 30294 89
imp 11308 24789
all 30296
all 30297
all 30298
all 30299
all 30300
= 5659 11317
imp 30302 89
all 30303
imp 30304 89
+ 11322 1174
= 132 30306
imp 30307 89
all 30308
imp 30309 89
imp 30310 89
imp 30305 30311
imp 30312 89
= 8554 11332
imp 30314 89
all 30315
imp 30316 89
+ 11337 348
= 17 30318
imp 30319 89
all 30320
imp 30321 89
imp 30322 89
imp 30317 30323
imp 30324 89
imp 30325 89
imp 30313 30326
imp 30327 89
imp 30328 89
imp 30301 30329
imp 30330 89
imp 30331 89
imp 253 30332
imp 30333 89
imp 30334 89
imp 237 30335
imp 30336 89
imp 30337 89
all 30338
imp 30339 89
imp 30340 89
all 30341
imp 30342 89
imp 30343 89
all 30344
imp 30345 89
imp 30346 89
all 30347
imp 30348 89
= 289 230
imp 30350 89
all 30351
imp 30352 89
imp 30353 89
imp 228 30354
imp 30355 89
= 330 272
imp 30357 89
all 30358
imp 30359 89
imp 30360 89
imp 269 30361
imp 30362 89
= 330 307
imp 30364 89
all 30365
imp 30366 89
imp 30367 89
imp 305 30368
imp 30369 89
imp 30370 22643
imp 298 30371
imp 30363 30372
imp 30234 30373
all 30374
all 30375
all 30376
all 30377
all 30378
= 289 30249
imp 30380 89
all 30381
imp 30382 89
imp 30383 89
imp 30247 30384
imp 30385 89
imp 30386 30272
imp 30387 89
imp 30388 89
imp 30379 30389
imp 30390 89
imp 30391 89
imp 253 30392
imp 30393 89
imp 30394 89
imp 30356 30395
imp 30396 89
imp 30397 89
all 30398
imp 30399 89
imp 30400 89
all 30401
imp 30402 89
imp 30403 89
all 30404
imp 30405 89
spec 30347 117 3102
imp 27446 22532
imp 298 30408
imp 27419 30409
imp 30124 30410
all 30411
all 30412
all 30413
all 30414
all 30415
* 30131 254
s 30417
= 5835 30418
imp 30419 89
all 30420
imp 30421 89
* 1 30418
+ 30423 330
= 282 30424
imp 30425 89
all 30426
imp 30427 89
imp 30428 89
imp 30422 30429
imp 30430 89
imp 30431 30162
imp 30432 89
imp 30433 89
imp 30416 30434
imp 30435 89
imp 30436 89
imp 253 30437
imp 30438 89
imp 30439 89
imp 27392 30440
imp 30441 89
imp 30442 89
all 30443
imp 30444 89
imp 30445 89
all 30446
imp 30447 89
spec 30404 17 3102
= 222 26571
imp 30450 89
all 30451
imp 30452 89
+ 26576 51
= 254 30454
imp 30455 89
all 30456
imp 30457 89
imp 30458 89
imp 30453 30459
imp 30460 89
= 117 246
imp 30462 89
all 30463
imp 30464 89
imp 30465 89
imp 244 30466
imp 30467 89
* 255 270
s 30469
= 262 30470
imp 30471 89
all 30472
imp 30473 89
* 1 30470
+ 30475 132
= 1988 30476
imp 30477 89
all 30478
imp 30479 89
imp 30480 89
imp 30474 30481
imp 30482 89
= 263 291
imp 30484 89
all 30485
imp 30486 89
imp 30487 89
imp 288 30488
imp 30489 89
* 299 270
s 30491
= 174 30492
imp 30493 89
all 30494
imp 30495 89
* 1 30492
+ 30497 17
= 1988 30498
imp 30499 89
all 30500
imp 30501 89
imp 30502 89
imp 30496 30503
imp 30504 89
= 263 322
imp 30506 89
all 30507
imp 30508 89
imp 30509 89
imp 320 30510
imp 30511 89
imp 30512 21754
imp 30505 30513
imp 30490 30514
imp 30483 30515
imp 27861 30516
all 30517
all 30518
all 30519
all 30520
all 30521
* 30066 132
s 30523
= 5615 30524
imp 30525 89
all 30526
imp 30527 89
* 1 30524
+ 30529 344
= 254 30530
imp 30531 89
all 30532
imp 30533 89
imp 30534 89
imp 30528 30535
imp 30536 89
= 117 30089
imp 30538 89
all 30539
imp 30540 89
imp 30541 89
imp 30087 30542
imp 30543 89
imp 30544 89
imp 30537 30545
imp 30546 89
imp 30547 89
imp 30522 30548
imp 30549 89
imp 30550 89
imp 30468 30551
imp 30552 89
imp 30553 89
imp 30461 30554
imp 30555 89
imp 30556 89
all 30557
imp 30558 89
spec 30446 5 3102
spec 30557 1 3102
= 238 6843
imp 30562 89
all 30563
imp 30564 89
= 238 1335
imp 30566 89
all 30567
imp 30568 89
s 7905
= 7 30570
imp 30571 89
all 30572
imp 30573 89
* 1 30570
+ 30575 5
= 270 30576
imp 30577 89
all 30578
imp 30579 89
imp 30580 89
imp 30574 30581
imp 30582 89
imp 30583 26596
imp 30569 30584
imp 30019 26960
imp 30189 30586
all 30587
spec 30588 0 3102
spec 30585 51 30589
spec 424 330 3102
mp 30565 30590 30591
mp 27177 30592 3102
mp 237 3102 30593
= 238 26599
imp 30595 89
all 30596
imp 30597 89
+ 26604 0
= 282 30599
imp 30600 89
all 30601
imp 30602 89
imp 30603 89
imp 30598 30604
imp 30605 89
= 7 27263
imp 30607 89
all 30608
imp 30609 89
+ 27268 5
= 289 30611
imp 30612 89
all 30613
imp 30614 89
imp 30615 89
imp 30610 30616
imp 30617 89
imp 30618 19336
imp 30569 30619
spec 30191 0 3102
spec 30620 0 30621
mp 30565 30622 30591
mp 30606 30623 3102
mp 253 3102 30624
= 132 1179
imp 30626 89
= 7 27433
imp 30628 89
all 30629
imp 30630 89
+ 27438 5
= 344 30632
imp 30633 89
all 30634
imp 30635 89
imp 30636 89
imp 30631 30637
imp 30638 89
= 281 27406
imp 30640 89
all 30641
imp 30642 89
+ 27411 117
= 344 30644
imp 30645 89
all 30646
imp 30647 89
imp 30648 89
imp 30643 30649
imp 30650 89
= 1347 3613
imp 30652 89
all 30653
imp 30654 89
* 1346 348
s 30656
= 256 30657
imp 30658 89
all 30659
imp 30660 89
* 1 30657
+ 30662 254
= 1174 30663
imp 30664 89
all 30665
imp 30666 89
imp 30667 89
imp 30661 30668
imp 30669 89
= 262 27503
imp 30671 89
all 30672
imp 30673 89
+ 27508 132
= 330 30675
imp 30676 89
all 30677
imp 30678 89
imp 30679 89
imp 30674 30680
imp 30681 89
* 14961 348
s 30683
= 281 30684
imp 30685 89
all 30686
imp 30687 89
* 1 30684
+ 30689 117
= 1174 30690
imp 30691 89
all 30692
imp 30693 89
imp 30694 89
imp 30688 30695
imp 30696 89
= 7 27533
imp 30698 89
all 30699
imp 30700 89
+ 27538 5
= 330 30702
imp 30703 89
all 30704
imp 30705 89
imp 30706 89
imp 30701 30707
imp 30708 89
= 281 4525
imp 30710 89
all 30711
imp 30712 89
imp 30713 4603
imp 30714 89
* 4525 282
* 21728 254
+ 30716 30717
+ 30718 4607
+ 132 4609
= 30719 30720
imp 30721 89
all 30722
imp 30723 89
imp 30724 89
all 30725
imp 30726 89
* 4441 282
+ 30728 21727
+ 30729 4607
= 30730 4619
imp 30731 89
all 30732
imp 30733 89
imp 30734 89
all 30735
imp 30736 89
imp 30737 89
imp 30727 30738
imp 30739 89
imp 30740 89
imp 30715 30741
imp 30742 89
imp 30709 30743
imp 30697 30744
imp 30682 30745
imp 30670 30746
imp 30655 30747
= 1255 3685
imp 30749 89
all 30750
imp 30751 89
* 1254 1174
s 30753
= 1347 30754
imp 30755 89
all 30756
imp 30757 89
* 1 30754
+ 30759 282
= 1418 30760
imp 30761 89
all 30762
imp 30763 89
imp 30764 89
imp 30758 30765
imp 30766 89
= 256 27599
imp 30768 89
all 30769
imp 30770 89
+ 27604 254
= 348 30772
imp 30773 89
all 30774
imp 30775 89
imp 30776 89
imp 30771 30777
imp 30778 89
* 1582 1174
s 30780
= 174 30781
imp 30782 89
all 30783
imp 30784 89
* 1 30781
+ 30786 17
= 1418 30787
imp 30788 89
all 30789
imp 30790 89
imp 30791 89
imp 30785 30792
imp 30793 89
= 7 27629
imp 30795 89
all 30796
imp 30797 89
+ 27634 5
= 348 30799
imp 30800 89
all 30801
imp 30802 89
imp 30803 89
imp 30798 30804
imp 30805 89
* 4606 289
* 22506 282
+ 30807 30808
+ 30809 4892
= 30810 4895
imp 30811 89
all 30812
imp 30813 89
imp 30814 89
all 30815
imp 30816 89
* 4525 289
* 4606 282
+ 30818 30819
+ 30820 4892
= 30821 4905
imp 30822 89
all 30823
imp 30824 89
imp 30825 89
all 30826
imp 30827 89
imp 30828 89
imp 30817 30829
imp 30830 89
imp 30831 89
imp 4889 30832
imp 30833 89
imp 30806 30834
imp 30794 30835
imp 30779 30836
imp 30767 30837
imp 30752 30838
all 30839
= 1237 4441
imp 30841 89
all 30842
imp 30843 89
* 1236 1418
s 30845
= 1255 30846
imp 30847 89
all 30848
imp 30849 89
* 1 30846
+ 30851 289
= 1192 30852
imp 30853 89
all 30854
imp 30855 89
imp 30856 89
imp 30850 30857
imp 30858 89
= 281 27694
imp 30860 89
all 30861
imp 30862 89
+ 27699 117
= 1174 30864
imp 30865 89
all 30866
imp 30867 89
imp 30868 89
imp 30863 30869
imp 30870 89
* 3114 1418
s 30872
= 174 30873
imp 30874 89
all 30875
imp 30876 89
* 1 30873
+ 30878 17
= 1192 30879
imp 30880 89
all 30881
imp 30882 89
imp 30883 89
imp 30877 30884
imp 30885 89
= 7 27724
imp 30887 89
all 30888
imp 30889 89
+ 27729 5
= 1174 30891
imp 30892 89
all 30893
imp 30894 89
imp 30895 89
imp 30890 30896
imp 30897 89
* 4891 263
+ 30899 22617
+ 30900 4973
= 30901 4976
imp 30902 89
all 30903
imp 30904 89
imp 30905 89
all 30906
imp 30907 89
* 4606 263
+ 30909 22627
+ 30910 4973
= 30911 4985
imp 30912 89
all 30913
imp 30914 89
imp 30915 89
all 30916
imp 30917 89
imp 30918 89
imp 30908 30919
imp 30920 89
imp 30921 89
imp 4971 30922
imp 30923 89
imp 30898 30924
imp 30886 30925
imp 30871 30926
imp 30859 30927
imp 30844 30928
all 30929
all 30930
= 3851 4525
imp 30932 89
all 30933
imp 30934 89
* 1238 1192
s 30936
= 262 30937
imp 30938 89
all 30939
imp 30940 89
* 1 30937
+ 30942 132
= 1179 30943
imp 30944 89
all 30945
imp 30946 89
imp 30947 89
imp 30941 30948
imp 30949 89
= 281 27791
imp 30951 89
all 30952
imp 30953 89
+ 27796 117
= 1418 30955
imp 30956 89
all 30957
imp 30958 89
imp 30959 89
imp 30954 30960
imp 30961 89
* 1348 1192
s 30963
= 174 30964
imp 30965 89
all 30966
imp 30967 89
* 1 30964
+ 30969 17
= 1179 30970
imp 30971 89
all 30972
imp 30973 89
imp 30974 89
imp 30968 30975
imp 30976 89
= 7 27821
imp 30978 89
all 30979
imp 30980 89
+ 27826 5
= 1418 30982
imp 30983 89
all 30984
imp 30985 89
imp 30986 89
imp 30981 30987
imp 30988 89
imp 30989 24785
imp 30977 30990
imp 30962 30991
imp 30950 30992
imp 30935 30993
all 30994
all 30995
all 30996
* 255 1179
s 30998
= 262 30999
imp 31000 89
all 31001
imp 31002 89
* 1 30999
+ 31004 132
= 1196 31005
imp 31006 89
all 31007
imp 31008 89
imp 31009 89
imp 31003 31010
imp 31011 89
= 281 27863
imp 31013 89
all 31014
imp 31015 89
+ 27868 117
= 1192 31017
imp 31018 89
all 31019
imp 31020 89
imp 31021 89
imp 31016 31022
imp 31023 89
* 299 1179
s 31025
= 174 31026
imp 31027 89
all 31028
imp 31029 89
* 1 31026
+ 31031 17
= 1196 31032
imp 31033 89
all 31034
imp 31035 89
imp 31036 89
imp 31030 31037
imp 31038 89
= 7 27893
imp 31040 89
all 31041
imp 31042 89
+ 27898 5
= 1192 31044
imp 31045 89
all 31046
imp 31047 89
imp 31048 89
imp 31043 31049
imp 31050 89
* 5264 254
* 343 4972
* 31053 132
+ 31052 31054
+ 31055 5345
= 31056 5348
imp 31057 89
all 31058
imp 31059 89
imp 31060 89
all 31061
imp 31062 89
* 5264 132
+ 22699 31064
+ 31065 5345
= 31066 5357
imp 31067 89
all 31068
imp 31069 89
imp 31070 89
all 31071
imp 31072 89
imp 31073 89
imp 31063 31074
imp 31075 89
imp 31076 89
imp 5343 31077
imp 31078 89
imp 31051 31079
imp 31039 31080
imp 31024 31081
imp 31012 31082
imp 9935 31083
all 31084
all 31085
all 31086
all 31087
spec 31088 132 3102
spec 30997 117 31089
spec 30931 17 31090
spec 30840 5 31091
spec 30748 1 31092
mp 21562 31093 3102
= 174 10255
imp 31095 89
all 31096
imp 31097 89
* 173 1174
s 31099
= 7 31100
imp 31101 89
all 31102
imp 31103 89
* 1 31100
+ 31105 5
= 1418 31106
imp 31107 89
all 31108
imp 31109 89
imp 31110 89
imp 31104 31111
imp 31112 89
* 173 1988
s 31114
= 7 31115
imp 31116 89
all 31117
imp 31118 89
* 1 31115
+ 31120 5
= 344 31121
imp 31122 89
all 31123
imp 31124 89
imp 31125 89
imp 31119 31126
imp 31127 89
imp 31113 31128
imp 31098 31129
all 31130
all 31131
= 174 10400
imp 31133 89
all 31134
imp 31135 89
* 173 1418
s 31137
= 7 31138
imp 31139 89
all 31140
imp 31141 89
* 1 31138
+ 31143 5
= 1192 31144
imp 31145 89
all 31146
imp 31147 89
imp 31148 89
imp 31142 31149
imp 31150 89
* 173 344
s 31152
= 7 31153
imp 31154 89
all 31155
imp 31156 89
* 1 31153
+ 31158 5
= 330 31159
imp 31160 89
all 31161
imp 31162 89
imp 31163 89
imp 31157 31164
imp 31165 89
imp 31151 31166
imp 31136 31167
all 31168
all 31169
= 1347 10110
imp 31171 89
all 31172
imp 31173 89
= 7 27518
imp 31175 89
all 31176
imp 31177 89
+ 27523 5
= 1988 31179
imp 31180 89
all 31181
imp 31182 89
imp 31183 89
imp 31178 31184
imp 31185 89
= 7 30657
imp 31187 89
all 31188
imp 31189 89
+ 30662 5
= 1174 31191
imp 31192 89
all 31193
imp 31194 89
imp 31195 89
imp 31190 31196
imp 31197 89
imp 31186 31198
imp 31174 31199
imp 31170 31200
= 174 10611
imp 31202 89
all 31203
imp 31204 89
* 173 1192
s 31206
= 7 31207
imp 31208 89
all 31209
imp 31210 89
* 1 31207
+ 31212 5
= 1179 31213
imp 31214 89
all 31215
imp 31216 89
imp 31217 89
imp 31211 31218
imp 31219 89
* 173 330
s 31221
= 7 31222
imp 31223 89
all 31224
imp 31225 89
* 1 31222
+ 31227 5
= 348 31228
imp 31229 89
all 31230
imp 31231 89
imp 31232 89
imp 31226 31233
imp 31234 89
imp 31220 31235
imp 31205 31236
all 31237
all 31238
imp 31128 31113
imp 31098 31240
imp 31239 31241
all 31242
* 173 1179
s 31244
= 7 31245
imp 31246 89
all 31247
imp 31248 89
* 1 31245
+ 31250 5
= 1196 31251
imp 31252 89
all 31253
imp 31254 89
imp 31255 89
imp 31249 31256
imp 31257 89
* 173 348
s 31259
= 7 31260
imp 31261 89
all 31262
imp 31263 89
* 1 31260
+ 31265 5
= 1174 31266
imp 31267 89
all 31268
imp 31269 89
imp 31270 89
imp 31264 31271
imp 31272 89
imp 31258 31273
imp 957 31274
all 31275
all 31276
imp 31166 31151
imp 1156 31278
imp 31277 31279
all 31280
all 31281
* 173 1196
s 31283
= 7 31284
imp 31285 89
all 31286
imp 31287 89
* 1 31284
+ 31289 5
= 3613 31290
imp 31291 89
all 31292
imp 31293 89
imp 31294 89
imp 31288 31295
imp 31296 89
= 1418 965
imp 31298 89
all 31299
imp 31300 89
imp 31301 89
imp 963 31302
imp 31303 89
imp 31297 31304
imp 957 31305
all 31306
all 31307
= 348 1062
imp 31309 89
all 31310
imp 31311 89
imp 31312 89
imp 1060 31313
imp 31314 89
imp 31315 31220
imp 1156 31316
imp 31308 31317
all 31318
all 31319
all 31320
* 173 3613
s 31322
= 7 31323
imp 31324 89
all 31325
imp 31326 89
* 1 31323
+ 31328 5
= 3685 31329
imp 31330 89
all 31331
imp 31332 89
imp 31333 89
imp 31327 31334
imp 31335 89
imp 31336 972
imp 957 31337
all 31338
all 31339
imp 1163 31258
imp 1156 31341
imp 31340 31342
all 31343
all 31344
all 31345
all 31346
= 4441 1141
imp 31348 89
all 31349
imp 31350 89
imp 31351 89
imp 1139 31352
imp 31353 89
imp 31354 972
imp 957 31355
all 31356
all 31357
= 3613 965
imp 31359 89
all 31360
imp 31361 89
imp 31362 89
imp 963 31363
imp 31364 89
imp 1163 31365
imp 1156 31366
imp 31358 31367
all 31368
all 31369
all 31370
all 31371
all 31372
spec 1172 330 3102
spec 31373 344 31374
spec 31347 263 31375
spec 31321 289 31376
spec 31282 9820 31377
spec 31243 132 31378
spec 31201 117 31379
mp 31132 31380 3102
+ 1196 1
= 31382 9968
imp 31383 89
all 31384
imp 31385 89
+ 3613 1
= 31387 5
imp 31388 89
all 31389
imp 31390 89
imp 31391 27952
imp 30655 31392
spec 27965 1179 27966
spec 31393 9820 31394
mp 21562 31395 3102
spec 107 1179 3102
mp 31386 31396 31397
mp 23569 31381 31398
mp 279 31399 3102
mp 27192 31094 31400
imp 31235 1148
imp 31098 31402
all 31403
all 31404
imp 31273 30019
imp 31136 31406
all 31407
all 31408
* 1346 289
s 31410
= 7 31411
imp 31412 89
all 31413
imp 31414 89
* 1 31411
+ 31416 5
= 263 31417
imp 31418 89
all 31419
imp 31420 89
imp 31421 89
imp 31415 31422
imp 31423 89
= 7 27503
imp 31425 89
all 31426
imp 31427 89
+ 27508 5
= 330 31429
imp 31430 89
all 31431
imp 31432 89
imp 31433 89
imp 31428 31434
imp 31435 89
imp 31424 31436
imp 31174 31437
imp 31409 31438
imp 31205 31129
all 31440
all 31441
imp 1148 31235
imp 31098 31443
imp 31442 31444
all 31445
imp 957 31167
all 31447
all 31448
imp 30019 31273
imp 1156 31450
imp 31449 31451
all 31452
all 31453
= 348 965
imp 31455 89
all 31456
imp 31457 89
imp 31458 89
imp 963 31459
imp 31460 89
imp 31220 31461
imp 957 31462
all 31463
all 31464
= 344 1062
imp 31466 89
all 31467
imp 31468 89
imp 31469 89
imp 1060 31470
imp 31471 89
imp 31472 31113
imp 1156 31473
imp 31465 31474
all 31475
all 31476
all 31477
imp 31258 972
imp 957 31479
all 31480
all 31481
imp 1163 31151
imp 1156 31483
imp 31482 31484
all 31485
all 31486
all 31487
all 31488
= 3613 1141
imp 31490 89
all 31491
imp 31492 89
imp 31493 89
imp 1139 31494
imp 31495 89
imp 31496 972
imp 957 31497
all 31498
all 31499
= 1179 965
imp 31501 89
all 31502
imp 31503 89
imp 31504 89
imp 963 31505
imp 31506 89
imp 1163 31507
imp 1156 31508
imp 31500 31509
all 31510
all 31511
all 31512
all 31513
all 31514
spec 1172 1988 3102
spec 31515 270 31516
spec 31489 282 31517
spec 31478 254 31518
spec 31454 9820 31519
spec 31446 132 31520
spec 31439 17 31521
mp 31405 31522 3102
mp 23569 31523 31398
mp 298 31524 3102
mp 30651 31401 31525
+ 299 1
= 31527 9968
imp 31528 89
all 31529
imp 31530 89
+ 14961 1
= 31532 10110
imp 31533 89
all 31534
imp 31535 89
= 7 30684
imp 31537 89
all 31538
imp 31539 89
+ 30689 5
= 1174 31541
imp 31542 89
all 31543
imp 31544 89
imp 31545 89
imp 31540 31546
imp 31547 89
imp 27561 31548
imp 31536 31549
imp 31170 31550
spec 31243 261 31378
spec 31551 5 31552
mp 31132 31553 3102
= 31532 6
imp 31555 89
all 31556
imp 31557 89
imp 27952 31558
spec 180 261 3102
spec 31559 1179 31560
mp 21562 31561 3102
mp 31531 31554 31562
mp 314 31563 3102
mp 27207 31526 31564
* 14961 289
s 31566
= 7 31567
imp 31568 89
all 31569
imp 31570 89
* 1 31567
+ 31572 5
= 263 31573
imp 31574 89
all 31575
imp 31576 89
imp 31577 89
imp 31571 31578
imp 31579 89
imp 31580 30709
imp 31536 31581
imp 31409 31582
spec 31446 261 31520
spec 31583 1 31584
mp 31405 31585 3102
mp 31531 31586 31562
mp 329 31587 3102
mp 30639 31565 31588
intro 31589
= 7217 1196
imp 31591 89
all 31592
imp 31593 89
= 7254 5
imp 31595 89
all 31596
imp 31597 89
imp 22342 27952
imp 31598 31599
spec 215 132 3102
spec 31600 1179 31601
= 1347 6
imp 31603 89
all 31604
imp 31605 89
imp 31606 31598
spec 733 132 3102
spec 31607 1179 31608
mp 23569 31609 3102
mp 31594 31602 31610
mp 30627 31611 3102
mp 21562 31590 31612
mp 21590 3102 31613
intro 31614
= 5659 316
imp 31616 89
all 31617
imp 31618 89
+ 321 1174
= 289 31620
imp 31621 89
all 31622
imp 31623 89
imp 31624 89
imp 31619 31625
imp 31626 89
= 174 31567
imp 31628 89
all 31629
imp 31630 89
+ 31572 17
= 263 31632
imp 31633 89
all 31634
imp 31635 89
imp 31636 89
imp 31631 31637
imp 31638 89
imp 31580 109
imp 31639 31640
* 1582 263
s 31642
= 174 31643
imp 31644 89
all 31645
imp 31646 89
* 1 31643
+ 31648 17
= 270 31649
imp 31650 89
all 31651
imp 31652 89
imp 31653 89
imp 31647 31654
imp 31655 89
= 7 31643
imp 31657 89
all 31658
imp 31659 89
+ 31648 5
= 270 31661
imp 31662 89
all 31663
imp 31664 89
imp 31665 89
imp 31660 31666
imp 31667 89
imp 31668 109
imp 31656 31669
all 31670
* 280 270
s 31672
= 174 31673
imp 31674 89
all 31675
imp 31676 89
* 1 31673
+ 31678 17
= 1988 31679
imp 31680 89
all 31681
imp 31682 89
imp 31683 89
imp 31677 31684
imp 31685 89
= 7 31673
imp 31687 89
all 31688
imp 31689 89
+ 31678 5
= 1988 31691
imp 31692 89
all 31693
imp 31694 89
imp 31695 89
imp 31690 31696
imp 31697 89
imp 31698 109
imp 31686 31699
all 31700
all 31701
= 344 912
imp 31703 89
all 31704
imp 31705 89
imp 31706 89
imp 910 31707
imp 31708 89
= 344 1036
imp 31710 89
all 31711
imp 31712 89
imp 31713 89
imp 1035 31714
imp 31715 89
imp 31716 109
imp 31709 31717
all 31718
all 31719
all 31720
spec 1049 282 3102
spec 31721 254 31722
spec 31702 261 31723
spec 31671 1 31724
spec 31641 348 31725
mp 329 31726 3102
s 6
* 31728 289
s 31729
= 5642 31730
imp 31731 89
all 31732
imp 31733 89
* 1 31730
+ 31735 1418
= 263 31736
imp 31737 89
all 31738
imp 31739 89
imp 31740 89
imp 31734 31741
imp 31742 89
subst 3765 132 1179 3102 3782
subst 31743 1179 132 31744 3102
mp 31627 31727 31745
subst 4128 1 348 31746 4136
= 5642 4525
imp 31748 89
all 31749
imp 31750 89
imp 31751 89
imp 4602 31752
imp 31753 89
= 30719 4619
imp 31755 89
all 31756
imp 31757 89
imp 31758 89
all 31759
imp 31760 89
+ 1192 4609
= 30730 31762
imp 31763 89
all 31764
imp 31765 89
imp 31766 89
all 31767
imp 31768 89
imp 31769 89
imp 31761 31770
imp 31771 89
imp 31772 89
imp 31754 31773
imp 31774 89
= 5642 301
imp 31776 89
all 31777
imp 31778 89
+ 306 1418
= 270 31780
imp 31781 89
all 31782
imp 31783 89
imp 31784 89
imp 31779 31785
imp 31786 89
= 281 27548
imp 31788 89
all 31789
imp 31790 89
+ 27553 117
= 1988 31792
imp 31793 89
all 31794
imp 31795 89
imp 31796 89
imp 31791 31797
imp 31798 89
imp 27561 614
imp 31799 31800
= 174 27644
imp 31802 89
all 31803
imp 31804 89
+ 27649 17
= 344 31806
imp 31807 89
all 31808
imp 31809 89
imp 31810 89
imp 31805 31811
imp 31812 89
imp 27657 109
imp 31813 31814
all 31815
* 280 344
s 31817
= 174 31818
imp 31819 89
all 31820
imp 31821 89
* 1 31818
+ 31823 17
= 330 31824
imp 31825 89
all 31826
imp 31827 89
imp 31828 89
imp 31822 31829
imp 31830 89
= 7 31818
imp 31832 89
all 31833
imp 31834 89
+ 31823 5
= 330 31836
imp 31837 89
all 31838
imp 31839 89
imp 31840 89
imp 31835 31841
imp 31842 89
imp 31843 109
imp 31831 31844
all 31845
all 31846
= 348 912
imp 31848 89
all 31849
imp 31850 89
imp 31851 89
imp 910 31852
imp 31853 89
= 348 1036
imp 31855 89
all 31856
imp 31857 89
imp 31858 89
imp 1035 31859
imp 31860 89
imp 31861 109
imp 31854 31862
all 31863
all 31864
all 31865
spec 1049 263 3102
spec 31866 289 31867
spec 31847 261 31868
spec 31816 5 31869
spec 31801 1174 31870
mp 314 31871 3102
* 31728 270
s 31873
= 5779 31874
imp 31875 89
all 31876
imp 31877 89
* 1 31874
+ 31879 1192
= 1988 31880
imp 31881 89
all 31882
imp 31883 89
imp 31884 89
imp 31878 31885
imp 31886 89
subst 31887 1179 132 31744 3102
mp 31787 31872 31888
subst 488 5 1174 31889 3759
= 5779 4525
imp 31891 89
all 31892
imp 31893 89
imp 31894 31752
imp 31895 89
* 21728 17
+ 30716 31897
+ 31898 4607
+ 1179 4609
= 31899 31900
imp 31901 89
all 31902
imp 31903 89
imp 31904 89
all 31905
imp 31906 89
* 4525 17
+ 30728 31908
+ 31909 4607
= 31910 31762
imp 31911 89
all 31912
imp 31913 89
imp 31914 89
all 31915
imp 31916 89
imp 31917 89
imp 31907 31918
imp 31919 89
imp 31920 89
imp 31896 31921
imp 31922 89
= 5779 284
imp 31924 89
all 31925
imp 31926 89
+ 290 1192
= 289 31928
imp 31929 89
all 31930
imp 31931 89
imp 31932 89
imp 31927 31933
imp 31934 89
= 262 31411
imp 31936 89
all 31937
imp 31938 89
+ 31416 132
= 263 31940
imp 31941 89
all 31942
imp 31943 89
imp 31944 89
imp 31939 31945
imp 31946 89
imp 31424 19337
imp 31947 31948
* 1254 263
s 31950
= 174 31951
imp 31952 89
all 31953
imp 31954 89
* 1 31951
+ 31956 17
= 270 31957
imp 31958 89
all 31959
imp 31960 89
imp 31961 89
imp 31955 31962
imp 31963 89
= 7 31951
imp 31965 89
all 31966
imp 31967 89
+ 31956 5
= 270 31969
imp 31970 89
all 31971
imp 31972 89
imp 31973 89
imp 31968 31974
imp 31975 89
imp 31976 109
imp 31964 31977
all 31978
spec 31702 132 31723
spec 31979 17 31980
spec 31949 1418 31981
mp 298 31982 3102
+ 9820 1
* 6 289
s 31985
= 31984 31986
imp 31987 89
all 31988
imp 31989 89
* 1 31986
+ 31991 1179
= 263 31992
imp 31993 89
all 31994
imp 31995 89
imp 31996 89
imp 31990 31997
imp 31998 89
* 9968 1988
s 32000
= 5779 32001
imp 32002 89
all 32003
imp 32004 89
* 1 32001
+ 32006 1192
= 344 32007
imp 32008 89
all 32009
imp 32010 89
imp 32011 89
imp 32005 32012
imp 32013 89
+ 9968 1
= 32015 9968
imp 32016 89
all 32017
imp 32018 89
+ 10110 1
= 32020 10110
imp 32021 89
all 32022
imp 32023 89
* 10110 344
s 32025
= 7 32026
imp 32027 89
all 32028
imp 32029 89
* 1 32026
+ 32031 5
= 330 32032
imp 32033 89
all 32034
imp 32035 89
imp 32036 89
imp 32030 32037
imp 32038 89
* 10110 289
s 32040
= 7 32041
imp 32042 89
all 32043
imp 32044 89
* 1 32041
+ 32046 5
= 263 32047
imp 32048 89
all 32049
imp 32050 89
imp 32051 89
imp 32045 32052
imp 32053 89
imp 32039 32054
imp 32024 32055
spec 31404 1179 3102
spec 32056 1418 32057
spec 97 9820 3102
mp 32019 32058 32059
mp 32014 32060 3102
subst 31999 1179 132 31744 32061
mp 31935 31983 32062
subst 463 17 1418 32063 4153
* 21728 1196
+ 31908 32065
+ 32066 4607
= 32067 31900
imp 32068 89
all 32069
imp 32070 89
imp 32071 89
all 32072
imp 32073 89
* 4441 17
* 4525 1196
+ 32075 32076
+ 32077 4607
= 32078 31762
imp 32079 89
all 32080
imp 32081 89
imp 32082 89
all 32083
imp 32084 89
imp 32085 89
imp 32074 32086
imp 32087 89
imp 32088 89
imp 31896 32089
imp 32090 89
= 31984 265
imp 32092 89
all 32093
imp 32094 89
+ 271 1179
= 270 32096
imp 32097 89
all 32098
imp 32099 89
imp 32100 89
imp 32095 32101
imp 32102 89
= 256 27518
imp 32104 89
all 32105
imp 32106 89
+ 27523 254
= 1988 32108
imp 32109 89
all 32110
imp 32111 89
imp 32112 89
imp 32107 32113
imp 32114 89
imp 31186 19132
imp 32115 32116
= 174 27614
imp 32118 89
all 32119
imp 32120 89
+ 27619 17
= 344 32122
imp 32123 89
all 32124
imp 32125 89
imp 32126 89
imp 32121 32127
imp 32128 89
= 7 27614
imp 32130 89
all 32131
imp 32132 89
+ 27619 5
= 344 32134
imp 32135 89
all 32136
imp 32137 89
imp 32138 89
imp 32133 32139
imp 32140 89
imp 32141 109
imp 32129 32142
all 32143
spec 31847 132 31868
spec 32144 117 32145
spec 32117 1192 32146
mp 279 32147 3102
* 6 270
s 32149
= 32015 32150
imp 32151 89
all 32152
imp 32153 89
* 1 32150
+ 32155 1196
= 1988 32156
imp 32157 89
all 32158
imp 32159 89
imp 32160 89
imp 32154 32161
imp 32162 89
* 9968 330
s 32164
= 31984 32165
imp 32166 89
all 32167
imp 32168 89
* 1 32165
+ 32170 1179
= 348 32171
imp 32172 89
all 32173
imp 32174 89
imp 32175 89
imp 32169 32176
imp 32177 89
* 10110 348
s 32179
= 7 32180
imp 32181 89
all 32182
imp 32183 89
* 1 32180
+ 32185 5
= 1174 32186
imp 32187 89
all 32188
imp 32189 89
imp 32190 89
imp 32184 32191
imp 32192 89
* 10110 270
s 32194
= 7 32195
imp 32196 89
all 32197
imp 32198 89
* 1 32195
+ 32200 5
= 1988 32201
imp 32202 89
all 32203
imp 32204 89
imp 32205 89
imp 32199 32206
imp 32207 89
imp 32193 32208
imp 32024 32209
spec 31131 1179 3102
spec 32210 1192 32211
mp 32019 32212 32059
mp 32178 32213 3102
subst 32163 1179 132 31744 32214
mp 32103 32148 32215
subst 3800 117 1192 32216 4103
* 4441 1196
* 21564 1179
+ 32218 32219
+ 32220 4526
+ 1192 4528
= 32221 32222
imp 32223 89
all 32224
imp 32225 89
imp 32226 89
all 32227
imp 32228 89
* 3685 1196
* 4441 1179
+ 32230 32231
+ 32232 4526
+ 1418 4528
= 32233 32234
imp 32235 89
all 32236
imp 32237 89
imp 32238 89
all 32239
imp 32240 89
imp 32241 89
imp 32229 32242
imp 32243 89
= 5642 4441
imp 32245 89
all 32246
imp 32247 89
= 5659 4441
imp 32249 89
all 32250
imp 32251 89
imp 32252 89
imp 32248 32253
imp 32254 89
mp 32255 3102 3102
mp 32244 32256 3102
intro 32257
subst 32091 1192 117 32217 32258
subst 31923 1418 17 32064 32259
subst 31775 1174 5 31890 32260
subst 30743 348 1 31747 32261
mp 21590 3102 32262
intro 32263
mp 30627 31615 32264
intro 32265
dne 32266
intro 32267
intro 32268
intro 32269
intro 32270
intro 32271
gen 32272
gen 32273
gen 32274
gen 32275
gen 32276
mp 23575 3102 32277
mp 29912 3102 3102
mp 29924 32279 3102
intro 32280
mp 29927 32278 32281
intro 32282
mp 29930 30625 32283
intro 32284
mp 29933 30594 32285
intro 32286
mp 29936 30561 32287
intro 32288
mp 30559 30560 32289
intro 32290
mp 30448 30449 32291
intro 32292
mp 30406 30407 32293
intro 32294
intro 32295
mp 30192 3102 3102
intro 32297
intro 32298
mp 30194 3102 32299
intro 32300
dne 32301
mp 30192 32296 32302
intro 32303
mp 29924 3102 3102
intro 32305
intro 32306
mp 30194 3102 32307
intro 32308
dne 32309
mp 29924 32304 32310
intro 32311
mp 30195 32312 3102
mp 30349 3102 32313
intro 32314
gen 32315
mp 30197 3102 32316
intro 32317
dne 32318
mp 30295 3102 32319
intro 32320
gen 32321
mp 30200 30230 32322
intro 32323
dne 32324
intro 32325
mp 29967 3102 3102
intro 32327
intro 32328
mp 29969 3102 32329
intro 32330
dne 32331
mp 29967 32326 32332
intro 32333
mp 29960 3102 3102
intro 32335
intro 32336
mp 29969 3102 32337
intro 32338
dne 32339
mp 29960 32334 32340
intro 32341
mp 29970 32342 3102
mp 30185 3102 32343
intro 32344
gen 32345
mp 29972 3102 32346
intro 32347
dne 32348
mp 30120 3102 32349
intro 32350
gen 32351
mp 29975 30059 32352
intro 32353
dne 32354
intro 32355
mp 1270 3102 3102
intro 32357
intro 32358
mp 1272 3102 32359
intro 32360
dne 32361
mp 1270 32356 32362
intro 32363
mp 1253 3102 3102
intro 32365
intro 32366
mp 1272 3102 32367
intro 32368
dne 32369
mp 1253 32364 32370
intro 32371
mp 1273 3102 3102
intro 32373
intro 32374
mp 1275 3102 32375
intro 32376
dne 32377
mp 1273 32372 32378
intro 32379
mp 1235 3102 3102
intro 32381
intro 32382
mp 1275 3102 32383
intro 32384
dne 32385
mp 1235 32380 32386
intro 32387
mp 1276 3102 3102
intro 32389
intro 32390
mp 1278 3102 32391
intro 32392
dne 32393
mp 1276 32388 32394
intro 32395
mp 1278 3102 26749
intro 32397
dne 32398
mp 253 32396 32399
intro 32400
mp 1279 3102 3102
intro 32402
intro 32403
mp 1281 3102 32404
intro 32405
dne 32406
mp 1279 32401 32407
intro 32408
mp 1281 3102 26765
intro 32410
dne 32411
mp 237 32409 32412
intro 32413
mp 1282 32414 3102
mp 29948 3102 32415
intro 32416
gen 32417
mp 1284 3102 32418
intro 32419
dne 32420
mp 29900 3102 32421
intro 32422
gen 32423
mp 1287 3102 32424
intro 32425
dne 32426
mp 23471 3102 32427
intro 32428
gen 32429
mp 1290 3102 32430
intro 32431
dne 32432
mp 29864 3102 32433
intro 32434
gen 32435
mp 1293 3102 32436
intro 32437
dne 32438
intro 32439
intro 32440
intro 32441
gen 32442
gen 32443
gen 32444
gen 32445
gen 32446
gen 32447
gen 32448
gen 32449
mp 1413 29828 32450
intro 32451
* 280 289
s 32453
= 7 32454
imp 32455 89
all 32456
imp 32457 89
* 1 32454
+ 32459 5
= 263 32460
imp 32461 89
all 32462
imp 32463 89
imp 32464 89
imp 32458 32465
imp 32466 89
imp 32467 89
all 32468
imp 1148 89
all 32470
imp 32471 89
= 1988 780
imp 32473 89
all 32474
imp 32475 89
imp 32476 89
imp 769 32477
imp 32478 89
imp 32479 89
all 32480
imp 32481 89
all 32482
spec 797 282 3102
spec 32483 254 32484
spec 32472 5 32485
= 174 32454
imp 32487 89
all 32488
imp 32489 89
+ 32459 17
= 263 32491
imp 32492 89
all 32493
imp 32494 89
imp 32495 89
imp 32490 32496
imp 32497 89
* 261 263
s 32499
= 7 32500
imp 32501 89
all 32502
imp 32503 89
* 1 32500
+ 32505 5
= 270 32506
imp 32507 89
all 32508
imp 32509 89
imp 32510 89
imp 32504 32511
imp 32512 89
* 261 282
s 32514
= 174 32515
imp 32516 89
all 32517
imp 32518 89
* 1 32515
+ 32520 17
= 289 32521
imp 32522 89
all 32523
imp 32524 89
imp 32525 89
imp 32519 32526
imp 32527 89
= 7 32515
imp 32529 89
all 32530
imp 32531 89
+ 32520 5
= 289 32533
imp 32534 89
all 32535
imp 32536 89
imp 32537 89
imp 32532 32538
imp 32539 89
imp 32540 109
imp 32528 32541
* 255 289
s 32543
= 174 32544
imp 32545 89
all 32546
imp 32547 89
* 1 32544
+ 32549 17
= 263 32550
imp 32551 89
all 32552
imp 32553 89
imp 32554 89
imp 32548 32555
imp 32556 89
= 7 32544
imp 32558 89
all 32559
imp 32560 89
+ 32549 5
= 263 32562
imp 32563 89
all 32564
imp 32565 89
imp 32566 89
imp 32561 32567
imp 32568 89
imp 32569 109
imp 32557 32570
all 32571
* 280 263
s 32573
= 174 32574
imp 32575 89
all 32576
imp 32577 89
* 1 32574
+ 32579 17
= 270 32580
imp 32581 89
all 32582
imp 32583 89
imp 32584 89
imp 32578 32585
imp 32586 89
= 7 32574
imp 32588 89
all 32589
imp 32590 89
+ 32579 5
= 270 32592
imp 32593 89
all 32594
imp 32595 89
imp 32596 89
imp 32591 32597
imp 32598 89
imp 32599 109
imp 32587 32600
all 32601
all 32602
= 1988 912
imp 32604 89
all 32605
imp 32606 89
imp 32607 89
imp 910 32608
imp 32609 89
= 1988 1036
imp 32611 89
all 32612
imp 32613 89
imp 32614 89
imp 1035 32615
imp 32616 89
imp 32617 109
imp 32610 32618
all 32619
all 32620
all 32621
spec 1049 254 3102
spec 32622 132 32623
spec 32603 17 32624
spec 32572 1 32625
spec 32542 5 32626
= 262 254
imp 32628 89
all 32629
imp 32630 89
imp 32513 32540
imp 32631 32632
imp 30019 1116
imp 1101 32634
all 32635
spec 32636 17 3102
spec 32633 1 32637
mp 25318 32638 3102
mp 32467 32639 3102
mp 18991 32627 32640
mp 19176 32641 3102
subst 32513 1 5 32642 3102
mp 32498 3102 32643
intro 32644
gen 32645
mp 32469 32486 32646
intro 32647
dne 32648
intro 32649
intro 32650
intro 32651
gen 32652
gen 32653
gen 32654
gen 32655
gen 32656
gen 32657
gen 32658
mp 1173 32452 32659
intro 32660
imp 822 749
imp 418 32662
all 32663
= 25547 5
imp 32665 89
all 32666
imp 32667 89
imp 32668 89
imp 32664 32669
imp 32670 89
imp 32671 89
imp 418 32672
imp 32673 89
imp 32674 89
all 32675
+ 282 117
+ 32677 1
= 32678 5
imp 32679 89
all 32680
imp 32681 89
imp 32682 89
imp 752 32683
imp 32684 89
imp 32685 89
imp 418 32686
imp 32687 89
imp 32688 89
all 32689
imp 32690 89
spec 762 118 3102
spec 32691 5 32692
= 262 2516
imp 32694 89
all 32695
imp 32696 89
+ 2521 132
= 17 32698
imp 32699 89
all 32700
imp 32701 89
imp 32702 89
imp 32697 32703
imp 32704 89
imp 659 29992
all 32706
all 32707
imp 32708 89
imp 32705 32709
imp 32710 89
imp 32711 89
all 32712
imp 32713 89
imp 32714 89
all 32715
imp 32716 89
imp 1116 1069
imp 1101 32718
all 32719
all 32720
imp 32721 89
all 32722
= 8 254
imp 32724 89
all 32725
imp 32726 89
imp 32727 749
imp 418 32728
all 32729
imp 1148 1069
imp 659 32731
all 32732
all 32733
imp 32734 89
all 32735
imp 32736 89
imp 31598 32737
imp 32730 32738
imp 418 32739
= 7258 5
imp 32741 89
all 32742
imp 32743 89
imp 30019 1069
imp 957 32745
all 32746
all 32747
imp 32748 89
all 32749
imp 32750 89
imp 32744 32751
imp 752 32752
imp 418 32753
all 32754
= 344 965
imp 32756 89
all 32757
imp 32758 89
imp 32759 89
imp 963 32760
imp 32761 89
imp 32762 1069
imp 957 32763
all 32764
all 32765
imp 32766 89
all 32767
imp 32768 89
imp 19038 32769
imp 752 32770
imp 418 32771
all 32772
all 32773
spec 1082 132 3102
spec 32774 117 32775
spec 32755 17 32776
spec 32740 1 32777
mp 418 32778 3102
mp 32664 32779 3102
= 7217 13147
imp 32781 89
all 32782
imp 32783 89
= 7254 32677
imp 32785 89
all 32786
imp 32787 89
imp 32682 31598
imp 32788 32789
= 7258 17
imp 32791 89
all 32792
imp 32793 89
imp 113 32744
imp 32794 32795
all 32796
spec 130 132 3102
spec 32797 13305 32798
spec 32790 1 32799
= 13305 13305
spec 32782 5 3102
refl 13305
law 32803
mp 32801 32802 32804
intro 32805
mp 32784 32800 32806
mp 32668 32807 3102
mp 25536 32780 32808
imp 1298 30020
all 32810
all 32811
imp 32812 89
imp 2587 32813
imp 32814 89
imp 32815 89
all 32816
imp 32817 89
imp 32818 89
all 32819
imp 32820 89
= 262 4017
imp 32822 89
all 32823
imp 32824 89
+ 4022 132
= 5 32826
imp 32827 89
all 32828
imp 32829 89
imp 32830 89
imp 32825 32831
imp 32832 89
= 132 26953
imp 32834 89
all 32835
imp 32836 89
imp 32837 89
imp 26951 32838
imp 32839 89
= 117 26953
imp 32841 89
all 32842
imp 32843 89
imp 32844 89
imp 26951 32845
imp 32846 89
imp 32840 32847
imp 659 32848
all 32849
all 32850
imp 32851 89
imp 32833 32852
imp 32853 89
imp 32854 89
all 32855
imp 32727 870
imp 418 32857
all 32858
= 8 282
imp 32860 89
all 32861
imp 32862 89
imp 32863 943
imp 418 32864
all 32865
* 1346 132
s 32867
= 174 32868
imp 32869 89
all 32870
imp 32871 89
* 1 32868
+ 32873 17
= 5 32874
imp 32875 89
all 32876
imp 32877 89
imp 32878 89
imp 32872 32879
imp 32880 89
= 254 965
imp 32882 89
all 32883
imp 32884 89
imp 32885 89
imp 963 32886
imp 32887 89
imp 32888 979
imp 1298 32889
all 32890
all 32891
imp 32892 89
imp 32881 32893
imp 32894 89
imp 32895 89
all 32896
imp 32897 89
imp 745 32898
imp 32866 32899
imp 468 32900
imp 745 826
imp 418 32902
all 32903
= 5 19169
imp 32905 89
all 32906
imp 32907 89
imp 32908 89
imp 19168 32909
imp 32910 89
= 282 1109
imp 32912 89
all 32913
imp 32914 89
imp 32915 89
imp 1107 32916
imp 32917 89
= 117 1109
imp 32919 89
all 32920
imp 32921 89
imp 32922 89
imp 1107 32923
imp 32924 89
imp 32918 32925
imp 957 32926
all 32927
all 32928
imp 32929 89
imp 32911 32930
imp 32931 89
imp 32932 89
all 32933
imp 32934 89
imp 822 32935
imp 32904 32936
imp 818 32937
all 32938
spec 995 1 3102
spec 994 5 32940
spec 32939 117 32941
spec 32901 17 32942
mp 493 32943 3102
mp 32859 32944 3102
= 32678 17
imp 32946 89
all 32947
imp 32948 89
= 118 32677
imp 32950 89
all 32951
imp 32952 89
+ 289 132
= 133 32954
imp 32955 89
all 32956
imp 32957 89
+ 32954 1
= 32959 5
imp 32960 89
all 32961
imp 32962 89
imp 32963 1054
imp 32958 32964
spec 26510 13147 26511
spec 32965 5 32966
= 13220 13147
spec 32951 254 3102
spec 25326 254 25327
mp 32968 32969 32970
intro 32971
mp 32953 32967 32972
mp 32949 32973 3102
mp 122 32945 32974
= 1347 1489
imp 32976 89
all 32977
imp 32978 89
+ 1494 282
= 17 32980
imp 32981 89
all 32982
imp 32983 89
imp 32984 89
imp 32979 32985
imp 32986 89
imp 31128 787
imp 1976 32988
all 32989
all 32990
imp 32991 89
imp 32987 32992
imp 32993 89
imp 32994 89
all 32995
imp 32996 89
imp 32997 89
all 32998
imp 32999 89
spec 32998 1 3102
imp 1148 32847
imp 659 33002
all 33003
all 33004
imp 33005 89
imp 32833 33006
imp 33007 89
spec 32816 17 3102
mp 32833 3102 3102
= 254 26647
imp 33011 89
all 33012
imp 33013 89
imp 33014 89
imp 26646 33015
imp 33016 89
= 132 26647
imp 33018 89
all 33019
imp 33020 89
imp 33021 89
imp 26646 33022
imp 33023 89
imp 33017 33024
imp 1692 33025
= 254 1109
imp 33027 89
all 33028
imp 33029 89
imp 33030 89
imp 1107 33031
imp 33032 89
imp 32918 33033
imp 1976 33034
all 33035
spec 33036 5 3102
spec 33026 1 33037
mp 659 33038 3102
imp 31698 33017
imp 1692 33040
imp 31128 32918
imp 1976 33042
all 33043
spec 33044 5 3102
spec 33041 1 33045
mp 659 33046 3102
mp 1148 33047 3102
mp 32840 33039 33048
intro 33049
intro 33050
gen 33051
gen 33052
mp 33005 33010 33053
intro 33054
mp 33008 33009 33055
intro 33056
mp 32818 33001 33057
intro 33058
intro 33059
mp 32851 3102 3102
intro 33061
intro 33062
mp 32853 3102 33063
intro 33064
dne 33065
mp 32851 33060 33066
intro 33067
intro 33010
intro 33069
mp 32853 3102 33070
intro 33071
dne 33072
mp 32833 33068 33073
intro 33074
mp 32854 33075 3102
mp 33000 3102 33076
intro 33077
gen 33078
mp 32856 32975 33079
intro 33080
dne 33081
mp 32821 3102 33082
intro 33083
gen 33084
mp 32723 32809 33085
intro 33086
dne 33087
intro 33088
mp 32668 3102 3102
intro 33090
intro 33091
mp 32670 3102 33092
intro 33093
dne 33094
mp 32668 33089 33095
intro 33096
mp 32664 3102 3102
intro 33098
intro 33099
mp 32670 3102 33100
intro 33101
dne 33102
mp 32664 33097 33103
intro 33104
mp 32671 3102 3102
intro 33106
intro 33107
mp 32673 3102 33108
intro 33109
dne 33110
mp 32671 33105 33111
intro 33112
mp 418 3102 3102
intro 33114
intro 33115
mp 32673 3102 33116
intro 33117
dne 33118
mp 418 33113 33119
intro 33120
mp 32674 33121 3102
mp 32717 3102 33122
intro 33123
gen 33124
mp 32676 32693 33125
intro 33126
dne 33127
gen 33128
gen 33129
gen 33130
gen 33131
mp 1133 32661 33132
intro 33133
imp 1116 32847
imp 25376 33135
all 33136
all 33137
imp 33138 89
all 33139
imp 33140 89
imp 745 33141
all 33142
= 25 17
imp 33144 89
all 33145
imp 33146 89
spec 33142 5 3102
spec 97 5 3102
mp 33147 33148 33149
intro 33150
= 174 261
imp 33152 89
all 33153
imp 33154 89
imp 33155 33135
all 33156
all 33157
imp 33158 89
all 33159
imp 33160 89
imp 447 33161
imp 33142 33162
all 33163
= 2 17
imp 33165 89
all 33166
imp 33167 89
imp 2393 1070
all 33169
all 33170
imp 33171 89
all 33172
imp 33173 89
imp 33168 33174
ind 33142
= 0 780
imp 33177 89
all 33178
imp 33179 89
imp 33180 89
imp 769 33181
imp 33182 89
imp 26960 33183
imp 2393 33184
all 33185
all 33186
spec 33172 0 3102
= 281 0
imp 33189 89
all 33190
imp 33191 89
imp 102 19042
imp 33192 33193
spec 19055 0 19056
spec 33194 5 33195
mp 2393 33196 3102
spec 102 5 3102
mp 33168 33197 33198
mp 25410 25411 33199
intro 33200
dne 33201
intro 33202
intro 33203
gen 33204
gen 33205
mp 33187 33188 33206
intro 33207
intro 33208
mp 33175 33176 33209
mp 745 3102 3102
= 174 255
imp 33212 89
all 33213
imp 33214 89
imp 1148 979
imp 33215 33216
all 33217
all 33218
imp 33219 89
all 33220
imp 33221 89
imp 26654 89
all 33223
imp 1116 89
all 33225
imp 33226 89
= 270 780
imp 33228 89
all 33229
imp 33230 89
imp 33231 89
imp 769 33232
imp 33233 89
imp 33234 89
all 33235
imp 33236 89
all 33237
spec 797 254 3102
spec 33238 132 33239
spec 33227 5 33240
imp 30019 32925
imp 2448 33242
all 33243
all 33244
imp 33245 89
all 33246
imp 33247 89
* 261 254
s 33249
= 174 33250
imp 33251 89
all 33252
imp 33253 89
* 1 33250
+ 33255 17
= 5 33256
imp 33257 89
all 33258
imp 33259 89
imp 33260 89
imp 33254 33261
imp 33262 89
imp 33033 32925
imp 1101 33264
all 33265
all 33266
imp 33267 89
imp 33263 33268
imp 33269 89
imp 33270 89
all 33271
= 59 282
imp 33273 89
all 33274
imp 33275 89
imp 32727 33276
imp 418 33277
all 33278
= 174 284
imp 33280 89
all 33281
imp 33282 89
+ 290 17
= 5 33284
imp 33285 89
all 33286
imp 33287 89
imp 33288 89
imp 33283 33289
imp 33290 89
= 282 1141
imp 33292 89
all 33293
imp 33294 89
imp 33295 89
imp 1139 33296
imp 33297 89
= 117 1141
imp 33299 89
all 33300
imp 33301 89
imp 33302 89
imp 1139 33303
imp 33304 89
imp 33298 33305
imp 659 33306
all 33307
all 33308
imp 33309 89
imp 33291 33310
imp 33311 89
imp 33312 89
all 33313
imp 33314 89
imp 32727 33315
imp 33279 33316
imp 655 33317
= 59 289
imp 33319 89
all 33320
imp 33321 89
imp 745 33322
imp 418 33323
all 33324
= 5 32491
imp 33326 89
all 33327
imp 33328 89
imp 33329 89
imp 32490 33330
imp 33331 89
= 289 30012
imp 33333 89
all 33334
imp 33335 89
imp 33336 89
imp 30010 33337
imp 33338 89
= 117 30012
imp 33340 89
all 33341
imp 33342 89
imp 33343 89
imp 30010 33344
imp 33345 89
imp 33339 33346
imp 957 33347
all 33348
all 33349
imp 33350 89
imp 33332 33351
imp 33352 89
imp 33353 89
all 33354
imp 33355 89
imp 32863 33356
imp 33325 33357
imp 13541 33358
all 33359
= 263 965
imp 33361 89
all 33362
imp 33363 89
imp 33364 89
imp 963 33365
imp 33366 89
imp 33367 979
imp 957 33368
all 33369
all 33370
imp 33371 89
imp 953 33372
imp 33373 89
imp 33374 89
all 33375
imp 33376 89
imp 745 33377
imp 946 33378
imp 468 33379
all 33380
all 33381
spec 995 5 3102
spec 33382 117 33383
spec 33360 17 33384
spec 33318 1 33385
mp 818 33386 3102
= 8 289
imp 33388 89
all 33389
imp 33390 89
imp 33391 33276
imp 418 33392
spec 33393 1 3102
mp 418 33394 3102
= 133 282
imp 33396 89
all 33397
imp 33398 89
= 25 254
imp 33400 89
all 33401
imp 33402 89
imp 25536 113
imp 33403 33404
spec 130 1 3102
spec 129 117 33406
spec 33405 254 33407
mp 822 33408 3102
mp 33399 33409 3102
mp 32863 33395 33410
intro 33411
intro 33412
gen 33413
mp 829 33387 33414
= 7258 132
imp 33416 89
all 33417
imp 33418 89
= 25 263
imp 33420 89
all 33421
imp 33422 89
imp 19038 113
imp 33423 33424
spec 129 282 33406
spec 33425 117 33426
* 261 289
s 33428
= 7 33429
imp 33430 89
all 33431
imp 33432 89
* 1 33429
+ 33434 5
= 263 33435
imp 33436 89
all 33437
imp 33438 89
imp 33439 89
imp 33433 33440
imp 33441 89
= 8 263
imp 33443 89
all 33444
imp 33445 89
imp 33442 33446
= 8 270
imp 33448 89
all 33449
imp 33450 89
imp 1148 33451
all 33452
= 8 1988
imp 33454 89
all 33455
imp 33456 89
imp 32479 33457
all 33458
all 33459
spec 1000 282 3102
spec 33460 254 33461
spec 33453 17 33462
spec 33447 1 33463
mp 26654 33464 3102
mp 33391 33427 33465
mp 33419 33466 3102
mp 822 33415 33467
imp 31128 33305
imp 18974 33469
all 33470
all 33471
imp 33472 89
all 33473
imp 33474 89
spec 33473 1 3102
= 5 254
imp 33477 89
= 282 32592
imp 33479 89
all 33480
imp 33481 89
imp 33482 89
imp 32591 33483
imp 33484 89
= 132 32592
imp 33486 89
all 33487
imp 33488 89
imp 33489 89
imp 32591 33490
imp 33491 89
imp 33485 33492
imp 19592 33493
= 254 30012
imp 33495 89
all 33496
imp 33497 89
imp 33498 89
imp 30010 33499
imp 33500 89
imp 33339 33501
imp 1298 33502
all 33503
spec 33504 5 3102
spec 33494 1 33505
mp 1101 33506 3102
* 280 1988
s 33508
= 7 33509
imp 33510 89
all 33511
imp 33512 89
* 1 33509
+ 33514 5
= 344 33515
imp 33516 89
all 33517
imp 33518 89
imp 33519 89
imp 33513 33520
imp 33521 89
imp 33522 33485
imp 19592 33523
imp 31166 33339
imp 1298 33525
all 33526
spec 33527 5 3102
spec 33524 1 33528
mp 1101 33529 3102
mp 30019 33530 3102
mp 33033 33507 33531
intro 33532
= 25 282
imp 33534 89
all 33535
imp 33536 89
imp 615 19042
imp 126 33538
spec 215 5 3102
spec 33539 254 33540
= 281 6
imp 33542 89
all 33543
imp 33544 89
imp 33545 126
spec 733 5 3102
spec 33546 254 33547
mp 2448 33548 3102
mp 33537 33541 33549
mp 33478 33550 3102
mp 1101 33533 33551
mp 32925 3102 33552
intro 33553
* 6 263
s 33555
= 174 33556
imp 33557 89
all 33558
imp 33559 89
* 1 33556
+ 33561 17
= 132 33562
imp 33563 89
all 33564
imp 33565 89
imp 33566 89
imp 33560 33567
imp 33568 89
subst 488 5 254 3102 3759
= 132 31969
imp 33571 89
all 33572
imp 33573 89
imp 33574 89
imp 31968 33575
imp 33576 89
imp 32141 19132
imp 27627 33578
= 174 27709
imp 33580 89
all 33581
imp 33582 89
+ 27714 17
= 330 33584
imp 33585 89
all 33586
imp 33587 89
imp 33588 89
imp 33583 33589
imp 33590 89
= 7 27709
imp 33592 89
all 33593
imp 33594 89
+ 27714 5
= 330 33596
imp 33597 89
all 33598
imp 33599 89
imp 33600 89
imp 33595 33601
imp 33602 89
imp 33603 109
imp 33591 33604
all 33605
* 280 330
s 33607
= 174 33608
imp 33609 89
all 33610
imp 33611 89
* 1 33608
+ 33613 17
= 348 33614
imp 33615 89
all 33616
imp 33617 89
imp 33618 89
imp 33612 33619
imp 33620 89
= 7 33608
imp 33622 89
all 33623
imp 33624 89
+ 33613 5
= 348 33626
imp 33627 89
all 33628
imp 33629 89
imp 33630 89
imp 33625 33631
imp 33632 89
imp 33633 109
imp 33621 33634
all 33635
all 33636
= 1174 912
imp 33638 89
all 33639
imp 33640 89
imp 33641 89
imp 910 33642
imp 33643 89
= 1174 1036
imp 33645 89
all 33646
imp 33647 89
imp 33648 89
imp 1035 33649
imp 33650 89
imp 33651 109
imp 33644 33652
all 33653
all 33654
all 33655
spec 1049 270 3102
spec 33656 263 33657
spec 33637 254 33658
spec 33606 117 33659
spec 33579 1 33660
mp 27531 33661 3102
mp 31186 33662 3102
subst 33577 117 1 33663 3102
intro 33664
* 6 1988
s 33666
= 174 33667
imp 33668 89
all 33669
imp 33670 89
* 1 33667
+ 33672 17
= 344 33673
imp 33674 89
all 33675
imp 33676 89
imp 33677 89
imp 33671 33678
imp 33679 89
subst 22205 254 5 33570 18645
subst 33680 5 254 33681 3102
mp 31186 33665 33682
subst 33569 254 5 33570 33683
mp 32925 3102 33684
intro 33685
mp 33478 33554 33686
intro 33687
dne 33688
intro 33689
intro 33690
gen 33691
gen 33692
mp 33245 33476 33693
intro 33694
intro 33695
mp 33267 3102 3102
intro 33697
intro 33698
mp 33269 3102 33699
intro 33700
dne 33701
mp 33267 33696 33702
intro 33703
mp 33263 3102 3102
intro 33705
intro 33706
mp 33269 3102 33707
intro 33708
dne 33709
mp 33263 33704 33710
intro 33711
mp 33270 33712 3102
mp 33475 3102 33713
intro 33714
gen 33715
mp 33272 33468 33716
intro 33717
dne 33718
mp 33248 3102 33719
intro 33720
gen 33721
mp 33224 33241 33722
intro 33723
dne 33724
mp 33222 3102 33725
intro 33726
gen 33727
mp 33140 33211 33728
intro 33729
dne 33730
intro 33731
imp 191 113
imp 25464 33733
spec 129 198 33406
spec 33734 17 33735
spec 107 1 3102
mp 107 33736 33737
mp 447 33738 3102
mp 745 33732 33739
intro 33740
intro 33741
gen 33742
mp 33164 33210 33743
mp 33143 33151 33744
intro 33745
intro 33746
intro 33747
gen 33748
gen 33749
gen 33750
gen 33751
mp 1083 33134 33752
intro 33753
+ 920 5
= 33755 254
imp 33756 89
all 33757
imp 33758 89
imp 33759 89
imp 1035 33760
imp 33761 89
+ 920 17
= 33763 254
imp 33764 89
all 33765
imp 33766 89
imp 33767 89
imp 910 33768
imp 33769 89
= 281 33250
imp 33771 89
all 33772
imp 33773 89
* 33250 1
+ 33775 117
= 33776 282
imp 33777 89
all 33778
imp 33779 89
imp 33780 89
imp 33774 33781
imp 33782 89
= 7 33250
imp 33784 89
all 33785
imp 33786 89
+ 33775 5
= 33788 282
imp 33789 89
all 33790
imp 33791 89
imp 33792 89
imp 33787 33793
imp 33794 89
imp 33795 614
imp 33783 33796
* 284 1
+ 33798 17
= 33799 289
imp 33800 89
all 33801
imp 33802 89
imp 33803 89
imp 33283 33804
imp 33805 89
= 7 284
imp 33807 89
all 33808
imp 33809 89
+ 33798 5
= 33811 289
imp 33812 89
all 33813
imp 33814 89
imp 33815 89
imp 33810 33816
imp 33817 89
imp 33818 109
imp 33806 33819
all 33820
= 1006 263
imp 33822 89
all 33823
imp 33824 89
imp 33825 89
imp 1005 33826
imp 33827 89
= 431 263
imp 33829 89
all 33830
imp 33831 89
imp 33832 89
imp 429 33833
imp 33834 89
imp 33835 109
imp 33828 33836
all 33837
all 33838
spec 1025 132 3102
spec 33839 764 33840
spec 33821 5 33841
spec 33797 1 33842
+ 33255 5
= 282 33844
imp 33845 89
all 33846
imp 33847 89
imp 33848 89
imp 33787 33849
imp 33850 89
imp 33851 33795
* 959 1
+ 33853 5
= 33854 289
imp 33855 89
all 33856
imp 33857 89
imp 33858 89
imp 963 33859
imp 33860 89
imp 972 33861
all 33862
= 263 780
imp 33864 89
all 33865
imp 33866 89
imp 33867 89
imp 769 33868
imp 33869 89
= 771 263
imp 33871 89
all 33872
imp 33873 89
imp 33874 89
imp 769 33875
imp 33876 89
imp 33870 33877
all 33878
all 33879
spec 1030 132 3102
spec 33880 117 33881
spec 33863 17 33882
spec 33852 5 33883
mp 919 33884 3102
mp 33770 33843 33885
spec 33852 1 33883
mp 1043 33887 3102
mp 33762 33886 33888
intro 33889
intro 33890
gen 33891
gen 33892
gen 33893
gen 33894
gen 33895
mp 1050 33754 33896
intro 33897
mp 769 3102 3102
intro 33899
intro 33900
mp 786 3102 33901
intro 33902
dne 33903
mp 769 3102 33904
mp 784 3102 3102
intro 33906
intro 33907
mp 786 3102 33908
intro 33909
dne 33910
spec 33765 1 3102
* 878 5
+ 33913 17
= 33914 1
subst 3765 132 780 3102 3782
= 33914 42
= 920 911
spec 66 765 3102
spec 33918 1 33919
refl 771
law 33921
subst 33917 770 779 33920 33922
subst 33915 780 132 33916 33923
mp 772 33912 33924
intro 33925
mp 33767 3102 33926
intro 33927
gen 33928
mp 783 33911 33929
intro 33930
dne 33931
mp 775 33905 33932
intro 33933
intro 33934
gen 33935
gen 33936
gen 33937
gen 33938
mp 1031 33898 33939
intro 33940
imp 584 89
all 33942
= 117 17
+ 579 17
= 580 33945
= 9288 13353
= 132 117
imp 33947 33948
= 13383 13
imp 33950 22206
all 33951
spec 46 117 3102
spec 33952 17 33953
spec 33949 579 33954
+ 18815 132
= 33956 1
* 255 1
+ 33958 117
+ 18815 117
= 33959 33960
= 281 255
imp 33962 89
all 33963
imp 33964 89
= 262 1346
imp 33966 89
all 33967
imp 33968 89
+ 2515 117
= 33970 282
+ 33958 132
= 33972 282
imp 33973 209
imp 33971 33974
imp 33969 33975
= 256 1254
imp 33977 89
all 33978
imp 33979 89
+ 2573 132
= 33981 289
* 1346 1
+ 33983 254
= 33984 289
imp 33985 209
imp 33982 33986
imp 33980 33987
all 33988
= 1347 1236
imp 33990 89
all 33991
imp 33992 89
+ 1488 254
= 33994 263
* 1254 1
+ 33996 17
= 33997 263
imp 33998 209
imp 33995 33999
imp 33993 34000
all 34001
all 34002
= 262 1238
imp 34004 89
all 34005
imp 34006 89
+ 2865 117
= 34008 270
* 1236 1
+ 34010 17
= 34011 270
imp 34012 209
imp 34009 34013
imp 34007 34014
all 34015
all 34016
all 34017
= 580 1988
= 583 1988
imp 34020 209
imp 34019 34021
imp 578 34022
all 34023
all 34024
all 34025
all 34026
spec 592 254 3102
spec 34027 132 34028
spec 34018 17 34029
spec 34003 117 34030
spec 33989 1 34031
spec 33976 5 34032
mp 33965 34033 3102
mp 584 34034 3102
mp 581 34035 3102
mp 113 25291 34036
= 256 1346
imp 34038 89
all 34039
imp 34040 89
= 33956 282
= 33959 282
imp 34043 745
imp 34042 34044
imp 34041 34045
= 1347 1254
imp 34047 89
all 34048
imp 34049 89
+ 2573 254
= 34051 289
+ 33983 132
= 34053 289
imp 34054 209
imp 34052 34055
imp 34050 34056
all 34057
= 1255 1236
imp 34059 89
all 34060
imp 34061 89
+ 1488 282
= 34063 263
imp 34064 33999
imp 34062 34065
all 34066
all 34067
spec 34018 117 34029
spec 34068 17 34069
spec 34058 5 34070
spec 34046 1 34071
mp 578 34072 3102
mp 581 34073 3102
mp 584 34074 3102
mp 209 34037 34075
subst 488 5 1 34076 3759
subst 4128 1 5 34077 4136
refl 33945
law 34079
subst 33961 5 1 34078 34080
= 1 33970
refl 583
law 34083
subst 34082 583 254 3102 34084
subst 22396 583 33945 34081 34085
subst 33957 254 33945 34086 3102
mp 33946 33955 34087
mp 33944 3102 34088
intro 34089
gen 34090
mp 33943 3102 34091
intro 34092
dne 34093
mp 37 3102 34094
intro 34095
gen 34096
mp 1009 3102 34097
intro 34098
dne 34099
intro 34100
mp 1017 3102 3102
intro 34102
intro 34103
mp 1019 3102 34104
intro 34105
dne 34106
mp 1017 34101 34107
intro 34108
mp 429 3102 3102
intro 34110
intro 34111
mp 1019 3102 34112
intro 34113
dne 34114
mp 429 34109 34115
intro 34116
mp 1020 34117 3102
intro 34118
mp 1010 3102 3102
intro 34120
intro 34121
mp 1012 3102 34122
intro 34123
dne 34124
mp 1010 34119 34125
intro 34126
mp 1005 3102 3102
intro 34128
intro 34129
mp 1012 3102 34130
intro 34131
dne 34132
mp 1005 34127 34133
intro 34134
mp 1013 34135 3102
intro 34136
intro 34137
gen 34138
gen 34139
gen 34140
gen 34141
mp 1026 33941 34142
intro 34143
+ 5 779
= 34145 132
spec 33401 779 3102
* 5 878
+ 17 34148
= 34149 1
spec 25324 779 26135
subst 34150 780 132 33916 34151
mp 34146 34147 34152
intro 34153
mp 33403 3102 34154
intro 34155
gen 34156
mp 783 33911 34157
intro 34158
dne 34159
intro 34160
gen 34161
gen 34162
gen 34163
gen 34164
mp 1001 34144 34165
intro 34166
* 6 254
s 34168
* 34169 1
* 33250 17
s 34171
= 34170 34172
imp 34173 89
all 34174
imp 34175 89
imp 543 34176
all 34177
imp 34178 89
all 34179
imp 209 826
imp 418 34181
all 34182
* 6 282
s 34184
* 34185 1
* 26629 17
s 34187
= 34186 34188
imp 34189 89
all 34190
imp 34191 89
imp 447 34192
all 34193
imp 34194 89
all 34195
imp 34196 89
imp 34183 34197
imp 818 34198
spec 892 17 3102
spec 34199 5 34200
mp 468 34201 3102
mp 946 34202 3102
+ 33255 117
= 5 34204
imp 34205 89
all 34206
imp 34207 89
imp 34208 89
imp 33774 34209
imp 34210 89
imp 1116 32925
imp 1101 34212
all 34213
all 34214
imp 34215 89
imp 34211 34216
imp 34217 89
imp 34218 89
all 34219
imp 34220 89
s 33913
* 877 254
+ 34223 17
* 34222 34224
+ 254 34225
= 34226 912
imp 34227 89
all 34228
imp 34229 89
imp 34230 89
imp 910 34231
imp 34232 89
* 284 117
s 34234
* 283 289
+ 34236 132
* 34235 34237
+ 289 34238
= 34239 965
imp 34240 89
all 34241
imp 34242 89
imp 34243 89
imp 963 34244
imp 34245 89
imp 972 34246
imp 957 34247
all 34248
all 34249
imp 34250 89
imp 34233 34251
imp 34252 89
s 770
* 764 132
+ 34255 5
* 34254 34256
+ 132 34257
spec 34219 34258 3102
= 25 877
imp 34260 89
all 34261
imp 34262 89
imp 126 33545
spec 180 5 3102
spec 34264 764 34265
= 133 877
imp 34267 89
all 34268
imp 34269 89
= 25 132
imp 34271 89
all 34272
imp 34273 89
= 118 254
imp 34275 89
all 34276
imp 34277 89
imp 25536 126
imp 34278 34279
spec 25477 117 25478
spec 34280 764 34281
mp 34274 34282 3102
+ 2901 1
= 34284 877
imp 34285 89
all 34286
imp 34287 89
= 133 2901
imp 34289 89
all 34290
imp 34291 89
= 7217 2178
imp 34293 89
all 34294
imp 34295 89
+ 2178 1
= 34297 5
imp 34298 89
all 34299
imp 34300 89
imp 34301 25536
imp 34296 34302
= 7254 17
imp 34304 89
all 34305
imp 34306 89
imp 113 31598
imp 34307 34308
all 34309
spec 130 117 3102
spec 34310 223 34311
spec 34303 764 34312
= 117 223
spec 26255 223 26256
= 1 2901
refl 223
law 34317
subst 34316 223 117 9375 34318
mp 34314 34315 34319
mp 34292 34313 34320
= 238 280
imp 34322 89
all 34323
imp 34324 89
= 238 261
imp 34326 89
all 34327
imp 34328 89
= 34297 579
imp 34330 89
all 34331
imp 34332 89
imp 25536 34333
imp 34329 34334
= 238 255
imp 34336 89
all 34337
imp 34338 89
+ 5602 1
= 34340 2515
imp 34341 89
all 34342
imp 34343 89
imp 113 34344
imp 34339 34345
all 34346
= 34340 153
imp 34348 89
all 34349
imp 34350 89
imp 113 34351
imp 468 34352
all 34353
all 34354
spec 162 51 3102
spec 34355 173 34356
spec 34347 117 34357
spec 34335 117 34358
spec 424 17 3102
mp 34325 34359 34360
spec 97 117 3102
mp 25532 34361 34362
mp 34288 34321 34363
mp 34270 34283 34364
mp 34263 34266 34365
mp 910 3102 34366
* 1 34256
+ 34368 132
* 34369 765
+ 34370 5
= 34258 34371
spec 34228 34369 3102
s 920
* 34374 34224
+ 254 34375
* 1 34224
+ 34377 254
* 34378 878
+ 34379 17
= 34376 34380
s 33775
* 33249 282
+ 34383 5
* 34382 34384
+ 282 34385
* 1 34384
+ 34387 282
* 34388 33250
+ 34389 5
= 34386 34390
all 34391
s 33798
* 283 17
+ 34394 5
* 34393 34395
+ 17 34396
* 1 34395
+ 34398 17
* 34399 284
+ 34400 5
= 34397 34401
all 34402
all 34403
spec 905 764 3102
spec 34404 132 34405
spec 34392 5 34406
spec 34381 1 34407
mp 34372 34373 34408
intro 34409
mp 34230 34367 34410
intro 34411
mp 34233 3102 34412
= 33853 34238
imp 34414 89
all 34415
imp 34416 89
* 32454 1
= 34418 5
imp 34419 89
all 34420
imp 34421 89
= 11157 32491
imp 34423 89
all 34424
imp 34425 89
imp 34426 89
imp 32490 34427
imp 34428 89
imp 34422 34429
imp 32498 34430
+ 34383 117
* 34172 34432
= 174 32500
imp 34434 89
all 34435
imp 34436 89
+ 32505 17
= 270 34438
imp 34439 89
all 34440
imp 34441 89
imp 34442 89
imp 34437 34443
imp 34444 89
* 32500 1
= 34446 5
imp 34447 89
all 34448
imp 34449 89
+ 270 5
= 34451 34438
imp 34452 89
all 34453
imp 34454 89
imp 34455 89
imp 34437 34456
imp 34457 89
imp 34450 34458
imp 34445 34459
all 34460
* 31673 1
= 34462 5
imp 34463 89
all 34464
imp 34465 89
= 17364 31679
imp 34467 89
all 34468
imp 34469 89
imp 34470 89
imp 31677 34471
imp 34472 89
imp 34466 34473
imp 31686 34474
all 34475
all 34476
+ 344 5
= 34478 912
imp 34479 89
all 34480
imp 34481 89
imp 34482 89
imp 910 34483
imp 34484 89
imp 924 34485
imp 31709 34486
all 34487
all 34488
all 34489
spec 938 282 3102
spec 34490 254 34491
spec 34477 5 34492
spec 34461 1 34493
spec 34431 34433 34494
mp 972 34495 3102
= 33853 34235
imp 34497 89
all 34498
imp 34499 89
* 31411 132
s 34501
= 34418 34502
imp 34503 89
all 34504
imp 34505 89
* 34502 5
= 34418 34507
imp 34508 89
all 34509
imp 34510 89
imp 34506 34511
= 34446 17
imp 34513 89
all 34514
imp 34515 89
= 34446 69
imp 34517 89
all 34518
imp 34519 89
imp 34516 34520
all 34521
spec 730 34169 3102
spec 34522 34172 34523
spec 34512 34432 34524
= 7 282
imp 34526 89
all 34527
imp 34528 89
* 31986 1
= 34530 34502
imp 34531 89
all 34532
imp 34533 89
imp 34529 34534
spec 34535 5 3102
mp 957 34536 3102
mp 34500 34525 34537
mp 34417 34496 34538
intro 34539
intro 34540
gen 34541
gen 34542
mp 34250 34413 34543
intro 34544
mp 34253 34259 34545
intro 34546
mp 34221 3102 34547
intro 34548
gen 34549
mp 34180 34203 34550
intro 34551
dne 34552
intro 34553
intro 34554
intro 34555
gen 34556
gen 34557
gen 34558
gen 34559
mp 996 34167 34560
intro 34561
mp 910 3102 3102
intro 34563
intro 34564
mp 918 3102 34565
intro 34566
dne 34567
mp 910 3102 34568
mp 916 3102 3102
intro 34570
intro 34571
mp 918 3102 34572
intro 34573
dne 34574
= 13145 34204
imp 34576 89
all 34577
imp 34578 89
= 33775 17
imp 34580 89
all 34581
+ 289 117
+ 290 132
= 34583 34584
imp 34585 89
all 34586
imp 34587 89
* 8 33250
+ 34589 117
= 13145 34590
spec 34586 8 3102
* 18 284
+ 34593 132
= 13353 34594
* 5 33250
+ 34596 117
= 1 289
subst 34598 282 34597 3102 16288
* 17 284
+ 34600 132
+ 34601 1
= 34602 34594
* 284 5
= 1 34604
refl 33775
law 34606
subst 34605 33775 17 3102 34607
subst 463 17 33775 34608 4153
+ 34601 34604
= 34610 1
* 1 20724
* 5 20724
+ 13371 117
+ 34613 34614
+ 5 34615
+ 7583 34616
+ 34612 34617
+ 1 34618
= 1 34594
= 34594 1
+ 34613 13371
+ 5 34622
+ 7583 34623
+ 34612 34624
+ 1 34625
+ 34626 117
* 254 282
* 5 34628
* 17 34628
+ 34630 9106
+ 17 34631
+ 2394 34632
+ 34629 34633
+ 5 34634
+ 34635 132
= 34636 1
+ 34625 117
+ 1 34638
+ 34634 132
+ 5 34640
= 34641 8
= 34640 1
+ 34624 117
+ 34612 34644
+ 34633 132
+ 34629 34646
+ 34629 1
= 34647 34648
= 34646 1
+ 34623 117
+ 7583 34651
+ 34632 132
+ 2394 34653
= 34654 13283
= 34653 1
+ 34622 117
+ 5 34657
+ 34631 132
+ 17 34659
= 34660 25
+ 34631 1
+ 34630 13381
= 34662 34663
* 282 289
* 117 34665
+ 34666 5
+ 34667 1
+ 34666 8
= 34668 34669
all 34670
spec 23 34613 3102
spec 34671 13371 34672
spec 34664 117 34673
refl 34658
law 34675
subst 34661 34657 34615 34674 34676
+ 34632 1
+ 17 34662
= 34678 34679
+ 117 8
= 164 34681
all 34682
spec 23 5 3102
spec 34683 34622 34684
spec 34680 117 34685
subst 34656 34658 34616 34677 34686
refl 34652
law 34688
subst 34655 34651 34616 34687 34689
+ 34633 1
+ 2394 34678
= 34691 34692
spec 13348 34623 13349
spec 34693 117 34694
subst 34650 34652 34617 34690 34695
refl 34645
law 34697
subst 34649 34644 34617 34696 34698
+ 34634 1
+ 34629 34691
= 34700 34701
* 17 34665
+ 34703 5
+ 34704 1
+ 34703 8
= 34705 34706
all 34707
spec 23 34612 3102
spec 34708 34624 34709
spec 34702 117 34710
subst 34643 34645 34618 34699 34711
refl 34639
law 34713
subst 34642 34638 34618 34712 34714
+ 34635 1
+ 5 34700
= 34716 34717
spec 23 1 3102
spec 22 34625 34719
spec 34718 117 34720
subst 34637 34639 34619 34715 34721
= 34594 9288
= 34593 1
+ 20724 254
+ 51 34725
* 13 34726
+ 34628 282
+ 51 34728
* 25379 34729
= 34730 1
+ 34612 7583
+ 1 34732
+ 34733 34623
+ 34629 2394
+ 5 34735
+ 34736 34632
= 34737 1
+ 34732 34623
+ 1 34739
+ 34735 34632
+ 5 34741
= 34742 8
+ 34735 1
+ 34629 13283
= 34744 34745
spec 34708 7583 34709
spec 34746 34623 34747
refl 34740
law 34749
subst 34743 34739 34625 34748 34750
+ 34736 1
+ 5 34744
= 34752 34753
spec 22 34732 34719
spec 34754 34623 34755
subst 34738 34740 34626 34751 34756
* 1 34726
* 5 34726
+ 34758 34759
* 5 34729
* 17 34729
+ 34761 34762
= 34763 1
+ 34733 34759
+ 34736 34762
= 34766 34752
= 34762 1
* 5 51
* 5 34725
+ 34769 34770
* 17 51
* 17 34728
+ 34772 34773
= 34774 1
+ 5 34770
+ 17 34773
= 34777 25
+ 34628 1
* 17 34779
+ 34630 70
= 34780 34781
* 117 8
+ 153 469
= 34783 34784
all 34785
spec 74 5 3102
spec 34786 20724 34787
spec 34782 254 34788
refl 34776
law 34790
subst 34778 34770 34622 34789 34791
+ 1 34773
= 34774 34793
spec 53 5 3102
refl 34771
law 34796
subst 34794 34769 5 34795 34797
subst 34775 34776 34623 34792 34798
* 17 238
+ 34772 70
= 34800 34801
spec 34786 51 34787
spec 34802 34725 34803
subst 34768 34771 34623 34799 34804
refl 34765
law 34806
subst 34767 34759 34623 34805 34807
+ 1 34762
= 34763 34809
= 34761 1
* 1 34725
+ 52 34812
* 5 34728
+ 34769 34814
= 34815 1
+ 1 34812
+ 5 34814
= 34818 8
* 5 34779
+ 34629 59
= 34820 34821
spec 74 1 3102
spec 73 20724 34823
spec 34822 254 34824
refl 34817
law 34826
subst 34819 34812 34732 34825 34827
+ 1 34814
= 34815 34829
spec 53 1 3102
refl 34813
law 34832
subst 34830 52 1 34831 34833
subst 34816 34817 34733 34828 34834
* 5 238
+ 34769 59
= 34836 34837
spec 73 51 34823
spec 34838 34725 34839
subst 34811 34813 34733 34835 34840
refl 34760
law 34842
subst 34810 34758 34733 34841 34843
subst 34764 34765 34734 34808 34844
* 25379 1
+ 59 70
= 34846 34847
spec 80 1 3102
spec 79 5 34849
spec 34848 34726 34850
subst 34731 34760 34734 34845 34851
subst 34731 34734 34626 34757 34852
* 13 33250
* 25379 284
= 34855 34846
= 284 1
+ 34725 51
+ 34728 51
= 34859 1
+ 51 254
+ 20724 34861
+ 34628 238
+ 51 34779
= 34863 34864
+ 34665 8
+ 34665 1
+ 5 34867
= 34866 34868
all 34869
spec 34 20724 3102
spec 34870 51 34871
spec 34865 254 34872
+ 254 51
+ 20724 34874
+ 282 51
+ 34628 34876
= 34877 34779
spec 7517 51 7518
refl 34875
law 34880
subst 34878 34874 34861 34879 34881
+ 34728 1
+ 34628 7254
= 34883 34884
+ 34665 5
+ 34886 1
= 34887 34866
all 34888
spec 23 20724 3102
spec 34889 254 34890
spec 34885 51 34891
subst 34860 34875 34862 34882 34892
subst 34860 34862 34726 34873 34893
s 34725
= 1 34859
+ 34725 0
s 34897
+ 34728 0
s 34899
= 34900 198
add0 34725
law 34902
refl 34898
law 34904
subst 34901 34897 34725 34903 34905
addS 34725 0
law 34907
subst 34860 34898 34895 34906 34908
refl 34858
law 34910
subst 34896 34858 34895 34909 34911
= 284 198
= 283 1
+ 51 132
* 34915 254
* 34861 282
= 34917 1
+ 254 20724
spec 7517 20724 7518
+ 2178 20724
+ 6192 34628
+ 1 34628
= 34922 34923
refl 34921
law 34925
subst 34924 2178 254 7393 34926
* 34861 1
+ 55 1540
= 34928 34929
spec 6983 132 6984
spec 34930 254 34931
subst 34918 34921 34919 34927 34932
subst 34918 34919 34725 34920 34933
= 283 7669
= 255 1
+ 132 51
spec 13384 51 13385
= 1 34874
= 34874 1
s 25798
+ 254 0
s 34942
= 34943 198
add0 132
law 34945
refl 34941
law 34947
subst 34944 25798 132 34946 34948
addS 132 0
law 34950
subst 34940 34941 261 34949 34951
refl 34937
law 34953
subst 34939 34937 261 34952 34954
subst 34936 34937 34915 34938 34955
refl 33249
law 34957
subst 34935 261 34915 34956 34958
subst 34914 34916 34725 34934 34959
refl 33250
law 34961
subst 34913 33249 34725 34960 34962
subst 34857 34895 34858 34912 34963
subst 34857 34858 34726 34894 34964
refl 34854
law 34966
subst 34856 33250 34726 34965 34967
= 34593 290
refl 34589
law 34970
subst 34969 8 13 26136 34971
subst 34724 34854 34727 34968 34972
subst 34724 34727 34626 34853 34973
refl 34590
law 34975
subst 34723 34589 34626 34974 34976
subst 34621 34627 34619 34722 34977
subst 34620 34590 34619 34978 34976
+ 34616 34733
+ 9106 132
+ 34630 34981
+ 17 34982
+ 34983 34736
= 34984 1
+ 7583 34615
+ 34612 34986
+ 1 34987
+ 5 34988
+ 2394 34982
+ 34629 34990
+ 5 34991
+ 17 34992
= 34993 1
+ 5 34987
+ 1 34995
+ 17 34991
+ 5 34997
= 34998 8
= 34997 1
+ 5 34986
+ 34612 35001
+ 17 34990
+ 34629 35003
= 35004 34648
+ 17 13283
+ 2394 25
= 35006 35007
+ 5 118
= 34681 35009
all 35010
spec 34 5 3102
spec 35011 7583 35012
spec 35008 34615 35013
refl 35002
law 35015
subst 35005 35001 34617 35014 35016
+ 17 34648
+ 34629 25
= 35018 35019
spec 35011 34612 35012
spec 35020 34986 35021
subst 35000 35002 34618 35017 35022
refl 34996
law 35024
subst 34999 34995 34618 35023 35025
spec 35011 1 35012
spec 32 34987 35027
subst 34994 34996 34619 35026 35028
+ 34615 34733
+ 5 35030
+ 34982 34736
+ 17 35032
= 35033 25
= 35032 1
+ 7583 34614
+ 34612 35036
+ 1 35037
+ 34613 35038
+ 2394 34981
+ 34629 35040
+ 5 35041
+ 34630 35042
= 35043 1
+ 34613 35037
+ 1 35045
+ 34630 35041
+ 5 35047
= 35048 8
= 35047 1
+ 34613 35036
+ 34612 35051
+ 34630 35040
+ 34629 35053
= 35054 34648
+ 34630 13283
+ 34630 1
+ 2394 35057
= 35056 35058
+ 34666 1
+ 5 35060
= 34669 35061
all 35062
spec 34 34613 3102
spec 35063 7583 35064
spec 35059 34614 35065
refl 35052
law 35067
subst 35055 35051 34986 35066 35068
+ 34630 34648
+ 34629 35057
= 35070 35071
spec 35063 34612 35064
spec 35072 35036 35073
subst 35050 35052 34987 35069 35074
refl 35046
law 35076
subst 35049 35045 34987 35075 35077
+ 34630 8
+ 5 35057
= 35079 35080
spec 35063 1 35064
spec 35081 35037 35082
subst 35044 35046 34988 35078 35083
+ 34614 34733
+ 34613 35085
+ 34981 34736
+ 34630 35087
= 35088 35057
= 35087 1
+ 34612 13281
+ 1 35091
+ 13371 35092
+ 34629 13331
+ 5 35094
+ 9106 35095
= 35096 1
+ 13371 35091
+ 1 35098
+ 9106 35094
+ 5 35100
= 35101 8
= 35100 1
+ 13371 13281
+ 34612 35104
+ 9106 13331
+ 34629 35106
= 35107 34648
+ 9106 13283
+ 2394 13381
= 35109 35110
+ 5 9134
= 13395 35112
all 35113
spec 34 13371 3102
spec 35114 7583 35115
spec 35111 117 35116
refl 35105
law 35118
subst 35108 35104 35036 35117 35119
+ 9106 34648
+ 34629 13381
= 35121 35122
spec 35114 34612 35115
spec 35123 13281 35124
subst 35103 35105 35037 35120 35125
refl 35099
law 35127
subst 35102 35098 35037 35126 35128
+ 9106 8
+ 5 13381
= 35130 35131
spec 35114 1 35115
spec 35132 35091 35133
subst 35097 35099 35038 35129 35134
+ 117 34733
+ 13371 35136
+ 132 34736
+ 9106 35138
= 35139 13381
= 35138 1
+ 117 34732
+ 1 35142
+ 132 34735
+ 5 35144
= 35145 8
= 35144 1
+ 34612 13294
+ 34629 13296
= 35149 34648
refl 35148
law 35151
subst 35150 13294 13281 13299 35152
+ 132 34648
+ 34629 133
= 35154 35155
spec 9258 34612 9259
spec 35156 7583 35157
subst 35147 35148 35091 35153 35158
refl 35143
law 35160
subst 35146 35142 35091 35159 35161
spec 9258 1 9259
spec 13289 34732 35163
subst 35141 35143 35092 35162 35164
refl 35137
law 35166
subst 35140 35136 35092 35165 35167
+ 34981 1
+ 9106 133
= 35169 35170
spec 13397 117 13398
spec 35171 34733 35172
subst 35090 35137 35093 35168 35173
subst 35090 35093 35038 35135 35174
refl 35086
law 35176
subst 35089 35085 35038 35175 35177
+ 34982 1
+ 34630 35169
= 35179 35180
spec 34671 34614 34672
spec 35181 34733 35182
subst 35035 35086 35039 35178 35183
subst 35035 35039 34988 35084 35184
refl 35031
law 35186
subst 35034 35030 34988 35185 35187
+ 34983 1
+ 17 35179
= 35189 35190
spec 34683 34615 34684
spec 35191 34733 35192
subst 34985 35031 34989 35188 35193
subst 34985 34989 34619 35029 35194
+ 34616 33775
+ 34983 34604
= 35197 35189
= 34604 1
* 34726 1
* 34729 5
= 35201 1
* 34725 1
+ 55 35203
* 34728 5
+ 239 35205
= 35206 1
+ 1 35203
+ 5 35205
= 35209 8
= 35205 1
* 20724 1
+ 35212 1540
* 34628 5
+ 35214 2100
= 35215 1
+ 34612 1540
+ 34629 2100
= 35218 34648
refl 35217
law 35220
subst 35219 1540 7583 13318 35221
= 35215 13322
= 35214 1
* 132 7583
* 254 2394
= 35226 1
* 9387 254
* 13371 1
* 5 1540
= 35229 35230
spec 85 132 20783
spec 35231 254 35232
* 517 254
* 1538 282
= 35235 7669
spec 21092 1 21093
refl 35234
law 35238
subst 35236 517 9387 35237 35239
= 1 35235
* 1538 1
* 254 59
= 35242 35243
all 20795
spec 86 132 3102
spec 35245 1 35246
spec 35244 254 35247
subst 35241 35234 35225 35248 35239
subst 35227 35234 35228 35240 35249
subst 35227 35228 34612 35233 35250
* 132 1540
* 254 2100
= 35253 1540
refl 35252
law 35255
subst 35254 1540 7583 13318 35256
* 34628 1
* 254 2102
= 35258 35259
spec 35245 254 35246
spec 35260 1 35261
subst 35224 35252 35225 35257 35262
subst 35224 35225 34612 35251 35263
refl 35213
law 35265
subst 35223 35212 34612 35264 35266
subst 35216 35217 34732 35222 35267
* 34728 1
+ 35258 2102
= 35269 35270
* 34886 1
* 34665 1
+ 35273 59
= 35272 35274
all 35275
spec 80 20724 3102
spec 35276 254 35277
spec 35271 1 35278
subst 35211 35213 34732 35268 35279
refl 35208
law 35281
subst 35210 35203 34732 35280 35282
+ 1 35205
= 35206 35284
refl 35204
law 35286
subst 35285 55 1 16226 35287
subst 35207 35208 34733 35283 35288
* 34729 1
+ 55 35269
= 35290 35291
spec 6983 34725 6984
spec 35292 1 35293
subst 35202 35204 34733 35289 35294
= 34604 64
subst 35296 33250 34726 34965 34607
subst 35199 35200 34733 35295 35297
refl 35196
law 35299
subst 35198 33775 34733 35298 35300
+ 1 34604
= 34610 35302
= 34601 1
= 34601 9288
= 34600 1
= 34600 70
refl 34596
law 35308
subst 35307 33250 34726 34965 35309
subst 35306 34759 34623 34805 35310
refl 34597
law 35312
subst 35305 34596 34623 35311 35313
subst 35304 34651 34616 34687 35314
+ 34597 33775
refl 35316
law 35317
subst 35303 34597 34616 35315 35318
subst 34611 35196 34980 35301 35319
subst 34611 34980 34619 35195 35320
subst 34611 34619 34590 34979 35321
subst 34603 33775 17 34609 35322
subst 34595 34597 282 34599 35323
mp 34591 34592 35324
intro 35325
mp 34588 3102 35326
intro 35327
gen 35328
mp 34582 3102 35329
intro 35330
dne 35331
mp 34579 3102 35332
intro 35333
gen 35334
mp 915 34575 35335
intro 35336
dne 35337
mp 929 34569 35338
intro 35339
intro 35340
intro 35341
gen 35342
gen 35343
gen 35344
gen 35345
gen 35346
mp 939 34562 35347
intro 35348
* 1084 599
+ 117 35350
= 35351 1
* 1 20769
* 1 2086
* 117 117
* 17 35355
* 1 35356
+ 17 2086
+ 5 35358
+ 35357 35359
+ 35354 35360
+ 35353 35361
+ 64 35362
* 5 599
+ 35364 117
* 35365 261
+ 35366 17
= 1 35367
= 35367 1
+ 35357 35358
+ 35354 35370
+ 35353 35371
+ 64 35372
+ 35373 5
* 5 2084
* 5 20713
* 132 132
* 117 35377
* 5 35378
+ 117 20713
+ 35379 35380
+ 35376 35381
+ 35375 35382
+ 20893 35383
+ 35384 17
= 35385 1
+ 35372 5
+ 64 35387
+ 35383 17
+ 20893 35389
+ 20893 1
= 35390 35391
= 35389 1
+ 35371 5
+ 35353 35394
+ 35382 17
+ 35375 35396
+ 35375 1
= 35397 35398
= 35396 1
+ 35370 5
+ 35354 35401
+ 35381 17
+ 35376 35403
+ 35376 1
= 35404 35405
= 35403 1
+ 35358 5
+ 35357 35408
+ 35380 17
+ 35379 35410
+ 35379 1
= 35411 35412
= 35410 1
+ 5 2086
+ 17 35415
+ 117 25
+ 17 118
= 35417 35418
spec 13290 5 13291
spec 35419 2086 35420
+ 2086 5
+ 17 35422
+ 20713 17
+ 117 35424
= 35425 118
spec 20762 5 20763
refl 35423
law 35428
subst 35426 35422 35415 35427 35429
+ 35380 1
+ 117 20760
= 35431 35432
spec 13308 2086 13309
spec 35433 5 35434
subst 35414 35423 35416 35430 35435
subst 35414 35416 35359 35421 35436
refl 35409
law 35438
subst 35413 35408 35359 35437 35439
+ 35381 1
+ 35379 35431
= 35441 35442
* 254 254
* 132 35444
* 17 35445
+ 35446 5
+ 35447 1
+ 35446 8
= 35448 35449
all 35450
spec 23 35357 3102
spec 35451 35358 35452
spec 35443 5 35453
subst 35407 35409 35360 35440 35454
refl 35402
law 35456
subst 35406 35401 35360 35455 35457
+ 35382 1
+ 35376 35441
= 35459 35460
* 17 20724
+ 35462 5
+ 35463 1
+ 35462 8
= 35464 35465
all 35466
spec 23 35354 3102
spec 35467 35370 35468
spec 35461 5 35469
subst 35400 35402 35361 35458 35470
refl 35395
law 35472
subst 35399 35394 35361 35471 35473
+ 35383 1
+ 35375 35459
= 35475 35476
* 17 20711
+ 35478 5
+ 35479 1
+ 35478 8
= 35480 35481
all 35482
spec 23 35353 3102
spec 35483 35371 35484
spec 35477 5 35485
subst 35393 35395 35362 35474 35486
refl 35388
law 35488
subst 35392 35387 35362 35487 35489
+ 35384 1
+ 20893 35475
= 35491 35492
+ 35422 1
+ 2086 8
= 35494 35495
all 35496
spec 23 64 3102
spec 35497 35372 35498
spec 35493 5 35499
subst 35386 35388 35363 35490 35500
= 35367 42
= 35366 1
+ 35354 17
+ 64 35504
+ 51 117
* 35505 35506
+ 35376 117
+ 20893 35508
* 35509 34915
= 35510 1
+ 64 35353
+ 35512 35371
+ 20893 35375
+ 35514 1
+ 20893 35398
= 35515 35516
spec 35497 35353 35498
spec 35517 35371 35518
* 64 35506
* 35504 35506
+ 35520 35521
* 20893 34915
* 35508 34915
+ 35523 35524
= 35525 1
+ 35512 35521
+ 35514 35524
= 35528 35515
= 35524 1
+ 35354 35357
+ 35531 35358
+ 35376 35379
+ 35533 1
+ 35376 35412
= 35534 35535
spec 35467 35357 35468
spec 35536 35358 35537
* 35354 35506
* 17 35506
+ 35539 35540
* 35376 34915
* 117 34915
+ 35542 35543
= 35544 1
+ 35531 35540
+ 35533 35543
= 35547 35534
= 35543 1
+ 34772 2086
* 117 51
+ 35551 20713
= 35552 20761
spec 53 17 3102
refl 35550
law 35555
subst 35553 34772 17 35554 35556
* 117 238
+ 35551 469
= 35558 35559
spec 20864 51 20865
spec 35560 117 35561
subst 35549 35550 35358 35557 35562
refl 35546
law 35564
subst 35548 35540 35358 35563 35565
+ 1 35543
= 35544 35567
= 35542 1
* 35354 51
* 35354 117
+ 35570 35571
* 35376 51
* 35376 132
+ 35573 35574
= 35575 1
+ 35354 35571
+ 35376 35574
= 35578 35405
= 35574 1
* 2086 117
* 1 35581
* 20713 132
* 5 35583
= 35584 59
* 20713 1
* 117 517
= 35586 35587
spec 20848 117 20849
spec 35588 117 35589
refl 35582
law 35591
subst 35585 35581 35356 35590 35592
* 35376 1
* 5 35586
= 35594 35595
spec 85 2086 20783
spec 35596 117 35597
subst 35580 35582 35357 35593 35598
refl 35577
law 35600
subst 35579 35571 35357 35599 35601
+ 1 35574
= 35575 35603
spec 53 35354 3102
refl 35572
law 35606
subst 35604 35570 35354 35605 35607
subst 35576 35577 35531 35602 35608
* 35376 238
+ 35573 35594
= 35610 35611
* 35462 8
* 35462 5
* 35462 1
+ 35614 35615
= 35613 35616
all 35617
spec 74 35354 3102
spec 35618 51 35619
spec 35612 117 35620
subst 35569 35572 35531 35609 35621
refl 35541
law 35623
subst 35568 35539 35531 35622 35624
subst 35545 35546 35532 35566 35625
* 35508 1
+ 35594 469
= 35627 35628
* 35463 1
+ 35615 59
= 35630 35631
all 35632
spec 80 35354 3102
spec 35633 17 35634
spec 35629 35506 35635
subst 35530 35541 35532 35626 35636
subst 35530 35532 35371 35538 35637
refl 35527
law 35639
subst 35529 35521 35371 35638 35640
+ 1 35524
= 35525 35642
= 35523 1
* 64 51
* 64 117
+ 35645 35646
* 20893 51
* 20893 132
+ 35648 35649
= 35650 1
+ 64 35646
+ 20893 35649
= 35653 35391
* 20893 1
* 5 70
= 35655 35656
spec 85 5 20783
spec 35657 117 35658
refl 35652
law 35660
subst 35654 35646 35353 35659 35661
+ 1 35649
= 35650 35663
spec 53 64 3102
refl 35647
law 35666
subst 35664 35645 64 35665 35667
subst 35651 35652 35512 35662 35668
* 20893 238
+ 35648 35655
= 35670 35671
* 2086 8
* 2086 5
+ 35674 20895
= 35673 35675
all 35676
spec 74 64 3102
spec 35677 51 35678
spec 35672 117 35679
subst 35644 35647 35512 35669 35680
refl 35522
law 35682
subst 35643 35520 35512 35681 35683
subst 35526 35527 35513 35641 35684
* 35509 1
+ 35655 35627
= 35686 35687
* 35422 1
+ 20895 59
= 35689 35690
all 35691
spec 80 64 3102
spec 35692 35504 35693
spec 35688 35506 35694
subst 35511 35522 35513 35685 35695
subst 35511 35513 35373 35519 35696
* 35505 280
* 35509 261
= 35699 35686
= 261 1
+ 117 51
spec 9289 51 9290
= 1 34937
= 34937 1
s 25667
= 34941 198
add0 117
law 35708
refl 35706
law 35710
subst 35707 25667 117 35709 35711
addS 117 0
law 35713
subst 35705 35706 280 35712 35714
refl 35702
law 35716
subst 35704 35702 280 35715 35717
subst 35701 35702 35506 35703 35718
refl 35698
law 35720
subst 35700 280 35506 35719 35721
* 1 261
= 35366 35723
= 35365 1
+ 64 35354
+ 35726 17
+ 20893 35376
+ 35728 1
+ 20893 35405
= 35729 35730
spec 35497 35354 35498
spec 35731 17 35732
= 35365 13353
= 35364 1
* 1 35415
* 5 25
+ 20893 59
= 35737 35738
spec 73 5 34823
spec 35739 2086 35740
= 35364 59
= 599 1
= 599 42
refl 895
law 35745
subst 35744 544 2086 21026 35746
subst 35743 35422 35415 35427 35747
refl 898
law 35749
subst 35742 895 35415 35748 35750
subst 35735 35736 35726 35741 35751
refl 899
law 35753
subst 35734 898 35726 35752 35754
subst 35725 35727 35505 35733 35755
refl 900
law 35757
subst 35724 899 35505 35756 35758
subst 35503 35698 35507 35722 35759
subst 35503 35507 35373 35697 35760
refl 901
law 35762
subst 35502 900 35373 35761 35763
subst 35369 35374 35363 35501 35764
subst 35368 901 35363 35765 35763
+ 35357 35415
+ 35354 35767
+ 35353 35768
+ 64 35769
+ 17 35770
+ 17 20713
+ 35379 35772
+ 35376 35773
+ 35375 35774
+ 20893 35775
+ 117 35776
= 35777 1
+ 17 35769
+ 64 35779
+ 117 35775
+ 20893 35781
= 35782 35391
= 35781 1
+ 17 35768
+ 35353 35785
+ 117 35774
+ 35375 35787
= 35788 35398
= 35787 1
+ 17 35767
+ 35354 35791
+ 117 35773
+ 35376 35793
= 35794 35405
= 35793 1
+ 35357 35416
+ 117 35772
+ 35379 35798
= 35799 35412
refl 35797
law 35801
subst 35800 35416 35359 35421 35802
+ 117 35412
+ 35379 118
= 35804 35805
spec 13290 35357 13291
spec 35806 35415 35807
subst 35796 35797 35360 35803 35808
refl 35792
law 35810
subst 35795 35791 35360 35809 35811
+ 117 35405
+ 35376 118
= 35813 35814
spec 13290 35354 13291
spec 35815 35767 35816
subst 35790 35792 35361 35812 35817
refl 35786
law 35819
subst 35789 35785 35361 35818 35820
+ 117 35398
+ 35375 118
= 35822 35823
spec 13290 35353 13291
spec 35824 35768 35825
subst 35784 35786 35362 35821 35826
refl 35780
law 35828
subst 35783 35779 35362 35827 35829
+ 117 35391
+ 20893 118
= 35831 35832
spec 13290 64 13291
spec 35833 35769 35834
subst 35778 35780 35363 35830 35835
= 35351 118
= 35350 1
+ 1 2542
+ 51 35839
* 35840 35415
* 5 132
+ 5 35842
+ 51 35843
* 35844 35772
= 35845 1
+ 35353 35531
+ 64 35847
+ 35415 35848
+ 35375 35533
+ 20893 35850
+ 35772 35851
= 35852 1
+ 35357 2086
+ 35354 35854
+ 35353 35855
+ 64 35856
+ 5 35857
+ 35379 20713
+ 35376 35859
+ 35375 35860
+ 20893 35861
+ 17 35862
= 35863 1
+ 5 35856
+ 64 35865
+ 17 35861
+ 20893 35867
= 35868 35391
= 35867 1
+ 5 35855
+ 35353 35871
+ 17 35860
+ 35375 35873
= 35874 35398
= 35873 1
+ 5 35854
+ 35354 35877
+ 17 35859
+ 35376 35879
= 35880 35405
+ 17 35412
+ 35379 25
= 35882 35883
spec 35011 35357 35012
spec 35884 2086 35885
refl 35878
law 35887
subst 35881 35877 35767 35886 35888
+ 17 35405
+ 35376 25
= 35890 35891
spec 35011 35354 35012
spec 35892 35854 35893
subst 35876 35878 35768 35889 35894
refl 35872
law 35896
subst 35875 35871 35768 35895 35897
+ 17 35398
+ 35375 25
= 35899 35900
spec 35011 35353 35012
spec 35901 35855 35902
subst 35870 35872 35769 35898 35903
refl 35866
law 35905
subst 35869 35865 35769 35904 35906
+ 17 35391
+ 20893 25
= 35908 35909
spec 35011 64 35012
spec 35910 35856 35911
subst 35864 35866 35770 35907 35912
+ 2086 35848
+ 5 35914
+ 20713 35851
+ 17 35916
= 35917 25
= 35916 1
+ 2086 35847
+ 64 35920
+ 20713 35850
+ 20893 35922
= 35923 35391
= 35922 1
+ 2086 35531
+ 35353 35926
+ 20713 35533
+ 35375 35928
= 35929 35398
= 35928 1
+ 2086 35357
+ 35354 35932
+ 20713 35379
+ 35376 35934
= 35935 35405
spec 20762 35357 20763
refl 35933
law 35938
subst 35936 35932 35854 35937 35939
+ 20713 35405
+ 35376 20760
= 35941 35942
+ 20724 8
+ 20724 1
+ 5 35945
= 35944 35946
all 35947
spec 34 2086 3102
spec 35948 35354 35949
spec 35943 35357 35950
subst 35931 35933 35855 35940 35951
refl 35927
law 35953
subst 35930 35926 35855 35952 35954
+ 20713 35398
+ 35375 20760
= 35956 35957
spec 35948 35353 35949
spec 35958 35531 35959
subst 35925 35927 35856 35955 35960
refl 35921
law 35962
subst 35924 35920 35856 35961 35963
+ 20713 35391
+ 20893 20760
= 35965 35966
spec 35948 64 35949
spec 35967 35847 35968
subst 35919 35921 35857 35964 35969
refl 35915
law 35971
subst 35918 35914 35857 35970 35972
+ 35772 1
+ 17 20760
= 35974 35975
spec 34683 2086 34684
spec 35976 35848 35977
subst 35853 35915 35858 35973 35978
subst 35853 35858 35770 35913 35979
* 51 35415
* 35839 35415
+ 35981 35982
* 51 35772
* 35843 35772
+ 35984 35985
= 35986 1
+ 35415 35982
+ 35772 35985
= 35989 35974
= 35985 1
+ 35353 35357
+ 35726 35992
+ 35375 35379
+ 35728 35994
= 35995 1
+ 35354 35992
+ 64 35997
+ 35376 35994
+ 20893 35999
= 36000 35391
+ 35376 35398
+ 35375 35405
= 36002 36003
+ 35462 1
+ 5 36005
= 35465 36006
all 36007
spec 34 35354 3102
spec 36008 35353 36009
spec 36004 35357 36010
refl 35998
law 36012
subst 36001 35997 35847 36011 36013
spec 35731 35992 35732
subst 35996 35998 35848 36014 36015
* 2542 35415
+ 35736 36017
* 5 35772
* 35842 35772
+ 36019 36020
= 36021 1
+ 35726 36017
+ 35728 36020
= 36024 35729
= 36020 1
* 2542 5
* 2542 2086
+ 36027 36028
* 35842 17
* 35842 20713
+ 36030 36031
= 36032 1
+ 35353 36028
+ 35375 36031
= 36035 35398
= 36031 1
* 117 2086
* 1 36038
* 132 20713
* 5 36040
= 36041 59
= 36040 1
* 544 117
* 598 132
= 36045 9387
refl 36044
law 36047
subst 36046 544 2086 21026 36048
= 1 36045
* 598 1
* 132 469
= 36051 36052
all 35244
spec 86 117 3102
spec 36054 17 36055
spec 36053 117 36056
subst 36050 36044 36038 36057 36048
subst 36043 36044 35581 36049 36058
subst 36043 35581 35356 35590 36059
refl 36039
law 36061
subst 36042 36038 35356 36060 36062
* 35842 1
* 5 517
= 36064 36065
spec 85 117 20783
spec 36066 2086 36067
subst 36037 36039 35357 36063 36068
refl 36034
law 36070
subst 36036 36028 35357 36069 36071
+ 1 36031
= 36032 36073
= 36030 1
* 1 153
* 5 151
= 36077 59
spec 21024 5 21025
refl 36076
law 36080
subst 36078 153 20769 36079 36081
spec 36066 5 36067
subst 36075 36076 35353 36082 36083
refl 36029
law 36085
subst 36074 36027 35353 36084 36086
subst 36033 36034 35992 36072 36087
* 35842 25
+ 36030 36064
= 36089 36090
* 20672 8
* 20672 5
* 20672 1
+ 36093 36094
= 36092 36095
all 36096
spec 74 2542 3102
spec 36097 5 36098
spec 36091 2086 36099
subst 36026 36029 35992 36088 36100
refl 36023
law 36102
subst 36025 36017 35992 36101 36103
+ 1 36020
= 36021 36105
refl 36018
law 36107
subst 36106 35736 35726 35741 36108
subst 36022 36023 35993 36104 36109
* 35843 1
+ 59 36064
= 36111 36112
spec 79 2542 34849
spec 36113 35415 36114
subst 35991 36018 35993 36110 36115
subst 35991 35993 35848 36016 36116
refl 35988
law 36118
subst 35990 35982 35848 36117 36119
+ 1 35985
= 35986 36121
= 35984 1
* 51 2086
+ 239 36124
* 51 20713
+ 5602 36126
= 36127 1
+ 5 36124
+ 17 36126
= 36130 25
spec 56 2086 3102
refl 36129
law 36133
subst 36131 36124 2086 36132 36134
+ 1 36126
= 36127 36136
refl 36125
law 36138
subst 36137 239 5 18630 36139
subst 36128 36129 35415 36135 36140
* 51 25
+ 5602 55
= 36142 36143
spec 7053 5 7054
spec 36144 2086 36145
subst 36123 36125 35415 36141 36146
refl 35983
law 36148
subst 36122 35981 35415 36147 36149
subst 35987 35988 35849 36120 36150
* 35844 1
+ 55 36111
= 36152 36153
spec 6983 35839 6984
spec 36154 35415 36155
subst 35846 35983 35849 36151 36156
subst 35846 35849 35770 35980 36157
* 35840 895
* 35844 599
= 36160 36152
refl 36159
law 36162
subst 36161 895 35415 35748 36163
* 1 599
= 35350 36165
= 1084 1
+ 35839 51
+ 35843 51
= 36169 1
+ 51 2542
+ 1 36171
+ 5 238
= 36173 6909
spec 34 1 3102
spec 33 51 36175
spec 36174 2542 36176
+ 2542 51
+ 1 36178
+ 35842 51
+ 5 36180
= 36181 8
+ 35842 1
+ 1 35842
= 36183 36184
spec 15 2542 3102
spec 36185 51 36186
refl 36179
law 36188
subst 36182 36178 36171 36187 36189
+ 35843 1
+ 5 36183
= 36191 36192
spec 22 2542 34719
spec 36193 51 36194
subst 36170 36179 36172 36190 36195
subst 36170 36172 35840 36177 36196
s 35839
= 1 36169
+ 35839 0
s 36200
+ 35843 0
s 36202
= 36203 198
add0 35839
law 36205
refl 36201
law 36207
subst 36204 36200 35839 36206 36208
addS 35839 0
law 36210
subst 36170 36201 36198 36209 36211
refl 36168
law 36213
subst 36199 36168 36198 36212 36214
= 1084 198
= 579 1
* 35506 1
* 34915 5
= 36219 1
+ 55 469
+ 239 515
= 36222 1
+ 1 469
+ 5 515
= 36225 8
refl 36224
law 36227
subst 36226 469 2542 26078 36228
+ 1 515
= 36222 36230
refl 36221
law 36232
subst 36231 55 1 16226 36233
subst 36223 36224 35839 36229 36234
* 34915 1
+ 55 517
= 36236 36237
spec 6983 117 6984
spec 36238 1 36239
subst 36220 36221 35839 36235 36240
= 579 64
refl 430
law 36243
subst 36242 280 35506 35719 36244
subst 36217 36218 35839 36241 36245
refl 894
law 36247
subst 36216 430 35839 36246 36248
subst 36167 36198 36168 36215 36249
subst 36167 36168 35840 36197 36250
refl 896
law 36252
subst 36166 894 35840 36251 36253
subst 35838 36159 35841 36164 36254
subst 35838 35841 35770 36158 36255
refl 897
law 36257
subst 35837 896 35770 36256 36258
subst 35352 35771 35363 35836 36259
subst 35352 35363 901 35766 36260
gen 36261
gen 36262
gen 36263
gen 36264
mp 906 35349 36265
intro 36266
imp 447 34176
all 36268
imp 36269 89
all 36270
imp 36271 89
imp 209 36272
all 36273
spec 36273 1 3102
spec 97 1 3102
mp 97 36275 36276
intro 36277
imp 429 34176
all 36279
imp 36280 89
all 36281
imp 36282 89
imp 497 36283
imp 36273 36284
all 36285
= 7 0
imp 36287 89
all 36288
imp 36289 89
imp 36290 884
all 36291
imp 36292 89
all 36293
imp 36294 89
imp 102 36295
ind 36273
* 6 117
s 36298
* 36299 1
* 765 0
s 36301
= 36300 36302
imp 36303 89
all 36304
imp 36305 89
imp 36290 36306
all 36307
spec 36293 0 3102
spec 186 1 3102
imp 102 191
imp 2393 36311
spec 25386 0 25387
spec 36312 1 36313
mp 36290 36314 3102
mp 102 36315 26483
mp 185 36310 36316
intro 36317
dne 36318
intro 36319
gen 36320
mp 36308 36309 36321
intro 36322
intro 36323
mp 36296 36297 36324
spec 33734 5 33735
mp 107 36326 33737
mp 497 36327 3102
mp 209 3102 36328
= 7 261
imp 36330 89
all 36331
imp 36332 89
* 284 17
s 36334
= 34186 36335
imp 36336 89
all 36337
imp 36338 89
imp 36333 36339
all 36340
imp 36341 89
all 36342
imp 36343 89
* 838 5
= 36345 34382
imp 36346 89
all 36347
imp 36348 89
imp 36349 89
all 36350
* 959 5
= 36352 34393
imp 36353 89
all 36354
imp 36355 89
imp 36356 89
all 36357
imp 36358 89
imp 543 36359
imp 25532 36360
imp 33279 36361
imp 655 36362
imp 32863 33322
imp 418 36364
all 36365
* 1103 5
s 34418
= 36367 36368
imp 36369 89
all 36370
imp 36371 89
imp 36372 89
all 36373
imp 36374 89
imp 497 36375
imp 33403 36376
imp 36366 36377
imp 13541 36378
all 36379
= 59 263
imp 36381 89
all 36382
imp 36383 89
imp 822 36384
imp 418 36385
all 36386
* 1135 5
* 32574 1
s 36389
= 36388 36390
imp 36391 89
all 36392
imp 36393 89
imp 36394 89
all 36395
imp 36396 89
imp 497 36397
imp 833 36398
imp 36387 36399
imp 13607 36400
all 36401
all 36402
spec 854 117 3102
spec 36403 17 36404
spec 36380 17 36405
spec 36363 5 36406
mp 818 36407 3102
mp 829 36408 3102
mp 25528 36409 25572
mp 1156 36410 3102
= 7 255
imp 36412 89
all 36413
imp 36414 89
* 31411 17
s 36416
= 34530 36417
imp 36418 89
all 36419
imp 36420 89
imp 36415 36421
all 36422
imp 36423 89
all 36424
imp 36425 89
= 7 1346
imp 36427 89
all 36428
imp 36429 89
* 33556 1
* 31951 17
s 36432
= 36431 36433
imp 36434 89
all 36435
imp 36436 89
imp 36430 36437
all 36438
imp 36439 89
all 36440
imp 36441 89
* 132 36417
+ 36443 17
* 31411 36444
s 36445
= 34530 36446
imp 36447 89
all 36448
imp 36449 89
imp 36415 36450
all 36451
* 17 34382
+ 36453 1
spec 36440 36454 3102
* 1135 1
= 36456 5
imp 36457 89
all 36458
imp 36459 89
s 34604
* 34235 36461
* 117 36461
+ 36463 5
* 284 36464
s 36465
= 1 36446
* 31411 1
s 36468
* 132 36469
+ 36470 1
* 31411 36471
s 36472
* 34502 36469
= 36473 36474
* 31951 1
s 36476
* 5 36477
+ 36478 1
* 31951 36479
s 36480
* 31951 5
s 36482
* 36483 36477
= 36481 36484
all 36485
spec 865 284 3102
spec 36486 117 36487
spec 36475 5 36488
refl 36466
law 36490
subst 36467 36466 36462 36489 36491
imp 3800 89
* 34502 36417
= 34530 36494
imp 36495 89
all 36496
imp 36497 89
* 31951 254
s 36499
= 36456 36500
imp 36501 89
all 36502
imp 36503 89
* 36500 5
= 36456 36505
imp 36506 89
all 36507
imp 36508 89
imp 36504 36509
= 34462 17
imp 36511 89
all 36512
imp 36513 89
= 34462 69
imp 36515 89
all 36516
imp 36517 89
imp 36514 36518
all 36519
* 198 282
s 36521
spec 730 36522 3102
spec 36520 34235 36523
spec 36510 36461 36524
= 36431 36500
imp 36526 89
all 36527
imp 36528 89
imp 34529 36529
spec 36530 1 3102
spec 215 1 3102
spec 214 132 36532
spec 733 1 3102
spec 732 132 36534
mp 36415 36535 3102
mp 32727 36533 36536
mp 36493 36537 3102
mp 607 36531 36538
mp 34534 36525 36539
mp 36498 3102 36540
intro 36541
* 31951 117
s 36543
* 36500 36544
= 36431 36545
imp 36546 89
all 36547
imp 36548 89
subst 4128 1 132 3102 4136
* 1346 263
s 36551
* 36552 1
= 36553 5
imp 36554 89
all 36555
imp 36556 89
* 36461 34235
= 1 36494
* 34502 1
* 1 34502
= 36560 36561
spec 66 34235 3102
spec 36562 36461 36563
refl 36462
law 36565
subst 36559 36462 36558 36564 36566
* 32544 1
= 36568 36417
imp 36569 89
all 36570
imp 36571 89
= 36553 36544
imp 36573 89
all 36574
imp 36575 89
* 36544 5
= 36553 36577
imp 36578 89
all 36579
imp 36580 89
imp 36576 36581
* 1254 270
s 36583
* 36584 1
= 36585 17
imp 36586 89
all 36587
imp 36588 89
= 36585 69
imp 36590 89
all 36591
imp 36592 89
imp 36589 36593
all 36594
spec 730 32515 3102
spec 36595 36461 36596
spec 36582 34235 36597
* 32515 17
= 36599 36461
spec 36570 17 3102
mp 36600 36601 3102
intro 36602
mp 36572 36598 36603
subst 36557 36558 36462 36567 36604
subst 36549 132 1 36550 36605
mp 36498 3102 36606
intro 36607
mp 36493 36542 36608
intro 36609
dne 36610
subst 36460 36462 36466 36492 36611
intro 36612
gen 36613
mp 36452 36455 36614
intro 36615
mp 36442 3102 36616
intro 36617
gen 36618
mp 36348 3102 36619
intro 36620
dne 36621
mp 36426 3102 36622
intro 36623
gen 36624
mp 36351 36411 36625
intro 36626
dne 36627
mp 36344 3102 36628
intro 36629
gen 36630
mp 36271 36329 36631
intro 36632
dne 36633
intro 36634
intro 36635
gen 36636
mp 36286 36325 36637
mp 36274 36278 36638
intro 36639
intro 36640
gen 36641
gen 36642
mp 893 36267 36643
intro 36644
s 153
* 17 36646
+ 36647 5
* 117 36648
s 36649
= 36650 1
* 17 17
* 5 36652
* 1 36653
+ 20767 20893
+ 36654 36655
+ 51 36656
s 544
* 36658 36646
= 1 36659
= 36659 1
+ 51 20893
+ 51 20767
* 36662 36663
+ 51 2086
+ 51 20769
* 36665 36666
= 36667 1
+ 36654 20893
+ 36663 36669
* 5 35356
+ 36671 2086
+ 36666 36672
= 36673 1
+ 20767 36669
+ 51 36675
+ 20769 36672
+ 51 36677
= 36678 238
+ 36671 1
+ 20769 36680
+ 20769 1
+ 36671 36682
= 36681 36683
+ 2084 8
+ 2084 1
+ 5 36686
= 36685 36687
all 36688
spec 34 20767 3102
spec 36689 36654 36690
spec 36684 20893 36691
refl 36676
law 36693
subst 36679 36675 36656 36692 36694
+ 36666 1
+ 51 36682
= 36696 36697
spec 6911 20767 6912
spec 36698 36669 36699
subst 36674 36676 36657 36695 36700
* 51 36663
* 20893 36663
+ 36702 36703
* 51 36666
* 2086 36666
+ 36705 36706
= 36707 1
+ 36663 36703
+ 36666 36706
= 36710 36696
= 36706 1
+ 20893 36654
+ 2086 1
+ 1 2086
= 36714 36715
spec 15 20893 3102
spec 36716 36654 36717
* 20893 20767
+ 35648 36719
* 2086 51
* 2086 20769
+ 36721 36722
= 36723 1
+ 20893 36719
+ 2086 36722
= 36726 36714
= 36722 1
* 1 36652
* 5 36729
* 5 35355
* 17 36731
= 36732 1
* 64 36652
spec 35657 36652 35658
* 59 36652
* 69 35355
* 1 35355
= 36737 36738
= 70 20767
spec 66 5 3102
spec 36740 1 36741
refl 36736
law 36743
subst 36739 59 64 36742 36744
= 1 36737
spec 20898 1 20899
spec 84 36652 36747
subst 36746 36736 36730 36748 36744
subst 36733 36736 36734 36745 36749
subst 36733 36734 36654 36735 36750
* 17 20767
* 5 36752
* 117 20769
* 17 36754
= 36755 70
= 36754 1
* 20767 17
spec 20832 17 20833
* 70 17
* 153 117
= 36761 2542
refl 36760
law 36763
subst 36762 70 20767 20810 36764
= 1 36761
spec 20844 17 20850
subst 36766 36760 36752 36767 36764
subst 36757 36760 36758 36765 36768
subst 36757 36758 36729 36759 36769
refl 36753
law 36771
subst 36756 36752 36729 36770 36772
spec 20897 20767 20900
subst 36728 36753 36730 36773 36774
subst 36728 36730 36654 36751 36775
refl 36725
law 36777
subst 36727 36719 36654 36776 36778
+ 1 36722
= 36723 36780
spec 53 20893 3102
refl 36720
law 36783
subst 36781 35648 20893 36782 36784
subst 36724 36725 36713 36779 36785
* 2086 238
+ 36721 20895
= 36787 36788
* 20713 8
* 20713 5
+ 36791 35586
= 36790 36792
all 36793
spec 74 20893 3102
spec 36794 51 36795
spec 36789 20767 36796
subst 36712 36720 36713 36786 36797
subst 36712 36713 36669 36718 36798
refl 36709
law 36800
subst 36711 36703 36669 36799 36801
+ 1 36706
= 36707 36803
= 36705 1
* 51 20767
+ 3497 36806
* 51 20769
+ 3497 36808
= 36809 1
+ 51 36806
+ 51 36808
= 36812 238
spec 56 20767 3102
refl 36811
law 36815
subst 36813 36806 20767 36814 36816
+ 1 36808
= 36809 36818
refl 36807
law 36820
subst 36819 3497 51 3789 36821
subst 36810 36811 36663 36817 36822
spec 7049 20767 7055
subst 36805 36807 36663 36823 36824
refl 36704
law 36826
subst 36804 36702 36663 36825 36827
subst 36708 36709 36670 36802 36828
* 36665 1
+ 55 20895
= 36830 36831
spec 6983 20893 6984
spec 36832 36663 36833
subst 36668 36704 36670 36829 36834
subst 36668 36670 36657 36701 36835
* 36662 856
* 36665 36646
= 36838 36830
= 36646 1
+ 20767 51
+ 1 20769
= 36682 36842
spec 15 20767 3102
spec 36843 51 36844
s 20767
+ 20769 51
= 1 36847
= 36847 1
+ 20767 0
s 36850
+ 20769 0
s 36852
= 36853 198
add0 20767
law 36855
refl 36851
law 36857
subst 36854 36850 20767 36856 36858
addS 20767 0
law 36860
subst 36849 36851 36846 36859 36861
refl 36841
law 36863
subst 36848 36841 36846 36862 36864
= 36646 198
refl 856
law 36867
subst 36866 70 20767 20810 36868
subst 36840 36846 36841 36865 36869
subst 36840 36841 36663 36845 36870
refl 36837
law 36872
subst 36839 856 36663 36871 36873
* 1 36646
= 36659 36875
= 36658 1
+ 20893 51
spec 36716 51 36717
s 20893
+ 2086 51
= 1 36881
= 36881 1
+ 20893 0
s 36884
+ 2086 0
s 36886
= 36887 198
add0 20893
law 36889
refl 36885
law 36891
subst 36888 36884 20893 36890 36892
addS 20893 0
law 36894
subst 36883 36885 36880 36893 36895
refl 36878
law 36897
subst 36882 36878 36880 36896 36898
= 36658 198
refl 861
law 36901
subst 36900 69 20893 20905 36902
subst 36877 36880 36878 36899 36903
subst 36877 36878 36662 36879 36904
refl 862
law 36906
subst 36876 861 36662 36905 36907
subst 36661 36837 36664 36874 36908
subst 36661 36664 36657 36836 36909
subst 36660 862 36657 36910 36907
+ 36656 51
+ 20769 2086
+ 36671 36913
+ 36914 51
= 36915 1
+ 51 36655
+ 36654 36917
+ 36671 238
+ 51 36680
= 36919 36920
* 17 35378
+ 36922 8
+ 36922 1
+ 5 36924
= 36923 36925
all 36926
spec 34 36654 3102
spec 36927 51 36928
spec 36921 36655 36929
+ 36655 51
+ 36654 36931
+ 36913 51
+ 36671 36933
= 36934 36680
= 36933 1
+ 20767 36662
+ 20769 238
= 36938 36697
spec 36689 51 36690
spec 36939 20893 36940
+ 20767 36878
+ 20769 36881
= 36943 36682
refl 36942
law 36945
subst 36944 36878 36662 36879 36946
+ 36913 1
+ 20769 36714
= 36948 36949
+ 2084 5
+ 36951 1
= 36952 36685
all 36953
spec 23 20767 3102
spec 36954 20893 36955
spec 36950 51 36956
subst 36936 36942 36937 36947 36957
subst 36936 36937 36917 36941 36958
refl 36932
law 36960
subst 36935 36931 36917 36959 36961
+ 36914 1
+ 36671 36948
= 36963 36964
+ 36922 5
+ 36966 1
= 36967 36923
all 36968
spec 23 36654 3102
spec 36969 36655 36970
spec 36965 51 36971
subst 36916 36932 36918 36962 36972
subst 36916 36918 36657 36930 36973
s 36656
= 1 36915
+ 36656 0
s 36977
+ 36914 0
s 36979
= 36980 198
add0 36656
law 36982
refl 36978
law 36984
subst 36981 36977 36656 36983 36985
addS 36656 0
law 36987
subst 36916 36978 36975 36986 36988
refl 36912
law 36990
subst 36976 36912 36975 36989 36991
= 36650 198
= 36649 1
* 1 20893
+ 36995 5
+ 1 36996
* 17 36997
* 5 2086
+ 36999 17
+ 5 37000
* 117 37001
= 37002 1
* 17 36996
+ 70 37004
* 117 37000
+ 153 37006
= 37007 1
+ 20767 37004
+ 20769 37006
= 37010 36682
= 37006 1
* 17 36995
+ 37013 69
* 117 36999
+ 37015 544
= 37016 1
+ 36654 69
+ 36671 544
= 37019 36680
refl 37018
law 37021
subst 37020 69 20893 20905 37022
+ 1 544
= 37016 37024
= 37015 1
* 17 20893
* 1 37027
* 5 36038
= 37029 59
= 36038 1
* 20893 17
spec 20897 17 20900
* 69 17
= 36044 2542
refl 37034
law 37036
subst 37035 69 20893 20905 37037
= 1 36044
spec 20912 17 20913
subst 37039 37034 37027 37040 37037
subst 37031 37034 37032 37038 37041
subst 37031 37032 36653 37033 37042
refl 37028
law 37044
subst 37030 37027 36653 37043 37045
* 20767 20893
spec 20832 20893 20833
* 70 20893
* 153 2086
= 37050 35354
refl 37049
law 37052
subst 37051 70 20767 20810 37053
= 1 37050
spec 20844 20893 20850
subst 37055 37049 37013 37056 37053
subst 37026 37049 37047 37054 37057
subst 37026 37047 37028 37048 37058
subst 37026 37028 36654 37046 37059
refl 37014
law 37061
subst 37025 37013 36654 37060 37062
subst 37017 37018 36669 37023 37063
+ 36999 1
* 117 37065
+ 37015 469
= 37066 37067
spec 20864 36995 20865
spec 37068 5 37069
subst 37012 37014 36669 37064 37070
refl 37009
law 37072
subst 37011 37004 36669 37071 37073
+ 1 37006
= 37007 37075
refl 37005
law 37077
subst 37076 70 20767 20810 37078
subst 37008 37009 36675 37074 37079
spec 20864 1 20865
spec 34785 36996 37081
subst 37003 37005 36675 37080 37082
subst 37003 36675 36656 36692 37083
= 36649 469
= 36648 1
+ 36996 1
+ 37000 5
= 37088 1
+ 36995 13
+ 36999 8
+ 5 37065
= 37091 37092
* 17 20713
+ 37094 8
+ 37094 1
+ 5 37096
= 37095 37097
all 37098
spec 34 36995 3102
spec 37099 1 37100
spec 37093 5 37101
+ 36995 8
+ 36999 18
= 37104 37065
refl 37103
law 37106
subst 37105 8 13 26136 37107
+ 37000 1
+ 36999 25
= 37109 37110
+ 37094 5
+ 37112 1
= 37113 37095
all 37114
spec 23 36995 3102
spec 37115 5 37116
spec 37111 1 37117
subst 37089 37103 37090 37108 37118
subst 37089 37090 36997 37102 37119
= 36648 13
= 36647 1
* 5 36663
* 17 36666
= 37124 1
+ 5 36995
spec 25324 36995 26135
* 5 20767
+ 34769 37128
* 17 20769
+ 34772 37130
= 37131 1
+ 5 37128
+ 17 37130
= 37134 25
= 37130 1
* 64 17
spec 35657 17 35658
* 59 17
* 69 117
= 37140 2542
refl 37139
law 37142
subst 37141 59 64 36742 37143
= 1 37140
spec 84 17 36747
subst 37145 37139 37128 37146 37143
subst 37136 37139 37137 37144 37147
subst 37136 37137 36995 37138 37148
refl 37133
law 37150
subst 37135 37128 36995 37149 37151
+ 1 37130
= 37131 37153
refl 37129
law 37155
subst 37154 34769 5 34795 37156
subst 37132 37133 37126 37152 37157
spec 34802 20767 34803
subst 37125 37129 37126 37158 37159
subst 37125 37126 36996 37127 37160
= 36647 70
refl 857
law 37163
subst 37162 856 36663 36871 37164
subst 37122 37123 36996 37161 37165
refl 858
law 37167
subst 37121 857 36996 37166 37168
subst 37086 37087 36997 37120 37169
refl 859
law 37171
subst 37085 858 36997 37170 37172
subst 36994 36998 36656 37084 37173
refl 860
law 37175
subst 36993 859 36656 37174 37176
subst 36651 36975 36912 36992 37177
subst 36651 36912 36657 36974 37178
subst 36651 36657 862 36911 37179
gen 37180
gen 37181
gen 37182
mp 866 36645 37183
intro 37184
* 26629 5
* 32515 1
s 37187
= 37186 37188
imp 37189 89
all 37190
imp 37191 89
imp 37192 89
all 37193
imp 37194 89
= 58 254
imp 37196 89
all 37197
spec 33278 198 3102
spec 424 1 3102
mp 424 37199 37200
= 118 132
imp 37202 89
all 37203
imp 37204 89
spec 25378 117 25388
+ 198 5
= 37207 17
spec 445 5 3102
+ 6 17
= 37210 1
+ 51 13
+ 173 5
= 1 37213
= 37213 1
+ 51 17
+ 37216 5
= 37217 1
+ 51 18
= 37219 238
refl 6909
law 37221
subst 37220 8 13 26136 37222
+ 37216 1
+ 51 25
= 37224 37225
spec 6911 5 6912
spec 37226 1 37227
subst 37218 6909 37212 37223 37228
= 37213 13
= 173 1
+ 5 51
spec 25324 51 26135
+ 17 51
= 1 37234
= 37234 1
s 18618
s 25666
= 37238 198
refl 37237
law 37240
subst 37239 18618 5 18620 37241
addS 5 0
law 37243
subst 37236 37237 6 37242 37244
refl 37232
law 37246
subst 37235 37232 6 37245 37247
subst 37231 37232 6907 37233 37248
refl 7
law 37250
subst 37230 6 6907 37249 37251
subst 37215 6908 37212 37229 37252
subst 37214 7 37212 37253 37251
+ 238 5
spec 6911 1 6912
spec 6910 5 37256
= 37210 42
= 6 1
+ 1 51
spec 15 1 3102
spec 14 51 37261
= 1 37232
= 37232 1
+ 1 0
s 37265
= 37237 198
add0 1
law 37268
refl 37266
law 37270
subst 37267 37265 1 37269 37271
addS 1 0
law 37273
subst 37264 37266 198 37272 37274
refl 37260
law 37276
subst 37263 37260 198 37275 37277
subst 37259 37260 238 37262 37278
refl 37207
law 37280
subst 37258 198 238 37279 37281
subst 37211 37255 37212 37257 37282
subst 37211 37212 7 37254 37283
subst 37211 7 17 3102 37284
mp 37208 37209 37285
intro 37286
mp 447 37206 37287
mp 37205 37288 3102
mp 543 37201 37289
* 33429 5
s 36568
= 37291 37292
imp 37293 89
all 37294
imp 37295 89
imp 37296 89
all 37297
imp 37298 89
* 26629 1
* 26628 26628
* 26628 37301
s 37302
= 37300 37303
imp 37304 89
all 37305
= 238 26628
imp 37307 89
all 37308
imp 37309 89
spec 806 834 3102
= 238 579
imp 37312 89
all 37313
imp 37314 89
imp 418 37315
imp 34329 37316
spec 718 173 3102
spec 37317 254 37318
mp 34325 37319 34360
mp 13541 37320 3102
mp 37310 37311 37321
* 265 5
s 36553
= 37323 37324
imp 37325 89
all 37326
imp 37327 89
imp 37328 89
all 37329
imp 37330 89
* 261 17
* 261 33428
* 37332 37333
+ 37334 5
* 33429 37335
= 37336 37292
imp 37337 89
all 37338
imp 37339 89
* 280 5
* 280 26628
* 37341 37342
+ 37343 1
spec 37329 37344 3102
* 26629 37344
* 32515 37343
s 37347
= 37346 37348
spec 37338 37343 3102
= 37336 1
* 26629 37343
+ 37352 37300
* 33429 37334
+ 37354 37291
= 37355 1
+ 37352 37303
* 33428 33428
* 33428 37358
s 37359
+ 37354 37360
= 37361 1
* 958 37343
s 37363
+ 37352 37364
* 32453 37334
s 37366
+ 37354 37367
= 37368 1
+ 26629 958
* 37370 37343
s 37371
+ 33429 32453
* 37373 37334
s 37374
* 1 37334
s 37376
= 37375 37377
= 1 32544
= 32544 1
+ 280 173
* 37381 282
s 37382
+ 261 280
* 37384 289
s 37385
= 37386 1
+ 26628 958
s 37388
= 1 37373
+ 33429 1
+ 33428 1
s 37392
= 37391 37393
spec 11 26628 3102
spec 37394 958 37395
refl 37370
law 37397
subst 37390 37370 37389 37396 37398
= 37386 198
* 37384 1
+ 582 430
= 37401 37402
+ 255 5
* 37404 1
+ 33958 59
= 37405 37406
all 37407
spec 80 280 3102
spec 37408 173 37409
spec 37403 282 37410
refl 37383
law 37412
subst 37400 37382 37388 37411 37413
subst 37387 37389 37370 37399 37414
s 9163
= 32544 37416
+ 280 17
s 37418
= 1 37384
addS 280 17
law 37421
refl 37381
law 37423
subst 37420 37381 37419 37422 37424
= 255 198
+ 261 117
= 1 37427
refl 37418
law 37429
subst 37428 37418 132 3102 37430
refl 261
law 37432
subst 37426 132 37418 37431 37433
subst 34936 37419 37381 37425 37434
refl 32515
law 37436
subst 37417 261 37381 37435 37437
subst 37380 37383 37370 37415 37438
subst 37379 32515 37370 37439 37437
refl 37372
law 37441
subst 37378 37370 32515 37440 37442
+ 37352 37363
s 37444
+ 37354 37366
s 37446
= 37447 198
= 1 37374
* 37373 1
* 33429 1
* 32453 1
+ 37451 37452
= 37450 37453
+ 265 5
* 37455 1
* 265 1
+ 37457 59
= 37456 37458
all 37459
spec 80 26629 3102
spec 37460 958 37461
spec 37454 37343 37462
refl 37371
law 37464
subst 37449 37371 37444 37463 37465
refl 37445
law 37467
subst 37448 37444 37371 37466 37468
addS 37352 37363
law 37470
subst 37369 37445 37372 37469 37471
subst 37369 37372 37348 37443 37472
+ 37354 198
= 37361 37474
= 1 37366
= 37366 1
* 173 37341
* 282 37342
* 37478 37479
* 289 37333
* 1 37481
= 37482 37359
* 280 37332
= 1 37484
= 37484 1
* 173 5
* 280 37487
* 280 17
* 261 37489
= 37490 582
refl 37488
law 37492
subst 37491 37487 282 3102 37493
+ 36999 20769
+ 20893 37495
+ 5 37496
= 1 37490
= 37490 1
+ 5 20893
* 35506 37500
* 34915 35358
= 37502 1
+ 37500 37495
+ 35358 1
+ 17 36714
= 37505 37506
spec 34683 20893 34684
spec 37507 37495 37508
* 51 37500
* 117 37500
+ 37510 37511
* 51 35358
* 132 35358
+ 37513 37514
= 37515 1
+ 37500 37511
+ 35358 37514
= 37518 37505
= 37514 1
+ 20769 36999
+ 1 2084
= 36686 37522
spec 15 20769 3102
spec 37523 36999 37524
* 117 20893
+ 153 37526
* 132 2086
+ 151 37528
= 37529 1
+ 20769 37526
+ 2084 37528
= 37532 36686
= 37528 1
* 5 544
* 17 598
= 37536 70
refl 37535
law 37538
subst 37537 544 2086 21026 37539
* 20769 17
* 2084 1
* 17 517
= 37542 37543
spec 20898 117 20899
spec 37544 17 37545
* 153 17
* 151 117
= 37548 2542
refl 37547
law 37550
subst 37549 153 20769 36079 37551
= 1 37548
* 151 1
* 132 70
= 37554 37555
spec 36054 5 36055
spec 37556 17 37557
subst 37553 37547 37526 37558 37551
subst 37534 37547 37541 37552 37559
subst 37534 37541 37535 37546 37560
subst 37534 37535 36999 37540 37561
refl 37531
law 37563
subst 37533 37526 36999 37562 37564
+ 1 37528
= 37529 37566
refl 37527
law 37568
subst 37567 153 20769 36079 37569
subst 37530 37531 37521 37565 37570
* 132 25
+ 151 517
= 37572 37573
* 254 8
+ 1538 1540
= 37575 37576
all 37577
spec 74 117 3102
spec 37578 5 37579
spec 37574 20893 37580
subst 37520 37527 37521 37571 37581
subst 37520 37521 37495 37525 37582
refl 37517
law 37584
subst 37519 37511 37495 37583 37585
+ 1 37514
= 37515 37587
= 37513 1
* 51 20893
+ 239 37590
+ 5602 36124
= 37592 1
+ 5 37590
+ 17 36124
= 37595 25
spec 56 20893 3102
refl 37594
law 37598
subst 37596 37590 20893 37597 37599
+ 1 36124
= 37592 37601
refl 37591
law 37603
subst 37602 239 5 18630 37604
subst 37593 37594 37500 37600 37605
spec 36144 20893 36145
subst 37589 37591 37500 37606 37607
refl 37512
law 37609
subst 37588 37510 37500 37608 37610
subst 37516 37517 37504 37586 37611
spec 36238 37500 36239
subst 37503 37512 37504 37612 37613
subst 37503 37504 37497 37509 37614
* 35506 37487
* 34915 37489
= 37617 36236
= 37489 1
* 37216 5
* 35506 17
= 37621 1
+ 239 69
+ 5602 544
= 37624 1
+ 5 69
+ 17 544
= 37627 25
refl 37626
law 37629
subst 37628 69 20893 20905 37630
= 37624 37024
refl 37623
law 37633
subst 37632 239 5 18630 37634
subst 37625 37626 37500 37631 37635
= 36218 36221
spec 6983 17 6984
spec 37637 5 37638
subst 37622 37623 37500 37636 37639
= 37489 20767
= 280 1
spec 25326 51 25327
= 1 35702
= 35702 1
= 35706 198
refl 37238
law 37647
subst 37646 25666 17 25677 37648
addS 17 0
law 37650
subst 37645 37238 173 37649 37651
refl 37234
law 37653
subst 37644 37234 173 37652 37654
subst 37642 37234 37216 37643 37655
refl 37487
law 37657
subst 37641 173 37216 37656 37658
subst 37619 37620 37500 37640 37659
refl 37616
law 37661
subst 37618 37487 37500 37660 37662
* 1 37489
= 37490 37664
subst 37665 280 35506 35719 37493
subst 37499 37616 37501 37663 37666
subst 37499 37501 37497 37615 37667
subst 37498 37488 37497 37668 37493
+ 5 20769
* 37216 37670
+ 17 2084
* 35506 37672
= 37673 1
+ 20893 36999
+ 37670 37675
+ 2086 37094
+ 37672 37677
= 37678 1
+ 20769 37675
+ 5 37680
+ 2084 37677
+ 17 37682
= 37683 25
= 37682 1
+ 20893 37521
+ 2084 37094
+ 2086 37687
= 37688 36714
refl 37686
law 37690
subst 37689 37521 37495 37525 37691
+ 2084 36714
+ 2086 36686
= 37693 37694
+ 20711 8
+ 5 20931
= 37696 37697
all 37698
spec 34 20769 3102
spec 37699 20893 37700
spec 37695 36999 37701
subst 37685 37686 37496 37692 37702
refl 37681
law 37704
subst 37684 37680 37496 37703 37705
+ 37672 1
+ 17 36686
= 37707 37708
spec 34683 20769 34684
spec 37709 37675 37710
subst 37679 37681 37497 37706 37711
* 51 37670
* 17 37670
+ 37713 37714
* 51 37672
* 117 37672
+ 37716 37717
= 37718 1
+ 37670 37714
+ 37672 37717
= 37721 37707
= 37717 1
+ 69 37130
* 117 2084
+ 544 37725
= 37726 1
+ 20893 37130
+ 2086 37725
= 37729 36714
= 37725 1
* 20893 117
spec 20897 117 20900
* 544 132
= 37734 9387
refl 37140
law 37736
subst 37735 69 20893 20905 37737
= 1 37734
spec 20912 117 20913
subst 37739 37140 37130 37740 37737
subst 37731 37140 37732 37738 37741
subst 37731 37732 36999 37733 37742
refl 37728
law 37744
subst 37730 37130 36999 37743 37745
+ 1 37725
= 37726 37747
refl 37724
law 37749
subst 37748 69 20893 20905 37750
subst 37727 37728 37675 37746 37751
* 117 25
+ 544 469
= 37753 37754
spec 20864 5 20865
spec 37755 20769 37756
subst 37723 37724 37675 37752 37757
refl 37720
law 37759
subst 37722 37714 37675 37758 37760
+ 1 37717
= 37718 37762
= 37716 1
+ 239 36808
* 51 2084
+ 5602 37766
= 37767 1
+ 5 36808
+ 17 37766
= 37770 25
spec 56 20769 3102
refl 37769
law 37773
subst 37771 36808 20769 37772 37774
+ 1 37766
= 37767 37776
refl 37765
law 37778
subst 37777 239 5 18630 37779
subst 37768 37769 37670 37775 37780
spec 36144 20769 36145
subst 37764 37765 37670 37781 37782
refl 37715
law 37784
subst 37763 37713 37670 37783 37785
subst 37719 37720 37676 37761 37786
spec 37637 37670 37638
subst 37674 37715 37676 37787 37788
subst 37674 37676 37497 37712 37789
* 37216 37341
* 35506 37332
= 37792 36218
= 37332 1
* 35506 5
* 34915 17
= 37796 1
+ 239 153
+ 5602 151
= 37799 1
+ 5 153
+ 17 151
= 37802 25
refl 37801
law 37804
subst 37803 153 20769 36079 37805
+ 1 151
= 37799 37807
refl 37798
law 37809
subst 37808 239 5 18630 37810
subst 37800 37801 37670 37806 37811
spec 36238 5 36239
subst 37797 37798 37670 37812 37813
= 37332 20767
refl 37341
law 37816
subst 37815 280 35506 35719 37817
subst 37794 37795 37670 37814 37818
refl 37791
law 37820
subst 37793 37341 37670 37819 37821
* 1 37332
= 37484 37823
refl 37478
law 37825
subst 37824 173 37216 37656 37826
subst 37486 37791 37671 37822 37827
subst 37486 37671 37497 37790 37828
subst 37486 37497 37488 37669 37829
subst 37486 37488 26628 37494 37830
subst 37485 37478 26628 37831 37826
* 33428 1
= 37833 37359
= 1 37481
= 37481 1
* 282 280
* 37837 26628
* 289 261
* 37839 33428
* 1 33428
= 37840 37841
spec 9164 280 9165
refl 37838
law 37844
subst 37842 37837 26628 37843 37845
= 1 37840
* 37839 1
* 289 582
= 37848 37849
* 671 1
* 263 59
= 37851 37852
all 37853
spec 86 282 3102
spec 37854 280 37855
spec 37850 26628 37856
subst 37847 37838 37479 37857 37845
subst 37836 37838 37301 37846 37858
refl 37479
law 37860
subst 37835 37479 37301 37859 37861
refl 37302
law 37863
subst 37834 37301 37479 37862 37864
subst 37483 26628 37478 37832 37865
* 37332 1
* 32453 37867
* 37484 3458
= 37868 37869
* 32499 59
* 579 673
= 37871 37872
all 37873
* 18815 59
* 2515 70
= 37875 37876
all 37877
all 37878
spec 813 173 3102
spec 37879 282 37880
spec 37874 37341 37881
spec 37870 37342 37882
subst 37477 37480 37302 37866 37883
refl 37363
law 37885
subst 37476 37363 37302 37884 37886
refl 37357
law 37888
subst 37475 37302 37363 37887 37889
subst 37362 37365 37348 37473 37890
+ 37354 1
= 37355 37892
refl 37353
law 37894
subst 37893 37300 37303 3102 37895
subst 37356 37357 37348 37891 37896
+ 37334 1
* 33429 37898
+ 37354 37451
= 37899 37900
* 265 8
+ 37323 37457
= 37902 37903
all 37904
spec 74 26629 3102
spec 37905 37343 37906
spec 37901 1 37907
subst 37351 37353 37348 37897 37908
mp 37349 37350 37909
intro 37910
mp 37340 37345 37911
intro 37912
mp 37331 3102 37913
intro 37914
gen 37915
mp 37306 37322 37916
intro 37917
dne 37918
mp 37299 3102 37919
intro 37920
gen 37921
mp 37198 37290 37922
intro 37923
dne 37924
mp 37195 3102 37925
intro 37926
gen 37927
mp 496 3102 37928
intro 37929
dne 37930
intro 37931
intro 37932
intro 37933
intro 37934
gen 37935
gen 37936
gen 37937
gen 37938
mp 855 37185 37939
intro 37940
* 598 69
= 37942 1
* 117 83
* 117 69
* 132 37945
= 37946 1
* 117 35656
* 151 153
= 1 37949
spec 37556 70 37557
refl 809
law 37952
subst 37950 809 37948 37951 37953
= 37946 517
= 37945 1
* 17 153
= 1 37957
= 37957 1
= 37957 70
refl 35656
law 37961
subst 37960 70 20767 20810 37962
subst 37959 37128 36995 37149 37963
subst 37958 35656 36995 37964 37962
* 17 64
= 37526 1
* 1 69
= 37535 59
refl 37968
law 37970
subst 37969 69 20893 20905 37971
* 20767 5
spec 20832 5 20833
* 70 5
= 37547 20767
refl 37975
law 37977
subst 37976 70 20767 20810 37978
= 1 37547
spec 20844 5 20850
subst 37980 37975 37966 37981 37978
subst 37967 37975 37973 37979 37982
subst 37967 37973 37968 37974 37983
subst 37967 37968 36995 37972 37984
= 37945 469
refl 83
law 37987
subst 37986 59 64 36742 37988
subst 37956 37966 36995 37985 37989
subst 37956 36995 35656 37965 37990
refl 37944
law 37992
subst 37955 83 35656 37991 37993
subst 37947 37948 809 37954 37994
spec 36053 59 36056
subst 37943 37944 809 37995 37996
gen 37997
gen 37998
gen 37999
gen 38000
mp 814 37941 38001
intro 38002
spec 419 1 3102
mp 418 38004 3102
* 173 1
* 17 36652
s 38007
= 38006 38008
imp 38009 89
all 38010
imp 38011 89
s 59
* 6 38013
= 38014 801
spec 38010 38013 3102
s 64
* 198 38017
* 1 1
* 1 38019
s 38020
= 38018 38021
subst 488 5 198 3102 3759
* 6 5
s 38024
* 31728 38025
= 38026 1
+ 38019 38020
+ 38019 38028
+ 38019 38029
+ 1 38030
+ 1 38031
+ 1 38032
+ 51 38033
+ 51 38034
* 198 198
* 198 38036
s 38037
* 6 6
* 6 38039
s 38040
= 1 38041
= 38041 1
+ 38034 51
+ 799 800
+ 799 38045
+ 799 38046
+ 5 38047
+ 5 38048
+ 5 38049
+ 51 38050
+ 38051 51
= 38052 1
+ 38033 51
+ 51 38054
+ 38050 51
+ 51 38056
= 38057 238
= 38056 1
+ 51 38032
+ 1 38060
spec 36174 38032 36176
+ 38032 51
+ 1 38063
+ 38049 51
+ 5 38065
= 38066 8
= 38065 1
+ 51 38031
+ 1 38069
spec 36174 38031 36176
+ 38031 51
+ 1 38072
+ 38048 51
+ 5 38074
= 38075 8
= 38074 1
+ 51 38030
+ 1 38078
spec 36174 38030 36176
+ 38030 51
+ 1 38081
+ 38047 51
+ 5 38083
= 38084 8
= 38083 1
+ 51 38029
+ 38019 38087
+ 799 238
+ 799 1
+ 51 38090
= 38089 38091
+ 36652 8
+ 36652 1
+ 5 38094
= 38093 38095
all 38096
spec 34 38019 3102
spec 38097 51 38098
spec 38092 38029 38099
+ 38029 51
+ 38019 38101
+ 38046 51
+ 799 38103
= 38104 38090
= 38103 1
+ 51 38028
+ 38019 38107
spec 38092 38028 38099
+ 38028 51
+ 38019 38110
+ 38045 51
+ 799 38112
= 38113 38090
= 38112 1
+ 51 38020
+ 38019 38116
spec 38092 38020 38099
+ 38020 51
+ 38019 38119
+ 800 51
+ 799 38121
= 38122 38090
+ 800 1
+ 1 800
= 38124 38125
spec 15 38020 3102
spec 38126 51 38127
refl 38120
law 38129
subst 38123 38119 38116 38128 38130
+ 38045 1
+ 799 38124
= 38132 38133
+ 36652 5
+ 38135 1
= 38136 38093
all 38137
spec 23 38019 3102
spec 38138 38020 38139
spec 38134 51 38140
subst 38115 38120 38117 38131 38141
subst 38115 38117 38107 38118 38142
refl 38111
law 38144
subst 38114 38110 38107 38143 38145
+ 38046 1
+ 799 38132
= 38147 38148
spec 38138 38028 38139
spec 38149 51 38150
subst 38106 38111 38108 38146 38151
subst 38106 38108 38087 38109 38152
refl 38102
law 38154
subst 38105 38101 38087 38153 38155
+ 38047 1
+ 799 38147
= 38157 38158
spec 38138 38029 38139
spec 38159 51 38160
subst 38086 38102 38088 38156 38161
subst 38086 38088 38078 38100 38162
refl 38082
law 38164
subst 38085 38081 38078 38163 38165
+ 38048 1
+ 5 38157
= 38167 38168
spec 22 38030 34719
spec 38169 51 38170
subst 38077 38082 38079 38166 38171
subst 38077 38079 38069 38080 38172
refl 38073
law 38174
subst 38076 38072 38069 38173 38175
+ 38049 1
+ 5 38167
= 38177 38178
spec 22 38031 34719
spec 38179 51 38180
subst 38068 38073 38070 38176 38181
subst 38068 38070 38060 38071 38182
refl 38064
law 38184
subst 38067 38063 38060 38183 38185
+ 38050 1
+ 5 38177
= 38187 38188
spec 22 38032 34719
spec 38189 51 38190
subst 38059 38064 38061 38186 38191
subst 38059 38061 38034 38062 38192
refl 38055
law 38194
subst 38058 38054 38034 38193 38195
+ 38051 1
+ 51 38187
= 38197 38198
spec 6911 38033 6912
spec 38199 51 38200
subst 38053 38055 38035 38196 38201
s 38034
= 1 38052
+ 38034 0
s 38205
+ 38051 0
s 38207
= 38208 198
add0 38034
law 38210
refl 38206
law 38212
subst 38209 38205 38034 38211 38213
addS 38034 0
law 38215
subst 38053 38206 38203 38214 38216
refl 38044
law 38218
subst 38204 38044 38203 38217 38219
= 38041 198
= 38040 1
+ 1 38019
+ 1 38223
+ 51 38224
* 238 38225
+ 5 799
+ 5 38227
+ 51 38228
* 6907 38229
= 38230 1
+ 1 38029
+ 38225 38232
+ 5 38046
+ 38229 38234
= 38235 1
+ 38224 38232
+ 51 38237
+ 38228 38234
+ 51 38239
= 38240 238
= 38239 1
+ 38223 38232
+ 1 38243
+ 38227 38234
+ 5 38245
= 38246 8
= 38245 1
+ 38019 38232
+ 1 38249
+ 799 38234
+ 5 38251
= 38252 8
+ 799 8
+ 5 38090
= 38254 38255
spec 38097 1 38098
spec 38256 38029 38257
refl 38250
law 38259
subst 38253 38249 38031 38258 38260
+ 38227 1
= 38262 38255
spec 22 38019 34719
spec 38263 38232 38264
subst 38248 38250 38032 38261 38265
refl 38244
law 38267
subst 38247 38243 38032 38266 38268
+ 38228 1
+ 5 38262
= 38270 38271
spec 22 38223 34719
spec 38272 38232 38273
subst 38242 38244 38033 38269 38274
refl 38238
law 38276
subst 38241 38237 38033 38275 38277
+ 38229 1
+ 51 38270
= 38279 38280
spec 6911 38224 6912
spec 38281 38232 38282
subst 38236 38238 38034 38278 38283
* 51 38225
* 1 38225
+ 38285 38286
* 51 38229
* 5 38229
+ 38288 38289
= 38290 1
+ 38225 38286
+ 38229 38289
= 38293 38279
= 38289 1
* 1 38224
+ 52 38296
* 5 38228
+ 34769 38298
= 38299 1
+ 1 38296
+ 5 38298
= 38302 8
= 38298 1
* 1 38223
+ 38019 38305
* 5 38227
+ 799 38307
= 38308 38090
* 5 8
+ 799 59
= 38310 38311
spec 73 1 34823
spec 38312 38019 38313
refl 38306
law 38315
subst 38309 38305 38028 38314 38316
spec 38312 38223 38313
subst 38304 38306 38029 38317 38318
refl 38301
law 38320
subst 38303 38296 38029 38319 38321
+ 1 38298
= 38299 38323
refl 38297
law 38325
subst 38324 52 1 34831 38326
subst 38300 38301 38232 38322 38327
spec 34838 38224 34839
subst 38295 38297 38232 38328 38329
refl 38292
law 38331
subst 38294 38286 38232 38330 38332
+ 1 38289
= 38290 38334
= 38288 1
* 51 38224
+ 3497 38337
* 51 38228
+ 3497 38339
= 38340 1
+ 51 38337
+ 51 38339
= 38343 238
= 38339 1
* 51 38223
+ 55 38346
* 51 38227
+ 239 38348
= 38349 1
+ 1 38346
+ 5 38348
= 38352 8
= 38348 1
* 51 38019
+ 55 38355
* 51 799
+ 239 38357
= 38358 1
+ 1 38355
+ 5 38357
= 38361 8
spec 56 38019 3102
refl 38360
law 38364
subst 38362 38355 38019 38363 38365
+ 1 38357
= 38358 38367
refl 38356
law 38369
subst 38368 55 1 16226 38370
subst 38359 38360 38223 38366 38371
spec 7053 1 7054
spec 7052 38019 38373
subst 38354 38356 38223 38372 38374
refl 38351
law 38376
subst 38353 38346 38223 38375 38377
+ 1 38348
= 38349 38379
refl 38347
law 38381
subst 38380 55 1 16226 38382
subst 38350 38351 38224 38378 38383
spec 7052 38223 38373
subst 38345 38347 38224 38384 38385
refl 38342
law 38387
subst 38344 38337 38224 38386 38388
+ 1 38339
= 38340 38390
refl 38338
law 38392
subst 38391 3497 51 3789 38393
subst 38341 38342 38225 38389 38394
spec 7049 38224 7055
subst 38336 38338 38225 38395 38396
refl 38287
law 38398
subst 38335 38285 38225 38397 38399
subst 38291 38292 38233 38333 38400
spec 6983 1 6984
spec 6982 38225 38402
subst 38231 38287 38233 38401 38403
subst 38231 38233 38034 38284 38404
* 238 38036
* 6907 38039
= 38407 6980
= 38039 1
* 238 238
* 6907 6907
= 38411 1
+ 238 38223
spec 6910 38223 37256
* 1 238
+ 7047 38415
* 51 6907
* 5 6907
+ 38417 38418
= 38419 1
+ 238 38415
+ 6907 38418
= 38422 6908
= 38418 1
+ 52 38019
+ 34769 799
+ 1 799
= 38426 38427
refl 38425
law 38429
subst 38428 52 1 34831 38430
spec 34838 1 34839
subst 38424 38425 38223 38431 38432
refl 38421
law 38434
subst 38423 38415 38223 38433 38435
+ 1 38418
= 38419 38437
= 38417 1
+ 3497 239
= 38440 1
+ 51 55
+ 51 239
= 38443 238
refl 38442
law 38445
subst 38444 55 1 16226 38446
= 38440 16230
refl 7048
law 38449
subst 38448 3497 51 3789 38450
subst 38441 38442 238 38447 38451
spec 7049 1 7055
subst 38439 7048 238 38452 38453
refl 38416
law 38455
subst 38438 7047 238 38454 38456
subst 38420 38421 38413 38436 38457
spec 6982 238 38402
subst 38412 38416 38413 38458 38459
subst 38412 38413 38225 38414 38460
* 238 198
* 6907 6
= 38463 6980
refl 38462
law 38465
subst 38464 198 238 37279 38466
* 1 6
= 38039 38468
refl 38036
law 38470
subst 38469 198 238 37279 38471
subst 38409 38462 38410 38467 38472
subst 38409 38410 38225 38461 38473
refl 38406
law 38475
subst 38408 38036 38225 38474 38476
* 1 38039
= 38040 38478
refl 38037
law 38480
subst 38479 198 238 37279 38481
subst 38222 38406 38226 38477 38482
subst 38222 38226 38034 38405 38483
refl 38038
law 38485
subst 38221 38037 38034 38484 38486
subst 38043 38203 38044 38220 38487
subst 38043 38044 38035 38202 38488
subst 38042 38038 38035 38489 38486
+ 51 38223
* 7624 38491
+ 51 6907
+ 51 38227
* 38493 38494
= 38495 1
+ 1 38232
+ 51 38497
+ 38491 38498
+ 5 38234
+ 51 38500
+ 38494 38501
= 38502 1
+ 38223 38498
+ 51 38504
+ 38227 38501
+ 51 38506
= 38507 238
= 38506 1
+ 38019 38498
+ 1 38510
+ 799 38501
+ 5 38512
= 38513 8
= 38512 1
+ 38019 38497
+ 51 38516
+ 799 38500
+ 51 38518
= 38519 238
= 38518 1
spec 38256 38232 38257
subst 38521 38250 38032 38261 38522
refl 38517
law 38524
subst 38520 38516 38032 38523 38525
spec 38092 38497 38099
subst 38515 38517 38060 38526 38527
refl 38511
law 38529
subst 38514 38510 38060 38528 38530
spec 38263 38498 38264
subst 38509 38511 38061 38531 38532
subst 38509 38061 38034 38062 38533
refl 38505
law 38535
subst 38508 38504 38034 38534 38536
+ 38494 1
+ 51 38262
= 38538 38539
spec 6911 38223 6912
spec 38540 38498 38541
subst 38503 38505 38035 38537 38542
* 51 38491
* 238 38491
+ 38544 38545
* 51 38494
* 6907 38494
+ 38547 38548
= 38549 1
+ 38491 38545
+ 38494 38548
= 38552 38538
= 38548 1
+ 1 38028
+ 38491 38555
+ 5 38045
+ 38494 38557
= 38558 1
+ 38223 38555
+ 51 38560
+ 38227 38557
+ 51 38562
= 38563 238
= 38562 1
+ 38019 38555
+ 1 38566
+ 799 38557
+ 5 38568
= 38569 8
spec 38256 38028 38257
refl 38567
law 38572
subst 38570 38566 38232 38571 38573
spec 38263 38555 38264
subst 38565 38567 38497 38574 38575
refl 38561
law 38577
subst 38564 38560 38497 38576 38578
spec 38540 38555 38541
subst 38559 38561 38498 38579 38580
* 1 38491
+ 38544 38582
* 5 38494
+ 38547 38584
= 38585 1
+ 38491 38582
+ 38494 38584
= 38588 38538
= 38584 1
+ 52 38305
+ 34769 38307
= 38592 1
+ 1 38305
+ 5 38307
= 38595 8
refl 38594
law 38597
subst 38596 38305 38028 38314 38598
+ 1 38307
= 38592 38600
refl 38591
law 38602
subst 38601 52 1 34831 38603
subst 38593 38594 38555 38599 38604
spec 34838 38223 34839
subst 38590 38591 38555 38605 38606
refl 38587
law 38608
subst 38589 38582 38555 38607 38609
+ 1 38584
= 38585 38611
= 38547 1
+ 3497 38346
+ 3497 38348
= 38615 1
+ 51 38346
+ 51 38348
= 38618 238
refl 38617
law 38620
subst 38619 38346 38223 38375 38621
= 38615 38379
refl 38614
law 38624
subst 38623 3497 51 3789 38625
subst 38616 38617 38491 38622 38626
spec 7049 38223 7055
subst 38613 38614 38491 38627 38628
refl 38583
law 38630
subst 38612 38544 38491 38629 38631
subst 38586 38587 38556 38610 38632
spec 6982 38491 38402
subst 38554 38583 38556 38633 38634
subst 38554 38556 38498 38581 38635
refl 38551
law 38637
subst 38553 38545 38498 38636 38638
+ 1 38548
= 38549 38640
refl 38546
law 38642
subst 38641 38544 38491 38629 38643
subst 38550 38551 38499 38639 38644
* 38493 1
+ 55 6980
= 38646 38647
spec 6983 238 6984
spec 38648 38491 38649
subst 38496 38546 38499 38645 38650
subst 38496 38499 38035 38543 38651
* 198 1
s 38653
* 7624 38654
* 38493 38025
= 38656 38646
= 38025 1
+ 38223 51
+ 38227 51
= 38660 1
+ 51 38019
+ 1 38662
spec 36174 38019 36176
+ 38019 51
+ 1 38665
+ 799 51
+ 5 38667
= 38668 8
= 38090 38427
spec 15 38019 3102
spec 38670 51 38671
refl 38666
law 38673
subst 38669 38665 38662 38672 38674
spec 38263 51 38264
subst 38661 38666 38663 38675 38676
subst 38661 38663 38491 38664 38677
s 38223
= 1 38660
+ 38223 0
s 38681
+ 38227 0
s 38683
= 38684 198
add0 38223
law 38686
refl 38682
law 38688
subst 38685 38681 38223 38687 38689
addS 38223 0
law 38691
subst 38661 38682 38679 38690 38692
refl 38659
law 38694
subst 38680 38659 38679 38693 38695
= 38025 198
= 38024 1
* 238 1
* 6907 5
= 38700 1
+ 55 38019
+ 239 799
= 38703 38427
refl 38702
law 38705
subst 38704 55 1 16226 38706
spec 6982 1 38402
subst 38701 38702 38223 38707 38708
= 38024 64
refl 38653
law 38711
subst 38710 198 238 37279 38712
subst 38698 38699 38223 38709 38713
refl 38654
law 38715
subst 38697 38653 38223 38714 38716
subst 38658 38679 38659 38696 38717
subst 38658 38659 38491 38678 38718
refl 38655
law 38720
subst 38657 38654 38491 38719 38721
* 1 38025
= 38026 38723
s 198
= 31728 1
+ 238 51
+ 6907 51
= 38728 1
+ 51 37260
+ 51 37232
= 38731 238
refl 38730
law 38733
subst 38732 37260 238 37262 38734
spec 6910 51 37256
subst 38729 38730 7624 38735 38736
s 238
= 1 38728
+ 238 0
s 38740
+ 6907 0
s 38742
= 38743 198
add0 238
law 38745
refl 38741
law 38747
subst 38744 38740 238 38746 38748
addS 238 0
law 38750
subst 38729 38741 38738 38749 38751
refl 38727
law 38753
subst 38739 38727 38738 38752 38754
= 31728 198
refl 38725
law 38757
subst 38756 198 238 37279 38758
subst 38726 38738 38727 38755 38759
subst 38726 38727 7624 38737 38760
* 38725 38654
refl 38762
law 38763
subst 38724 38725 7624 38761 38764
subst 38027 38655 38492 38722 38765
subst 38027 38492 38035 38652 38766
subst 38027 38035 38038 38490 38767
subst 38022 198 5 38023 38768
mp 38015 38016 38769
intro 38770
mp 38012 3102 38771
intro 38772
gen 38773
mp 201 38005 38774
intro 38775
dne 38776
intro 38777
gen 38778
mp 807 38003 38779
intro 38780
imp 778 89
all 38782
= 33755 17
imp 38784 89
all 38785
imp 38786 89
imp 38787 89
imp 1035 38788
imp 38789 89
imp 38790 89
all 38791
imp 38792 89
* 198 5
spec 442 38794 3102
spec 38793 17 38795
imp 1043 89
all 38797
imp 38798 89
spec 38797 1 3102
imp 33762 1043
* 835 1
+ 38802 5
= 38803 282
imp 38804 89
all 38805
imp 38806 89
imp 38807 89
imp 26951 38808
imp 38809 89
imp 38810 26960
all 38811
= 771 289
imp 38813 89
all 38814
imp 38815 89
imp 38816 89
imp 769 38817
imp 38818 89
imp 38819 26970
all 38820
all 38821
spec 791 117 3102
spec 38822 17 38823
spec 38812 5 38824
spec 38801 1 38825
mp 778 38826 3102
mp 787 38800 38827
intro 38828
mp 38799 3102 38829
intro 38830
gen 38831
mp 38783 38796 38832
intro 38833
dne 38834
gen 38835
gen 38836
gen 38837
mp 798 38781 38838
intro 38839
mp 777 3102 33901
intro 38841
dne 38842
mp 769 3102 38843
mp 775 3102 3102
intro 38845
intro 38846
mp 777 3102 38847
intro 38848
dne 38849
spec 914 1 3102
= 1 33914
subst 38852 771 132 3102 33922
subst 22341 771 780 33923 38853
mp 781 38851 38854
intro 38855
mp 916 3102 38856
intro 38857
gen 38858
mp 774 38850 38859
intro 38860
dne 38861
mp 784 38844 38862
intro 38863
intro 38864
gen 38865
gen 38866
gen 38867
gen 38868
mp 792 38840 38869
intro 38870
= 8 280
imp 38872 89
all 38873
imp 38874 89
imp 38875 749
imp 418 38876
all 38877
imp 38878 753
imp 38879 89
imp 38880 89
imp 418 38881
imp 38882 89
imp 38883 89
all 38884
imp 38885 89
imp 761 38886
all 38887
imp 1863 749
imp 418 38889
all 38890
imp 38891 205
imp 38892 89
imp 38893 89
imp 418 38894
imp 38895 89
imp 38896 89
all 38897
imp 38898 89
ind 761
= 59 173
imp 38901 89
all 38902
imp 38903 89
imp 1863 38904
imp 418 38905
all 38906
imp 107 89
imp 38907 38908
imp 38909 89
imp 38910 89
imp 424 38911
imp 38912 89
spec 38897 198 3102
mp 424 3102 37200
= 238 0
imp 38916 89
all 38917
imp 38918 89
spec 186 0 3102
imp 113 418
imp 493 38921
all 38922
spec 130 51 3102
spec 38923 1 38924
spec 38922 0 38925
mp 418 38926 3102
mp 1863 38927 3102
mp 38919 38920 38928
intro 38929
dne 38930
intro 38931
intro 38932
gen 38933
mp 38907 3102 38934
mp 107 38935 33737
intro 38936
mp 38910 38915 38937
intro 38938
mp 38913 38914 38939
intro 38940
mp 38899 38900 38941
= 8 261
imp 38943 89
all 38944
imp 38945 89
imp 38946 749
imp 418 38947
all 38948
imp 1054 89
imp 38949 38950
imp 38951 89
imp 38952 89
imp 418 38953
imp 38954 89
imp 38955 89
all 38956
imp 38957 89
* 5 173
= 238 38959
imp 38960 89
all 38961
imp 38962 89
* 17 280
= 59 38964
imp 38965 89
all 38966
imp 38967 89
imp 38875 38968
imp 418 38969
all 38970
= 118 38959
imp 38972 89
all 38973
imp 38974 89
imp 38975 89
imp 38971 38976
imp 38977 89
imp 38978 89
imp 38963 38979
imp 38980 89
spec 38956 38468 3102
= 238 173
imp 38983 89
all 38984
imp 38985 89
spec 718 1 3102
spec 717 6 38987
mp 418 38988 3102
spec 424 5 3102
mp 38986 38989 38990
mp 38963 3102 38991
= 1 173
imp 38993 89
= 70 117
imp 38995 89
all 38996
imp 38997 89
= 70 153
imp 38999 89
all 39000
imp 39001 89
imp 38998 39002
spec 730 1 3102
spec 729 5 39004
spec 39003 173 39005
imp 822 870
imp 418 39007
spec 39008 1 3102
mp 418 39009 3102
spec 732 17 36534
spec 214 173 36532
mp 38875 39012 3102
mp 38994 39013 3102
mp 429 39011 39014
mp 745 39010 39015
mp 749 39006 39016
mp 38968 3102 39017
intro 39018
= 64 38959
spec 38966 5 3102
= 20767 38964
subst 4128 1 173 3102 4136
* 1 280
= 430 39024
spec 66 173 3102
spec 39025 5 39026
subst 39022 173 1 39023 39027
mp 39020 39021 39028
intro 39029
mp 38968 3102 39030
intro 39031
mp 38994 39019 39032
intro 39033
dne 39034
intro 39035
intro 39036
gen 39037
mp 38971 3102 39038
= 8 38959
imp 39040 89
all 39041
imp 39042 89
spec 26510 1 26511
spec 25476 38468 39044
mp 126 39045 3102
spec 740 1 3102
spec 739 6 39047
mp 38986 39048 38990
mp 39043 39046 39049
mp 38975 39039 39050
intro 39051
mp 38978 38992 39052
intro 39053
mp 38981 38982 39054
intro 39055
intro 39056
mp 126 3102 3102
intro 39058
intro 39059
mp 754 3102 39060
intro 39061
dne 39062
mp 126 39057 39063
intro 39064
mp 752 3102 3102
intro 39066
intro 39067
mp 754 3102 39068
intro 39069
dne 39070
mp 752 39065 39071
intro 39072
mp 755 3102 3102
intro 39074
intro 39075
mp 757 3102 39076
intro 39077
dne 39078
mp 755 39073 39079
intro 39080
mp 757 3102 33116
intro 39082
dne 39083
mp 418 39081 39084
intro 39085
mp 758 39086 3102
mp 38958 3102 39087
intro 39088
gen 39089
mp 760 3102 39090
intro 39091
dne 39092
intro 39093
gen 39094
mp 38888 38942 39095
gen 39096
mp 763 38871 39097
intro 39098
+ 34772 1
= 39100 69
imp 39101 89
all 39102
imp 39103 89
= 25 34772
imp 39105 89
all 39106
imp 39107 89
= 118 35551
imp 39109 89
all 39110
imp 39111 89
+ 35551 1
= 39113 5
imp 39114 89
all 39115
imp 39116 89
imp 39117 126
imp 39112 39118
spec 25477 34769 25478
spec 39119 59 39120
= 5 34769
imp 614 126
spec 115 5 3102
spec 39123 34769 39124
= 1 34772
refl 34769
law 39127
subst 39126 34769 5 34795 39128
mp 39122 39125 39129
mp 39108 39121 39130
= 39113 153
imp 39132 89
all 39133
imp 39134 89
imp 418 39135
imp 25528 39136
= 152 515
imp 39138 89
all 39139
imp 39140 89
imp 113 39141
imp 25532 39142
all 39143
= 7217 117
imp 39145 89
all 39146
imp 39147 89
= 26303 153
imp 39149 89
all 39150
imp 39151 89
imp 113 39152
imp 39148 39153
all 39154
all 39155
spec 162 5 3102
spec 39156 5 39157
spec 39144 51 39158
spec 39137 1 39159
mp 33147 39160 33149
mp 418 39161 3102
mp 39104 39131 39162
intro 39163
gen 39164
gen 39165
mp 741 39099 39166
intro 39167
+ 37234 1
= 39169 37232
imp 39170 89
all 39171
imp 39172 89
= 13306 18
imp 39174 89
all 39175
imp 39176 89
imp 39177 25474
all 39178
spec 171 5 3102
spec 39179 1 39180
spec 169 51 39181
= 174 37232
imp 39183 89
all 39184
imp 39185 89
= 39169 173
imp 39187 89
all 39188
imp 39189 89
+ 35702 1
= 39191 280
imp 39192 89
all 39193
imp 39194 89
= 39191 5
imp 39196 89
all 39197
imp 39198 89
imp 19042 39199
imp 39195 39200
+ 34937 1
= 39202 17
imp 39203 89
all 39204
imp 39205 89
= 39202 5
imp 39207 89
all 39208
imp 39209 89
imp 113 39210
imp 39206 39211
all 39212
spec 130 37232 3102
spec 39213 6 39214
spec 39201 37260 39215
= 37232 6
imp 37236 39199
spec 115 37232 3102
spec 39218 6 39219
refl 6
law 39221
subst 38993 6 6907 37249 39222
subst 37236 6907 6 39223 37233
mp 39217 39220 39224
mp 39190 39216 39225
= 7 37232
imp 39227 89
all 39228
imp 39229 89
= 281 173
imp 39231 89
all 39232
imp 39233 89
imp 191 19042
imp 39234 39235
spec 19055 198 19056
spec 39236 37260 39237
mp 178 39238 3102
= 198 37260
imp 37259 191
spec 115 198 3102
spec 39241 37260 39242
subst 37263 37260 238 37262 37277
subst 37259 238 37260 39244 37279
mp 39240 39243 39245
mp 39230 39239 39246
mp 39186 39226 39247
mp 39173 39182 39248
intro 39249
gen 39250
gen 39251
mp 734 39168 39252
intro 39253
= 517 544
imp 39255 89
all 39256
imp 39257 89
* 117 64
= 39259 69
spec 39256 64 3102
* 132 20893
= 39262 1
* 469 5
* 515 17
= 39265 20767
refl 39264
law 39267
subst 39266 469 17 3102 39268
= 1 39265
spec 36054 1 36055
spec 20847 5 39271
subst 39270 39264 39259 39272 39268
subst 39263 39264 69 39269 39273
mp 39260 39261 39274
intro 39275
mp 39258 3102 39276
intro 39277
gen 39278
mp 722 3102 39279
intro 39280
dne 39281
intro 39282
gen 39283
gen 39284
gen 39285
mp 731 39254 39286
intro 39287
+ 3497 1
= 39289 69
imp 39290 89
all 39291
imp 39292 89
= 238 3497
imp 39294 89
all 39295
imp 39296 89
= 39289 5
imp 39298 89
all 39299
imp 39300 89
imp 39301 418
imp 39297 39302
spec 38923 3497 38924
spec 39303 59 39304
= 51 3497
imp 3496 418
spec 115 51 3102
spec 39307 3497 39308
mp 39306 39309 3790
mp 39297 39305 39310
= 39289 153
imp 39312 89
all 39313
imp 39314 89
imp 418 39315
imp 468 39316
= 34340 515
imp 39318 89
all 39319
imp 39320 89
imp 113 39321
imp 818 39322
all 39323
spec 34355 5 34356
spec 39324 51 39325
spec 39317 1 39326
mp 493 39327 3102
mp 418 39328 3102
mp 39293 39311 39329
intro 39330
intro 39331
gen 39332
gen 39333
mp 719 39288 39334
intro 39335
= 254 0
* 10755 5
+ 151 39338
= 1 39339
imp 39337 39340
+ 2102 5
* 9618 17
+ 2120 39343
= 39342 39344
imp 39345 89
all 39346
imp 39347 89
imp 39348 89
imp 34529 39349
imp 39350 89
imp 13541 39351
imp 39352 89
imp 39341 39353
imp 39354 89
imp 39355 89
all 39356
= 1 39344
imp 487 39358
* 9620 117
+ 20572 39360
= 498 39361
imp 39362 89
all 39363
imp 39364 89
imp 39365 89
imp 497 39366
imp 39367 89
imp 493 39368
imp 39369 89
imp 39359 39370
imp 39371 89
imp 39372 89
all 39373
imp 39374 89
* 10735 1
+ 153 39376
spec 513 39377 3102
spec 39375 132 39378
* 1307 254
+ 22140 39380
+ 39381 1310
= 39382 1313
imp 39383 89
all 39384
imp 39385 89
imp 39386 89
all 39387
imp 39388 89
* 289 282
+ 39390 1306
+ 39391 1310
= 39392 1324
imp 39393 89
all 39394
imp 39395 89
imp 39396 89
all 39397
imp 39398 89
imp 39399 89
imp 39389 39400
imp 39401 89
imp 39402 89
imp 1305 39403
imp 39404 89
imp 39405 89
all 39406
imp 39407 89
imp 39408 89
all 39409
imp 39410 89
= 282 0
+ 598 20622
= 1 39413
imp 39412 39414
+ 3458 5
+ 20574 3070
= 39416 39417
imp 39418 89
all 39419
imp 39420 89
imp 39421 89
imp 663 39422
imp 39423 89
imp 13607 39424
imp 39425 89
imp 39415 39426
imp 39427 89
imp 39428 89
all 39429
= 1 39417
imp 487 39431
= 498 684
imp 39433 89
all 39434
imp 39435 89
imp 39436 89
imp 497 39437
imp 39438 89
imp 493 39439
imp 39440 89
imp 39432 39441
imp 39442 89
imp 39443 89
all 39444
imp 39445 89
+ 544 515
spec 513 39447 3102
spec 39446 254 39448
imp 2033 89
imp 1983 39450
imp 39451 89
imp 39452 89
all 39453
imp 39454 89
imp 39455 89
all 39456
imp 39457 89
imp 1692 1303
imp 39459 89
= 39382 1712
imp 39461 89
all 39462
imp 39463 89
imp 39464 89
all 39465
imp 39466 89
imp 39467 39400
imp 39468 89
imp 39469 89
imp 39460 39470
imp 39471 89
imp 39472 89
all 39473
imp 39474 89
spec 39456 5 3102
spec 39473 1 3102
+ 3458 17
= 39478 39361
imp 39479 89
all 39480
imp 39481 89
imp 39482 89
imp 659 39483
= 5 39344
imp 39412 39485
imp 39484 89
imp 13607 39487
imp 39488 89
imp 39486 39489
mp 39488 3102 3102
intro 39491
intro 39492
mp 39490 3102 39493
intro 39494
dne 39495
mp 13607 39496 3102
mp 659 3102 3102
intro 39498
intro 39499
mp 39484 39497 39500
intro 39501
dne 39502
mp 659 3102 39503
mp 39425 3102 3102
intro 39505
intro 39506
mp 39427 3102 39507
intro 39508
dne 39509
mp 13607 39510 3102
mp 663 3102 3102
intro 39512
intro 39513
mp 39423 39511 39514
intro 39515
dne 39516
mp 663 39504 39517
intro 39518
mp 666 3102 39519
+ 670 673
= 2328 39521
imp 39522 89
all 39523
imp 39524 89
imp 39525 89
all 39526
imp 39527 89
= 13833 1712
imp 39529 89
all 39530
imp 39531 89
imp 39532 89
all 39533
imp 39534 89
imp 13127 39535
spec 19570 5 19571
spec 39536 39344 39537
imp 39490 89
= 289 0
= 1 39361
imp 39540 39541
+ 673 5
= 39543 670
imp 39544 89
all 39545
imp 39546 89
imp 39547 89
imp 1302 39548
imp 39549 89
imp 4508 39550
imp 39551 89
imp 39542 39552
imp 39553 89
+ 39381 1312
= 13833 39555
imp 39556 89
all 39557
imp 39558 89
imp 39559 89
all 39560
imp 39561 89
imp 39554 39562
= 1 670
imp 487 39564
= 498 39381
imp 39566 89
all 39567
imp 39568 89
imp 39569 89
imp 497 39570
imp 39571 89
imp 493 39572
imp 39573 89
imp 39565 39574
imp 39575 89
+ 1987 469
= 639 39577
imp 39578 89
all 39579
imp 39580 89
imp 39581 89
all 39582
imp 39583 89
imp 39576 39584
all 39585
spec 650 39344 3102
spec 39586 282 39587
spec 39563 5 39588
mp 39539 39589 3102
mp 39528 39538 39590
mp 681 3102 39591
+ 684 673
= 2337 39593
imp 39594 89
all 39595
imp 39596 89
imp 39597 89
all 39598
imp 39599 89
= 13833 1313
imp 39601 89
all 39602
imp 39603 89
imp 39604 89
all 39605
imp 39606 89
imp 13120 39607
spec 19570 1 19571
spec 39608 39413 39609
imp 39540 39431
= 39543 684
imp 39612 89
all 39613
imp 39614 89
imp 39615 89
imp 1302 39616
imp 39617 89
imp 4508 39618
imp 39619 89
imp 39611 39620
imp 39621 89
+ 39391 1312
= 13833 39623
imp 39624 89
all 39625
imp 39626 89
imp 39627 89
all 39628
imp 39629 89
imp 39622 39630
= 1 684
imp 487 39632
= 498 39391
imp 39634 89
all 39635
imp 39636 89
imp 39637 89
imp 497 39638
imp 39639 89
imp 493 39640
imp 39641 89
imp 39633 39642
imp 39643 89
+ 2002 469
= 639 39645
imp 39646 89
all 39647
imp 39648 89
imp 39649 89
all 39650
imp 39651 89
imp 39644 39652
all 39653
spec 650 39413 3102
spec 39654 282 39655
spec 39631 1 39656
mp 39428 39657 3102
mp 39600 39610 39658
mp 693 39592 39659
intro 39660
mp 696 39520 39661
intro 39662
mp 699 39477 39663
intro 39664
mp 39475 39476 39665
intro 39666
mp 39458 3102 39667
intro 39668
gen 39669
mp 39430 39449 39670
intro 39671
dne 39672
mp 39411 3102 39673
intro 39674
gen 39675
mp 39357 39379 39676
intro 39677
dne 39678
intro 39679
gen 39680
gen 39681
gen 39682
gen 39683
gen 39684
mp 711 39336 39685
intro 39686
imp 462 196
= 26489 132
imp 39689 89
imp 543 39690
imp 39691 89
imp 39692 89
all 39693
imp 39694 89
imp 468 39695
imp 39696 89
imp 39688 39697
imp 39698 89
imp 39699 89
all 39700
= 448 254
imp 39702 89
imp 447 39703
imp 39704 89
imp 39705 89
all 39706
imp 39707 89
imp 493 39708
imp 39709 89
imp 562 39710
imp 39711 89
imp 39712 89
all 39713
imp 39714 89
spec 570 17 3102
spec 39715 5 39716
+ 254 517
= 516 39718
imp 39719 89
all 39720
imp 39721 89
imp 39722 89
all 39723
imp 39724 89
spec 39723 1 3102
+ 117 20534
= 20536 39727
spec 642 0 3102
= 639 1
+ 153 17
= 39731 1
+ 132 25839
= 1 39733
= 39733 1
= 39733 133
refl 39727
law 39737
subst 39736 20534 0 25870 39738
subst 39735 25667 117 35709 39739
subst 39734 39727 117 39740 39738
= 5 117
imp 462 39742
+ 469 17
= 39744 132
imp 39745 89
all 39746
imp 39747 89
imp 39748 89
imp 1156 39749
imp 39750 89
imp 468 39751
imp 39752 89
imp 39743 39753
imp 39754 89
imp 26562 487
= 152 254
imp 39757 89
imp 607 39758
imp 39759 89
imp 39760 89
all 39761
imp 39762 89
imp 818 39763
imp 39764 89
imp 39756 39765
imp 39766 89
imp 26562 3800
+ 517 5
= 39769 254
imp 39770 89
all 39771
imp 39772 89
imp 39773 89
imp 543 39774
imp 39775 89
imp 818 39776
imp 39777 89
imp 39768 39778
imp 39779 89
imp 39780 39689
imp 39767 39781
imp 26567 487
= 26303 282
imp 39784 89
imp 34529 39785
imp 39786 89
imp 39787 89
all 39788
imp 39789 89
imp 655 39790
imp 39791 89
imp 39783 39792
imp 39793 89
imp 26567 3765
+ 1540 5
= 39796 282
imp 39797 89
all 39798
imp 39799 89
imp 39800 89
imp 607 39801
imp 39802 89
imp 655 39803
imp 39804 89
imp 39795 39805
imp 39806 89
imp 39807 609
imp 39794 39808
all 39809
= 545 289
imp 39811 89
imp 543 39812
imp 39813 89
imp 39814 89
all 39815
imp 39816 89
imp 468 39817
imp 39818 89
imp 539 39819
imp 39820 89
imp 462 22205
= 470 289
imp 39823 89
all 39824
imp 39825 89
imp 39826 89
imp 447 39827
imp 39828 89
imp 468 39829
imp 39830 89
imp 39822 39831
imp 39832 89
= 448 282
imp 39833 39834
imp 39821 39835
all 39836
all 39837
spec 637 117 3102
spec 39838 17 39839
spec 39810 1 39840
spec 39782 5 39841
mp 39699 39842 3102
mp 39755 39843 3102
subst 39732 117 39727 39741 39844
+ 20767 5
= 1 39731
= 39731 42
refl 498
law 39849
subst 39848 70 20767 20810 39850
subst 39847 498 39846 39851 39850
+ 5 20767
spec 25324 20767 26135
= 639 25
refl 20536
law 39856
subst 39855 70 20767 20810 39857
subst 39730 39853 39846 39854 39858
subst 39730 39846 498 39852 39859
subst 39730 498 39727 39845 39860
mp 39728 39729 39861
intro 39862
mp 644 39726 39863
intro 39864
mp 39725 3102 39865
intro 39866
gen 39867
mp 39701 39717 39868
intro 39869
dne 39870
intro 39871
gen 39872
gen 39873
gen 39874
mp 651 39687 39875
intro 39876
imp 26562 462
+ 598 1
= 39879 254
imp 39880 89
imp 607 39881
imp 39882 89
imp 39883 89
all 39884
imp 39885 89
imp 818 39886
imp 39887 89
imp 39878 39888
imp 39889 89
imp 39780 549
imp 39890 39891
imp 818 39892
imp 39807 612
imp 39794 39894
imp 655 39895
all 39896
imp 39834 89
imp 447 39898
imp 39899 89
imp 39833 39900
imp 39821 39901
imp 468 39902
all 39903
all 39904
spec 631 117 3102
spec 39905 17 39906
spec 39897 5 39907
spec 39893 1 39908
= 0 17
imp 39910 89
= 2 117
imp 39912 89
all 39913
imp 39914 89
spec 26523 17 26524
spec 102 17 3102
mp 39915 39916 39917
subst 196 0 17 3102 15520
mp 462 3102 39919
intro 39920
mp 39911 39918 39921
mp 468 39909 39922
mp 556 39923 3102
mp 481 39924 3102
mp 449 3102 3102
intro 39926
intro 39927
mp 451 39925 39928
intro 39929
dne 39930
mp 449 3102 39931
intro 39932
= 895 1
mp 464 3102 3102
intro 39935
intro 39936
mp 480 3102 39937
intro 39938
dne 39939
mp 462 39940 3102
spec 3 1 3102
= 895 13
= 544 1
= 544 20767
refl 69
law 39946
subst 39945 17 0 3102 39947
subst 39944 16201 0 16271 39948
refl 448
law 39950
subst 39943 69 0 39949 39951
subst 39934 2 1 39942 39952
subst 39934 1 117 39941 39953
mp 449 3102 39954
intro 39955
mp 3802 39933 39956
intro 39957
dne 39958
intro 39959
intro 39960
gen 39961
gen 39962
gen 39963
gen 39964
mp 638 39877 39965
intro 39966
mp 553 3102 3102
intro 39968
intro 39969
mp 555 3102 39970
intro 39971
dne 39972
mp 468 39973 3102
= 895 132
imp 39975 89
imp 25376 39976
imp 39977 89
+ 517 17
= 39979 254
imp 39980 89
all 39981
imp 39982 89
imp 39983 89
imp 25376 39984
imp 39985 89
imp 597 39981
imp 39987 89
+ 20574 1
= 39989 282
imp 39990 89
imp 34529 39991
imp 39992 89
= 5 17
imp 39994 89
imp 19337 39995
+ 598 5
= 39997 254
imp 39998 89
imp 957 39999
imp 40000 89
= 281 282
imp 40002 89
all 40003
imp 40004 89
+ 20574 17
= 40006 282
imp 40007 89
imp 40005 40008
imp 40009 89
= 26270 282
imp 40011 89
imp 34529 40012
imp 40013 89
= 132 5
imp 40015 615
imp 40016 89
imp 40014 40017
imp 40010 40018
+ 682 117
= 40020 289
imp 40021 89
imp 19588 40022
imp 40023 89
+ 2100 1
= 40025 289
imp 40026 89
imp 663 40027
imp 40028 89
imp 22206 24600
imp 40030 89
imp 40029 40031
imp 40024 40032
all 40033
+ 39390 17
= 40035 263
imp 40036 89
imp 1692 40037
imp 40038 89
+ 3456 1
= 40040 263
imp 40041 89
imp 1302 40042
imp 40043 89
imp 40044 24755
imp 40039 40045
all 40046
all 40047
+ 1696 17
= 40049 270
imp 40050 89
imp 1969 40051
imp 40052 89
+ 671 1
= 40054 270
imp 40055 89
imp 1980 40056
imp 40057 89
imp 40058 617
imp 40053 40059
all 40060
all 40061
all 40062
= 599 1988
imp 40064 89
imp 597 40065
imp 40066 89
= 608 1988
imp 40068 89
imp 607 40069
imp 40070 89
imp 40071 617
imp 40067 40072
all 40073
all 40074
all 40075
all 40076
spec 624 254 3102
spec 40077 132 40078
spec 40063 117 40079
spec 40048 5 40080
spec 40034 1 40081
spec 40019 17 40082
mp 40001 40083 3102
mp 39988 40084 3102
mp 39994 3102 3102
intro 40086
intro 40087
mp 39996 40085 40088
intro 40089
dne 40090
subst 39993 5 17 40091 3102
intro 40092
mp 597 3102 3102
mp 39980 40094 3102
intro 40095
mp 39988 40093 40096
mp 603 3102 40097
intro 40098
gen 40099
mp 39982 3102 40100
intro 40101
dne 40102
intro 40103
mp 39983 3102 3102
intro 40105
intro 40106
mp 39985 3102 40107
intro 40108
dne 40109
mp 39983 40104 40110
intro 40111
mp 25376 3102 3102
intro 40113
intro 40114
mp 39985 3102 40115
intro 40116
dne 40117
mp 25376 40112 40118
intro 40119
= 5 132
imp 26562 40121
imp 818 39986
imp 40123 89
imp 40122 40124
mp 40123 3102 3102
intro 40126
intro 40127
mp 40125 3102 40128
intro 40129
dne 40130
mp 818 40131 3102
mp 39986 40120 40132
intro 40133
mp 546 3102 3102
intro 40135
intro 40136
mp 548 3102 40137
intro 40138
dne 40139
mp 546 40134 40140
intro 40141
mp 543 3102 3102
intro 40143
intro 40144
mp 548 3102 40145
intro 40146
dne 40147
mp 543 40142 40148
intro 40149
mp 549 40150 3102
mp 39978 3102 40151
intro 40152
gen 40153
mp 551 39974 40154
intro 40155
dne 40156
intro 40157
intro 40158
intro 40159
gen 40160
gen 40161
gen 40162
gen 40163
mp 632 39967 40164
intro 40165
= 254 198
imp 40167 89
all 40168
spec 419 132 3102
imp 19052 418
imp 34329 40171
spec 38923 173 38924
spec 40172 132 40173
imp 102 424
spec 180 0 3102
spec 40175 17 40176
mp 39915 40177 39917
mp 34325 40174 40178
intro 40094
intro 40180
mp 602 3102 40181
intro 40182
dne 40183
mp 597 40179 40184
mp 655 40170 40185
= 262 6
imp 40187 89
all 40188
imp 40189 89
* 198 132
+ 40191 117
= 40192 282
imp 40193 89
imp 40190 40194
imp 40195 89
* 198 17
+ 40197 5
= 40198 282
imp 40199 89
imp 178 40200
imp 40201 89
imp 32863 22341
imp 31598 40203
spec 219 132 3102
spec 40204 17 40205
+ 36298 17
= 40207 289
+ 58 132
= 40209 289
imp 40210 822
imp 40208 40211
imp 39234 40212
= 262 280
imp 40214 89
all 40215
imp 40216 89
+ 37487 117
= 40218 263
+ 38006 254
= 40220 263
imp 40221 209
imp 40219 40222
imp 40217 40223
all 40224
= 256 261
imp 40226 89
all 40227
imp 40228 89
+ 37341 132
= 40230 270
= 1006 270
imp 40232 209
imp 40231 40233
imp 40229 40234
all 40235
all 40236
= 580 344
= 583 344
imp 40239 209
imp 40238 40240
imp 578 40241
all 40242
all 40243
all 40244
all 40245
spec 592 282 3102
spec 40246 1 40247
spec 34026 5 40248
spec 40237 117 40249
spec 40225 17 40250
spec 40213 132 40251
mp 178 40252 3102
mp 40199 40253 3102
mp 40193 40254 3102
mp 39148 40206 40255
= 256 173
imp 40257 89
all 40258
imp 40259 89
+ 34168 132
= 40261 289
+ 58 17
= 40263 289
imp 40264 32863
imp 40262 40265
imp 40260 40266
= 1347 280
imp 40268 89
all 40269
imp 40270 89
+ 37487 254
= 40272 263
+ 38006 117
= 40274 263
imp 40275 209
imp 40273 40276
imp 40271 40277
all 40278
= 1255 261
imp 40280 89
all 40281
imp 40282 89
+ 37341 282
= 40284 270
imp 40285 40233
imp 40283 40286
all 40287
all 40288
spec 34026 117 40248
spec 40289 5 40290
spec 40279 132 40291
spec 40267 17 40292
mp 40190 40293 3102
mp 40193 40294 3102
mp 40199 40295 3102
mp 34278 40256 40296
mp 23380 3102 40297
+ 40191 5
= 40192 40299
= 9288 42
imp 40301 23380
spec 33952 5 33953
spec 40302 40191 40303
= 40261 1
= 40207 40263
subst 3765 132 17 40297 3782
refl 40198
law 40308
subst 40306 17 132 40307 40309
= 1 40207
subst 40311 40198 282 3102 40309
subst 24029 40198 40299 40310 40312
subst 40305 282 40299 40313 3102
mp 40300 40304 40314
mp 613 40298 40315
intro 40316
intro 40317
mp 40199 3102 3102
intro 40319
intro 40320
mp 40201 3102 40321
intro 40322
dne 40323
mp 40199 40318 40324
intro 40325
mp 178 3102 3102
intro 40327
intro 40328
mp 40201 3102 40329
intro 40330
dne 40331
mp 178 40326 40332
intro 40333
+ 2542 17
= 40335 289
imp 40336 89
imp 19042 40337
imp 40338 89
subst 40339 254 198 3102 3102
mp 40202 40334 40340
intro 40341
mp 40193 3102 3102
intro 40343
intro 40344
mp 40195 3102 40345
intro 40346
dne 40347
mp 40193 40342 40348
intro 40349
mp 40190 3102 3102
intro 40351
intro 40352
mp 40195 3102 40353
intro 40354
dne 40355
mp 40190 40350 40356
intro 40357
= 256 5
imp 40359 89
all 40360
imp 40361 89
+ 7583 132
= 40363 289
imp 40364 89
imp 40362 40365
imp 40366 89
subst 40367 254 198 3102 3102
mp 40196 40358 40368
mp 23383 3102 40369
intro 40370
gen 40371
mp 40169 40186 40372
intro 40373
dne 40374
intro 40375
intro 40376
gen 40377
gen 40378
gen 40379
gen 40380
gen 40381
gen 40382
mp 625 40166 40383
intro 40384
s 33956
+ 40386 1
= 40387 33956
imp 40388 89
all 40389
imp 40390 89
spec 186 580 3102
+ 33970 1
= 40393 33956
imp 40394 89
all 40395
imp 40396 89
= 40387 33970
imp 40398 89
all 40399
imp 40400 89
+ 19214 254
s 40402
+ 40403 1
* 1346 17
+ 40405 132
= 40404 40406
imp 40407 89
all 40408
imp 40409 89
+ 40406 1
= 40411 5
imp 40412 89
all 40413
imp 40414 89
= 40404 5
imp 40416 89
all 40417
imp 40418 89
imp 40415 40419
imp 40410 40420
* 1254 132
+ 40422 282
s 40423
+ 40424 1
= 40425 17
imp 40426 89
all 40427
imp 40428 89
= 40425 5
imp 40430 89
all 40431
imp 40432 89
imp 113 40433
imp 40429 40434
all 40435
s 580
spec 130 40437 3102
spec 40436 583 40438
spec 40421 580 40439
+ 18815 255
+ 40441 1
= 40442 33970
imp 40443 89
all 40444
imp 40445 89
= 40387 40441
imp 40447 89
all 40448
imp 40449 89
+ 19214 1346
= 40404 40451
imp 40452 89
all 40453
imp 40454 89
+ 40451 1
= 40456 5
imp 40457 89
all 40458
imp 40459 89
imp 40460 40419
imp 40455 40461
+ 579 261
spec 40436 40463 40438
spec 40462 583 40464
+ 18815 261
+ 40466 1
= 40467 40441
imp 40468 89
all 40469
imp 40470 89
= 40387 40466
imp 40472 89
all 40473
imp 40474 89
+ 19214 255
= 40404 40476
imp 40477 89
all 40478
imp 40479 89
+ 40476 1
= 40481 5
imp 40482 89
all 40483
imp 40484 89
imp 40485 40419
imp 40480 40486
+ 579 280
spec 40436 40488 40438
spec 40487 40463 40489
= 40437 40488
= 40386 1
imp 40492 40419
spec 115 40437 3102
spec 40493 40488 40494
= 1 40466
addS 579 117
law 40497
refl 40488
law 40499
subst 40496 40488 40437 40498 40500
mp 40491 40495 40501
mp 40475 40490 40502
+ 18815 1
= 40504 18815
imp 40505 89
all 40506
imp 40507 89
+ 19214 1
= 40509 19214
imp 40510 89
all 40511
imp 40512 89
+ 19214 5
= 40481 40514
imp 40515 89
all 40516
imp 40517 89
imp 40362 40518
imp 40513 40519
+ 40422 1
= 40521 40422
imp 40522 89
all 40523
imp 40524 89
+ 40422 17
+ 40526 1
+ 40422 5
= 40527 40528
imp 40529 89
all 40530
imp 40531 89
imp 113 40532
imp 40525 40533
all 40534
* 1236 254
+ 40536 1
= 40537 117
imp 40538 89
all 40539
imp 40540 89
+ 40536 17
+ 40542 1
= 40543 140
imp 40544 89
all 40545
imp 40546 89
imp 113 40547
imp 40541 40548
all 40549
all 40550
spec 149 579 3102
spec 40551 579 40552
spec 40535 280 40553
spec 40520 261 40554
spec 97 579 3102
mp 40508 40555 40556
mp 578 40557 3102
mp 40471 40503 40558
mp 40450 40465 40559
+ 2515 1
= 40561 33970
imp 40562 89
all 40563
imp 40564 89
= 40442 2515
imp 40566 89
all 40567
imp 40568 89
= 40456 40405
imp 40570 89
all 40571
imp 40572 89
+ 40405 1
= 40574 5
imp 40575 89
all 40576
imp 40577 89
imp 40578 40460
imp 40573 40579
+ 40422 1254
+ 40581 1
= 40582 17
imp 40583 89
all 40584
imp 40585 89
= 40582 5
imp 40587 89
all 40588
imp 40589 89
imp 113 40590
imp 40586 40591
all 40592
spec 130 40463 3102
spec 40593 582 40594
spec 40580 583 40595
* 255 173
+ 40597 1
= 40598 2515
imp 40599 89
all 40600
imp 40601 89
= 40442 40597
imp 40603 89
all 40604
imp 40605 89
* 1346 280
= 40456 40607
imp 40608 89
all 40609
imp 40610 89
+ 40607 1
= 40612 5
imp 40613 89
all 40614
imp 40615 89
imp 40616 40460
imp 40611 40617
* 261 6
spec 40593 40619 40594
spec 40618 582 40620
= 40463 40619
= 40441 1
imp 40623 40460
spec 115 40463 3102
spec 40624 40619 40625
= 1 40597
mulS 261 5
law 40628
refl 40619
law 40630
subst 40627 40619 40463 40629 40631
mp 40622 40626 40632
mp 40606 40621 40633
= 40612 2573
imp 40635 89
all 40636
imp 40637 89
imp 19042 40638
imp 19213 40639
= 1255 1254
imp 40641 89
all 40642
imp 40643 89
* 1254 17
+ 40645 1
= 40646 1488
imp 40647 89
all 40648
imp 40649 89
imp 113 40650
imp 40644 40651
all 40652
= 1237 117
imp 40654 89
all 40655
imp 40656 89
* 1236 17
+ 40658 1
= 40659 153
imp 40660 89
all 40661
imp 40662 89
imp 113 40663
imp 40657 40664
all 40665
all 40666
spec 162 261 3102
spec 40667 261 40668
spec 40653 6 40669
spec 40640 1 40670
mp 19209 40671 19247
mp 191 40672 3102
mp 40602 40634 40673
mp 40569 40596 40674
= 583 583
spec 40563 17 3102
mp 40676 40677 34084
intro 40678
mp 40565 40675 40679
mp 40446 40560 40680
mp 40401 40440 40681
= 583 580
= 33970 1
imp 40684 40415
spec 115 583 3102
spec 40685 580 40686
= 1 33956
refl 580
law 40689
subst 40688 580 254 3102 40690
subst 40684 254 580 40691 3102
mp 40683 40687 40692
mp 40397 40682 40693
mp 40391 40392 40694
intro 40695
imp 209 89
spec 573 1 3102
spec 572 5 40698
mp 40697 40699 3102
mp 191 40696 40700
intro 40701
dne 40702
intro 40703
intro 40704
intro 40705
gen 40706
gen 40707
gen 40708
gen 40709
gen 40710
gen 40711
mp 593 40385 40712
intro 40713
imp 4128 89
spec 214 5 36532
mp 209 40716 26382
spec 39123 1 39124
subst 4128 1 5 3102 4136
mp 109 40718 40719
mp 113 3102 40720
intro 40721
mp 40715 40717 40722
intro 40723
gen 40724
gen 40725
mp 574 40714 40726
intro 40727
= 448 132
imp 40729 89
imp 447 40730
imp 40731 89
imp 40732 89
all 40733
imp 40734 89
imp 40735 89
all 40736
imp 40737 89
imp 418 40738
spec 460 5 3102
spec 40739 1 40740
mp 418 40741 26530
imp 39701 89
imp 26562 196
imp 612 89
all 40745
imp 40746 89
imp 818 40747
imp 40748 89
imp 40744 40749
imp 40750 89
imp 40751 89
all 40752
imp 40753 89
spec 40752 5 3102
imp 549 39890
imp 612 39794
all 40757
imp 39900 39821
all 40759
all 40760
spec 560 117 3102
spec 40761 17 40762
spec 40758 5 40763
spec 40756 1 40764
mp 452 40765 3102
mp 556 40755 40766
intro 40767
mp 40754 3102 40768
intro 40769
gen 40770
mp 454 3102 40771
intro 40772
dne 40773
mp 40743 3102 40774
intro 40775
gen 40776
mp 457 40742 40777
intro 40778
dne 40779
mp 569 3102 40780
intro 40781
= 0 0
imp 196 40783
+ 20542 1
= 40785 17
imp 40786 89
imp 497 40787
imp 40788 89
imp 40789 89
all 40790
imp 40791 89
imp 418 40792
imp 40793 89
imp 40784 40794
imp 40795 89
spec 567 0 3102
intro 15520
mp 40784 3102 40798
imp 418 26521
spec 194 0 3102
spec 40800 1 40801
mp 418 40802 3102
mp 4124 40803 25670
intro 40804
dne 40805
intro 40806
mp 40793 40799 40807
intro 40808
mp 40796 40797 40809
intro 40810
mp 569 3102 40811
intro 40812
mp 197 40782 40813
intro 40814
dne 40815
gen 40816
gen 40817
mp 571 40728 40818
intro 40819
spec 40800 17 40801
imp 191 418
imp 38986 40822
spec 38923 198 38924
spec 40823 17 40824
spec 40175 1 40176
mp 102 40826 26483
mp 424 40825 40827
mp 447 3102 3102
intro 40829
intro 40830
mp 451 3102 40831
intro 40832
dne 40833
mp 447 40828 40834
mp 468 40821 40835
mp 39910 40836 26158
intro 40837
dne 40838
intro 40839
mp 539 3102 40840
spec 550 1 3102
mp 452 40842 3102
intro 40843
intro 40844
mp 553 40841 40845
intro 40846
intro 40847
gen 40848
gen 40849
gen 40850
gen 40851
mp 561 40820 40852
intro 40853
+ 254 2102
= 13272 40855
imp 40856 89
all 40857
imp 40858 89
imp 40859 89
all 40860
imp 40861 89
spec 40860 1 3102
= 518 516
spec 15167 5 3102
+ 132 20622
= 1 40866
refl 516
law 40868
subst 40867 516 518 3102 40869
mp 40864 40865 40870
intro 40871
mp 15169 40863 40872
intro 40873
mp 40862 3102 40874
intro 40875
gen 40876
mp 521 3102 40877
intro 40878
dne 40879
mp 15172 3102 40880
intro 40881
gen 40882
mp 524 3102 40883
intro 40884
dne 40885
intro 40886
gen 40887
gen 40888
gen 40889
mp 538 40854 40890
intro 40891
imp 481 89
all 40893
imp 40894 89
imp 39780 89
all 40896
imp 40897 89
spec 40896 1 3102
imp 549 39780
imp 612 39807
all 40901
imp 39900 39833
all 40903
all 40904
spec 485 117 3102
spec 40905 17 40906
spec 40902 5 40907
spec 40900 1 40908
mp 452 40909 3102
mp 481 40899 40910
intro 40911
mp 40898 3102 40912
intro 40913
gen 40914
mp 454 3102 40915
intro 40916
dne 40917
mp 40895 3102 40918
intro 40919
gen 40920
mp 457 40742 40921
intro 40922
dne 40923
mp 512 3102 40924
intro 40925
= 5 5
imp 196 40927
+ 59 17
= 40929 17
imp 40930 89
all 40931
imp 40932 89
imp 40933 89
imp 191 40934
imp 40935 89
imp 418 40936
imp 40937 89
imp 40928 40938
imp 40939 89
spec 510 5 3102
intro 3759
mp 40928 3102 40942
mp 40937 40943 40807
intro 40944
mp 40940 40941 40945
intro 40946
mp 512 3102 40947
intro 40948
mp 197 40926 40949
intro 40950
dne 40951
gen 40952
gen 40953
mp 514 40892 40954
intro 40955
mp 464 3102 40840
mp 447 3102 40834
spec 472 5 3102
mp 451 3102 39928
intro 40960
dne 40961
mp 449 40959 40962
intro 40963
mp 474 40958 40964
intro 40965
intro 40966
mp 478 40957 40967
intro 40968
intro 40969
gen 40970
gen 40971
gen 40972
gen 40973
mp 486 40956 40974
intro 40975
imp 39695 89
all 40977
imp 40978 89
imp 39708 89
all 40980
imp 40981 89
= 7 173
imp 40983 89
all 40984
imp 40985 89
+ 38006 5
= 40987 132
imp 40988 89
all 40989
imp 40990 89
imp 40991 89
imp 40986 40992
imp 40993 89
imp 40994 89
all 40995
spec 442 1 3102
spec 441 17 40997
+ 37341 1
= 40999 254
imp 41000 89
imp 36333 41001
imp 41002 89
imp 41003 89
all 41004
imp 41005 89
imp 41006 89
all 41007
imp 41008 89
+ 579 1
= 41010 282
imp 41011 89
imp 36415 41012
imp 41013 89
imp 41014 89
all 41015
imp 41016 89
imp 41017 89
all 41018
imp 41019 89
spec 41018 1 3102
imp 1005 40989
imp 41022 89
spec 41004 5 3102
mp 40988 34128 3102
intro 41025
mp 41023 41024 41026
intro 41027
mp 41006 41021 41028
intro 41029
mp 41020 3102 41030
intro 41031
gen 41032
mp 40990 3102 41033
intro 41034
dne 41035
intro 41036
mp 40991 3102 3102
intro 41038
intro 41039
mp 40993 3102 41040
intro 41041
dne 41042
mp 40991 41037 41043
intro 41044
mp 40986 3102 3102
intro 41046
intro 41047
mp 40993 3102 41048
intro 41049
dne 41050
mp 40986 41045 41051
intro 41052
mp 40994 41053 3102
mp 41009 3102 41054
intro 41055
gen 41056
mp 40996 40998 41057
intro 41058
dne 41059
subst 40982 198 5 38023 41060
mp 40979 3102 41061
intro 41062
gen 41063
mp 201 38005 41064
intro 41065
dne 41066
intro 41067
gen 41068
gen 41069
mp 461 40976 41070
intro 41071
= 431 173
imp 41073 89
all 41074
imp 41075 89
imp 41076 89
imp 429 41077
imp 41078 89
imp 41079 89
all 41080
imp 41081 89
imp 441 41082
all 41083
= 40987 0
imp 41085 89
all 41086
imp 41087 89
imp 41088 89
imp 40986 41089
imp 41090 89
imp 41091 89
all 41092
imp 41093 89
ind 441
+ 58 0
= 41096 0
imp 41097 89
all 41098
imp 41099 89
imp 41100 89
imp 424 41101
imp 41102 89
spec 41092 0 3102
* 198 0
+ 41105 0
= 41106 0
spec 41098 0 3102
* 6 0
+ 41109 0
= 41110 1
mul0 198
law 41112
add0 41105
law 41114
subst 41111 41105 0 41113 41115
mp 41107 41108 41116
intro 41117
mp 41100 38915 41118
intro 41119
mp 41103 41104 41120
intro 41121
mp 41094 41095 41122
+ 582 5
= 41124 280
imp 41125 89
all 41126
imp 41127 89
imp 41128 89
imp 36333 41129
imp 41130 89
imp 41131 89
all 41132
imp 41133 89
mp 435 3102 3102
intro 41135
intro 41136
mp 437 3102 41137
intro 41138
dne 41139
+ 33958 5
= 41141 261
imp 41142 89
all 41143
imp 41144 89
imp 41145 89
imp 36415 41146
imp 41147 89
imp 41148 89
all 41149
imp 41150 89
= 6 280
imp 41152 89
+ 2397 1
= 41154 261
imp 41155 89
all 41156
imp 41157 89
+ 582 173
= 41159 280
imp 41160 89
all 41161
imp 41162 89
imp 41163 89
imp 41158 41164
imp 41165 89
spec 41149 6 3102
imp 37231 89
+ 18992 1
= 41169 5
imp 41170 89
all 41171
imp 41172 89
imp 41168 41173
imp 19042 41174
spec 215 6 3102
spec 41175 280 41176
mp 33155 41177 3102
mp 41153 41178 3102
mp 41158 3102 41179
+ 430 6
= 41181 173
spec 41161 1 3102
+ 579 173
= 41184 1
s 431
s 33945
= 41187 198
refl 41186
law 41189
subst 41188 431 17 3102 41190
addS 430 5
law 41192
subst 41185 41186 173 41191 41193
mp 41182 41183 41194
intro 41195
mp 41163 41180 41196
intro 41197
mp 41166 41167 41198
intro 41199
mp 41151 3102 41200
intro 41201
+ 582 0
= 41203 280
imp 41204 89
all 41205
imp 41206 89
imp 41207 89
imp 34329 41208
imp 41209 89
spec 41149 0 3102
spec 424 117 3102
mp 34329 3102 41212
* 280 198
+ 41214 0
= 41215 173
spec 41205 198 3102
+ 40619 0
= 41218 1
+ 430 280
= 40463 1
+ 64 1
+ 64 173
= 41222 41223
= 1 261
subst 38993 6 280 3102 39222
refl 280
law 41227
subst 41225 280 6 41226 41228
+ 58 6
refl 41230
law 41231
subst 41224 6 280 41229 41232
subst 41221 41181 173 41194 41233
mulS 280 1
law 41235
add0 41214
law 41237
subst 41219 41214 41220 41236 41238
subst 41219 41220 173 41234 41239
mp 41216 41217 41240
intro 41241
mp 41207 41213 41242
intro 41243
mp 41210 41211 41244
intro 41245
mp 41151 3102 41246
intro 41247
mp 41153 41202 41248
intro 41249
dne 41250
mp 41151 3102 41251
intro 41252
gen 41253
mp 434 41140 41254
intro 41255
dne 41256
intro 41257
mp 437 3102 34112
intro 41259
dne 41260
mp 429 41258 41261
mp 41134 3102 41262
intro 41263
gen 41264
mp 440 3102 41265
intro 41266
dne 41267
intro 41268
gen 41269
mp 41084 41123 41270
gen 41271
mp 443 41072 41272
intro 41273
gen 40827
mp 425 41274 41275
intro 41276
spec 203 1 3102
mp 197 41278 40805
intro 41279
gen 41280
mp 420 41277 41281
intro 41282
= 51 230
imp 41284 89
all 41285
imp 41286 89
imp 41287 89
imp 228 41288
imp 41289 89
= 51 272
imp 41291 89
all 41292
imp 41293 89
imp 41294 89
imp 269 41295
imp 41296 89
= 51 307
imp 41298 89
all 41299
imp 41300 89
imp 41301 89
imp 305 41302
imp 41303 89
+ 360 29493
+ 41305 5043
= 41306 19989
imp 41307 89
all 41308
imp 41309 89
imp 41310 89
all 41311
imp 41312 89
+ 29231 22827
+ 41314 5043
= 41315 16130
imp 41316 89
all 41317
imp 41318 89
imp 41319 89
all 41320
imp 41321 89
imp 41322 89
imp 41313 41323
imp 41324 89
imp 41325 89
imp 19987 41326
imp 41327 89
imp 329 41328
imp 41304 41329
imp 298 41330
imp 41297 41331
imp 260 41332
all 41333
all 41334
all 41335
all 41336
all 41337
imp 41290 388
imp 41339 89
imp 41340 89
imp 41338 41341
imp 41342 89
imp 41343 89
imp 253 41344
imp 41345 89
imp 41346 89
imp 41290 41347
imp 41348 89
imp 41349 89
all 41350
imp 41351 89
imp 41352 89
all 41353
imp 41354 89
imp 41355 89
all 41356
imp 41357 89
spec 409 51 3102
s 3497
= 222 41360
imp 41361 89
all 41362
imp 41363 89
* 1 41360
+ 41365 51
= 51 41366
imp 41367 89
all 41368
imp 41369 89
imp 41370 89
imp 41364 41371
imp 41372 89
* 255 51
s 41374
= 262 41375
imp 41376 89
all 41377
imp 41378 89
* 1 41375
+ 41380 132
= 51 41381
imp 41382 89
all 41383
imp 41384 89
imp 41385 89
imp 41379 41386
imp 41387 89
* 299 51
s 41389
= 174 41390
imp 41391 89
all 41392
imp 41393 89
* 1 41390
+ 41395 17
= 51 41396
imp 41397 89
all 41398
imp 41399 89
imp 41400 89
imp 41394 41401
imp 41402 89
imp 329 29256
imp 41403 41404
imp 298 41405
imp 41388 41406
imp 260 41407
all 41408
all 41409
all 41410
all 41411
all 41412
imp 41373 388
imp 41414 89
imp 41415 89
imp 41413 41416
imp 41417 89
imp 41418 89
imp 253 41419
imp 41420 89
imp 41421 89
imp 41373 41422
imp 41423 89
imp 41424 89
all 41425
imp 41426 89
imp 41427 89
all 41428
imp 41429 89
spec 41356 51 3102
= 0 246
imp 41432 89
all 41433
imp 41434 89
imp 41435 89
imp 244 41436
imp 41437 89
= 0 291
imp 41439 89
all 41440
imp 41441 89
imp 41442 89
imp 288 41443
imp 41444 89
= 0 322
imp 41446 89
all 41447
imp 41448 89
imp 41449 89
imp 320 41450
imp 41451 89
+ 4710 29198
+ 41453 1989
= 41454 2015
imp 41455 89
all 41456
imp 41457 89
imp 41458 89
all 41459
imp 41460 89
+ 1306 29208
+ 41462 1989
= 41463 2023
imp 41464 89
all 41465
imp 41466 89
imp 41467 89
all 41468
imp 41469 89
imp 41470 89
imp 41461 41471
imp 41472 89
imp 41473 89
imp 1983 41474
imp 41475 89
imp 41452 41476
imp 41403 41477
imp 41445 41478
imp 41388 41479
imp 260 41480
all 41481
all 41482
all 41483
all 41484
all 41485
imp 41438 89
imp 41373 41487
imp 41488 89
imp 41489 89
imp 41486 41490
imp 41491 89
imp 41492 89
imp 41438 41493
imp 41494 89
imp 41495 89
imp 41373 41496
imp 41497 89
imp 41498 89
all 41499
imp 41500 89
spec 41428 0 3102
= 238 41360
imp 41503 89
all 41504
imp 41505 89
+ 41365 0
= 0 41507
imp 41508 89
all 41509
imp 41510 89
imp 41511 89
imp 41506 41512
imp 41513 89
= 281 41375
imp 41515 89
all 41516
imp 41517 89
+ 41380 117
= 0 41519
imp 41520 89
all 41521
imp 41522 89
imp 41523 89
imp 41518 41524
imp 41525 89
= 7 41390
imp 41527 89
all 41528
imp 41529 89
+ 41395 5
= 0 41531
imp 41532 89
all 41533
imp 41534 89
imp 41535 89
imp 41530 41536
imp 41537 89
imp 41538 2059
imp 41403 41539
imp 41526 41540
imp 41388 41541
imp 260 41542
all 41543
all 41544
all 41545
all 41546
all 41547
imp 41514 89
imp 41373 41549
imp 41550 89
imp 41551 89
imp 41548 41552
imp 41553 89
imp 41554 89
imp 41514 41555
imp 41556 89
imp 41557 89
imp 41373 41558
imp 41559 89
spec 41499 51 3102
+ 221 0
= 41562 41360
spec 41362 0 3102
= 41562 1
= 1 41360
= 41360 1
= 41360 198
refl 41360
law 41569
subst 41568 3497 51 3789 41570
subst 41567 221 4068 4089 41571
subst 41566 41360 4068 41572 41570
= 41562 37265
refl 41562
law 41575
subst 41574 221 4068 4089 41576
subst 41565 7631 4068 7635 41577
subst 41565 4068 41360 41573 41578
mp 41563 41564 41579
intro 41580
mp 41364 3102 41581
* 0 41360
+ 41583 51
= 51 41584
spec 41368 0 3102
= 1 41584
= 41584 1
+ 0 51
spec 3 51 3102
= 41584 37260
= 41583 1
* 0 4068
spec 49 4068 3102
= 41583 48
refl 41583
law 41596
subst 41595 41360 4068 41572 41597
subst 41592 41593 0 41594 41598
refl 41584
law 41600
subst 41591 41583 0 41599 41601
subst 41588 41589 51 41590 41602
subst 41587 41584 51 41603 41601
mp 41585 41586 41604
intro 41605
mp 41370 41582 41606
intro 41607
mp 41373 3102 41608
= 4068 41360
spec 41504 51 3102
mp 41610 41611 41573
intro 41612
mp 41506 3102 41613
+ 41583 0
= 0 41615
spec 41509 0 3102
= 1 41615
= 41615 1
+ 0 0
add0 0
law 41621
= 41615 37265
refl 41615
law 41624
subst 41623 41583 0 41599 41625
subst 41619 41620 0 41622 41626
subst 41618 41615 0 41627 41625
mp 41616 41617 41628
intro 41629
mp 41511 41614 41630
intro 41631
mp 41514 3102 41632
= 256 254
imp 41634 89
all 41635
imp 41636 89
spec 186 132 3102
= 2 254
imp 41639 89
all 41640
imp 41641 89
= 1347 0
imp 41643 89
all 41644
imp 41645 89
imp 102 27952
imp 41646 41647
spec 27965 0 27966
spec 41648 132 41649
mp 260 41650 3102
spec 102 132 3102
mp 41642 41651 41652
mp 41637 41638 41653
intro 41654
dne 41655
intro 41656
intro 41657
intro 41658
intro 41659
intro 41660
gen 41661
gen 41662
gen 41663
gen 41664
gen 41665
mp 41548 3102 41666
mp 41514 41609 41632
intro 41668
mp 41551 41667 41669
intro 41670
mp 41554 41633 41671
intro 41672
mp 41557 41609 41673
intro 41674
mp 41560 41561 41675
intro 41676
mp 41501 41502 41677
intro 41678
mp 41430 41431 41679
intro 41680
mp 41358 41359 41681
intro 41682
gen 41683
gen 41684
gen 41685
mp 414 41283 41686
intro 41687
spec 19055 1 19056
spec 25385 5 41689
spec 33539 1 33540
mp 113 41691 3102
mp 192 41692 3102
mp 191 41690 41693
mp 209 41694 3102
mp 25410 25411 41695
intro 41696
dne 41697
intro 41698
intro 41699
gen 41700
gen 41701
mp 220 41688 41702
intro 41703
mp 197 41278 3102
= 262 117
imp 41706 89
all 41707
imp 41708 89
spec 41707 1 3102
+ 261 5
= 41711 1
= 1 138
refl 140
law 41714
subst 41713 140 17 3102 41715
subst 463 17 140 41716 4153
= 41711 133
+ 51 13353
+ 117 198
+ 132 6
= 1 41721
= 41721 1
+ 117 238
+ 132 6907
= 41725 1
+ 51 118
+ 51 13305
= 41728 238
spec 9289 1 9290
refl 41727
law 41731
subst 41729 118 13353 41730 41732
+ 132 238
+ 51 133
= 41734 41735
spec 9258 51 9259
spec 41736 1 41737
subst 41726 41727 41719 41733 41738
= 41721 133
refl 41720
law 41741
subst 41740 198 238 37279 41742
subst 41723 41724 41719 41739 41743
subst 41722 41720 41719 41744 41742
+ 35506 1
+ 34915 5
= 41747 1
+ 34915 1
= 41749 41735
spec 6911 117 6912
spec 41750 1 41751
subst 41748 41727 41719 41733 41752
= 41711 13
refl 281
law 41755
subst 41754 280 35506 35719 41756
subst 41712 41746 41719 41753 41757
subst 41712 41719 41720 41745 41758
subst 41718 198 5 38023 41759
subst 41712 140 17 41717 41760
mp 25380 41710 41761
intro 41762
mp 41709 3102 41763
intro 41764
gen 41765
mp 201 41705 41766
intro 41767
dne 41768
mp 25383 3102 41769
intro 41770
= 117 118
subst 41772 0 1 25670 25678
subst 19337 25 5 3102 41773
mp 37 3102 41774
intro 41775
dne 41776
mp 25383 3102 41777
intro 41778
mp 197 41771 41779
intro 41780
dne 41781
mp 25383 3102 41782
intro 41783
gen 41784
mp 112 3102 41785
intro 41786
dne 41787
intro 41788
intro 41789
gen 41790
gen 41791
mp 216 41704 41792
intro 41793
imp 191 89
= 8 173
imp 41796 89
all 41797
imp 41798 89
imp 41795 41799
all 41800
imp 211 41801
all 41802
imp 102 89
imp 41804 1863
all 41805
ind 211
mp 102 3102 26483
intro 41808
dne 41809
intro 41810
gen 41811
mp 41806 41807 41812
= 25 280
imp 41814 89
all 41815
imp 41816 89
spec 180 1 3102
spec 179 17 41818
imp 38950 822
spec 41820 1 3102
imp 1054 40190
spec 180 17 3102
spec 41822 1 41823
mp 126 41824 3102
subst 19052 198 5 38023 41825
mp 25383 3102 41826
intro 41827
mp 753 41821 41828
mp 745 41819 41829
subst 38946 198 5 38023 41830
mp 41817 3102 41831
intro 41832
gen 41833
mp 201 41705 41834
intro 41835
dne 41836
mp 41799 3102 41837
intro 41838
spec 102 6 3102
subst 38875 0 1 25670 41840
mp 41799 3102 41841
intro 41842
mp 197 41839 41843
intro 41844
dne 41845
intro 41846
gen 41847
intro 41848
gen 41849
mp 41803 41813 41850
mp 212 41794 41851
intro 41852
= 198 0
imp 41854 89
= 6 198
imp 41856 89
all 41857
imp 41858 89
imp 41855 41859
imp 203 41860
all 41861
imp 40783 89
= 0 198
imp 41864 89
all 41865
imp 41866 89
imp 41863 41867
ind 203
mp 40783 3102 15520
intro 41870
dne 41871
intro 41872
mp 41868 41869 41873
= 198 198
spec 41857 1 3102
refl 198
law 41877
mp 41875 41876 41878
intro 41879
intro 41880
intro 41881
gen 41882
mp 41862 41874 41883
mp 204 41853 41884
intro 41885
mp 191 41690 3102
spec 115 1 3102
spec 114 5 41888
subst 488 5 1 3102 3759
mp 4128 41889 41890
mp 209 41887 41891
mp 25410 25411 41892
intro 41893
intro 41894
gen 41895
gen 41896
mp 195 41886 41897
intro 41898
nz 1
law 41900
+ 5 198
= 41902 18618
+ 1 6
= 41904 37265
= 6 0
imp 41905 41906
+ 1 173
= 41908 13
= 173 5
imp 41909 41910
all 41911
spec 46 198 3102
spec 41912 0 41913
spec 41907 5 41914
+ 17 6
= 41916 1
subst 37215 5 18618 25769 3102
+ 17 6907
= 41919 1
+ 17 238
= 41921 37225
spec 35011 51 35012
spec 41922 1 41923
subst 41920 6909 37212 37223 41924
= 41916 25
refl 41902
law 41927
subst 41926 198 238 37279 41928
subst 41917 36173 37212 41925 41929
subst 41917 37212 7 37254 41930
subst 41917 7 18618 41918 41931
mp 41903 41915 41932
mp 41854 41901 41933
mp 89 3102 41934
intro 41935
gen 41936
mp 184 3102 41937
intro 41938
dne 41939
intro 41940
gen 41941
mp 187 41899 41942
intro 41943
spec 39232 1 3102
+ 280 5
= 41946 198
subst 488 5 25 25648 3759
= 41946 1
+ 51 42
s 25
s 140
= 1 41952
= 41952 1
+ 42 51
+ 1946 51
= 41956 1
+ 1 37216
spec 36174 17 36176
+ 1 37234
+ 5 35702
= 41961 8
refl 41960
law 41963
subst 41962 37234 37216 37643 41964
= 25412 35009
spec 22 17 34719
spec 41966 51 41967
subst 41957 41960 41958 41965 41968
subst 41957 41958 41950 41959 41969
s 42
= 1 41956
+ 42 0
s 41973
+ 1946 0
s 41975
= 41976 198
add0 42
law 41978
refl 41974
law 41980
subst 41977 41973 42 41979 41981
addS 42 0
law 41983
subst 41957 41974 41971 41982 41984
refl 41955
law 41986
subst 41972 41955 41971 41985 41987
= 41952 198
refl 41951
law 41990
subst 41989 25 42 25328 41991
subst 41954 41971 41955 41988 41992
subst 41954 41955 41950 41970 41993
subst 41953 41951 41950 41994 41991
+ 35506 5
= 41996 1
+ 51 140
= 41998 238
refl 37225
law 42000
subst 41999 25 42 25328 42001
= 41746 41727
spec 6911 17 6912
spec 42003 1 42004
subst 41997 37225 41950 42002 42005
= 41946 13
refl 174
law 42008
subst 42007 173 37216 37656 42009
subst 41949 37224 41950 42006 42010
subst 41949 41950 41951 41995 42011
subst 41947 25 5 41948 42012
mp 175 41945 42013
intro 42014
mp 39234 3102 42015
intro 42016
gen 42017
mp 112 3102 42018
intro 42019
dne 42020
intro 42021
gen 42022
gen 42023
mp 181 41944 42024
intro 42025
spec 135 1 3102
+ 118 5
= 42028 18
= 13306 118
= 13305 117
imp 42030 42031
= 25547 8
= 13147 5
imp 42033 42034
all 42035
spec 40 118 3102
spec 42036 17 42037
spec 42032 5 42038
+ 13305 17
= 42040 1
+ 1 1946
+ 138 5
= 1 42043
= 42043 1
+ 1895 5
= 42046 1
+ 5 13353
spec 32 117 35027
+ 17 13305
= 42050 25
refl 35009
law 42052
subst 42051 118 13353 41730 42053
+ 17 133
= 25421 42055
spec 34683 117 34684
spec 42056 1 42057
subst 42047 35009 42048 42054 42058
subst 42047 42048 42042 42049 42059
= 42043 13
refl 164
law 42062
subst 42061 140 1946 28880 42063
subst 42045 25412 42042 42060 42064
subst 42044 164 42042 42065 42063
+ 13353 5
+ 25292 17
= 42068 1
+ 1 140
+ 5 138
= 42071 8
refl 42070
law 42073
subst 42072 140 1946 28880 42074
+ 25292 1
= 42076 13288
spec 22 117 34719
spec 42077 5 42078
subst 42069 42070 42042 42075 42079
= 42040 42
refl 42028
law 42082
subst 42081 118 13353 41730 42083
subst 42041 42067 42042 42080 42084
subst 42041 42042 164 42066 42085
subst 42041 164 18 3102 42086
mp 42029 42039 42087
mp 119 42027 42088
intro 42089
mp 137 3102 42090
intro 42091
gen 42092
mp 167 3102 42093
intro 42094
dne 42095
intro 42096
gen 42097
gen 42098
gen 42099
mp 172 42026 42100
intro 42101
+ 2120 1
= 42103 151
imp 42104 89
all 42105
imp 42106 89
+ 20572 1
= 42108 2120
imp 42109 89
all 42110
imp 42111 89
+ 20769 517
+ 2120 42113
= 42114 151
spec 42110 42113 3102
+ 2084 64
+ 20572 42117
= 42118 2542
= 1 13145
refl 925
law 42121
subst 42120 925 132 3102 42122
subst 3765 132 925 42123 3782
* 13145 5
+ 2084 42125
+ 20572 42126
* 13145 1
= 42127 42128
= 1 13305
refl 118
law 42131
subst 42130 118 17 3102 42132
subst 463 17 118 42133 4153
= 42127 1
+ 20769 20711
+ 7583 42136
+ 64 42137
* 925 118
* 13145 13305
= 1 42140
= 42140 1
* 25299 13353
+ 17 282
* 42144 25292
= 42145 1
+ 64 20769
+ 7583 20711
+ 42147 42148
+ 20893 2084
+ 2394 20722
+ 42150 42151
= 42152 1
+ 20769 42148
+ 64 42154
+ 2084 42151
+ 20893 42156
= 42157 35391
+ 2084 13283
+ 2394 36686
= 42159 42160
spec 37699 7583 37700
spec 42161 20711 42162
refl 42155
law 42164
subst 42158 42154 42137 42163 42165
+ 42150 1
+ 20893 36686
= 42167 42168
spec 35497 20769 35498
spec 42169 42148 42170
subst 42153 42155 42138 42166 42171
* 5 13353
* 254 13353
+ 42173 42174
* 17 25292
* 282 25292
+ 42176 42177
= 42178 1
+ 42147 42174
+ 42150 42177
= 42181 42167
= 42177 1
+ 1540 2120
+ 2100 20572
= 42185 1
+ 7583 2120
+ 2394 20572
= 42188 13283
spec 13316 117 13317
refl 42187
law 42191
subst 42189 2120 20711 42190 42192
+ 1 20572
= 42185 42194
refl 42184
law 42196
subst 42195 1540 7583 13318 42197
subst 42186 42187 42148 42193 42198
spec 26432 1 26433
spec 17608 117 42200
subst 42183 42184 42148 42199 42201
refl 42180
law 42203
subst 42182 42174 42148 42202 42204
+ 1 42177
= 42178 42206
= 42176 1
+ 59 20769
+ 69 2084
= 42210 37522
refl 42209
law 42212
subst 42211 59 64 36742 42213
spec 34786 1 34787
spec 72 117 42215
subst 42208 42209 42147 42214 42216
refl 42175
law 42218
subst 42207 42173 42147 42217 42219
subst 42179 42180 42149 42205 42220
* 42144 1
+ 70 2102
= 42222 42223
* 140 1
+ 469 59
= 42225 42226
all 42227
spec 80 5 3102
spec 42228 254 42229
spec 42224 13353 42230
subst 42146 42175 42149 42221 42231
subst 42146 42149 42138 42172 42232
* 25299 118
* 42144 13305
= 42235 42222
refl 42234
law 42237
subst 42236 118 13353 41730 42238
* 1 13305
= 42140 42240
spec 7517 5 7518
refl 42139
law 42243
subst 42241 925 25299 42242 42244
subst 42142 42234 42143 42239 42245
subst 42142 42143 42138 42233 42246
subst 42141 42139 42138 42247 42244
+ 7583 20769
+ 64 42249
+ 20711 42250
+ 2394 2084
+ 20893 42252
+ 20722 42253
= 42254 1
+ 20711 42249
+ 64 42256
+ 20722 42252
+ 20893 42258
= 42259 35391
= 42258 1
+ 20711 20769
+ 7583 42262
+ 20722 2084
+ 2394 42264
= 42265 13283
+ 20722 1
+ 1 20722
= 42267 42268
spec 15 20711 3102
spec 42269 20769 42270
refl 42263
law 42272
subst 42266 42262 42136 42271 42273
+ 20722 13283
+ 2394 42267
= 42275 42276
* 254 289
+ 42278 8
+ 42278 1
+ 5 42280
= 42279 42281
all 42282
spec 34 20711 3102
spec 42283 7583 42284
spec 42277 20769 42285
subst 42261 42263 42137 42274 42286
refl 42257
law 42288
subst 42260 42256 42137 42287 42289
+ 20722 35391
+ 20893 42267
= 42291 42292
spec 42283 64 42284
spec 42293 42249 42294
subst 42255 42257 42138 42290 42295
* 925 1
+ 20769 42297
+ 20711 42298
+ 20722 42126
= 42300 42267
= 42126 1
+ 64 7583
+ 20769 42303
+ 20893 2394
+ 2084 42305
= 42306 1
+ 20769 7583
+ 64 42308
+ 2084 2394
+ 20893 42310
= 42311 35391
spec 37523 7583 37524
refl 42309
law 42314
subst 42312 42308 42249 42313 42315
+ 2084 35391
= 42317 42168
spec 37699 64 37700
spec 42318 7583 42319
subst 42307 42309 42250 42316 42320
= 42126 36686
= 42125 1
* 25299 1
* 42144 5
= 42325 1
+ 59 1540
+ 69 2100
= 42328 1
+ 64 1540
+ 20893 2100
= 42331 35391
refl 42330
law 42333
subst 42332 1540 7583 13318 42334
= 42328 13322
refl 42327
law 42337
subst 42336 59 64 36742 42338
subst 42329 42330 42303 42335 42339
spec 42224 1 42230
subst 42326 42327 42303 42340 42341
= 42125 64
refl 42297
law 42344
subst 42343 925 25299 42242 42345
subst 42323 42324 42303 42342 42346
refl 42298
law 42348
subst 42322 42297 42303 42347 42349
subst 42302 42304 42250 42321 42350
refl 42299
law 42352
subst 42301 42298 42250 42351 42353
+ 1 42126
= 42127 42355
+ 2120 42298
refl 42357
law 42358
subst 42356 2120 20711 42190 42359
subst 42135 42299 42251 42354 42360
subst 42135 42251 42138 42296 42361
subst 42135 42138 42139 42248 42362
subst 42129 118 17 42134 42363
subst 42119 925 132 42124 42364
mp 42115 42116 42365
intro 42366
mp 42112 3102 42367
intro 42368
gen 42369
mp 121 3102 42370
intro 42371
dne 42372
mp 42107 3102 42373
intro 42374
gen 42375
mp 136 3102 42376
intro 42377
dne 42378
intro 42379
intro 42380
gen 42381
gen 42382
gen 42383
gen 42384
mp 163 42102 42385
intro 42386
+ 2825 1
= 42388 138
imp 42389 89
all 42390
imp 42391 89
+ 13051 1
= 42393 2825
imp 42394 89
all 42395
imp 42396 89
+ 2825 8
= 42398 138
spec 42395 8 3102
+ 13051 18
= 42401 13353
= 42401 25559
= 42401 1
+ 5 13415
+ 1 42405
+ 925 118
+ 13145 13305
= 1 42408
= 42408 1
+ 25299 13353
+ 42144 25292
= 42412 1
+ 1 13415
+ 5 42414
spec 32 13415 35027
+ 254 13353
+ 5 42417
+ 282 25292
+ 17 42419
= 42420 25
= 42419 1
+ 1 2825
+ 5 13051
= 42424 8
spec 7517 117 7518
refl 42423
law 42427
subst 42425 2825 13415 42426 42428
spec 7261 1 7262
spec 28560 117 42430
subst 42422 42423 42414 42429 42431
refl 42418
law 42433
subst 42421 42417 42414 42432 42434
+ 42144 1
+ 17 7254
= 42436 42437
spec 34683 254 34684
spec 42438 13353 42439
subst 42413 42418 42415 42435 42440
subst 42413 42415 42406 42416 42441
+ 25299 118
+ 42144 13305
= 42444 42436
refl 42443
law 42446
subst 42445 118 13353 41730 42447
+ 1 13305
= 42408 42449
refl 42407
law 42451
subst 42450 925 25299 42242 42452
subst 42410 42443 42411 42448 42453
subst 42410 42411 42406 42442 42454
subst 42409 42407 42406 42455 42452
+ 13415 13
+ 25900 25379
= 42458 1
+ 1 25299
+ 117 42460
+ 5 42144
+ 132 42462
= 42463 1
+ 117 25299
+ 1 42465
+ 132 42144
+ 5 42467
= 42468 8
+ 132 25
= 42470 42055
spec 9258 5 9259
spec 42471 254 42472
refl 42466
law 42474
subst 42469 42465 42405 42473 42475
spec 13289 25299 35163
subst 42464 42466 42406 42476 42477
+ 254 13
+ 117 42479
+ 282 25379
+ 132 42481
= 42482 133
= 42481 1
+ 1 925
+ 5 13145
= 42486 8
refl 42485
law 42488
subst 42487 925 25299 42242 42489
spec 28560 5 42430
subst 42484 42485 42460 42490 42491
refl 42480
law 42493
subst 42483 42479 42460 42492 42494
+ 25900 1
+ 132 7254
= 42496 42497
spec 9310 254 9311
spec 42498 13 42499
subst 42459 42480 42461 42495 42500
subst 42459 42461 42406 42478 42501
+ 13415 8
+ 25900 18
= 42504 42496
refl 42503
law 42506
subst 42505 8 13 26136 42507
+ 1 18
= 42401 42509
refl 42398
law 42511
subst 42510 2825 13415 42426 42512
subst 42404 42503 42457 42508 42513
subst 42404 42457 42406 42502 42514
subst 42404 42406 42407 42456 42515
subst 42403 118 17 42134 42516
subst 42402 925 132 42124 42517
mp 42399 42400 42518
intro 42519
mp 42397 3102 42520
intro 42521
gen 42522
mp 121 3102 42523
intro 42524
dne 42525
mp 42392 3102 42526
intro 42527
gen 42528
mp 136 3102 42529
intro 42530
dne 42531
intro 42532
intro 42533
gen 42534
gen 42535
gen 42536
gen 42537
mp 150 42387 42538
intro 42539
= 13287 17
spec 39146 8 3102
+ 254 18
= 42543 1
= 42543 13
= 1 13147
subst 42546 13305 117 3102 32804
subst 3800 117 13305 42547 4103
+ 1 25292
+ 13147 5
= 1 42550
= 42550 1
+ 13220 5
= 42553 1
+ 5 9288
spec 32 132 35027
+ 17 925
= 42557 25
spec 13384 1 13385
refl 13288
law 42560
subst 42558 133 9288 42559 42561
+ 17 7217
= 25433 42563
spec 34683 132 34684
spec 42564 1 42565
subst 42554 13288 42555 42562 42566
subst 42554 42555 42549 42556 42567
= 42550 13
spec 13384 5 13385
refl 13306
law 42571
subst 42569 13305 25292 42570 42572
subst 42552 42076 42549 42568 42573
subst 42551 13306 42549 42574 42572
+ 132 13
+ 254 25379
= 42577 1
+ 5 13147
= 42579 8
refl 42449
law 42581
subst 42580 13305 25292 42570 42582
spec 28561 1 28562
spec 9257 5 42584
subst 42578 42449 42549 42583 42585
= 42543 7217
refl 13287
law 42588
subst 42587 8 13 26136 42589
subst 42544 42576 42549 42586 42590
subst 42544 42549 13306 42575 42591
subst 42545 13305 117 42548 42592
subst 42544 118 17 42134 42593
mp 42541 42542 42594
intro 42595
mp 39148 3102 42596
intro 42597
gen 42598
mp 121 3102 42599
intro 42600
dne 42601
mp 25474 3102 42602
intro 42603
gen 42604
mp 121 3102 42605
intro 42606
dne 42607
intro 42608
intro 42609
gen 42610
gen 42611
gen 42612
mp 131 42540 42613
intro 42614
= 18618 1
spec 111 0 3102
= 25666 1
subst 42618 5 1 3102 18620
mp 42616 42617 42619
intro 42620
intro 42621
gen 42622
gen 42623
mp 116 42615 42624
intro 42625
= 37260 198
spec 105 51 3102
= 1 6
subst 42629 198 238 37279 41878
subst 37264 238 198 42630 37262
mp 42627 42628 42631
intro 42632
gen 42633
mp 108 42626 42634
intro 42635
spec 100 1 3102
mp 3 42637 39942
intro 42638
gen 42639
mp 103 42636 42640
intro 42641
= 37265 1
spec 95 0 3102
mp 42643 42644 37269
intro 42645
gen 42646
mp 98 42642 42647
intro 42648
= 4072 0
spec 90 0 3102
mul0 1
law 42652
mp 42650 42651 42653
intro 42654
gen 42655
mp 93 42649 42656
intro 42657
* 69 198
* 5 198
* 17 42660
= 42659 42661
imp 84 42662
all 42663
* 59 0
* 5 4072
= 42665 42666
ind 84
* 69 0
= 42669 1
= 20534 70
= 1 20542
refl 4072
law 42673
subst 42672 4072 0 42653 42674
refl 20542
law 42676
subst 42671 0 4072 42675 42677
= 1 20534
mul0 5
law 42680
subst 42679 20542 0 42681 42677
subst 4124 20542 42666 42678 42682
mul0 59
law 42684
subst 42670 0 42666 42683 42685
mp 42667 42668 42686
* 544 6
= 42688 1
+ 82 69
* 544 5
+ 42691 544
= 42692 1
+ 83 69
+ 37945 544
= 42695 1
+ 59 5
* 17 42697
+ 69 17
* 117 42699
= 42700 469
* 17 6
= 1 42702
mulS 5 1
law 42704
refl 42660
law 42706
subst 42703 42660 42697 42705 42707
refl 42698
law 42709
subst 42701 42697 42660 42708 42710
= 1 42700
* 117 448
+ 37945 469
= 42713 42714
spec 20864 59 20865
spec 42715 5 42716
subst 42712 42698 42694 42717 42710
subst 42696 42698 42661 42711 42718
= 42692 37024
refl 42690
law 42721
subst 42720 82 83 3102 42722
subst 42693 42694 42661 42719 42723
mulS 69 1
law 42725
subst 42689 42690 42661 42724 42726
intro 42727
gen 42728
mp 42664 42687 42729
gen 42730
gen 42731
mp 87 42658 42732
intro 42733
* 1919 5
= 42735 1
* 1 18
* 5 1919
= 42738 1
+ 20767 64
+ 20769 20893
= 42741 1
+ 70 64
+ 153 20893
= 42744 26489
spec 66 1 3102
spec 65 5 42746
refl 42743
law 42748
subst 42745 64 59 42747 42749
+ 1 20893
= 42741 42751
spec 65 17 42746
refl 42740
law 42754
subst 42752 20767 70 42753 42755
subst 42742 42743 77 42750 42756
* 5 118
+ 20769 59
= 42758 42759
spec 73 17 34823
spec 42760 5 42761
subst 42739 42740 77 42757 42762
* 1919 1
* 1 1919
= 42764 42765
spec 66 18 3102
spec 42766 1 42767
subst 42736 42737 77 42763 42768
gen 42769
gen 42770
gen 42771
mp 81 42734 42772
intro 42773
* 17 41902
* 17 198
+ 69 42776
= 42775 42777
imp 72 42778
all 42779
* 5 37265
+ 59 20542
= 42781 42782
ind 72
* 17 18618
= 42785 1
= 69 1
+ 59 0
+ 69 0
= 42789 448
refl 42788
law 42791
subst 42790 0 20542 42682 42792
= 1 42789
add0 59
law 42795
subst 42794 42788 59 42796 42792
subst 42787 42788 42782 42793 42797
= 42785 70
refl 42781
law 42800
subst 42799 37265 1 37269 42801
subst 42786 59 42782 42798 42802
mp 42783 42784 42803
* 117 41916
= 42805 1
* 17 9
s 18
* 117 42808
= 42809 1
+ 68 17
* 117 18
+ 42812 117
= 42813 1
+ 71 17
+ 544 153
+ 42816 117
= 42817 1
+ 70 17
+ 69 42819
+ 153 117
+ 544 42821
= 42822 545
* 117 6
= 1 42824
mulS 17 1
law 42826
refl 42776
law 42828
subst 42825 42776 42819 42827 42829
refl 42820
law 42831
subst 42823 42819 42776 42830 42832
+ 42816 1
+ 544 26489
= 42834 42835
+ 39997 1
+ 598 8
= 42837 42838
all 42839
spec 23 69 3102
spec 42840 70 42841
spec 42836 17 42842
subst 42818 42820 42777 42833 42843
= 42813 13353
refl 42811
law 42846
subst 42845 68 71 3102 42847
subst 42814 42815 42777 42844 42848
mulS 17 8
law 42850
subst 42810 42811 42777 42849 42851
= 42805 469
addS 5 1
law 42854
refl 42775
law 42856
subst 42853 41902 9 42855 42857
subst 42806 42807 42777 42852 42858
intro 42859
gen 42860
mp 42780 42804 42861
gen 42862
gen 42863
mp 75 42774 42864
intro 42865
= 42660 38794
imp 65 42867
all 42868
= 4072 48
ind 65
= 20542 1
= 1 16201
refl 48
law 42874
subst 42873 48 0 18624 42875
subst 42872 0 48 42876 42653
mp 42870 42871 42877
= 42702 1
= 42699 1
+ 64 5
* 6 17
= 1 42882
spec 62 1 3102
spec 61 5 42884
refl 38794
law 42886
subst 42883 38794 42881 42885 42887
= 42699 42
refl 42697
law 42890
subst 42889 59 64 3102 42891
subst 42880 42881 38794 42888 42892
subst 42879 42697 38794 42893 42705
intro 42894
gen 42895
mp 42869 42878 42896
gen 42897
mp 67 42866 42898
intro 42899
* 6 198
+ 42660 198
= 42901 42902
imp 61 42903
all 42904
+ 4072 0
= 41105 42906
ind 61
= 41109 1
+ 20542 0
= 1 42910
add0 4072
law 42912
refl 42906
law 42914
subst 42911 42906 4072 42913 42915
subst 4124 4072 42906 42916 42675
subst 42909 0 42906 42917 41113
mp 42907 42908 42918
* 173 6
= 42920 1
+ 37487 173
= 42922 1
+ 60 6
+ 69 5
+ 42925 173
= 42926 1
+ 60 5
s 42928
+ 42925 17
s 42930
= 42931 1
+ 42697 1
s 42933
+ 42699 5
s 42935
= 42936 1
+ 42697 198
+ 42699 6
= 42939 41904
refl 42938
law 42941
subst 42940 42697 42660 42708 42942
= 1 42939
addS 42697 1
law 42945
subst 42944 42938 42934 42946 42942
subst 42937 42938 42902 42943 42947
= 42931 198
+ 42925 1
+ 448 5
= 42950 42951
+ 895 1
+ 545 5
= 42953 42954
all 42955
spec 29 59 3102
spec 42956 1 42957
spec 42952 5 42958
refl 42929
law 42960
subst 42949 42928 42933 42959 42961
subst 42932 42934 42902 42948 42962
addS 60 5
law 42964
subst 42927 42929 42902 42963 42965
= 42922 41908
subst 42967 58 60 3102 41232
subst 42923 42924 42902 42966 42968
mulS 6 1
law 42970
subst 42921 41230 42902 42969 42971
intro 42972
gen 42973
mp 42905 42919 42974
gen 42975
mp 63 42900 42976
intro 42977
* 51 198
= 42979 198
imp 56 42980
all 42981
* 51 0
= 42983 0
ind 56
mul0 51
law 42986
mp 42984 42985 42987
* 51 6
= 42989 1
+ 55 51
+ 239 51
= 42992 1
+ 55 0
s 42994
+ 239 0
s 42996
= 42997 1
s 55
= 240 198
refl 42999
law 43001
subst 43000 55 1 3102 43002
= 42997 198
add0 55
law 43005
refl 42995
law 43007
subst 43004 42994 55 43006 43008
subst 42998 42999 198 43003 43009
addS 55 0
law 43011
subst 42993 42995 198 43010 43012
mulS 51 1
law 43014
subst 42990 42991 198 43013 43015
intro 43016
gen 43017
mp 42982 42988 43018
mp 57 42978 43019
intro 43020
= 34769 1
+ 4072 1
+ 20542 5
= 43024 1
= 43024 13
refl 43023
law 43027
subst 43026 4072 0 42653 43028
subst 43025 2 1 39942 43029
mulS 1 0
law 43031
subst 43022 43023 1 43030 43032
gen 43033
mp 54 43021 43034
intro 43035
* 0 198
= 43037 0
imp 49 43038
all 43039
* 0 0
= 43041 0
ind 49
mul0 0
law 43044
mp 43042 43043 43045
* 0 6
= 43047 1
+ 48 0
+ 16201 0
= 43050 1
add0 48
law 43052
subst 43051 48 0 3102 43053
mulS 0 1
law 43055
subst 43048 43049 0 43054 43056
intro 43057
gen 43058
mp 43040 43046 43059
mp 50 43036 43060
intro 43061
= 118 25
imp 43063 33944
= 133 8
imp 43065 40015
all 43066
spec 40 17 3102
spec 43067 5 43068
spec 43064 1 43069
= 1946 1
spec 14 5 37261
subst 43071 13 8 43072 3102
subst 25655 42 8 43073 25328
mp 36 43070 43074
intro 43075
gen 43076
gen 43077
gen 43078
mp 47 43062 43079
intro 43080
+ 17 198
= 43082 41902
imp 43083 37
imp 38 43084
all 43085
= 18618 37265
imp 43087 109
ind 38
subst 42618 37265 1 37269 3102
subst 614 18618 1 43090 25769
intro 43091
mp 43088 43089 43092
= 41951 9
inj 25 8
law 43095
+ 117 6
= 43097 1
subst 43098 41902 9 42855 3102
= 1 43097
addS 17 1
law 43101
refl 43082
law 43103
subst 43100 43082 41951 43102 43104
subst 41954 43082 9 43099 43105
mp 43094 43096 43106
mp 36 3102 43107
intro 43108
intro 43109
gen 43110
mp 43086 43093 43111
gen 43112
gen 43113
mp 41 43081 43114
intro 43115
+ 117 18
= 43117 1
+ 1919 5
= 43119 1
+ 25379 1
= 1936 35418
spec 34683 17 34684
spec 43122 1 43123
= 43119 13
refl 19
law 43126
subst 43125 18 25379 25393 43127
subst 43120 43121 31 43124 43128
= 1 43119
+ 1919 1
= 43131 35417
spec 13308 5 13309
spec 43132 1 43133
subst 43130 19 20 43134 43127
subst 43118 19 31 43129 43135
gen 43136
gen 43137
gen 43138
mp 35 43116 43139
intro 43140
+ 17 13
+ 140 17
= 1 43143
spec 13308 1 13309
spec 34682 5 43145
refl 26
law 43147
subst 43144 26 43142 43146 43148
= 43117 118
refl 20
law 43151
subst 43150 8 13 26136 43152
subst 43118 43142 26 43149 43153
subst 43120 20 26 43154 43134
gen 43155
gen 43156
gen 43157
mp 30 43141 43158
intro 43159
+ 18 198
+ 17 41902
= 43161 43162
imp 21 43163
all 43164
+ 8 0
+ 5 37265
= 43166 43167
ind 21
+ 18 0
= 43170 1
= 18 25
= 1 18618
refl 37265
law 43174
subst 43173 37265 1 37269 43175
subst 43172 1 37265 43176 25771
add0 8
law 43178
subst 43171 8 43167 43177 43179
mp 43168 43169 43180
+ 1919 6
= 43182 1
s 19
s 43119
= 43185 1
s 20
s 43117
= 43188 1
+ 17 9
+ 117 42808
= 43191 118
= 1 41916
subst 43193 41902 9 42855 41928
refl 43190
law 43195
subst 43192 9 41902 43194 43196
= 1 43191
addS 17 8
law 43199
subst 43198 43190 43187 43200 43196
subst 43189 43190 43162 43197 43201
= 43185 198
refl 43184
law 43204
subst 43203 19 20 3102 43205
subst 43186 43187 43162 43202 43206
addS 18 1
law 43208
subst 43183 43184 43162 43207 43209
intro 43210
gen 43211
mp 43165 43181 43212
gen 43213
gen 43214
mp 24 43160 43215
intro 43216
= 41902 37207
imp 14 43218
all 43219
= 37265 2
ind 14
= 1 26172
refl 2
law 43224
subst 43223 2 1 39942 43225
subst 42616 1 2 43226 37269
mp 43221 43222 43227
= 42808 1
s 13
= 1 37210
spec 11 1 3102
spec 10 5 43232
subst 43231 37207 43230 43233 37281
= 42808 198
refl 9
law 43236
subst 43235 8 13 3102 43237
subst 43229 43230 37207 43234 43238
subst 41917 9 37207 43239 42855
intro 43240
gen 43241
mp 43220 43228 43242
gen 43243
mp 16 43217 43244
intro 43245
+ 6 198
s 41902
= 43247 43248
imp 10 43249
all 43250
+ 198 0
= 43252 37266
ind 10
+ 6 0
= 43255 1
subst 41856 1 37265 43176 41878
add0 198
law 43258
subst 43256 198 37266 43257 43259
mp 43253 43254 43260
+ 173 6
= 43262 1
s 7
s 37213
= 43265 1
s 9
s 42808
= 43268 198
refl 43267
law 43270
subst 43269 9 41902 43194 43271
= 43265 198
refl 43264
law 43274
subst 43273 7 9 3102 43275
subst 43266 43267 43248 43272 43276
addS 6 1
law 43278
subst 43263 43264 43248 43277 43279
intro 43280
gen 43281
mp 43251 43261 43282
gen 43283
mp 12 43246 43284
intro 43285
+ 0 198
= 43287 198
imp 3 43288
all 43289
= 41620 0
ind 3
mp 43291 43292 41622
+ 0 6
= 43294 1
s 2
s 26172
= 43297 198
refl 43296
law 43299
subst 43298 2 1 3102 43300
addS 0 1
law 43302
subst 43295 43296 198 43301 43303
intro 43304
gen 43305
mp 43290 43293 43306
mp 4 43286 43307"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n9) * n6))) → False)) → False) → (((∀ n14 : Nat, ((n5 = ((n14 * (Nat.succ ((Nat.succ n9) * n6))) + n10)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n14 : Nat, ((n7 = ((n14 * (Nat.succ ((Nat.succ n9) * n8))) + n11)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) → False)) → False) → (((∀ n14 : Nat, ((n5 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n14 : Nat, ((n7 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n13)) → False)) → False) → False)) → False) → ((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n0) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n0) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((0 * n10) + (((Nat.succ (Nat.succ (Nat.succ 0))) * (Nat.succ 0)) * n11)) + (n0 * n14)) = (n12 + (n0 * n15))) → False)) → False) → False)) → False) → (((∀ n14 : Nat, (((∀ n15 : Nat, ((((((Nat.succ 0) * n10) + (0 * n11)) + (n0 * n14)) = (n13 + (n0 * n15))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) * n6))) + n3)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((n3 + (n0 * n5)) = (0 + (n0 * n6))) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + (n0 * n5)) = (n2 + (n0 * n6))) → False)) → False) → False)) → False) → False)) → False))))))))) → ((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n1) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * (Nat.succ (Nat.succ 0)))) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n2) + n9) = (Nat.succ ((Nat.succ n1) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n11) + n16) = ((Nat.succ (Nat.succ 0)) * n1)) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n11) * n8))) → False)) → False) → (((∀ n16 : Nat, ((n7 = ((n16 * (Nat.succ ((Nat.succ n11) * n8))) + n12)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n16 : Nat, ((n9 = ((n16 * (Nat.succ ((Nat.succ n11) * n10))) + n13)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n8))) → False)) → False) → (((∀ n16 : Nat, ((n7 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n8))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n16 : Nat, ((n9 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + n15)) → False)) → False) → False)) → False) → ((((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n0) → False)) → False) → (((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n0) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, ((((((Nat.succ 0) * n12) + (((Nat.succ (Nat.succ (Nat.succ 0))) * (Nat.succ 0)) * n13)) + (n0 * n16)) = (n14 + (n0 * n17))) → False)) → False) → False)) → False) → (((∀ n16 : Nat, (((∀ n17 : Nat, ((((((Nat.succ 0) * n12) + ((Nat.succ 0) * n13)) + (n0 * n16)) = (n15 + (n0 * n17))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n11 : Nat, ((((Nat.succ n3) + n11) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) * n8))) + n3)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n4) + n11) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) * n10))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n11) + n16) = n1) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n11) * n8))) → False)) → False) → (((∀ n16 : Nat, ((n7 = ((n16 * (Nat.succ ((Nat.succ n11) * n8))) + n12)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n16 : Nat, ((n9 = ((n16 * (Nat.succ ((Nat.succ n11) * n10))) + n13)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n8))) → False)) → False) → (((∀ n16 : Nat, ((n7 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n8))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n16 : Nat, ((n9 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + n15)) → False)) → False) → False)) → False) → ((((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n0) → False)) → False) → (((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n0) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, ((((((Nat.succ (Nat.succ 0)) * n12) + (((Nat.succ (Nat.succ (Nat.succ 0))) * (Nat.succ 0)) * n13)) + (n0 * n16)) = (n14 + (n0 * n17))) → False)) → False) → False)) → False) → (((∀ n16 : Nat, (((∀ n17 : Nat, ((((((Nat.succ 0) * n12) + ((Nat.succ (Nat.succ 0)) * n13)) + (n0 * n16)) = (n15 + (n0 * n17))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n11 : Nat, ((((Nat.succ n5) + n11) = (Nat.succ ((Nat.succ n1) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n1) * n8))) + n5)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n1) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((n3 + (n0 * n7)) = ((n2 * n5) + (n0 * n8))) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n4 + (n0 * n7)) = ((n2 * n6) + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False)))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n2)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1)))) → (((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n9) * n6)))) ∧ (∃ n14 : Nat, (n5 = ((n14 * (Nat.succ ((Nat.succ n9) * n6))) + n10)))) → (((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n14 : Nat, (n7 = ((n14 * (Nat.succ ((Nat.succ n9) * n8))) + n11)))) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6)))) ∧ (∃ n14 : Nat, (n5 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n14 : Nat, (n7 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n13)))) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = n0)) ∧ (∃ n14 : Nat, (((Nat.succ n13) + n14) = n0))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, ((((0 * n10) + (((Nat.succ (Nat.succ (Nat.succ 0))) * (Nat.succ 0)) * n11)) + (n0 * n14)) = (n12 + (n0 * n15))))) ∧ (∃ n14 : Nat, (∃ n15 : Nat, (((((Nat.succ 0) * n10) + (0 * n11)) + (n0 * n14)) = (n13 + (n0 * n15))))))))))))))))) ∧ (((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) * n6))) + n3)))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) * n8))) + n4)))))))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, ((n3 + (n0 * n5)) = (0 + (n0 * n6))))) ∧ (∃ n5 : Nat, (∃ n6 : Nat, ((n4 + (n0 * n5)) = (n2 + (n0 * n6)))))))))))))) ∧ (∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n1)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * (Nat.succ (Nat.succ 0)))) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n2) + n9) = (Nat.succ ((Nat.succ n1) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n2)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n11) + n16) = ((Nat.succ (Nat.succ 0)) * n1))) → (((∃ n16 : Nat, (((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n11) * n8)))) ∧ (∃ n16 : Nat, (n7 = ((n16 * (Nat.succ ((Nat.succ n11) * n8))) + n12)))) → (((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n16 : Nat, (n9 = ((n16 * (Nat.succ ((Nat.succ n11) * n10))) + n13)))) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n8)))) ∧ (∃ n16 : Nat, (n7 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n8))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n16 : Nat, (n9 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + n15)))) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = n0)) ∧ (∃ n16 : Nat, (((Nat.succ n15) + n16) = n0))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((((Nat.succ 0) * n12) + (((Nat.succ (Nat.succ (Nat.succ 0))) * (Nat.succ 0)) * n13)) + (n0 * n16)) = (n14 + (n0 * n17))))) ∧ (∃ n16 : Nat, (∃ n17 : Nat, (((((Nat.succ 0) * n12) + ((Nat.succ 0) * n13)) + (n0 * n16)) = (n15 + (n0 * n17))))))))))))))))) ∧ (((∃ n11 : Nat, (((Nat.succ n3) + n11) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) * n8))) + n3)))) ∧ ((∃ n11 : Nat, (((Nat.succ n4) + n11) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) * n10))) + n4)))))))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n11) + n16) = n1)) → (((∃ n16 : Nat, (((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n11) * n8)))) ∧ (∃ n16 : Nat, (n7 = ((n16 * (Nat.succ ((Nat.succ n11) * n8))) + n12)))) → (((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n16 : Nat, (n9 = ((n16 * (Nat.succ ((Nat.succ n11) * n10))) + n13)))) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n8)))) ∧ (∃ n16 : Nat, (n7 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n8))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n16 : Nat, (n9 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + n15)))) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = n0)) ∧ (∃ n16 : Nat, (((Nat.succ n15) + n16) = n0))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((((Nat.succ (Nat.succ 0)) * n12) + (((Nat.succ (Nat.succ (Nat.succ 0))) * (Nat.succ 0)) * n13)) + (n0 * n16)) = (n14 + (n0 * n17))))) ∧ (∃ n16 : Nat, (∃ n17 : Nat, (((((Nat.succ 0) * n12) + ((Nat.succ (Nat.succ 0)) * n13)) + (n0 * n16)) = (n15 + (n0 * n17))))))))))))))))) ∧ (((∃ n11 : Nat, (((Nat.succ n5) + n11) = (Nat.succ ((Nat.succ n1) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n1) * n8))) + n5)))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n1) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n6)))))))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, ((n3 + (n0 * n7)) = ((n2 * n5) + (n0 * n8))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n4 + (n0 * n7)) = ((n2 * n6) + (n0 * n8)))))))))))))))))) :=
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
