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
v n5
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n6
= 12 13
imp 14 7
all 15
imp 16 7
= 3 1
imp 18 7
= 3 5
imp 19 20
imp 17 21
all 22
imp 23 7
imp 10 24
imp 25 7
s 2
+ 27 3
= 28 5
imp 29 7
all 30
imp 31 7
* 5 3
v n4
= 33 34
imp 35 7
all 36
imp 37 7
= 4 34
imp 39 7
all 40
imp 41 7
v n2
+ 2 43
v n3
= 44 45
imp 42 46
+ 34 3
= 48 2
imp 49 7
all 50
imp 51 7
= 43 0
imp 52 53
imp 54 7
imp 47 55
imp 56 7
* 1 11
s 58
= 4 59
imp 60 7
all 61
imp 62 7
* 3 59
+ 64 1
= 43 65
imp 66 7
all 67
imp 68 7
imp 69 7
imp 63 70
imp 71 7
s 43
+ 73 3
= 74 13
imp 75 7
all 76
imp 77 7
s 11
+ 79 3
* 73 45
s 81
= 80 82
imp 83 7
all 84
imp 85 7
* 3 82
+ 87 11
= 34 88
imp 89 7
all 90
imp 91 7
imp 92 7
imp 86 93
imp 94 7
* 11 2
s 96
+ 97 3
s 73
* 99 45
s 100
= 98 101
imp 102 7
all 103
imp 104 7
* 3 101
+ 106 96
= 34 107
imp 108 7
all 109
imp 110 7
imp 111 7
imp 105 112
imp 113 7
imp 95 114
imp 78 115
all 116
all 117
s 45
+ 119 3
s 34
* 121 11
s 122
= 120 123
imp 124 7
all 125
imp 126 7
* 3 123
+ 128 45
= 43 129
imp 130 7
all 131
imp 132 7
imp 133 7
imp 127 134
imp 135 7
imp 136 7
imp 118 137
imp 138 7
imp 139 7
imp 72 140
imp 141 7
imp 142 7
all 143
imp 144 7
imp 145 7
all 146
imp 147 7
= 13 0
s 27
= 43 150
imp 149 151
+ 1 3
v n7
= 153 154
imp 155 7
all 156
imp 157 7
= 120 154
imp 159 7
all 160
imp 161 7
* 154 3
+ 163 45
= 164 150
imp 165 7
all 166
imp 167 7
imp 168 7
imp 162 169
imp 170 7
imp 158 171
imp 172 7
imp 152 173
imp 174 7
= 120 59
imp 176 7
all 177
imp 178 7
+ 64 45
= 43 180
imp 181 7
all 182
imp 183 7
imp 184 7
imp 179 185
imp 186 7
= 74 154
imp 188 7
all 189
imp 190 7
v n9
= 192 0
* 11 11
v n8
+ 194 195
= 3 196
imp 193 197
v n10
= 153 199
imp 200 7
all 201
imp 202 7
= 80 199
imp 204 7
all 205
imp 206 7
* 199 3
+ 208 11
* 43 43
+ 210 192
= 209 211
imp 212 7
all 213
imp 214 7
imp 215 7
imp 207 216
imp 217 7
imp 203 218
imp 219 7
imp 198 220
imp 221 7
s 119
* 223 34
s 224
= 80 225
imp 226 7
all 227
imp 228 7
* 3 225
+ 230 11
= 5 231
imp 232 7
all 233
imp 234 7
imp 235 7
imp 229 236
imp 237 7
imp 238 7
imp 222 239
imp 240 7
imp 241 7
all 242
imp 243 7
imp 95 244
imp 191 245
all 246
all 247
s 5
* 249 11
s 250
= 153 251
imp 252 7
all 253
imp 254 7
* 3 251
+ 256 0
= 43 257
imp 258 7
all 259
imp 260 7
imp 261 7
imp 255 262
imp 263 7
imp 264 7
imp 248 265
imp 266 7
imp 267 7
imp 187 268
imp 269 7
imp 270 7
imp 175 271
imp 272 7
imp 273 7
all 274
imp 275 7
imp 276 7
all 277
imp 278 7
imp 279 7
all 280
imp 281 7
* 1 45
s 283
= 4 284
imp 285 7
all 286
imp 287 7
* 3 284
+ 289 1
= 34 290
imp 291 7
all 292
imp 293 7
imp 294 7
imp 288 295
imp 296 7
= 153 59
imp 298 7
all 299
imp 300 7
+ 64 0
= 43 302
imp 303 7
all 304
imp 305 7
imp 306 7
imp 301 307
imp 308 7
+ 249 3
* 150 199
= 310 311
imp 312 7
all 313
imp 314 7
+ 121 3
* 249 195
s 317
= 316 318
imp 319 7
all 320
imp 321 7
* 3 318
+ 323 34
= 192 324
imp 325 7
all 326
imp 327 7
imp 328 7
imp 322 329
imp 330 7
* 249 13
s 332
= 120 333
imp 334 7
all 335
imp 336 7
* 3 333
+ 338 45
= 154 339
imp 340 7
all 341
imp 342 7
imp 343 7
imp 337 344
imp 345 7
s 249
* 347 195
s 348
= 74 349
imp 350 7
all 351
imp 352 7
* 3 349
+ 354 43
= 192 355
imp 356 7
all 357
imp 358 7
imp 359 7
imp 353 360
imp 361 7
* 347 13
s 363
= 80 364
imp 365 7
all 366
imp 367 7
* 3 364
+ 369 11
= 154 370
imp 371 7
all 372
imp 373 7
imp 374 7
imp 368 375
imp 376 7
v n14
= 74 378
imp 379 7
all 380
imp 381 7
= 80 378
imp 383 7
all 384
imp 385 7
imp 386 7
imp 382 387
imp 388 7
* 2 5
* 27 34
+ 390 391
v n15
* 393 11
+ 392 394
* 393 3
+ 45 396
= 395 397
imp 398 7
all 399
imp 400 7
imp 401 7
all 402
imp 403 7
* 2 34
+ 5 405
+ 406 394
+ 43 396
= 407 408
imp 409 7
all 410
imp 411 7
imp 412 7
all 413
imp 414 7
imp 415 7
imp 404 416
imp 417 7
imp 418 7
imp 389 419
imp 420 7
imp 377 421
imp 362 422
imp 346 423
imp 331 424
imp 315 425
all 426
all 427
all 428
all 429
all 430
* 150 5
s 432
* 433 45
s 434
= 4 435
imp 436 7
all 437
imp 438 7
* 3 435
+ 440 1
= 34 441
imp 442 7
all 443
imp 444 7
imp 445 7
imp 439 446
imp 447 7
* 433 11
s 449
= 153 450
imp 451 7
all 452
imp 453 7
* 3 450
+ 455 0
= 43 456
imp 457 7
all 458
imp 459 7
imp 460 7
imp 454 461
imp 462 7
imp 463 7
imp 448 464
imp 465 7
imp 466 7
imp 431 467
imp 468 7
imp 469 7
imp 309 470
imp 471 7
imp 472 7
imp 297 473
imp 474 7
imp 475 7
all 476
imp 477 7
imp 478 7
all 479
imp 480 7
imp 481 7
all 482
imp 483 7
imp 484 7
all 485
imp 486 7
* 2 199
= 310 488
imp 489 7
all 490
imp 491 7
imp 492 425
all 493
all 494
all 495
all 496
all 497
s 390
* 499 45
s 500
= 4 501
imp 502 7
all 503
imp 504 7
* 3 501
+ 506 1
= 34 507
imp 508 7
all 509
imp 510 7
imp 511 7
imp 505 512
imp 513 7
* 499 11
s 515
= 153 516
imp 517 7
all 518
imp 519 7
* 3 516
+ 521 0
= 43 522
imp 523 7
all 524
imp 525 7
imp 526 7
imp 520 527
imp 528 7
imp 529 7
imp 514 530
imp 531 7
imp 532 7
imp 498 533
imp 534 7
imp 535 7
imp 309 536
imp 537 7
imp 538 7
imp 297 539
imp 540 7
imp 541 7
all 542
imp 543 7
imp 544 7
all 545
imp 546 7
imp 547 7
all 548
imp 549 7
imp 550 7
all 551
imp 552 7
imp 553 7
imp 554 7
imp 487 555
imp 556 7
imp 282 557
imp 148 558
imp 57 559
imp 42 560
imp 38 561
imp 32 562
imp 26 563
all 564
all 565
all 566
all 567
all 568
imp 191 115
all 570
all 571
= 316 251
imp 573 7
all 574
imp 575 7
+ 256 34
= 43 577
imp 578 7
all 579
imp 580 7
imp 581 7
imp 576 582
imp 583 7
imp 584 7
imp 572 585
imp 586 7
imp 587 7
imp 72 588
imp 589 7
imp 590 7
all 591
imp 592 7
imp 593 7
all 594
imp 595 7
s 154
= 74 597
imp 598 7
all 599
imp 600 7
imp 601 115
all 602
all 603
* 347 11
s 605
= 120 606
imp 607 7
all 608
imp 609 7
* 3 606
+ 611 45
= 43 612
imp 613 7
all 614
imp 615 7
imp 616 7
imp 610 617
imp 618 7
imp 619 7
imp 604 620
imp 621 7
imp 622 7
imp 72 623
imp 624 7
imp 625 7
all 626
imp 627 7
imp 628 7
all 629
imp 630 7
= 310 199
imp 632 7
all 633
imp 634 7
v n13
= 74 636
imp 637 7
all 638
imp 639 7
= 80 636
imp 641 7
all 642
imp 643 7
imp 644 7
imp 640 645
imp 646 7
* 378 11
+ 392 648
* 378 3
+ 45 650
= 649 651
imp 652 7
all 653
imp 654 7
imp 655 7
all 656
imp 657 7
+ 406 648
+ 43 650
= 659 660
imp 661 7
all 662
imp 663 7
imp 664 7
all 665
imp 666 7
imp 667 7
imp 658 668
imp 669 7
imp 670 7
imp 647 671
imp 672 7
imp 377 673
imp 362 674
imp 346 675
imp 331 676
imp 635 677
all 678
all 679
all 680
all 681
all 682
* 249 45
s 684
= 4 685
imp 686 7
all 687
imp 688 7
* 3 685
+ 690 1
= 34 691
imp 692 7
all 693
imp 694 7
imp 695 7
imp 689 696
imp 697 7
imp 698 265
imp 699 7
imp 700 7
imp 683 701
imp 702 7
imp 703 7
imp 309 704
imp 705 7
imp 706 7
imp 297 707
imp 708 7
imp 709 7
all 710
imp 711 7
imp 712 7
all 713
imp 714 7
imp 715 7
all 716
imp 717 7
imp 718 7
all 719
imp 720 7
v n11
= 310 722
imp 723 7
all 724
imp 725 7
imp 726 677
all 727
all 728
all 729
all 730
all 731
s 13
* 733 45
s 734
= 4 735
imp 736 7
all 737
imp 738 7
* 3 735
+ 740 1
= 34 741
imp 742 7
all 743
imp 744 7
imp 745 7
imp 739 746
imp 747 7
* 733 11
s 749
= 153 750
imp 751 7
all 752
imp 753 7
* 3 750
+ 755 0
= 43 756
imp 757 7
all 758
imp 759 7
imp 760 7
imp 754 761
imp 762 7
imp 763 7
imp 748 764
imp 765 7
imp 766 7
imp 732 767
imp 768 7
imp 769 7
imp 309 770
imp 771 7
imp 772 7
imp 297 773
imp 774 7
imp 775 7
all 776
imp 777 7
imp 778 7
all 779
imp 780 7
imp 781 7
all 782
imp 783 7
imp 784 7
all 785
imp 786 7
imp 787 7
= 153 11
imp 789 7
all 790
imp 791 7
= 80 43
imp 793 7
all 794
imp 795 7
imp 635 425
all 797
all 798
all 799
all 800
all 801
imp 802 701
imp 803 7
imp 804 7
imp 309 805
imp 806 7
imp 807 7
imp 297 808
imp 809 7
imp 810 7
all 811
imp 812 7
imp 813 7
all 814
imp 815 7
imp 816 7
all 817
imp 818 7
imp 819 7
all 820
imp 821 7
imp 822 7
imp 796 823
imp 792 824
all 825
imp 788 826
imp 721 827
imp 631 828
imp 596 829
imp 42 830
all 831
all 832
all 833
all 834
= 4 43
imp 836 7
all 837
imp 838 7
v n12
= 74 840
imp 841 7
all 842
imp 843 7
= 80 840
imp 845 7
all 846
imp 847 7
imp 848 7
imp 844 849
imp 850 7
* 636 11
+ 392 852
* 636 3
+ 45 854
= 853 855
imp 856 7
all 857
imp 858 7
imp 859 7
all 860
imp 861 7
+ 406 852
+ 43 854
= 863 864
imp 865 7
all 866
imp 867 7
imp 868 7
all 869
imp 870 7
imp 871 7
imp 862 872
imp 873 7
imp 874 7
imp 851 875
imp 876 7
imp 377 877
imp 362 878
imp 346 879
imp 331 880
imp 635 881
all 882
all 883
all 884
all 885
all 886
imp 887 701
imp 888 7
imp 889 7
imp 309 890
imp 891 7
imp 892 7
imp 297 893
imp 894 7
imp 895 7
all 896
imp 897 7
imp 898 7
all 899
imp 900 7
imp 901 7
all 902
imp 903 7
imp 904 7
all 905
imp 906 7
imp 907 7
imp 796 908
imp 792 909
all 910
+ 11 3
= 912 210
imp 913 7
all 914
imp 915 7
imp 911 916
imp 839 917
all 918
all 919
= 74 192
imp 921 7
all 922
imp 923 7
imp 924 115
all 925
all 926
+ 733 3
* 597 11
s 929
= 928 930
imp 931 7
all 932
imp 933 7
* 3 930
+ 935 13
= 43 936
imp 937 7
all 938
imp 939 7
imp 940 7
imp 934 941
imp 942 7
imp 943 7
imp 927 944
imp 945 7
imp 946 7
imp 72 947
imp 948 7
imp 949 7
all 950
imp 951 7
imp 952 7
all 953
imp 954 7
s 192
s 956
= 74 957
imp 958 7
all 959
imp 960 7
imp 961 115
all 962
all 963
s 597
s 965
* 966 11
s 967
= 310 968
imp 969 7
all 970
imp 971 7
* 3 968
+ 973 5
= 43 974
imp 975 7
all 976
imp 977 7
imp 978 7
imp 972 979
imp 980 7
imp 981 7
imp 964 982
imp 983 7
imp 984 7
imp 72 985
imp 986 7
imp 987 7
all 988
imp 989 7
imp 990 7
all 991
imp 992 7
+ 11 1
= 994 43
= 4 11
imp 839 996
+ 43 3
= 998 2
imp 999 7
all 1000
imp 1001 7
= 3 0
imp 1002 1003
imp 1004 7
imp 997 1005
imp 1006 7
= 34 0
imp 1008 151
= 153 5
imp 1010 7
all 1011
imp 1012 7
= 120 5
imp 1014 7
all 1015
imp 1016 7
+ 33 45
= 1018 150
imp 1019 7
all 1020
imp 1021 7
imp 1022 7
imp 1017 1023
imp 1024 7
imp 1013 1025
imp 1026 7
imp 1009 1027
imp 1028 7
= 74 199
imp 1030 7
all 1031
imp 1032 7
= 154 0
+ 194 13
= 3 1035
imp 1034 1036
= 153 195
imp 1038 7
all 1039
imp 1040 7
= 80 195
imp 1042 7
all 1043
imp 1044 7
* 195 3
+ 1046 11
+ 210 154
= 1047 1048
imp 1049 7
all 1050
imp 1051 7
imp 1052 7
imp 1045 1053
imp 1054 7
imp 1041 1055
imp 1056 7
imp 1037 1057
imp 1058 7
imp 1059 239
imp 1060 7
imp 1061 7
all 1062
imp 1063 7
imp 95 1064
imp 1033 1065
all 1066
all 1067
s 195
* 1069 11
s 1070
= 153 1071
imp 1072 7
all 1073
imp 1074 7
* 3 1071
+ 1076 0
= 43 1077
imp 1078 7
all 1079
imp 1080 7
imp 1081 7
imp 1075 1082
imp 1083 7
imp 1084 7
imp 1068 1085
imp 1086 7
imp 1087 7
imp 187 1088
imp 1089 7
imp 1090 7
imp 1029 1091
imp 1092 7
imp 1093 7
all 1094
imp 1095 7
imp 1096 7
all 1097
imp 1098 7
imp 1099 7
all 1100
imp 1101 7
= 12 45
imp 1103 7
all 1104
imp 1105 7
= 3 43
imp 19 1107
imp 1106 1108
all 1109
imp 1110 7
imp 839 1111
imp 1112 7
imp 1102 1113
imp 1007 1114
imp 995 1115
imp 993 1116
imp 955 1117
all 1118
all 1119
all 1120
all 1121
all 1122
imp 920 1123
imp 835 1124
imp 569 1125"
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
s 51
+ 231 1
= 232 5
imp 233 89
all 234
imp 235 89
= 59 17
imp 237 89
all 238
imp 239 89
= 1 51
imp 241 89
= 1 5
imp 242 243
imp 240 244
all 245
imp 246 89
imp 236 247
imp 248 89
imp 249 89
imp 243 89
imp 251 89
imp 242 252
imp 253 89
imp 254 89
imp 240 255
imp 256 89
imp 257 89
all 258
imp 259 89
imp 250 260
imp 236 261
all 262
= 48 5
imp 264 89
all 265
imp 266 89
imp 267 206
all 268
= 70 5
imp 270 89
all 271
imp 272 89
= 5 0
imp 274 89
imp 207 275
imp 273 276
all 277
all 278
+ 51 1
= 280 5
imp 281 89
all 282
imp 283 89
= 25 69
imp 285 89
all 286
imp 287 89
imp 284 288
all 289
all 290
imp 207 123
imp 273 292
all 293
all 294
= 7 17
imp 296 89
all 297
imp 298 89
imp 299 89
imp 236 300
imp 301 89
imp 302 89
imp 240 303
imp 304 89
imp 305 89
all 306
imp 307 89
imp 250 308
imp 236 309
all 310
s 142
+ 312 1
= 313 127
imp 314 89
all 315
imp 316 89
= 280 17
imp 318 89
all 319
imp 320 89
s 161
+ 322 1
= 323 163
imp 324 89
all 325
imp 326 89
imp 123 327
imp 321 328
imp 317 329
all 330
all 331
all 332
all 333
= 184 127
imp 335 89
all 336
imp 337 89
= 7 127
imp 339 89
all 340
imp 341 89
imp 342 238
imp 343 89
imp 344 89
imp 338 345
imp 346 89
imp 347 89
all 348
imp 349 89
imp 350 89
all 351
imp 352 89
imp 250 353
imp 353 250
imp 355 89
imp 354 356
imp 357 89
imp 236 358
all 359
imp 188 123
all 361
all 362
* 127 1
= 364 17
imp 365 89
all 366
imp 367 89
= 364 5
imp 369 89
all 370
imp 371 89
imp 273 372
imp 368 373
all 374
all 375
all 376
* 0 0
+ 378 1
= 379 0
imp 380 89
all 381
imp 382 89
* 51 51
= 280 384
imp 385 89
all 386
imp 387 89
imp 388 89
imp 383 389
imp 390 89
imp 215 299
all 392
all 393
imp 201 89
imp 395 219
all 396
all 397
* 5 5
s 399
+ 400 1
* 6 6
= 401 402
imp 403 89
all 404
imp 405 89
all 406
+ 399 1
= 408 399
imp 409 89
all 410
imp 411 89
imp 406 89
imp 412 413
imp 414 89
all 415
= 408 17
imp 417 89
all 418
imp 419 89
= 184 402
imp 421 89
all 422
imp 423 89
imp 424 89
imp 420 425
imp 426 89
s 127
= 408 428
imp 429 89
all 430
imp 431 89
s 428
+ 433 1
= 434 402
imp 435 89
all 436
imp 437 89
imp 438 89
imp 432 439
imp 440 89
imp 441 89
all 442
imp 443 89
imp 427 444
all 445
all 446
imp 427 89
all 448
imp 449 89
all 450
= 5 51
imp 452 89
imp 202 250
imp 453 454
imp 273 455
all 456
all 457
= 232 17
imp 459 89
all 460
imp 461 89
imp 201 250
imp 462 463
imp 273 464
all 465
all 466
= 7 399
imp 468 89
all 469
imp 470 89
imp 236 471
all 472
imp 427 299
imp 462 474
all 475
all 476
all 474
imp 236 478
all 479
* 17 17
+ 481 1
= 482 127
imp 483 89
all 484
imp 485 89
= 408 127
imp 487 89
all 488
imp 489 89
+ 428 1
= 491 402
imp 492 89
all 493
imp 494 89
imp 495 89
imp 490 496
imp 497 89
imp 498 123
imp 486 499
all 500
all 501
all 502
all 499
imp 240 89
imp 504 505
imp 236 506
all 507
imp 508 89
imp 236 509
imp 510 89
imp 249 511
imp 511 249
imp 513 89
imp 512 514
imp 515 89
all 516
= 59 127
imp 518 89
all 519
imp 520 89
imp 521 89
imp 219 522
imp 236 523
all 524
= 1 17
imp 242 526
imp 521 527
all 528
imp 529 89
imp 462 530
imp 531 89
imp 525 532
imp 424 533
imp 462 534
all 535
all 536
= 232 231
imp 538 89
all 539
imp 540 89
= 59 231
imp 542 89
all 543
imp 544 89
= 1 231
imp 242 546
imp 545 547
all 548
imp 549 89
imp 541 550
imp 551 89
imp 249 505
imp 553 89
imp 554 89
all 555
imp 556 89
imp 242 557
all 558
imp 420 89
imp 240 560
imp 561 89
imp 562 89
imp 249 563
imp 564 89
imp 565 89
all 566
imp 567 89
imp 250 568
imp 236 569
all 570
* 51 5
s 572
= 232 573
imp 574 89
all 575
imp 576 89
* 1 573
+ 578 51
= 17 579
imp 580 89
all 581
imp 582 89
imp 583 89
imp 577 584
imp 585 89
= 184 0
imp 587 89
all 588
imp 589 89
* 183 127
s 591
= 7 592
imp 593 89
all 594
imp 595 89
* 1 592
+ 597 5
= 142 598
imp 599 89
all 600
imp 601 89
imp 602 89
imp 596 603
imp 604 89
v n5
* 5 606
s 607
+ 608 1
s 183
* 610 127
s 611
= 609 612
imp 613 89
all 614
imp 615 89
* 1 612
+ 617 607
= 142 618
imp 619 89
all 620
imp 621 89
imp 622 89
imp 616 623
imp 624 89
imp 605 625
imp 590 626
all 627
all 628
imp 586 89
imp 629 630
imp 631 89
imp 632 89
imp 586 633
imp 634 89
imp 635 89
all 636
imp 637 89
imp 638 89
all 639
imp 640 89
all 641
= 280 6
imp 643 89
all 644
imp 645 89
all 646
= 280 69
imp 648 89
all 649
imp 650 89
imp 284 651
imp 321 652
all 653
all 654
= 364 69
imp 656 89
all 657
imp 658 89
imp 368 659
all 660
all 661
all 662
= 8 127
imp 664 89
all 665
imp 666 89
imp 667 240
imp 284 668
all 669
imp 136 89
imp 670 671
imp 672 89
imp 673 89
imp 284 674
imp 675 89
imp 676 89
all 677
imp 678 89
all 679
all 680
= 7 428
imp 682 89
all 683
imp 684 89
* 428 1
+ 686 5
= 687 17
imp 688 89
all 689
imp 690 89
imp 691 89
imp 685 692
imp 693 89
imp 694 89
all 695
imp 696 89
all 697
all 698
* 592 1
+ 700 5
= 701 142
imp 702 89
all 703
imp 704 89
imp 705 89
imp 596 706
imp 707 89
imp 708 605
all 709
all 710
all 711
all 712
imp 605 89
all 714
imp 715 89
all 716
all 717
all 718
imp 284 212
all 720
* 5 399
s 722
= 58 723
imp 724 89
all 725
imp 726 89
imp 284 727
all 728
* 127 17
* 730 59
* 163 70
= 731 732
all 733
all 734
all 735
all 736
= 280 142
imp 738 89
all 739
imp 740 89
= 8 142
imp 742 89
all 743
imp 744 89
= 59 606
imp 746 89
all 747
imp 748 89
imp 745 749
imp 284 750
all 751
= 25 127
imp 753 89
all 754
imp 755 89
* 183 606
s 757
* 758 5
* 428 606
s 760
* 761 1
s 762
= 759 763
imp 764 89
all 765
imp 766 89
imp 767 89
all 768
imp 769 89
imp 299 770
imp 756 771
imp 752 772
imp 741 773
all 774
all 775
all 776
all 777
s 70
* 5 779
+ 780 1
* 17 781
s 782
s 69
* 784 779
= 783 785
all 786
all 787
all 788
imp 219 521
imp 284 790
all 791
* 6 142
s 793
* 794 1
* 428 142
s 796
* 797 17
s 798
= 795 799
imp 800 89
all 801
imp 802 89
imp 342 803
all 804
imp 805 89
all 806
imp 807 89
imp 792 808
imp 321 809
all 810
all 811
s 686
+ 730 5
* 813 814
+ 17 815
* 1 814
+ 817 17
* 818 428
+ 819 5
= 816 820
all 821
all 822
all 823
all 824
= 184 797
imp 826 89
all 827
imp 828 89
* 1 797
+ 830 17
= 606 831
imp 832 89
all 833
imp 834 89
imp 835 89
imp 829 836
imp 837 89
* 797 1
= 839 5
imp 840 89
all 841
imp 842 89
+ 606 5
= 844 831
imp 845 89
all 846
imp 847 89
imp 848 89
imp 829 849
imp 850 89
imp 843 851
imp 838 852
all 853
all 854
all 855
all 856
all 857
= 280 127
imp 859 89
all 860
imp 861 89
= 59 142
imp 863 89
all 864
imp 865 89
imp 667 866
imp 284 867
all 868
= 5 831
imp 870 89
all 871
imp 872 89
imp 873 89
imp 829 874
imp 875 89
= 184 606
imp 877 89
all 878
imp 879 89
v n6
* 183 881
s 882
= 7 883
imp 884 89
all 885
imp 886 89
v n7
* 1 883
+ 889 5
= 888 890
imp 891 89
all 892
imp 893 89
imp 894 89
imp 887 895
imp 896 89
= 127 890
imp 898 89
all 899
imp 900 89
imp 901 89
imp 887 902
imp 903 89
imp 897 904
imp 880 905
all 906
all 907
imp 908 89
imp 876 909
imp 910 89
imp 911 89
all 912
imp 913 89
imp 667 914
imp 869 915
imp 862 916
all 917
all 918
all 919
all 920
imp 605 745
all 922
all 923
all 924
all 925
s 606
= 313 927
imp 928 89
all 929
imp 930 89
* 312 5
+ 932 127
= 933 606
* 312 1
+ 935 17
= 936 606
imp 937 219
imp 934 938
imp 931 939
all 940
all 941
all 942
all 943
all 944
all 945
= 184 428
imp 947 89
all 948
imp 949 89
+ 686 17
= 951 142
imp 952 89
all 953
imp 954 89
imp 955 89
imp 950 956
imp 957 89
= 687 142
imp 959 89
all 960
imp 961 89
imp 962 89
imp 685 963
imp 964 89
imp 965 119
imp 958 966
all 967
all 968
all 969
all 970
imp 605 708
all 972
all 973
all 974
all 975
= 7 797
imp 977 89
all 978
imp 979 89
+ 830 5
= 606 981
imp 982 89
all 983
imp 984 89
imp 985 89
imp 980 986
imp 987 89
imp 988 119
imp 838 989
all 990
all 991
all 992
all 993
all 994
= 143 5
imp 996 89
all 997
imp 998 89
* 183 142
s 1000
= 7 1001
imp 1002 89
all 1003
imp 1004 89
* 1 1001
+ 1006 5
= 127 1007
imp 1008 89
all 1009
imp 1010 89
imp 1011 89
imp 1005 1012
imp 1013 89
imp 897 1014
imp 880 1015
all 1016
all 1017
imp 1018 89
all 1019
imp 1020 89
imp 999 1021
imp 670 1022
imp 284 1023
all 1024
all 1025
all 1026
all 1027
s 932
= 491 1029
imp 1030 89
all 1031
imp 1032 89
* 1 1029
+ 1034 127
= 17 1035
imp 1036 89
all 1037
imp 1038 89
imp 1039 89
imp 1033 1040
imp 1041 89
= 184 881
imp 1043 89
all 1044
imp 1045 89
* 183 888
s 1047
= 7 1048
imp 1049 89
all 1050
imp 1051 89
v n8
* 1 1048
+ 1054 5
= 1053 1055
imp 1056 89
all 1057
imp 1058 89
imp 1059 89
imp 1052 1060
imp 1061 89
imp 1062 605
imp 1046 1063
all 1064
all 1065
imp 1066 89
imp 1042 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
all 1075
all 1076
all 1077
all 1078
* 183 1053
s 1080
= 7 1081
imp 1082 89
all 1083
imp 1084 89
v n9
* 1 1081
+ 1087 5
= 1086 1088
imp 1089 89
all 1090
imp 1091 89
imp 1092 89
imp 1085 1093
imp 1094 89
imp 1095 897
imp 880 1096
all 1097
all 1098
= 606 1007
imp 1100 89
all 1101
imp 1102 89
imp 1103 89
imp 1005 1104
imp 1105 89
imp 1106 897
imp 338 1107
imp 1099 1108
all 1109
all 1110
all 1111
all 1112
all 1113
all 1114
all 1115
* 5 888
s 1117
+ 1118 1
= 1119 612
imp 1120 89
all 1121
imp 1122 89
+ 617 1117
= 142 1124
imp 1125 89
all 1126
imp 1127 89
imp 1128 89
imp 1123 1129
imp 1130 89
imp 605 1131
imp 1046 1132
all 1133
all 1134
imp 1042 89
imp 1135 1136
imp 1137 89
imp 1138 89
imp 586 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
s 881
= 184 1148
imp 1149 89
all 1150
imp 1151 89
imp 1152 1132
all 1153
all 1154
* 127 606
s 1156
+ 1157 1
s 312
* 1159 5
s 1160
= 1158 1161
imp 1162 89
all 1163
imp 1164 89
* 1 1161
+ 1166 1156
= 17 1167
imp 1168 89
all 1169
imp 1170 89
imp 1171 89
imp 1165 1172
imp 1173 89
imp 1174 89
imp 1155 1175
imp 1176 89
imp 1177 89
imp 586 1178
imp 1179 89
imp 1180 89
all 1181
imp 1182 89
imp 1183 89
all 1184
imp 1185 89
imp 1147 1186
all 1187
all 1188
all 1189
imp 1147 89
all 1191
imp 1192 89
all 1193
all 1194
* 5 881
s 1196
+ 1197 1
= 1198 612
imp 1199 89
all 1200
imp 1201 89
+ 617 1196
= 142 1203
imp 1204 89
all 1205
imp 1206 89
imp 1207 89
imp 1202 1208
imp 1209 89
imp 605 1210
imp 590 1211
all 1212
all 1213
= 491 573
imp 1215 89
all 1216
imp 1217 89
+ 578 127
= 17 1219
imp 1220 89
all 1221
imp 1222 89
imp 1223 89
imp 1218 1224
imp 1225 89
imp 1226 89
imp 1214 1227
imp 1228 89
imp 1229 89
imp 586 1230
imp 1231 89
imp 1232 89
all 1233
imp 1234 89
imp 1235 89
all 1236
imp 1237 89
imp 1238 241
all 1239
all 1240
= 491 1161
imp 1242 89
all 1243
imp 1244 89
+ 1166 127
= 17 1246
imp 1247 89
all 1248
imp 1249 89
imp 1250 89
imp 1245 1251
imp 1252 89
imp 1253 89
imp 1155 1254
imp 1255 89
imp 1256 89
imp 586 1257
imp 1258 89
imp 1259 89
all 1260
imp 1261 89
imp 1262 89
all 1263
imp 1264 89
= 184 888
imp 1266 89
all 1267
imp 1268 89
* 5 1053
s 1270
+ 1271 1
= 1272 612
imp 1273 89
all 1274
imp 1275 89
+ 617 1270
= 142 1277
imp 1278 89
all 1279
imp 1280 89
imp 1281 89
imp 1276 1282
imp 1283 89
imp 605 1284
imp 1269 1285
all 1286
all 1287
* 927 5
s 1289
= 491 1290
imp 1291 89
all 1292
imp 1293 89
* 1 1290
+ 1295 127
= 17 1296
imp 1297 89
all 1298
imp 1299 89
imp 1300 89
imp 1294 1301
imp 1302 89
imp 1303 89
imp 1288 1304
imp 1305 89
imp 1306 89
imp 586 1307
imp 1308 89
imp 1309 89
all 1310
imp 1311 89
imp 1312 89
all 1313
imp 1314 89
* 1 127
= 5 1316
imp 1317 89
imp 1315 1318
imp 1319 89
imp 1320 89
all 1321
imp 1322 89
imp 1265 1323
all 1324
all 1325
all 1326
= 313 1290
imp 1328 89
all 1329
imp 1330 89
+ 1295 142
= 17 1332
imp 1333 89
all 1334
imp 1335 89
imp 1336 89
imp 1331 1337
imp 1338 89
imp 1339 89
imp 1288 1340
imp 1341 89
imp 1342 89
imp 586 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
imp 1348 89
all 1349
imp 1350 89
imp 1315 119
imp 1351 1352
all 1353
all 1354
all 1355
all 1356
* 5 1086
s 1358
+ 1359 1
= 1360 612
imp 1361 89
all 1362
imp 1363 89
+ 617 1358
= 142 1365
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
imp 1364 1370
imp 1371 89
imp 605 1372
imp 1046 1373
all 1374
all 1375
imp 1376 1136
imp 1377 89
imp 1378 89
imp 586 1379
imp 1380 89
imp 1381 89
all 1382
imp 1383 89
imp 1384 89
all 1385
imp 1386 89
+ 1053 881
= 184 1388
imp 1389 89
all 1390
imp 1391 89
imp 1392 1373
all 1393
all 1394
* 606 127
s 1396
+ 1397 1
+ 881 142
s 1399
* 1400 5
s 1401
= 1398 1402
imp 1403 89
all 1404
imp 1405 89
* 1 1402
+ 1407 1396
= 17 1408
imp 1409 89
all 1410
imp 1411 89
imp 1412 89
imp 1406 1413
imp 1414 89
imp 1415 89
imp 1395 1416
imp 1417 89
imp 1418 89
imp 586 1419
imp 1420 89
imp 1421 89
all 1422
imp 1423 89
imp 1424 89
all 1425
imp 1426 89
imp 1387 1427
all 1428
all 1429
imp 1147 1430
all 1431
all 1432
all 1433
= 184 1053
imp 1435 89
all 1436
imp 1437 89
imp 1438 1373
all 1439
all 1440
* 1148 5
s 1442
= 313 1443
imp 1444 89
all 1445
imp 1446 89
* 1 1443
+ 1448 142
= 17 1449
imp 1450 89
all 1451
imp 1452 89
imp 1453 89
imp 1447 1454
imp 1455 89
imp 1456 89
imp 1441 1457
imp 1458 89
imp 1459 89
imp 586 1460
imp 1461 89
imp 1462 89
all 1463
imp 1464 89
imp 1465 89
all 1466
imp 1467 89
imp 1269 1373
all 1469
all 1470
imp 1471 1304
imp 1472 89
imp 1473 89
imp 586 1474
imp 1475 89
imp 1476 89
all 1477
imp 1478 89
imp 1479 89
all 1480
imp 1481 89
imp 1482 273
imp 1468 1483
imp 147 1484
all 1485
all 1486
all 1487
all 1488
all 1489
imp 1147 284
all 1491
all 1492
imp 284 1493
all 1494
= 280 606
imp 1496 89
all 1497
imp 1498 89
imp 1482 123
imp 1468 1500
imp 147 1501
imp 1499 1502
all 1503
all 1504
all 1505
all 1506
all 1507
= 184 51
imp 1509 89
all 1510
imp 1511 89
imp 1512 626
all 1513
all 1514
* 231 5
s 1516
= 491 1517
imp 1518 89
all 1519
imp 1520 89
* 1 1517
+ 1522 127
= 17 1523
imp 1524 89
all 1525
imp 1526 89
imp 1527 89
imp 1521 1528
imp 1529 89
imp 1530 89
imp 1515 1531
imp 1532 89
imp 1533 89
imp 586 1534
imp 1535 89
imp 1536 89
all 1537
imp 1538 89
imp 1539 89
all 1540
imp 1541 89
all 1542
= 184 231
imp 1544 89
all 1545
imp 1546 89
imp 1547 626
all 1548
all 1549
* 127 127
s 1551
+ 1552 1
s 231
* 1554 5
s 1555
= 1553 1556
imp 1557 89
all 1558
imp 1559 89
* 1 1556
+ 1561 1551
= 17 1562
imp 1563 89
all 1564
imp 1565 89
imp 1566 89
imp 1560 1567
imp 1568 89
imp 1569 89
imp 1550 1570
imp 1571 89
imp 1572 89
imp 586 1573
imp 1574 89
imp 1575 89
all 1576
imp 1577 89
imp 1578 89
all 1579
imp 1580 89
all 1581
imp 240 119
imp 273 1583
all 1584
all 1585
= 59 51
imp 1587 89
all 1588
imp 1589 89
imp 1590 241
all 1591
= 8 0
imp 1593 89
all 1594
imp 1595 89
imp 1596 206
all 1597
= 364 18
imp 1599 89
all 1600
imp 1601 89
imp 1602 372
imp 368 1603
all 1604
all 1605
all 1606
imp 490 89
imp 521 1608
imp 1609 89
imp 1610 89
imp 249 1611
imp 1612 89
imp 1613 89
all 1614
imp 532 89
hyp
spec 570 5 1617
+ 1554 1
= 1619 17
imp 1620 89
all 1621
imp 1622 89
= 232 1554
imp 1624 89
all 1625
imp 1626 89
= 1619 5
imp 1628 89
all 1629
imp 1630 89
imp 1631 236
imp 1627 1632
imp 123 236
imp 462 1634
all 1635
spec 140 231 1617
spec 1636 1554 1637
spec 1633 5 1638
+ 231 51
= 1640 1554
spec 1625 51 1617
= 1640 1
+ 51 51
+ 51 1644
= 1 1554
= 1554 1
+ 1644 51
+ 1644 1
+ 51 280
= 1649 1650
+ 51 5
+ 1652 1
+ 51 8
= 1653 1654
all 1655
spec 23 51 1617
spec 1656 51 1657
spec 1651 51 1658
s 1644
= 1 1648
= 1648 1
+ 1644 0
s 1663
= 1664 208
add0 1644
law 1666
refl 1664
law 1668
subst 1665 1663 1644 1667 1669
addS 1644 0
law 1671
subst 1662 1664 1660 1670 1672
refl 1648
law 1674
subst 1661 1648 1660 1673 1675
= 1554 208
= 1 1644
= 1644 1
+ 51 0
s 1680
= 1681 208
add0 51
law 1683
refl 1681
law 1685
subst 1682 1680 51 1684 1686
addS 51 0
law 1688
subst 1679 1681 231 1687 1689
refl 1644
law 1691
subst 1678 1644 231 1690 1692
refl 1554
law 1694
subst 1677 231 1644 1693 1695
subst 1647 1660 1648 1676 1696
subst 1647 1648 1645 1659 1697
subst 1646 1554 1645 1698 1695
+ 1 51
= 1640 1700
refl 1640
law 1702
subst 1701 231 1644 1693 1703
subst 1643 1648 1645 1659 1704
subst 1643 1645 1554 1699 1705
mp 1641 1642 1706
intro 1707
mp 1627 1639 1708
s 1554
+ 1710 1
= 1711 183
imp 1712 89
all 1713
imp 1714 89
= 1711 6
imp 1716 89
all 1717
imp 1718 89
imp 1719 1631
spec 362 1554 1617
spec 1720 5 1721
= 1711 5
imp 1723 89
all 1724
imp 1725 89
= 127 1
+ 5 51
+ 17 51
= 1729 1
= 1 183
= 183 1
= 25 42
spec 15 5 1617
spec 1733 51 1734
= 1 1729
+ 5 0
s 1737
+ 17 0
s 1739
= 1740 208
add0 5
law 1742
refl 1738
law 1744
subst 1741 1737 5 1743 1745
addS 5 0
law 1747
subst 1730 1738 6 1746 1748
refl 1728
law 1750
subst 1736 1728 6 1749 1751
subst 1732 1728 1652 1735 1752
refl 6
law 1754
subst 1731 6 1652 1753 1755
subst 1730 1652 6 1756 1735
subst 1736 1728 17 1617 1751
subst 1727 1728 6 1757 1758
s 1086
s 1760
= 184 1761
imp 1762 89
all 1763
imp 1764 89
* 5 231
s 1766
+ 1767 1
= 1768 612
imp 1769 89
all 1770
imp 1771 89
+ 617 1766
= 142 1773
imp 1774 89
all 1775
imp 1776 89
imp 1777 89
imp 1772 1778
imp 1779 89
imp 605 1780
imp 1765 1781
all 1782
all 1783
+ 927 1
s 888
s 1786
s 1787
* 1788 5
s 1789
= 1785 1790
imp 1791 89
all 1792
imp 1793 89
* 1 1790
+ 1795 606
= 17 1796
imp 1797 89
all 1798
imp 1799 89
imp 1800 89
imp 1794 1801
imp 1802 89
imp 1803 89
imp 1784 1804
imp 1805 89
imp 1806 89
imp 586 1807
imp 1808 89
imp 1809 89
all 1810
imp 1811 89
imp 1812 89
all 1813
imp 1814 89
imp 1547 1781
all 1816
all 1817
s 1710
+ 1819 1
= 1820 1556
imp 1821 89
all 1822
imp 1823 89
+ 1561 1710
= 17 1825
imp 1826 89
all 1827
imp 1828 89
imp 1829 89
imp 1824 1830
imp 1831 89
imp 1832 89
imp 1818 1833
imp 1834 89
imp 1835 89
imp 586 1836
imp 1837 89
imp 1838 89
all 1839
imp 1840 89
imp 1841 89
all 1842
imp 1843 89
s 927
= 232 1845
imp 1846 89
all 1847
imp 1848 89
= 280 231
imp 1850 89
all 1851
imp 1852 89
s 1148
= 232 1854
imp 1855 89
all 1856
imp 1857 89
v n10
s 1859
s 1860
= 184 1861
imp 1862 89
all 1863
imp 1864 89
imp 1865 1781
all 1866
all 1867
s 1053
s 1869
s 1870
* 1871 5
s 1872
= 491 1873
imp 1874 89
all 1875
imp 1876 89
* 1 1873
+ 1878 127
= 17 1879
imp 1880 89
all 1881
imp 1882 89
imp 1883 89
imp 1877 1884
imp 1885 89
imp 1886 89
imp 1868 1887
imp 1888 89
imp 1889 89
imp 586 1890
imp 1891 89
imp 1892 89
all 1893
imp 1894 89
imp 1895 89
all 1896
imp 1897 89
imp 1898 1726
imp 1844 1899
imp 1858 1900
imp 1853 1901
= 232 1787
imp 1903 89
all 1904
imp 1905 89
= 313 1556
imp 1907 89
all 1908
imp 1909 89
+ 1561 142
= 17 1911
imp 1912 89
all 1913
imp 1914 89
imp 1915 89
imp 1910 1916
imp 1917 89
imp 1918 89
imp 1818 1919
imp 1920 89
imp 1921 89
imp 586 1922
imp 1923 89
imp 1924 89
all 1925
imp 1926 89
imp 1927 89
all 1928
imp 1929 89
v n11
s 1931
s 1932
= 184 1933
imp 1934 89
all 1935
imp 1936 89
imp 1937 1781
all 1938
all 1939
s 1761
* 1941 5
s 1942
= 491 1943
imp 1944 89
all 1945
imp 1946 89
* 1 1943
+ 1948 127
= 17 1949
imp 1950 89
all 1951
imp 1952 89
imp 1953 89
imp 1947 1954
imp 1955 89
imp 1956 89
imp 1940 1957
imp 1958 89
imp 1959 89
imp 586 1960
imp 1961 89
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
imp 1968 123
imp 1930 1969
imp 1906 1970
imp 1853 1971
all 1972
= 232 127
imp 1974 89
all 1975
imp 1976 89
imp 1269 1781
all 1978
all 1979
imp 1980 1304
imp 1981 89
imp 1982 89
imp 586 1983
imp 1984 89
imp 1985 89
all 1986
imp 1987 89
imp 1988 89
all 1989
imp 1990 89
imp 1991 123
imp 1930 1992
imp 1977 1993
imp 1853 1994
all 1995
all 1996
imp 1438 1781
all 1998
all 1999
imp 2000 1457
imp 2001 89
imp 2002 89
imp 586 2003
imp 2004 89
imp 2005 89
all 2006
imp 2007 89
imp 2008 89
all 2009
imp 2010 89
imp 2011 1992
imp 147 2012
imp 1853 2013
all 2014
all 2015
all 2016
spec 1507 231 1617
spec 2017 231 2018
spec 1997 1159 2019
spec 1973 1710 2020
spec 1902 17 2021
spec 646 51 1617
mp 1853 2022 2023
= 280 927
imp 2025 89
all 2026
imp 2027 89
= 232 6
imp 2029 89
all 2030
imp 2031 89
imp 284 2032
spec 190 51 1617
spec 2033 312 2034
= 2 606
imp 2036 89
all 2037
imp 2038 89
imp 112 646
spec 190 0 1617
spec 2040 142 2041
spec 112 142 1617
mp 2039 2042 2043
mp 2028 2035 2044
mp 1849 2024 2045
= 491 1556
imp 2047 89
all 2048
imp 2049 89
+ 1561 127
= 17 2051
imp 2052 89
all 2053
imp 2054 89
imp 2055 89
imp 2050 2056
imp 2057 89
imp 2058 89
imp 1818 2059
imp 2060 89
imp 2061 89
imp 586 2062
imp 2063 89
imp 2064 89
all 2065
imp 2066 89
imp 2067 89
all 2068
imp 2069 89
* 231 231
= 2071 1
+ 51 1645
= 1 1710
= 1710 1
+ 1645 51
= 2076 1
+ 51 1648
= 2078 280
refl 2078
law 2080
subst 2079 1648 1645 1659 2081
+ 1645 1
+ 51 1649
= 2083 2084
spec 1656 1644 1657
spec 2085 51 2086
subst 2077 2078 2073 2082 2087
s 1645
= 1 2076
+ 1645 0
s 2091
= 2092 208
add0 1645
law 2094
refl 2092
law 2096
subst 2093 2091 1645 2095 2097
addS 1645 0
law 2099
subst 2077 2092 2089 2098 2100
refl 2076
law 2102
subst 2090 2076 2089 2101 2103
= 1710 208
refl 1710
law 2106
subst 2105 1554 1645 1698 2107
subst 2075 2089 2076 2104 2108
subst 2075 2076 2073 2088 2109
subst 2074 1710 2073 2110 2107
* 1644 1644
= 2112 1
+ 1644 1644
spec 1651 1644 1658
* 51 1644
+ 2116 2116
= 2117 1
+ 1644 2116
= 2119 1649
= 2116 1
+ 384 384
= 2122 1
+ 51 384
= 2124 280
spec 56 51 1617
refl 2124
law 2127
subst 2125 384 51 2126 2128
+ 1 384
= 2122 2130
refl 2122
law 2132
subst 2131 384 51 2126 2133
subst 2123 2124 1644 2129 2134
* 51 280
+ 384 55
= 2136 2137
* 51 8
+ 572 55
= 2139 2140
all 2141
spec 74 51 1617
spec 2142 51 2143
spec 2138 51 2144
subst 2121 2122 1644 2135 2145
refl 2119
law 2147
subst 2120 2116 1644 2146 2148
+ 1 2116
= 2117 2150
refl 2117
law 2152
subst 2151 2116 1644 2146 2153
subst 2118 2119 2114 2149 2154
* 1644 1
+ 55 55
= 2156 2157
* 1652 1
+ 55 59
= 2159 2160
all 2161
spec 80 51 1617
spec 2162 51 2163
spec 2158 1644 2164
subst 2113 2117 2114 2155 2165
subst 2113 2114 2073 2115 2166
* 1644 231
= 2168 2156
refl 2168
law 2170
subst 2169 231 1644 1693 2171
* 1 231
= 2071 2173
refl 2071
law 2175
subst 2174 231 1644 1693 2176
subst 2072 2168 2112 2172 2177
subst 2072 2112 2073 2167 2178
subst 2072 2073 1710 2111 2179
spec 1581 231 1617
subst 2070 2071 1710 2180 2181
mp 1844 2046 2182
mp 1815 2183 1617
subst 1726 17 6 1759 2184
mp 1715 1722 2185
mp 1623 1709 2186
mp 462 1618 2187
mp 1616 2188 1617
= 491 127
imp 2190 89
all 2191
imp 2192 89
spec 196 17 1617
= 491 142
imp 2195 89
all 2196
imp 2197 89
= 313 606
imp 2199 89
all 2200
imp 2201 89
+ 606 1
= 2203 5
imp 2204 89
all 2205
imp 2206 89
= 313 5
imp 2208 89
all 2209
imp 2210 89
imp 2207 2211
imp 2202 2212
= 1785 17
imp 2214 89
all 2215
imp 2216 89
= 1785 5
imp 2218 89
all 2219
imp 2220 89
imp 123 2221
imp 2217 2222
all 2223
spec 140 183 1617
spec 2224 127 2225
spec 2213 17 2226
= 428 1
+ 51 17
+ 127 51
= 1 2230
+ 1 127
= 128 2232
spec 15 17 1617
spec 2233 51 2234
refl 1729
law 2236
subst 2231 1729 2229 2235 2237
= 2230 1
+ 127 0
s 2240
= 2241 208
add0 17
law 2243
refl 1740
law 2245
subst 2242 1739 17 2244 2246
addS 17 0
law 2248
subst 2239 1740 183 2247 2249
subst 2231 1729 183 2250 2237
subst 2228 1729 2229 2235 2251
subst 2228 2229 1729 2238 2252
subst 2228 1729 127 1617 2253
spec 107 183 1617
subst 2211 183 127 2254 2255
mp 2198 2227 2256
= 143 399
imp 2258 89
all 2259
imp 2260 89
= 2203 481
imp 2262 89
all 2263
imp 2264 89
= 482 5
imp 2266 89
all 2267
imp 2268 89
imp 2269 2207
imp 2265 2270
+ 881 1
= 2272 17
imp 2273 89
all 2274
imp 2275 89
= 2272 5
imp 2277 89
all 2278
imp 2279 89
imp 123 2280
imp 2276 2281
all 2282
* 1 1
spec 140 127 1617
spec 2283 2284 2285
spec 2271 17 2286
= 7 606
imp 2288 89
all 2289
imp 2290 89
* 51 127
s 2292
= 232 2293
imp 2294 89
all 2295
imp 2296 89
* 1 2293
+ 2298 51
= 142 2299
imp 2300 89
all 2301
imp 2302 89
imp 2303 89
imp 2297 2304
imp 2305 89
= 280 573
imp 2307 89
all 2308
imp 2309 89
+ 578 0
= 17 2311
imp 2312 89
all 2313
imp 2314 89
imp 2315 89
imp 2310 2316
imp 2317 89
= 1785 1859
imp 2319 89
all 2320
imp 2321 89
* 927 1053
s 2323
= 313 2324
imp 2325 89
all 2326
imp 2327 89
* 1 2324
+ 2329 142
= 1086 2330
imp 2331 89
all 2332
imp 2333 89
imp 2334 89
imp 2328 2335
imp 2336 89
* 927 881
s 2338
= 491 2339
imp 2340 89
all 2341
imp 2342 89
* 1 2339
+ 2344 127
= 888 2345
imp 2346 89
all 2347
imp 2348 89
imp 2349 89
imp 2343 2350
imp 2351 89
* 1845 1053
s 2353
= 184 2354
imp 2355 89
all 2356
imp 2357 89
* 1 2354
+ 2359 17
= 1086 2360
imp 2361 89
all 2362
imp 2363 89
imp 2364 89
imp 2358 2365
imp 2366 89
* 1845 881
s 2368
= 7 2369
imp 2370 89
all 2371
imp 2372 89
* 1 2369
+ 2374 5
= 888 2375
imp 2376 89
all 2377
imp 2378 89
imp 2379 89
imp 2373 2380
imp 2381 89
= 184 1931
imp 2383 89
all 2384
imp 2385 89
= 7 1931
imp 2387 89
all 2388
imp 2389 89
imp 2390 89
imp 2386 2391
imp 2392 89
* 231 606
* 1554 142
+ 2394 2395
v n12
* 2397 5
+ 2396 2398
* 2397 1
+ 127 2400
= 2399 2401
imp 2402 89
all 2403
imp 2404 89
imp 2405 89
all 2406
imp 2407 89
* 231 142
+ 606 2409
+ 2410 2398
+ 17 2400
= 2411 2412
imp 2413 89
all 2414
imp 2415 89
imp 2416 89
all 2417
imp 2418 89
imp 2419 89
imp 2408 2420
imp 2421 89
imp 2422 89
imp 2393 2423
imp 2424 89
imp 2382 2425
imp 2367 2426
imp 2352 2427
imp 2337 2428
imp 2322 2429
all 2430
all 2431
all 2432
all 2433
all 2434
* 927 127
s 2436
= 232 2437
imp 2438 89
all 2439
imp 2440 89
* 1 2437
+ 2442 51
= 142 2443
imp 2444 89
all 2445
imp 2446 89
imp 2447 89
imp 2441 2448
imp 2449 89
= 280 1290
imp 2451 89
all 2452
imp 2453 89
+ 1295 0
= 17 2455
imp 2456 89
all 2457
imp 2458 89
imp 2459 89
imp 2454 2460
imp 2461 89
imp 2462 89
imp 2450 2463
imp 2464 89
imp 2465 89
imp 2435 2466
imp 2467 89
imp 2468 89
imp 2318 2469
imp 2470 89
imp 2471 89
imp 2306 2472
imp 2473 89
imp 2474 89
all 2475
imp 2476 89
imp 2477 89
all 2478
imp 2479 89
imp 2480 89
all 2481
imp 2482 89
imp 2483 89
all 2484
imp 2485 89
imp 2486 89
imp 2291 2487
imp 284 2488
all 2489
= 184 2397
imp 2491 89
all 2492
imp 2493 89
= 7 2397
imp 2495 89
all 2496
imp 2497 89
imp 2498 89
imp 2494 2499
imp 2500 89
v n13
* 2502 5
+ 2396 2503
* 2502 1
+ 127 2505
= 2504 2506
imp 2507 89
all 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
+ 2410 2503
+ 17 2505
= 2514 2515
imp 2516 89
all 2517
imp 2518 89
imp 2519 89
all 2520
imp 2521 89
imp 2522 89
imp 2513 2523
imp 2524 89
imp 2525 89
imp 2501 2526
imp 2527 89
imp 2382 2528
imp 2367 2529
imp 2352 2530
imp 2337 2531
imp 2322 2532
all 2533
all 2534
all 2535
all 2536
all 2537
imp 2538 2466
imp 2539 89
imp 2540 89
imp 2318 2541
imp 2542 89
imp 2543 89
imp 2306 2544
imp 2545 89
imp 2546 89
all 2547
imp 2548 89
imp 2549 89
all 2550
imp 2551 89
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
imp 2558 89
imp 299 2559
imp 284 2560
all 2561
= 8 481
imp 2563 89
all 2564
imp 2565 89
imp 2562 2566
imp 462 2567
all 2568
spec 2569 1 1617
spec 2568 127 2570
imp 236 236
imp 541 2572
spec 1636 231 1637
spec 2573 1 2574
spec 107 231 1617
mp 541 2575 2576
spec 1633 1 1638
spec 117 231 1617
mp 1627 2578 2579
= 231 1
imp 2581 89
imp 2582 1631
imp 236 2583
spec 225 231 1617
spec 2584 1 2585
mp 236 1617 1617
intro 2587
intro 2588
mp 248 1617 2589
intro 2590
dne 2591
mp 236 2586 2592
= 51 231
= 51 1
imp 2595 89
imp 236 2596
spec 204 51 1617
spec 2597 231 2598
+ 231 0
= 2600 231
spec 539 0 1617
= 2600 1
refl 231
law 2604
subst 546 231 1644 1693 2605
+ 1 0
= 2600 2607
refl 2600
law 2609
subst 2608 231 1644 1693 2610
subst 2603 1663 1644 1667 2611
subst 2603 1644 231 2606 2612
mp 2601 2602 2613
intro 2614
mp 541 2599 2615
* 231 1
= 2617 51
imp 2618 89
all 2619
imp 2620 89
spec 1591 231 1617
= 2617 2230
imp 2623 89
all 2624
imp 2625 89
= 2617 127
imp 2627 89
all 2628
imp 2629 89
= 2617 142
imp 2631 89
all 2632
imp 2633 89
+ 142 5
= 2617 2635
imp 2636 89
all 2637
imp 2638 89
= 2617 5
imp 2640 89
all 2641
imp 2642 89
imp 2639 2643
imp 2634 2644
= 2617 17
imp 2646 89
all 2647
imp 2648 89
= 2617 18
imp 2650 89
all 2651
imp 2652 89
imp 2653 2643
imp 2649 2654
all 2655
spec 1606 231 1617
spec 2656 17 2657
spec 2645 51 2658
subst 546 231 1 1617 2605
subst 866 1 231 2660 1617
mp 2630 2659 2661
subst 2231 1729 127 1617 2237
+ 1148 1
= 2664 1873
imp 2665 89
all 2666
imp 2667 89
+ 1878 881
= 17 2669
imp 2670 89
all 2671
imp 2672 89
imp 2673 89
imp 2668 2674
imp 2675 89
imp 2676 89
imp 1868 2677
imp 2678 89
imp 2679 89
imp 586 2680
imp 2681 89
imp 2682 89
all 2683
imp 2684 89
imp 2685 89
all 2686
imp 2687 89
imp 1512 1781
all 2689
all 2690
= 1619 1517
imp 2692 89
all 2693
imp 2694 89
+ 1522 231
= 17 2696
imp 2697 89
all 2698
imp 2699 89
imp 2700 89
imp 2695 2701
imp 2702 89
imp 2703 89
imp 2691 2704
imp 2705 89
imp 2706 89
imp 586 2707
imp 2708 89
imp 2709 89
all 2710
imp 2711 89
imp 2712 89
all 2713
imp 2714 89
= 280 1854
imp 2716 89
all 2717
imp 2718 89
= 280 1787
imp 2720 89
all 2721
imp 2722 89
imp 1968 2643
imp 2715 2724
imp 2723 2725
= 280 1870
imp 2727 89
all 2728
imp 2729 89
= 313 1517
imp 2731 89
all 2732
imp 2733 89
+ 1522 142
= 17 2735
imp 2736 89
all 2737
imp 2738 89
imp 2739 89
imp 2734 2740
imp 2741 89
imp 2742 89
imp 2691 2743
imp 2744 89
imp 2745 89
imp 586 2746
imp 2747 89
imp 2748 89
all 2749
imp 2750 89
imp 2751 89
all 2752
imp 2753 89
s 2397
s 2755
= 184 2756
imp 2757 89
all 2758
imp 2759 89
imp 2760 1781
all 2761
all 2762
s 1861
* 2764 5
s 2765
= 491 2766
imp 2767 89
all 2768
imp 2769 89
* 1 2766
+ 2771 127
= 17 2772
imp 2773 89
all 2774
imp 2775 89
imp 2776 89
imp 2770 2777
imp 2778 89
imp 2779 89
imp 2763 2780
imp 2781 89
imp 2782 89
imp 586 2783
imp 2784 89
imp 2785 89
all 2786
imp 2787 89
imp 2788 89
all 2789
imp 2790 89
imp 2791 273
imp 2754 2792
imp 2730 2793
all 2794
imp 1991 273
imp 2754 2796
imp 862 2797
all 2798
all 2799
imp 2011 2796
imp 147 2801
all 2802
all 2803
all 2804
spec 1489 231 1617
spec 2805 51 2806
spec 2800 1845 2807
spec 2795 231 2808
spec 2726 127 2809
= 2 1148
imp 2811 89
all 2812
imp 2813 89
spec 2040 927 2041
spec 112 927 1617
mp 2814 2815 2816
mp 2719 2810 2817
spec 1542 231 1617
mp 2715 2818 2819
mp 2688 2820 1617
subst 2643 127 1729 2663 2821
mp 2626 2662 2822
mp 2621 2622 2823
subst 546 231 51 2824 2605
mp 2594 2616 2825
intro 2826
mp 2582 2593 2827
mp 1631 2580 2828
mp 236 2577 2829
mp 236 2571 2830
v n14
* 231 2832
= 1785 2833
imp 2834 89
all 2835
imp 2836 89
= 184 1859
imp 2838 89
all 2839
imp 2840 89
= 7 1859
imp 2842 89
all 2843
imp 2844 89
imp 2845 89
imp 2841 2846
imp 2847 89
* 1931 5
+ 2396 2849
* 1931 1
+ 127 2851
= 2850 2852
imp 2853 89
all 2854
imp 2855 89
imp 2856 89
all 2857
imp 2858 89
+ 2410 2849
+ 17 2851
= 2860 2861
imp 2862 89
all 2863
imp 2864 89
imp 2865 89
all 2866
imp 2867 89
imp 2868 89
imp 2859 2869
imp 2870 89
imp 2871 89
imp 2848 2872
imp 2873 89
imp 2382 2874
imp 2367 2875
imp 2352 2876
imp 2337 2877
imp 2837 2878
all 2879
all 2880
all 2881
all 2882
all 2883
* 231 1086
s 2885
* 2886 127
s 2887
= 232 2888
imp 2889 89
all 2890
imp 2891 89
* 1 2888
+ 2893 51
= 142 2894
imp 2895 89
all 2896
imp 2897 89
imp 2898 89
imp 2892 2899
imp 2900 89
* 2886 5
s 2902
= 280 2903
imp 2904 89
all 2905
imp 2906 89
* 1 2903
+ 2908 0
= 17 2909
imp 2910 89
all 2911
imp 2912 89
imp 2913 89
imp 2907 2914
imp 2915 89
imp 2916 89
imp 2901 2917
imp 2918 89
imp 2919 89
imp 2884 2920
imp 2921 89
imp 2922 89
imp 2318 2923
imp 2924 89
imp 2925 89
imp 2306 2926
imp 2927 89
imp 2928 89
all 2929
imp 2930 89
imp 2931 89
all 2932
imp 2933 89
imp 2934 89
all 2935
imp 2936 89
imp 2937 89
all 2938
imp 2939 89
imp 2940 89
= 1785 2502
imp 2942 89
all 2943
imp 2944 89
imp 2945 2878
all 2946
all 2947
all 2948
all 2949
all 2950
* 1869 127
s 2952
= 232 2953
imp 2954 89
all 2955
imp 2956 89
* 1 2953
+ 2958 51
= 142 2959
imp 2960 89
all 2961
imp 2962 89
imp 2963 89
imp 2957 2964
imp 2965 89
* 1869 5
s 2967
= 280 2968
imp 2969 89
all 2970
imp 2971 89
* 1 2968
+ 2973 0
= 17 2974
imp 2975 89
all 2976
imp 2977 89
imp 2978 89
imp 2972 2979
imp 2980 89
imp 2981 89
imp 2966 2982
imp 2983 89
imp 2984 89
imp 2951 2985
imp 2986 89
imp 2987 89
imp 2318 2988
imp 2989 89
imp 2990 89
imp 2306 2991
imp 2992 89
imp 2993 89
all 2994
imp 2995 89
imp 2996 89
all 2997
imp 2998 89
imp 2999 89
all 3000
imp 3001 89
imp 3002 89
all 3003
imp 3004 89
= 184 1860
imp 3006 89
all 3007
imp 3008 89
imp 3009 1781
all 3010
all 3011
* 231 888
s 3013
+ 3014 1
* 1870 5
s 3016
= 3015 3017
imp 3018 89
all 3019
imp 3020 89
* 1 3017
+ 3022 3013
= 17 3023
imp 3024 89
all 3025
imp 3026 89
imp 3027 89
imp 3021 3028
imp 3029 89
imp 3030 89
imp 3012 3031
imp 3032 89
imp 3033 89
imp 586 3034
imp 3035 89
imp 3036 89
all 3037
imp 3038 89
imp 3039 89
all 3040
imp 3041 89
= 184 1932
imp 3043 89
all 3044
imp 3045 89
imp 3046 1781
all 3047
all 3048
* 231 1053
s 3050
+ 3051 1
* 1761 5
s 3053
= 3052 3054
imp 3055 89
all 3056
imp 3057 89
* 1 3054
+ 3059 3050
= 17 3060
imp 3061 89
all 3062
imp 3063 89
imp 3064 89
imp 3058 3065
imp 3066 89
imp 3067 89
imp 3049 3068
imp 3069 89
imp 3070 89
imp 586 3071
imp 3072 89
imp 3073 89
all 3074
imp 3075 89
imp 3076 89
all 3077
imp 3078 89
v n15
* 231 3080
= 1785 3081
imp 3082 89
all 3083
imp 3084 89
imp 3085 2429
all 3086
all 3087
all 3088
all 3089
all 3090
* 231 1859
s 3092
* 3093 127
s 3094
= 232 3095
imp 3096 89
all 3097
imp 3098 89
* 1 3095
+ 3100 51
= 142 3101
imp 3102 89
all 3103
imp 3104 89
imp 3105 89
imp 3099 3106
imp 3107 89
* 3093 5
s 3109
= 280 3110
imp 3111 89
all 3112
imp 3113 89
* 1 3110
+ 3115 0
= 17 3116
imp 3117 89
all 3118
imp 3119 89
imp 3120 89
imp 3114 3121
imp 3122 89
imp 3123 89
imp 3108 3124
imp 3125 89
imp 3126 89
imp 3091 3127
imp 3128 89
imp 3129 89
imp 2318 3130
imp 3131 89
imp 3132 89
imp 2306 3133
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
imp 3138 89
all 3139
imp 3140 89
imp 3141 89
all 3142
imp 3143 89
imp 3144 89
all 3145
imp 3146 89
imp 3147 89
imp 3148 2562
imp 2486 3149
imp 1968 3150
imp 3079 3151
imp 462 3152
= 184 2755
imp 3154 89
all 3155
imp 3156 89
imp 3157 1781
all 3158
all 3159
* 1861 5
s 3161
= 313 3162
imp 3163 89
all 3164
imp 3165 89
* 1 3162
+ 3167 142
= 17 3168
imp 3169 89
all 3170
imp 3171 89
imp 3172 89
imp 3166 3173
imp 3174 89
imp 3175 89
imp 3160 3176
imp 3177 89
imp 3178 89
imp 586 3179
imp 3180 89
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
all 3185
imp 3186 89
= 1785 1931
imp 3188 89
all 3189
imp 3190 89
imp 3191 2532
all 3192
all 3193
all 3194
all 3195
all 3196
* 1148 127
s 3198
= 232 3199
imp 3200 89
all 3201
imp 3202 89
* 1 3199
+ 3204 51
= 142 3205
imp 3206 89
all 3207
imp 3208 89
imp 3209 89
imp 3203 3210
imp 3211 89
= 280 1443
imp 3213 89
all 3214
imp 3215 89
+ 1448 0
= 17 3217
imp 3218 89
all 3219
imp 3220 89
imp 3221 89
imp 3216 3222
imp 3223 89
imp 3224 89
imp 3212 3225
imp 3226 89
imp 3227 89
imp 3197 3228
imp 3229 89
imp 3230 89
imp 2318 3231
imp 3232 89
imp 3233 89
imp 2306 3234
imp 3235 89
imp 3236 89
all 3237
imp 3238 89
imp 3239 89
all 3240
imp 3241 89
imp 3242 89
all 3243
imp 3244 89
imp 3245 89
all 3246
imp 3247 89
imp 3248 89
= 184 2502
imp 3250 89
all 3251
imp 3252 89
= 7 2502
imp 3254 89
all 3255
imp 3256 89
imp 3257 89
imp 3253 3258
imp 3259 89
* 2832 5
+ 2396 3261
* 2832 1
+ 127 3263
= 3262 3264
imp 3265 89
all 3266
imp 3267 89
imp 3268 89
all 3269
imp 3270 89
+ 2410 3261
+ 17 3263
= 3272 3273
imp 3274 89
all 3275
imp 3276 89
imp 3277 89
all 3278
imp 3279 89
imp 3280 89
imp 3271 3281
imp 3282 89
imp 3283 89
imp 3260 3284
imp 3285 89
imp 2382 3286
imp 2367 3287
imp 2352 3288
imp 2337 3289
imp 2322 3290
all 3291
all 3292
all 3293
all 3294
all 3295
imp 3296 2466
imp 3297 89
imp 3298 89
imp 2318 3299
imp 3300 89
imp 3301 89
imp 2306 3302
imp 3303 89
imp 3304 89
all 3305
imp 3306 89
imp 3307 89
all 3308
imp 3309 89
imp 3310 89
all 3311
imp 3312 89
imp 3313 89
all 3314
imp 3315 89
imp 3316 89
imp 299 3317
imp 284 3318
all 3319
imp 3249 3320
imp 2558 3321
imp 2791 3322
imp 3187 3323
imp 1977 3324
all 3325
= 232 142
imp 3327 89
all 3328
imp 3329 89
imp 1980 1340
imp 3331 89
imp 3332 89
imp 586 3333
imp 3334 89
imp 3335 89
all 3336
imp 3337 89
imp 3338 89
all 3339
imp 3340 89
= 184 1786
imp 3342 89
all 3343
imp 3344 89
imp 3345 1781
all 3346
all 3347
* 1845 5
s 3349
= 491 3350
imp 3351 89
all 3352
imp 3353 89
* 1 3350
+ 3355 127
= 17 3356
imp 3357 89
all 3358
imp 3359 89
imp 3360 89
imp 3354 3361
imp 3362 89
imp 3363 89
imp 3348 3364
imp 3365 89
imp 3366 89
imp 586 3367
imp 3368 89
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
imp 3191 3290
all 3376
all 3377
all 3378
all 3379
all 3380
imp 3381 3228
imp 3382 89
imp 3383 89
imp 2318 3384
imp 3385 89
imp 3386 89
imp 2306 3387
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
imp 3401 89
= 184 2832
imp 3403 89
all 3404
imp 3405 89
= 7 2832
imp 3407 89
all 3408
imp 3409 89
imp 3410 89
imp 3406 3411
imp 3412 89
* 3080 5
+ 2396 3414
* 3080 1
+ 127 3416
= 3415 3417
imp 3418 89
all 3419
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
+ 2410 3414
+ 17 3416
= 3425 3426
imp 3427 89
all 3428
imp 3429 89
imp 3430 89
all 3431
imp 3432 89
imp 3433 89
imp 3424 3434
imp 3435 89
imp 3436 89
imp 3413 3437
imp 3438 89
imp 2382 3439
imp 2367 3440
imp 2352 3441
imp 2337 3442
imp 2322 3443
all 3444
all 3445
all 3446
all 3447
all 3448
imp 3449 2466
imp 3450 89
imp 3451 89
imp 2318 3452
imp 3453 89
imp 3454 89
imp 2306 3455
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
imp 3466 89
all 3467
imp 3468 89
imp 3469 89
imp 299 3470
imp 284 3471
all 3472
imp 3402 3473
imp 3316 3474
imp 3375 3475
imp 3341 3476
imp 3330 3477
all 3478
all 3479
all 3480
spec 3481 1 1617
spec 3480 927 3482
spec 3326 2409 3483
spec 3153 127 3484
mp 236 3485 2830
= 491 3054
imp 3487 89
all 3488
imp 3489 89
+ 3059 127
= 17 3491
imp 3492 89
all 3493
imp 3494 89
imp 3495 89
imp 3490 3496
imp 3497 89
imp 3498 89
imp 3049 3499
imp 3500 89
imp 3501 89
imp 586 3502
imp 3503 89
imp 3504 89
all 3505
imp 3506 89
imp 3507 89
all 3508
imp 3509 89
* 142 231
* 606 231
= 3512 1
+ 142 142
= 1 2394
= 2394 1
* 1644 142
* 1644 606
= 3518 1
* 51 142
+ 3520 3520
* 51 606
+ 3522 3522
= 3523 1
+ 142 3520
+ 606 3522
= 3526 2203
spec 56 142 1617
refl 3525
law 3529
subst 3527 3520 142 3528 3530
+ 1 3522
= 3523 3532
refl 3521
law 3534
subst 3533 3520 142 3528 3535
subst 3524 3525 3514 3531 3536
spec 2158 142 2164
subst 3519 3521 3514 3537 3538
* 1 606
= 2394 3540
refl 2409
law 3542
subst 3541 231 1644 1693 3543
subst 3516 3517 3514 3539 3544
subst 3515 2409 3514 3545 3543
* 142 1644
* 606 1644
= 3548 1
* 142 51
+ 3550 3550
* 606 51
+ 3552 3552
= 3553 1
+ 142 3550
+ 606 3552
= 3556 2203
spec 53 142 1617
refl 3555
law 3559
subst 3557 3550 142 3558 3560
+ 1 3552
= 3553 3562
refl 3551
law 3564
subst 3563 3550 142 3558 3565
subst 3554 3555 3514 3561 3566
* 606 280
* 606 1
+ 3552 3569
= 3568 3570
* 881 8
* 881 5
* 881 1
+ 3573 3574
= 3572 3575
all 3576
spec 74 142 1617
spec 3577 51 3578
spec 3571 51 3579
subst 3549 3551 3514 3567 3580
= 3512 3569
refl 3511
law 3583
subst 3582 231 1644 1693 3584
subst 3513 3547 3514 3581 3585
subst 3513 3514 2409 3546 3586
imp 2841 1781
all 3588
all 3589
+ 1786 1
= 3591 2968
imp 3592 89
all 3593
imp 3594 89
+ 2973 888
= 17 3596
imp 3597 89
all 3598
imp 3599 89
imp 3600 89
imp 3595 3601
imp 3602 89
imp 3603 89
imp 3590 3604
imp 3605 89
imp 3606 89
imp 586 3607
imp 3608 89
imp 3609 89
all 3610
imp 3611 89
imp 3612 89
all 3613
imp 3614 89
imp 2386 1781
all 3616
all 3617
* 1760 5
s 3619
= 491 3620
imp 3621 89
all 3622
imp 3623 89
* 1 3620
+ 3625 127
= 17 3626
imp 3627 89
all 3628
imp 3629 89
imp 3630 89
imp 3624 3631
imp 3632 89
imp 3633 89
imp 3618 3634
imp 3635 89
imp 3636 89
imp 586 3637
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
imp 3642 89
all 3643
imp 3644 89
* 127 231
s 3646
+ 3647 1
= 3648 3054
imp 3649 89
all 3650
imp 3651 89
+ 3059 3646
= 17 3653
imp 3654 89
all 3655
imp 3656 89
imp 3657 89
imp 3652 3658
imp 3659 89
imp 3660 89
imp 3049 3661
imp 3662 89
imp 3663 89
imp 586 3664
imp 3665 89
imp 3666 89
all 3667
imp 3668 89
imp 3669 89
all 3670
imp 3671 89
imp 3645 3672
imp 1046 1781
all 3674
all 3675
imp 3676 1136
imp 3677 89
imp 3678 89
imp 586 3679
imp 3680 89
imp 3681 89
all 3682
imp 3683 89
imp 3684 89
all 3685
imp 3686 89
imp 1152 1781
all 3688
all 3689
= 3648 1161
imp 3691 89
all 3692
imp 3693 89
+ 1166 3646
= 17 3695
imp 3696 89
all 3697
imp 3698 89
imp 3699 89
imp 3694 3700
imp 3701 89
imp 3702 89
imp 3690 3703
imp 3704 89
imp 3705 89
imp 586 3706
imp 3707 89
imp 3708 89
all 3709
imp 3710 89
imp 3711 89
all 3712
imp 3713 89
imp 3687 3714
all 3715
spec 1189 231 1617
spec 3716 606 3717
spec 3673 142 3718
mp 3615 3719 1617
subst 3510 3511 2409 3587 3720
mp 3042 3486 3721
mp 2688 3722 1617
* 1710 142
* 1710 888
s 3725
+ 3726 1
= 3727 1873
imp 3728 89
all 3729
imp 3730 89
+ 1878 3725
= 17 3732
imp 3733 89
all 3734
imp 3735 89
imp 3736 89
imp 3731 3737
imp 3738 89
imp 3739 89
imp 1868 3740
imp 3741 89
imp 3742 89
imp 586 3743
imp 3744 89
imp 3745 89
all 3746
imp 3747 89
imp 3748 89
all 3749
imp 3750 89
* 1710 1053
s 3752
+ 3753 1
= 3754 1943
imp 3755 89
all 3756
imp 3757 89
+ 1948 3752
= 17 3759
imp 3760 89
all 3761
imp 3762 89
imp 3763 89
imp 3758 3764
imp 3765 89
imp 3766 89
imp 1940 3767
imp 3768 89
imp 3769 89
imp 586 3770
imp 3771 89
imp 3772 89
all 3773
imp 3774 89
imp 3775 89
all 3776
imp 3777 89
* 1710 606
= 3779 1
imp 1968 3780
imp 3778 3781
= 313 2766
imp 3783 89
all 3784
imp 3785 89
+ 2771 142
= 17 3787
imp 3788 89
all 3789
imp 3790 89
imp 3791 89
imp 3786 3792
imp 3793 89
imp 3794 89
imp 2763 3795
imp 3796 89
imp 3797 89
imp 586 3798
imp 3799 89
imp 3800 89
all 3801
imp 3802 89
imp 3803 89
all 3804
imp 3805 89
imp 2791 119
imp 3806 3807
all 3808
imp 1991 119
imp 3341 3810
all 3811
all 3812
spec 1356 231 1617
spec 3813 1845 3814
spec 3809 3724 3815
spec 3782 127 3816
* 2409 231
* 2394 231
= 3819 1
+ 142 3514
+ 142 3821
= 1 3779
* 2073 142
* 2073 606
= 3825 1
* 1645 142
+ 3520 3827
* 1645 606
+ 3522 3829
= 3830 1
+ 142 3827
+ 606 3829
= 3833 2203
= 3829 1
+ 3520 3517
+ 3522 3518
= 3837 1
+ 142 3517
+ 606 3518
= 3840 2203
refl 3839
law 3842
subst 3841 3517 3514 3539 3843
+ 1 3518
= 3837 3845
refl 3836
law 3847
subst 3846 3520 142 3528 3848
subst 3838 3839 3821 3844 3849
* 1645 1
+ 55 2156
= 3851 3852
spec 2162 1644 2163
spec 3853 142 3854
subst 3835 3836 3821 3850 3855
refl 3832
law 3857
subst 3834 3827 3821 3856 3858
+ 1 3829
= 3830 3860
refl 3828
law 3862
subst 3861 3520 142 3528 3863
subst 3831 3832 3822 3859 3864
* 2073 1
+ 55 3851
= 3866 3867
spec 2162 1645 2163
spec 3868 142 3869
subst 3826 3828 3822 3865 3870
= 3779 3540
refl 3724
law 3873
subst 3872 1710 2073 2110 3874
subst 3780 3824 3822 3871 3875
subst 3823 3724 3822 3876 3874
* 3514 1644
+ 606 606
* 3879 1644
= 3880 1
+ 3514 3514
+ 3879 1
+ 606 2203
= 3883 3884
+ 881 5
+ 3886 1
+ 881 8
= 3887 3888
all 3889
spec 23 142 1617
spec 3890 142 3891
spec 3885 3514 3892
+ 3547 3547
+ 3548 3548
= 3895 1
+ 3514 3547
+ 3879 3548
= 3898 3883
refl 3897
law 3900
subst 3899 3547 3514 3581 3901
+ 1 3548
= 3895 3903
refl 3894
law 3905
subst 3904 3547 3514 3581 3906
subst 3896 3897 3882 3902 3907
* 3879 1
+ 3569 3569
= 3909 3910
* 3886 1
+ 3574 59
= 3912 3913
all 3914
spec 80 142 1617
spec 3915 142 3916
spec 3911 1644 3917
subst 3881 3894 3882 3908 3918
subst 3881 3882 3822 3893 3919
* 3514 231
* 3879 231
= 3922 3909
refl 3921
law 3924
subst 3923 231 1644 1693 3925
= 3819 2173
refl 3818
law 3928
subst 3927 2409 3514 3545 3929
subst 3820 3921 3878 3926 3930
subst 3820 3878 3822 3920 3931
subst 3820 3822 3724 3877 3932
= 3648 1943
imp 3934 89
all 3935
imp 3936 89
+ 1948 3646
= 17 3938
imp 3939 89
all 3940
imp 3941 89
imp 3942 89
imp 3937 3943
imp 3944 89
imp 3945 89
imp 1940 3946
imp 3947 89
imp 3948 89
imp 586 3949
imp 3950 89
imp 3951 89
all 3952
imp 3953 89
imp 3954 89
all 3955
imp 3956 89
imp 3510 3957
spec 3716 927 3717
spec 3958 2409 3959
mp 3042 3960 3721
subst 1968 3818 3724 3933 3961
mp 3751 3817 3962
mp 2688 3963 1617
* 1710 2832
= 1785 3965
imp 3966 89
all 3967
imp 3968 89
imp 3969 2878
all 3970
all 3971
all 3972
all 3973
all 3974
* 1710 1086
s 3976
* 3977 127
s 3978
= 232 3979
imp 3980 89
all 3981
imp 3982 89
* 1 3979
+ 3984 51
= 142 3985
imp 3986 89
all 3987
imp 3988 89
imp 3989 89
imp 3983 3990
imp 3991 89
* 3977 5
s 3993
= 280 3994
imp 3995 89
all 3996
imp 3997 89
* 1 3994
+ 3999 0
= 17 4000
imp 4001 89
all 4002
imp 4003 89
imp 4004 89
imp 3998 4005
imp 4006 89
imp 4007 89
imp 3992 4008
imp 4009 89
imp 4010 89
imp 3975 4011
imp 4012 89
imp 4013 89
imp 2318 4014
imp 4015 89
imp 4016 89
imp 2306 4017
imp 4018 89
imp 4019 89
all 4020
imp 4021 89
imp 4022 89
all 4023
imp 4024 89
imp 4025 89
all 4026
imp 4027 89
imp 4028 89
all 4029
imp 4030 89
imp 2941 89
imp 4031 4032
= 606 0
= 17 1710
imp 4034 4035
= 280 881
imp 4037 89
all 4038
imp 4039 89
= 491 881
imp 4041 89
all 4042
imp 4043 89
+ 3574 127
= 4045 1710
imp 4046 89
all 4047
imp 4048 89
imp 4049 89
imp 4044 4050
imp 4051 89
imp 4040 4052
imp 4053 89
imp 4036 4054
imp 4055 89
= 1053 0
+ 399 888
= 1 4058
imp 4057 4059
= 280 1086
imp 4061 89
all 4062
imp 4063 89
= 7 1086
imp 4065 89
all 4066
imp 4067 89
* 1086 1
+ 4069 5
+ 481 1053
= 4070 4071
imp 4072 89
all 4073
imp 4074 89
imp 4075 89
imp 4068 4076
imp 4077 89
imp 4064 4078
imp 4079 89
imp 4060 4080
imp 4081 89
* 433 142
s 4083
= 7 4084
imp 4085 89
all 4086
imp 4087 89
* 1 4084
+ 4089 5
= 606 4090
imp 4091 89
all 4092
imp 4093 89
imp 4094 89
imp 4088 4095
imp 4096 89
imp 4097 89
imp 4082 4098
imp 4099 89
imp 4100 89
all 4101
imp 4102 89
imp 605 4103
imp 2386 4104
all 4105
all 4106
= 280 3620
imp 4108 89
all 4109
imp 4110 89
+ 3625 0
= 17 4112
imp 4113 89
all 4114
imp 4115 89
imp 4116 89
imp 4111 4117
imp 4118 89
imp 4119 89
imp 4107 4120
imp 4121 89
imp 4122 89
imp 1226 4123
imp 4124 89
imp 4125 89
imp 4056 4126
imp 4127 89
imp 4128 89
all 4129
imp 4130 89
imp 4131 89
all 4132
imp 4133 89
imp 4134 89
all 4135
imp 4136 89
+ 231 5
= 4138 17
imp 1977 4139
= 128 231
imp 4141 89
all 4142
imp 4143 89
imp 4144 274
imp 4145 89
imp 4140 4146
imp 4147 89
= 70 142
imp 4149 89
all 4150
imp 4151 89
+ 231 17
= 4153 127
imp 3330 4154
= 143 231
imp 4156 89
all 4157
imp 4158 89
= 17 0
imp 4159 4160
imp 4161 89
imp 4155 4162
imp 4163 89
= 881 0
imp 4165 4035
= 280 888
imp 4167 89
all 4168
imp 4169 89
= 491 888
imp 4171 89
all 4172
imp 4173 89
* 888 1
+ 4175 127
= 4176 1710
imp 4177 89
all 4178
imp 4179 89
imp 4180 89
imp 4174 4181
imp 4182 89
imp 4170 4183
imp 4184 89
imp 4166 4185
imp 4186 89
= 1086 0
+ 399 1053
= 1 4189
imp 4188 4190
= 280 1859
imp 4192 89
all 4193
imp 4194 89
* 1859 1
+ 4196 5
+ 481 1086
= 4197 4198
imp 4199 89
all 4200
imp 4201 89
imp 4202 89
imp 2845 4203
imp 4204 89
imp 4195 4205
imp 4206 89
imp 4191 4207
imp 4208 89
imp 4209 4098
imp 4210 89
imp 4211 89
all 4212
imp 4213 89
imp 605 4214
imp 2494 4215
all 4216
all 4217
* 1860 5
s 4219
= 280 4220
imp 4221 89
all 4222
imp 4223 89
* 1 4220
+ 4225 0
= 17 4226
imp 4227 89
all 4228
imp 4229 89
imp 4230 89
imp 4224 4231
imp 4232 89
imp 4233 89
imp 4218 4234
imp 4235 89
imp 4236 89
imp 1226 4237
imp 4238 89
imp 4239 89
imp 4187 4240
imp 4241 89
imp 4242 89
all 4243
imp 4244 89
imp 4245 89
all 4246
imp 4247 89
imp 4248 89
all 4249
imp 4250 89
* 1710 1859
= 1785 4252
imp 4253 89
all 4254
imp 4255 89
imp 4256 2429
all 4257
all 4258
all 4259
all 4260
all 4261
s 3779
* 4263 127
s 4264
= 232 4265
imp 4266 89
all 4267
imp 4268 89
* 1 4265
+ 4270 51
= 142 4271
imp 4272 89
all 4273
imp 4274 89
imp 4275 89
imp 4269 4276
imp 4277 89
* 4263 5
s 4279
= 280 4280
imp 4281 89
all 4282
imp 4283 89
* 1 4280
+ 4285 0
= 17 4286
imp 4287 89
all 4288
imp 4289 89
imp 4290 89
imp 4284 4291
imp 4292 89
imp 4293 89
imp 4278 4294
imp 4295 89
imp 4296 89
imp 4262 4297
imp 4298 89
imp 4299 89
imp 2318 4300
imp 4301 89
imp 4302 89
imp 2306 4303
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
imp 4308 89
all 4309
imp 4310 89
imp 4311 89
all 4312
imp 4313 89
imp 4314 89
all 4315
imp 4316 89
= 1785 3092
imp 4318 89
all 4319
imp 4320 89
imp 4321 2429
all 4322
all 4323
all 4324
all 4325
all 4326
s 2394
* 4328 127
s 4329
= 232 4330
imp 4331 89
all 4332
imp 4333 89
* 1 4330
+ 4335 51
= 142 4336
imp 4337 89
all 4338
imp 4339 89
imp 4340 89
imp 4334 4341
imp 4342 89
* 4328 5
s 4344
= 280 4345
imp 4346 89
all 4347
imp 4348 89
* 1 4345
+ 4350 0
= 17 4351
imp 4352 89
all 4353
imp 4354 89
imp 4355 89
imp 4349 4356
imp 4357 89
imp 4358 89
imp 4343 4359
imp 4360 89
imp 4361 89
imp 4327 4362
imp 4363 89
imp 4364 89
imp 2318 4365
imp 4366 89
imp 4367 89
imp 2306 4368
imp 4369 89
imp 4370 89
all 4371
imp 4372 89
imp 4373 89
all 4374
imp 4375 89
imp 4376 89
all 4377
imp 4378 89
imp 4379 89
all 4380
imp 4381 89
imp 4382 89
imp 4383 89
imp 4317 4384
imp 4385 89
imp 4251 4386
imp 3645 4387
imp 4164 4388
imp 3330 4389
imp 4152 4390
imp 1623 4391
imp 532 4392
= 1 127
imp 242 4394
imp 866 4395
all 4396
imp 4397 89
imp 1977 4398
imp 4399 89
= 1619 127
imp 4401 89
all 4402
imp 4403 89
= 364 606
imp 4405 89
all 4406
imp 4407 89
= 232 606
imp 4409 89
all 4410
imp 4411 89
+ 231 127
= 4413 142
imp 4412 4414
= 2203 231
imp 4416 89
all 4417
imp 4418 89
= 127 0
imp 4419 4420
imp 4421 89
imp 4415 4422
imp 4423 89
= 888 0
imp 4425 4035
= 280 1053
imp 4427 89
all 4428
imp 4429 89
= 491 1053
imp 4431 89
all 4432
imp 4433 89
* 1053 1
+ 4435 127
= 4436 1710
imp 4437 89
all 4438
imp 4439 89
imp 4440 89
imp 4434 4441
imp 4442 89
imp 4430 4443
imp 4444 89
imp 4426 4445
imp 4446 89
= 1859 0
+ 399 1086
= 1 4449
imp 4448 4450
= 280 1931
imp 4452 89
all 4453
imp 4454 89
+ 2851 5
+ 481 1859
= 4456 4457
imp 4458 89
all 4459
imp 4460 89
imp 4461 89
imp 2390 4462
imp 4463 89
imp 4455 4464
imp 4465 89
imp 4451 4466
imp 4467 89
imp 4468 4098
imp 4469 89
imp 4470 89
all 4471
imp 4472 89
imp 605 4473
imp 1269 4474
all 4475
all 4476
imp 4477 2463
imp 4478 89
imp 4479 89
imp 1226 4480
imp 4481 89
imp 4482 89
imp 4447 4483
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
imp 4256 2532
all 4495
all 4496
all 4497
all 4498
all 4499
imp 4500 4297
imp 4501 89
imp 4502 89
imp 2318 4503
imp 4504 89
imp 4505 89
imp 2306 4506
imp 4507 89
imp 4508 89
all 4509
imp 4510 89
imp 4511 89
all 4512
imp 4513 89
imp 4514 89
all 4515
imp 4516 89
imp 4517 89
all 4518
imp 4519 89
imp 4321 2532
all 4521
all 4522
all 4523
all 4524
all 4525
imp 4526 4362
imp 4527 89
imp 4528 89
imp 2318 4529
imp 4530 89
imp 4531 89
imp 2306 4532
imp 4533 89
imp 4534 89
all 4535
imp 4536 89
imp 4537 89
all 4538
imp 4539 89
imp 4540 89
all 4541
imp 4542 89
imp 4543 89
all 4544
imp 4545 89
imp 4546 89
imp 4547 89
imp 4520 4548
imp 4549 89
imp 4494 4550
imp 3687 4551
imp 4424 4552
imp 4412 4553
imp 4408 4554
imp 4404 4555
imp 4400 4556
all 4557
= 1 142
imp 242 4559
imp 749 4560
all 4561
imp 4562 89
imp 3330 4563
imp 4564 89
= 1619 142
imp 4566 89
all 4567
imp 4568 89
* 142 1
= 4570 881
imp 4571 89
all 4572
imp 4573 89
= 232 881
imp 4575 89
all 4576
imp 4577 89
= 4153 606
imp 4578 4579
= 2272 231
imp 4581 89
all 4582
imp 4583 89
imp 4584 4160
imp 4585 89
imp 4580 4586
imp 4587 89
imp 4057 4035
= 491 1086
imp 4590 89
all 4591
imp 4592 89
+ 4069 127
= 4594 1710
imp 4595 89
all 4596
imp 4597 89
imp 4598 89
imp 4593 4599
imp 4600 89
imp 4064 4601
imp 4602 89
imp 4589 4603
imp 4604 89
= 1931 0
imp 4606 4190
= 280 2397
imp 4608 89
all 4609
imp 4610 89
+ 2400 5
= 4612 4198
imp 4613 89
all 4614
imp 4615 89
imp 4616 89
imp 2498 4617
imp 4618 89
imp 4611 4619
imp 4620 89
imp 4607 4621
imp 4622 89
imp 4623 4098
imp 4624 89
imp 4625 89
all 4626
imp 4627 89
imp 605 4628
imp 1269 4629
all 4630
all 4631
imp 4632 2463
imp 4633 89
imp 4634 89
imp 1226 4635
imp 4636 89
imp 4637 89
imp 4605 4638
imp 4639 89
imp 4640 89
all 4641
imp 4642 89
imp 4643 89
all 4644
imp 4645 89
imp 4646 89
all 4647
imp 4648 89
imp 4256 3290
all 4650
all 4651
all 4652
all 4653
all 4654
imp 4655 4297
imp 4656 89
imp 4657 89
imp 2318 4658
imp 4659 89
imp 4660 89
imp 2306 4661
imp 4662 89
imp 4663 89
all 4664
imp 4665 89
imp 4666 89
all 4667
imp 4668 89
imp 4669 89
all 4670
imp 4671 89
imp 4672 89
all 4673
imp 4674 89
imp 4321 3290
all 4676
all 4677
all 4678
all 4679
all 4680
imp 4681 4362
imp 4682 89
imp 4683 89
imp 2318 4684
imp 4685 89
imp 4686 89
imp 2306 4687
imp 4688 89
imp 4689 89
all 4690
imp 4691 89
imp 4692 89
all 4693
imp 4694 89
imp 4695 89
all 4696
imp 4697 89
imp 4698 89
all 4699
imp 4700 89
imp 4701 89
imp 4702 89
imp 4675 4703
imp 4704 89
imp 4649 4705
imp 3687 4706
imp 4588 4707
imp 4578 4708
imp 4574 4709
imp 4569 4710
imp 4565 4711
all 4712
all 4713
= 59 881
imp 4715 89
all 4716
imp 4717 89
= 1 606
imp 242 4719
imp 4718 4720
all 4721
imp 4722 89
imp 4412 4723
imp 4724 89
= 1619 606
imp 4726 89
all 4727
imp 4728 89
= 3569 142
imp 4730 89
all 4731
imp 4732 89
imp 1269 4215
all 4734
all 4735
imp 4736 2463
imp 4737 89
imp 4738 89
imp 1226 4739
imp 4740 89
imp 4741 89
imp 4187 4742
imp 4743 89
imp 4744 89
all 4745
imp 4746 89
imp 4747 89
all 4748
imp 4749 89
imp 4750 89
all 4751
imp 4752 89
imp 4256 3443
all 4754
all 4755
all 4756
all 4757
all 4758
imp 4759 4297
imp 4760 89
imp 4761 89
imp 2318 4762
imp 4763 89
imp 4764 89
imp 2306 4765
imp 4766 89
imp 4767 89
all 4768
imp 4769 89
imp 4770 89
all 4771
imp 4772 89
imp 4773 89
all 4774
imp 4775 89
imp 4776 89
all 4777
imp 4778 89
imp 4321 3443
all 4780
all 4781
all 4782
all 4783
all 4784
imp 4785 4362
imp 4786 89
imp 4787 89
imp 2318 4788
imp 4789 89
imp 4790 89
imp 2306 4791
imp 4792 89
imp 4793 89
all 4794
imp 4795 89
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
all 4800
imp 4801 89
imp 4802 89
all 4803
imp 4804 89
imp 4805 89
imp 4806 89
imp 4779 4807
imp 4808 89
imp 4753 4809
imp 3687 4810
imp 4164 4811
imp 3330 4812
imp 4733 4813
imp 4729 4814
imp 4725 4815
all 4816
all 4817
all 4818
all 4819
spec 4820 1 1617
spec 4819 17 4821
spec 4714 5 4822
spec 4558 606 4823
spec 4393 142 4824
mp 249 4825 1617
mp 1631 4826 2828
mp 521 4827 1617
spec 1633 17 1638
mp 1627 4829 1708
= 1711 428
imp 4831 89
all 4832
imp 4833 89
spec 1720 17 1721
= 142 1
= 1 428
refl 183
law 4838
subst 4837 183 2229 2252 4839
subst 2239 2229 183 4840 2235
subst 4836 1729 183 4841 2663
imp 1968 1726
imp 1844 4843
imp 1906 4844
imp 1853 4845
= 232 1870
imp 4847 89
all 4848
imp 4849 89
imp 2791 123
imp 1930 4851
imp 4850 4852
imp 1853 4853
all 4854
spec 1997 1845 2019
spec 4855 1710 4856
spec 4846 127 4857
mp 1853 4858 2023
= 280 1148
imp 4860 89
all 4861
imp 4862 89
spec 2033 927 2034
= 2 881
imp 4865 89
all 4866
imp 4867 89
spec 2040 606 2041
spec 112 606 1617
mp 4868 4869 4870
mp 4863 4864 4871
mp 1858 4859 4872
mp 1844 4873 2182
mp 2688 4874 1617
subst 1726 127 183 4842 4875
mp 4834 4835 4876
mp 4404 4830 4877
mp 1977 4828 4878
mp 4148 4879 1617
mp 3615 4880 1617
mp 4137 4881 1617
mp 4031 1617 1617
intro 4883
intro 4884
mp 4033 4882 4885
intro 4886
dne 4887
subst 2486 3724 127 3964 4888
mp 3005 3723 4889
mp 2941 1617 1617
intro 4891
intro 4892
mp 4033 4882 4893
intro 4894
dne 4895
mp 2941 4890 4896
mp 2490 2831 4897
mp 2261 2287 4898
mp 490 4899 1617
mp 147 2257 4900
mp 2193 2194 4901
intro 4902
mp 490 1617 1617
intro 4904
intro 4905
mp 1609 1617 4906
intro 4907
dne 4908
mp 490 4903 4909
intro 4910
mp 521 1617 1617
intro 4912
intro 4913
mp 1609 1617 4914
intro 4915
dne 4916
mp 521 4911 4917
intro 4918
mp 1610 1617 1617
intro 4920
intro 4921
mp 1612 1617 4922
intro 4923
dne 4924
mp 1610 4919 4925
intro 4926
mp 249 1617 1617
intro 4928
intro 4929
mp 1612 1617 4930
intro 4931
dne 4932
mp 249 4927 4933
intro 4934
mp 1613 4935 1617
mp 89 1617 4936
intro 4937
gen 4938
mp 1615 2189 4939
intro 4940
dne 4941
intro 4942
dne 4943
intro 4944
intro 4945
intro 4946
intro 4947
intro 4948
gen 4949
gen 4950
gen 4951
gen 4952
gen 4953
intro 4954
intro 4955
intro 4956
intro 4957
= 4570 17
imp 4959 89
all 4960
imp 4961 89
+ 127 17
= 4570 4963
imp 4964 89
all 4965
= 3569 127
imp 4967 89
all 4968
imp 4969 89
+ 142 127
+ 4971 1
= 4972 142
imp 4973 89
all 4974
imp 4975 89
= 3574 5
imp 4977 89
all 4978
imp 4979 89
refl 17
law 4981
subst 4394 17 0 1617 4982
spec 102 142 1617
subst 4980 0 17 4983 4984
intro 4985
= 128 0
imp 4987 89
all 4988
imp 4989 89
spec 1597 17 1617
+ 127 142
+ 4992 1
+ 0 142
= 4993 4994
imp 4995 89
all 4996
imp 4997 89
+ 2635 1
+ 0 5
= 4999 5000
imp 5001 89
all 5002
imp 5003 89
= 143 0
imp 5005 89
all 5006
imp 5007 89
imp 5004 5008
+ 844 1
= 5010 18
imp 5011 89
all 5012
imp 5013 89
= 2203 17
imp 5015 89
all 5016
imp 5017 89
imp 5014 5018
all 5019
spec 181 17 1617
spec 5020 0 5021
spec 5009 127 5022
= 4972 4994
imp 5024 89
all 5025
imp 5026 89
= 4993 4971
imp 5028 89
all 5029
imp 5030 89
+ 142 606
+ 5032 1
+ 606 142
= 5033 5034
imp 5035 89
all 5036
imp 5037 89
+ 5034 1
= 5039 5
imp 5040 89
all 5041
imp 5042 89
= 5033 5
imp 5044 89
all 5045
imp 5046 89
imp 5043 5047
imp 5038 5048
+ 0 127
+ 606 881
+ 5051 1
= 5052 17
imp 5053 89
all 5054
imp 5055 89
= 5052 5
imp 5057 89
all 5058
imp 5059 89
imp 123 5060
imp 5056 5061
all 5062
+ 17 127
spec 140 5064 1617
spec 5063 4963 5065
spec 5049 5050 5066
= 5064 4963
= 4992 1
imp 5069 5047
spec 125 5064 1617
spec 5070 4963 5071
= 1 4971
+ 1 142
= 143 5074
spec 15 127 1617
spec 5075 17 5076
refl 4963
law 5078
subst 5073 4963 5064 5077 5079
mp 5068 5072 5080
mp 5031 5067 5081
= 143 4994
imp 5083 89
all 5084
imp 5085 89
= 5039 606
imp 5087 89
all 5088
imp 5089 89
imp 2207 5043
imp 5090 5091
+ 881 606
+ 5093 1
= 5094 17
imp 5095 89
all 5096
imp 5097 89
= 5094 5
imp 5099 89
all 5100
imp 5101 89
imp 123 5102
imp 5098 5103
all 5104
spec 140 4963 1617
spec 5105 127 5106
spec 5092 5050 5107
mp 4976 5108 1617
= 127 5050
imp 4836 2207
spec 125 127 1617
spec 5111 5050 5112
= 1 4994
spec 3 127 1617
refl 5050
law 5116
subst 5114 5050 127 5115 5117
mp 5110 5113 5118
mp 5086 5109 5119
mp 5027 5082 5120
mp 4998 5023 5121
mp 4990 4991 5122
mp 4160 4986 5123
intro 5124
* 606 5
+ 5126 1
= 5127 142
imp 5128 89
all 5129
imp 5130 89
= 4972 5126
imp 5132 89
all 5133
imp 5134 89
* 881 17
= 5039 5136
imp 5137 89
all 5138
imp 5139 89
+ 5136 1
= 5141 5
imp 5142 89
all 5143
imp 5144 89
imp 5145 5043
imp 5140 5146
spec 5105 4570 5106
spec 5147 127 5148
= 4963 4570
= 4971 1
imp 5151 5043
spec 125 4963 1617
spec 5152 4570 5153
= 1 5126
refl 4570
law 5156
subst 5155 4570 4963 1617 5157
mp 5150 5154 5158
mp 5135 5149 5159
* 606 17
+ 5161 1
= 5162 142
imp 5163 89
all 5164
imp 5165 89
= 5127 5161
imp 5167 89
all 5168
imp 5169 89
* 881 127
= 5141 5171
imp 5172 89
all 5173
imp 5174 89
+ 5171 1
= 5176 5
imp 5177 89
all 5178
imp 5179 89
imp 5180 5145
imp 5175 5181
* 888 127
+ 5183 1
= 5184 17
imp 5185 89
all 5186
imp 5187 89
= 5184 5
imp 5189 89
all 5190
imp 5191 89
imp 123 5192
imp 5188 5193
all 5194
* 142 5
spec 140 4570 1617
spec 5195 5196 5197
spec 5182 127 5198
= 2203 606
imp 5200 89
all 5201
imp 5202 89
= 2272 881
imp 5204 89
all 5205
imp 5206 89
= 5141 3573
imp 5208 89
all 5209
imp 5210 89
imp 123 5211
imp 5207 5212
+ 888 1
= 5214 888
imp 5215 89
all 5216
imp 5217 89
* 888 17
+ 5219 1
* 888 5
= 5220 5221
imp 5222 89
all 5223
imp 5224 89
imp 123 5225
imp 5218 5226
all 5227
+ 1053 1
= 5229 127
imp 5230 89
all 5231
imp 5232 89
* 1053 17
+ 5234 1
= 5235 163
imp 5236 89
all 5237
imp 5238 89
imp 123 5239
imp 5233 5240
all 5241
all 5242
spec 172 142 1617
spec 5243 142 5244
spec 5228 1 5245
spec 5213 5 5246
spec 107 142 1617
mp 5203 5247 5248
imp 671 667
spec 221 5 1617
spec 5250 1 5251
mp 215 5252 1617
mp 219 5249 5253
mp 5170 5199 5254
= 5196 127
= 5161 1
imp 5257 5180
spec 125 5196 1617
spec 5258 127 5259
mp 5256 5260 1617
mp 5166 5255 5261
mp 5131 5160 5262
mp 4976 5125 5263
mp 4970 1617 5264
intro 5265
= 3574 142
imp 5267 89
all 5268
imp 5269 89
spec 5268 1 1617
+ 142 3569
= 5272 4971
+ 1 3573
= 5274 5074
= 3573 142
imp 5275 5276
+ 1 5219
= 5278 13
= 5219 5
imp 5279 5280
all 5281
spec 46 3569 1617
spec 5282 127 5283
spec 5277 142 5284
+ 606 3573
= 5286 1
+ 5161 3569
+ 5171 3573
= 5289 1
* 606 25
* 881 150
= 5292 1
= 5292 3574
refl 5291
law 5295
subst 5294 25 5 1617 5296
subst 5293 5126 4971 1617 5297
= 1 5292
* 881 128
+ 5171 3574
= 5300 5301
* 888 8
+ 5221 4175
= 5303 5304
all 5305
spec 74 606 1617
spec 5306 17 5307
spec 5302 1 5308
subst 5299 5291 5288 5309 5296
subst 5290 5291 4971 5298 5310
= 5286 5274
= 1 5171
refl 5161
law 5314
subst 5313 5161 142 1617 5315
refl 5272
law 5317
subst 5312 142 5161 5316 5318
subst 5287 5288 4971 5311 5319
mp 5273 5285 5320
mp 4967 5271 5321
intro 5322
mp 5270 1617 5323
intro 5324
gen 5325
mp 122 1617 5326
intro 5327
dne 5328
mp 4970 1617 5329
intro 5330
mp 215 5266 5331
intro 5332
dne 5333
mp 4970 1617 5334
intro 5335
gen 5336
mp 4966 1617 5337
intro 5338
dne 5339
mp 4962 1617 5340
intro 5341
gen 5342
mp 367 1617 5343
intro 5344
dne 5345
intro 5346
intro 5347
gen 5348
gen 5349
gen 5350
mp 1607 4958 5351
intro 5352
spec 229 1 1617
spec 228 0 5354
mp 1596 5355 1617
spec 112 1 1617
mp 112 5356 5357
intro 5358
gen 5359
mp 1598 5353 5360
intro 5361
spec 1585 1 1617
spec 1584 51 5363
mp 1590 5364 1617
spec 97 1 1617
mp 97 5365 5366
intro 5367
gen 5368
mp 1592 5362 5369
intro 5370
= 17 1
imp 667 5372
imp 136 5373
spec 229 5 1617
spec 5374 1 5375
imp 207 136
imp 372 5377
spec 294 5 1617
spec 5378 1 5379
mp 273 5380 1617
mp 207 5381 1617
mp 123 5376 5382
spec 294 1 1617
spec 293 5 5384
mp 240 5385 1617
mp 275 5386 1617
mp 219 5383 5387
mp 119 1617 5388
intro 5389
refl 5
law 5391
subst 526 5 0 1617 5392
subst 119 0 5 5393 1617
intro 5394
= 48 17
imp 5396 89
all 5397
imp 5398 89
spec 268 5 1617
subst 521 1 0 1617 1617
mp 5399 5400 5401
mp 274 5395 5402
refl 1
law 5404
subst 243 1 5 5403 5405
mp 119 1617 5406
intro 5407
mp 207 5390 5408
intro 5409
dne 5410
mp 119 1617 5411
intro 5412
subst 243 1 0 1617 5405
subst 5372 0 1 5414 1617
intro 5415
spec 268 1 1617
subst 240 5 0 1617 1617
mp 267 5417 5418
mp 206 5416 5419
mp 119 1617 5420
intro 5421
mp 275 5413 5422
intro 5423
dne 5424
intro 5425
intro 5426
gen 5427
gen 5428
mp 1586 5371 5429
intro 5430
imp 1512 1211
all 5432
all 5433
imp 5434 1531
imp 5435 89
imp 5436 89
imp 586 5437
imp 5438 89
imp 5439 89
all 5440
imp 5441 89
imp 5442 89
all 5443
imp 5444 89
imp 1547 1211
all 5446
all 5447
* 127 142
s 5449
+ 5450 1
= 5451 1556
imp 5452 89
all 5453
imp 5454 89
+ 1561 5449
= 17 5456
imp 5457 89
all 5458
imp 5459 89
imp 5460 89
imp 5455 5461
imp 5462 89
imp 5463 89
imp 5448 5464
imp 5465 89
imp 5466 89
imp 586 5467
imp 5468 89
imp 5469 89
all 5470
imp 5471 89
imp 5472 89
all 5473
imp 5474 89
imp 5445 5475
spec 1189 1 1617
spec 1188 51 5477
spec 5476 1 5478
spec 1542 1 1617
mp 1542 5479 5480
gen 5481
mp 1582 5431 5482
intro 5483
spec 56 1 1617
= 5451 1517
imp 5486 89
all 5487
imp 5488 89
+ 1522 5449
= 17 5490
imp 5491 89
all 5492
imp 5493 89
imp 5494 89
imp 5489 5495
imp 5496 89
imp 5497 89
imp 5434 5498
imp 5499 89
imp 5500 89
imp 586 5501
imp 5502 89
imp 5503 89
all 5504
imp 5505 89
imp 5506 89
all 5507
imp 5508 89
imp 1238 5509
spec 1188 0 5477
spec 5510 51 5511
spec 641 1 1617
mp 641 5512 5513
subst 5445 55 1 5485 5514
gen 5515
mp 1543 5484 5516
intro 5517
= 2203 142
imp 5519 89
all 5520
imp 5521 89
= 184 1086
imp 5523 89
all 5524
imp 5525 89
* 5 1859
s 5527
+ 5528 1
= 5529 612
imp 5530 89
all 5531
imp 5532 89
+ 617 5527
= 142 5534
imp 5535 89
all 5536
imp 5537 89
imp 5538 89
imp 5533 5539
imp 5540 89
imp 605 5541
imp 5526 5542
all 5543
all 5544
* 1786 5
s 5546
= 1785 5547
imp 5548 89
all 5549
imp 5550 89
* 1 5547
+ 5552 606
= 17 5553
imp 5554 89
all 5555
imp 5556 89
imp 5557 89
imp 5551 5558
imp 5559 89
imp 5560 89
imp 5545 5561
imp 5562 89
imp 5563 89
imp 586 5564
imp 5565 89
imp 5566 89
all 5567
imp 5568 89
imp 5569 89
all 5570
imp 5571 89
imp 1438 5542
all 5573
all 5574
= 491 1443
imp 5576 89
all 5577
imp 5578 89
+ 1448 127
= 17 5580
imp 5581 89
all 5582
imp 5583 89
imp 5584 89
imp 5579 5585
imp 5586 89
imp 5587 89
imp 5575 5588
imp 5589 89
imp 5590 89
imp 586 5591
imp 5592 89
imp 5593 89
all 5594
imp 5595 89
imp 5596 89
all 5597
imp 5598 89
imp 5599 372
imp 5572 5600
imp 5522 5601
= 2272 606
imp 5603 89
all 5604
imp 5605 89
* 5 1931
s 5607
+ 5608 1
= 5609 612
imp 5610 89
all 5611
imp 5612 89
+ 617 5607
= 142 5614
imp 5615 89
all 5616
imp 5617 89
imp 5618 89
imp 5613 5619
imp 5620 89
imp 605 5621
imp 2841 5622
all 5623
all 5624
= 313 2968
imp 5626 89
all 5627
imp 5628 89
+ 2973 142
= 17 5630
imp 5631 89
all 5632
imp 5633 89
imp 5634 89
imp 5629 5635
imp 5636 89
imp 5637 89
imp 5625 5638
imp 5639 89
imp 5640 89
imp 586 5641
imp 5642 89
imp 5643 89
all 5644
imp 5645 89
imp 5646 89
all 5647
imp 5648 89
imp 5526 5622
all 5650
all 5651
= 491 5547
imp 5653 89
all 5654
imp 5655 89
+ 5552 127
= 17 5657
imp 5658 89
all 5659
imp 5660 89
imp 5661 89
imp 5656 5662
imp 5663 89
imp 5664 89
imp 5652 5665
imp 5666 89
imp 5667 89
imp 586 5668
imp 5669 89
imp 5670 89
all 5671
imp 5672 89
imp 5673 89
all 5674
imp 5675 89
imp 5676 273
imp 5649 5677
imp 5606 5678
all 5679
= 5214 127
imp 5681 89
all 5682
imp 5683 89
* 5 2397
s 5685
+ 5686 1
= 5687 612
imp 5688 89
all 5689
imp 5690 89
+ 617 5685
= 142 5692
imp 5693 89
all 5694
imp 5695 89
imp 5696 89
imp 5691 5697
imp 5698 89
imp 605 5699
imp 2386 5700
all 5701
all 5702
= 313 3620
imp 5704 89
all 5705
imp 5706 89
+ 3625 142
= 17 5708
imp 5709 89
all 5710
imp 5711 89
imp 5712 89
imp 5707 5713
imp 5714 89
imp 5715 89
imp 5703 5716
imp 5717 89
imp 5718 89
imp 586 5719
imp 5720 89
imp 5721 89
all 5722
imp 5723 89
imp 5724 89
all 5725
imp 5726 89
imp 1269 5700
all 5728
all 5729
imp 5730 1304
imp 5731 89
imp 5732 89
imp 586 5733
imp 5734 89
imp 5735 89
all 5736
imp 5737 89
imp 5738 89
all 5739
imp 5740 89
imp 5741 273
imp 5727 5742
imp 5684 5743
all 5744
all 5745
* 5 2502
s 5747
+ 5748 1
= 5749 612
imp 5750 89
all 5751
imp 5752 89
+ 617 5747
= 142 5754
imp 5755 89
all 5756
imp 5757 89
imp 5758 89
imp 5753 5759
imp 5760 89
imp 605 5761
imp 1438 5762
all 5763
all 5764
imp 5765 1457
imp 5766 89
imp 5767 89
imp 586 5768
imp 5769 89
imp 5770 89
all 5771
imp 5772 89
imp 5773 89
all 5774
imp 5775 89
imp 1269 5762
all 5777
all 5778
imp 5779 1304
imp 5780 89
imp 5781 89
imp 586 5782
imp 5783 89
imp 5784 89
all 5785
imp 5786 89
imp 5787 89
all 5788
imp 5789 89
imp 5790 273
imp 5776 5791
imp 147 5792
all 5793
all 5794
all 5795
spec 1489 142 1617
spec 5796 127 5797
spec 5746 17 5798
spec 5680 5 5799
spec 5602 1 5800
mp 147 5801 1617
mp 1468 5802 1617
mp 1482 5803 1617
mp 273 5380 5804
= 0 1
imp 5806 89
imp 284 5807
spec 204 0 1617
spec 5808 1 5809
imp 5599 284
imp 1046 5622
all 5812
all 5813
imp 5814 1136
imp 5815 89
imp 5816 89
imp 586 5817
imp 5818 89
imp 5819 89
all 5820
imp 5821 89
imp 5822 89
all 5823
imp 5824 89
imp 5825 284
all 5826
spec 1494 142 1617
mp 1499 5828 1617
spec 5827 17 5829
spec 5811 1 5830
mp 1482 5831 1617
mp 284 5810 5832
mp 5806 5833 5414
intro 5834
mp 207 5805 5835
intro 5836
intro 5837
intro 5838
intro 5839
gen 5840
gen 5841
gen 5842
gen 5843
gen 5844
mp 1508 5518 5845
intro 5846
imp 1265 284
all 5848
imp 1492 5849
all 5850
imp 1238 284
all 5852
ind 1492
imp 590 1132
all 5855
all 5856
imp 5857 1227
imp 5858 89
imp 5859 89
imp 586 5860
imp 5861 89
imp 5862 89
all 5863
imp 5864 89
imp 5865 89
all 5866
imp 5867 89
imp 5868 241
spec 1240 5 1617
spec 5869 1 5870
mp 1238 5871 1617
subst 243 1 51 5872 5405
spec 107 51 1617
subst 284 51 1 5873 5874
intro 5875
gen 5876
mp 5853 5854 5877
imp 3345 1285
all 5879
all 5880
imp 5881 3364
imp 5882 89
imp 5883 89
imp 586 5884
imp 5885 89
imp 5886 89
all 5887
imp 5888 89
imp 5889 89
all 5890
imp 5891 89
imp 1441 5588
imp 5893 89
imp 5894 89
imp 586 5895
imp 5896 89
imp 5897 89
all 5898
imp 5899 89
imp 5900 89
all 5901
imp 5902 89
* 1 142
= 5 5904
imp 5905 89
imp 5903 5906
imp 5907 89
imp 5908 89
all 5909
imp 5910 89
imp 5892 5911
imp 1152 1373
all 5913
all 5914
imp 5915 1254
imp 5916 89
imp 5917 89
imp 586 5918
imp 5919 89
imp 5920 89
all 5921
imp 5922 89
imp 5923 89
all 5924
imp 5925 89
imp 1269 5542
all 5927
all 5928
imp 5929 1304
imp 5930 89
imp 5931 89
imp 586 5932
imp 5933 89
imp 5934 89
all 5935
imp 5936 89
imp 5937 89
all 5938
imp 5939 89
= 5 3540
imp 5941 89
imp 5940 5942
imp 5943 89
imp 5944 89
all 5945
imp 5946 89
imp 5926 5947
all 5948
spec 1326 17 1617
spec 5949 5 5950
spec 5912 1 5951
mp 1265 5952 1617
mp 1317 1617 1617
intro 5954
intro 5955
mp 1319 1617 5956
intro 5957
dne 5958
subst 526 5 1316 5959 5392
spec 654 1 1617
spec 653 127 5961
imp 5903 284
spec 5963 1 1617
mp 1315 1617 1617
intro 5965
intro 5966
mp 1319 1617 5967
intro 5968
dne 5969
mp 1315 5964 5970
mp 284 5962 5971
mp 741 5972 1617
subst 284 1316 5 5960 5973
mp 321 1617 5974
intro 5975
gen 5976
mp 1322 5953 5977
intro 5978
dne 5979
intro 5980
gen 5981
intro 5982
gen 5983
mp 5851 5878 5984
intro 5985
gen 5986
mp 1495 5847 5987
intro 5988
imp 5825 89
all 5990
imp 1046 5700
all 5992
all 5993
imp 5994 1136
imp 5995 89
imp 5996 89
imp 586 5997
imp 5998 89
imp 5999 89
all 6000
imp 6001 89
imp 6002 89
all 6003
imp 6004 89
imp 6005 89
all 6006
imp 6007 89
spec 1194 606 1617
spec 6008 1 6009
= 4570 127
imp 6011 89
all 6012
imp 6013 89
= 3569 5
imp 6015 89
all 6016
imp 6017 89
imp 5652 5561
imp 6019 89
imp 6020 89
imp 586 6021
imp 6022 89
imp 6023 89
all 6024
imp 6025 89
imp 6026 89
all 6027
imp 6028 89
s 5171
+ 6030 1
= 6031 5547
imp 6032 89
all 6033
imp 6034 89
+ 5552 5171
= 17 6036
imp 6037 89
all 6038
imp 6039 89
imp 6040 89
imp 6035 6041
imp 6042 89
imp 6043 89
imp 5652 6044
imp 6045 89
imp 6046 89
imp 586 6047
imp 6048 89
imp 6049 89
all 6050
imp 6051 89
imp 6052 89
all 6053
imp 6054 89
imp 2841 5700
all 6056
all 6057
* 888 142
s 6059
+ 6060 1
= 6061 2968
imp 6062 89
all 6063
imp 6064 89
+ 2973 6059
= 17 6066
imp 6067 89
all 6068
imp 6069 89
imp 6070 89
imp 6065 6071
imp 6072 89
imp 6073 89
imp 6058 6074
imp 6075 89
imp 6076 89
imp 586 6077
imp 6078 89
imp 6079 89
all 6080
imp 6081 89
imp 6082 89
all 6083
imp 6084 89
= 491 2968
imp 6086 89
all 6087
imp 6088 89
+ 2973 127
= 17 6090
imp 6091 89
all 6092
imp 6093 89
imp 6094 89
imp 6089 6095
imp 6096 89
imp 6097 89
imp 6058 6098
imp 6099 89
imp 6100 89
imp 586 6101
imp 6102 89
imp 6103 89
all 6104
imp 6105 89
imp 6106 89
all 6107
imp 6108 89
= 5196 1
imp 6109 6110
imp 6085 6111
imp 2386 5762
all 6113
all 6114
imp 6115 5716
imp 6116 89
imp 6117 89
imp 586 6118
imp 6119 89
imp 6120 89
all 6121
imp 6122 89
imp 6123 89
all 6124
imp 6125 89
imp 6115 3634
imp 6127 89
imp 6128 89
imp 586 6129
imp 6130 89
imp 6131 89
all 6132
imp 6133 89
imp 6134 89
all 6135
imp 6136 89
imp 6137 119
imp 6126 6138
all 6139
* 5 2832
s 6141
+ 6142 1
= 6143 612
imp 6144 89
all 6145
imp 6146 89
+ 617 6141
= 142 6148
imp 6149 89
all 6150
imp 6151 89
imp 6152 89
imp 6147 6153
imp 6154 89
imp 605 6155
imp 1269 6156
all 6157
all 6158
imp 6159 1340
imp 6160 89
imp 6161 89
imp 586 6162
imp 6163 89
imp 6164 89
all 6165
imp 6166 89
imp 6167 89
all 6168
imp 6169 89
imp 6159 1304
imp 6171 89
imp 6172 89
imp 586 6173
imp 6174 89
imp 6175 89
all 6176
imp 6177 89
imp 6178 89
all 6179
imp 6180 89
imp 6181 119
imp 6170 6182
all 6183
all 6184
spec 1356 881 1617
spec 6185 142 6186
spec 6140 364 6187
spec 6112 17 6188
imp 880 5700
all 6190
all 6191
* 428 5
s 6193
= 6061 6194
imp 6195 89
all 6196
imp 6197 89
* 1 6194
+ 6199 6059
= 17 6200
imp 6201 89
all 6202
imp 6203 89
imp 6204 89
imp 6198 6205
imp 6206 89
imp 6207 89
imp 6192 6208
imp 6209 89
imp 6210 89
imp 586 6211
imp 6212 89
imp 6213 89
all 6214
imp 6215 89
imp 6216 89
all 6217
imp 6218 89
+ 1931 888
= 184 6220
imp 6221 89
all 6222
imp 6223 89
imp 6224 5700
all 6225
all 6226
s 5183
+ 6228 1
+ 1086 606
s 6230
* 6231 5
s 6232
= 6229 6233
imp 6234 89
all 6235
imp 6236 89
* 1 6233
+ 6238 5183
= 17 6239
imp 6240 89
all 6241
imp 6242 89
imp 6243 89
imp 6237 6244
imp 6245 89
imp 6246 89
imp 6227 6247
imp 6248 89
imp 6249 89
imp 586 6250
imp 6251 89
imp 6252 89
all 6253
imp 6254 89
imp 6255 89
all 6256
imp 6257 89
imp 5741 6258
imp 1046 5762
all 6260
all 6261
imp 6262 1136
imp 6263 89
imp 6264 89
imp 586 6265
imp 6266 89
imp 6267 89
all 6268
imp 6269 89
imp 6270 89
all 6271
imp 6272 89
+ 2397 881
= 184 6274
imp 6275 89
all 6276
imp 6277 89
imp 6278 5762
all 6279
all 6280
* 1053 127
s 6282
+ 6283 1
+ 1859 142
s 6285
* 6286 5
s 6287
= 6284 6288
imp 6289 89
all 6290
imp 6291 89
* 1 6288
+ 6293 6282
= 17 6294
imp 6295 89
all 6296
imp 6297 89
imp 6298 89
imp 6292 6299
imp 6300 89
imp 6301 89
imp 6281 6302
imp 6303 89
imp 6304 89
imp 586 6305
imp 6306 89
imp 6307 89
all 6308
imp 6309 89
imp 6310 89
all 6311
imp 6312 89
imp 6273 6313
all 6314
= 2664 2968
imp 6316 89
all 6317
imp 6318 89
+ 2973 881
= 17 6320
imp 6321 89
all 6322
imp 6323 89
imp 6324 89
imp 6319 6325
imp 6326 89
imp 6327 89
imp 5625 6328
imp 6329 89
imp 6330 89
imp 586 6331
imp 6332 89
imp 6333 89
all 6334
imp 6335 89
imp 6336 89
all 6337
imp 6338 89
imp 5703 3634
imp 6340 89
imp 6341 89
imp 586 6342
imp 6343 89
imp 6344 89
all 6345
imp 6346 89
imp 6347 89
all 6348
imp 6349 89
imp 1046 6156
all 6351
all 6352
imp 6353 1136
imp 6354 89
imp 6355 89
imp 586 6356
imp 6357 89
imp 6358 89
all 6359
imp 6360 89
imp 6361 89
all 6362
imp 6363 89
+ 2502 881
= 184 6365
imp 6366 89
all 6367
imp 6368 89
imp 6369 6156
all 6370
all 6371
+ 1931 142
s 6373
* 6374 5
s 6375
= 1398 6376
imp 6377 89
all 6378
imp 6379 89
* 1 6376
+ 6381 1396
= 17 6382
imp 6383 89
all 6384
imp 6385 89
imp 6386 89
imp 6380 6387
imp 6388 89
imp 6389 89
imp 6372 6390
imp 6391 89
imp 6392 89
imp 586 6393
imp 6394 89
imp 6395 89
all 6396
imp 6397 89
imp 6398 89
all 6399
imp 6400 89
imp 6364 6401
all 6402
all 6403
imp 6350 6404
* 5 3080
s 6406
+ 6407 1
= 6408 612
imp 6409 89
all 6410
imp 6411 89
+ 617 6406
= 142 6413
imp 6414 89
all 6415
imp 6416 89
imp 6417 89
imp 6412 6418
imp 6419 89
imp 605 6420
imp 1046 6421
all 6422
all 6423
imp 6424 1136
imp 6425 89
imp 6426 89
imp 586 6427
imp 6428 89
imp 6429 89
all 6430
imp 6431 89
imp 6432 89
all 6433
imp 6434 89
imp 1392 6421
all 6436
all 6437
imp 6438 1416
imp 6439 89
imp 6440 89
imp 586 6441
imp 6442 89
imp 6443 89
all 6444
imp 6445 89
imp 6446 89
all 6447
imp 6448 89
imp 6435 6449
all 6450
all 6451
imp 6273 6452
all 6453
spec 1433 881 1617
spec 6454 606 6455
spec 6405 127 6456
mp 6339 6457 1617
spec 6315 5 6458
spec 6259 1 6459
mp 5825 6460 1617
subst 6219 844 142 1617 6461
mp 6055 6189 6462
mp 6029 6463 1617
= 364 364
= 4570 5196
imp 6466 89
spec 6467 1 1617
refl 364
law 6469
mp 6465 6468 6470
intro 6471
subst 6018 364 17 6464 6472
mp 6014 1617 6473
intro 6474
gen 6475
mp 5991 6010 6476
intro 6477
dne 6478
mp 368 1617 6479
intro 6480
gen 6481
mp 146 1617 6482
intro 6483
dne 6484
intro 6485
intro 6486
intro 6487
gen 6488
gen 6489
gen 6490
gen 6491
gen 6492
mp 1490 5989 6493
intro 6494
+ 1053 1148
= 184 6496
imp 6497 89
all 6498
imp 6499 89
imp 6500 1373
all 6501
all 6502
+ 881 312
s 6504
* 6505 5
s 6506
= 1398 6507
imp 6508 89
all 6509
imp 6510 89
* 1 6507
+ 6512 1396
= 17 6513
imp 6514 89
all 6515
imp 6516 89
imp 6517 89
imp 6511 6518
imp 6519 89
imp 6520 89
imp 6503 6521
imp 6522 89
imp 6523 89
imp 586 6524
imp 6525 89
imp 6526 89
all 6527
imp 6528 89
imp 6529 89
all 6530
imp 6531 89
imp 5926 6532
all 6533
imp 1429 6534
all 6535
imp 590 1285
all 6537
all 6538
imp 6539 1227
imp 6540 89
imp 6541 89
imp 586 6542
imp 6543 89
imp 6544 89
all 6545
imp 6546 89
imp 6547 89
all 6548
imp 6549 89
+ 888 0
= 184 6551
imp 6552 89
all 6553
imp 6554 89
imp 6555 1285
all 6556
all 6557
* 142 127
s 6559
+ 6560 1
+ 606 0
s 6562
* 6563 5
s 6564
= 6561 6565
imp 6566 89
all 6567
imp 6568 89
* 1 6565
+ 6570 6559
= 17 6571
imp 6572 89
all 6573
imp 6574 89
imp 6575 89
imp 6569 6576
imp 6577 89
imp 6578 89
imp 6558 6579
imp 6580 89
imp 6581 89
imp 586 6582
imp 6583 89
imp 6584 89
all 6585
imp 6586 89
imp 6587 89
all 6588
imp 6589 89
imp 6550 6590
all 6591
ind 1429
+ 1053 0
= 184 6594
imp 6595 89
all 6596
imp 6597 89
imp 6598 1373
all 6599
all 6600
+ 881 0
s 6602
* 6603 5
s 6604
= 491 6605
imp 6606 89
all 6607
imp 6608 89
* 1 6605
+ 6610 127
= 17 6611
imp 6612 89
all 6613
imp 6614 89
imp 6615 89
imp 6609 6616
imp 6617 89
imp 6618 89
imp 6601 6619
imp 6620 89
imp 6621 89
imp 586 6622
imp 6623 89
imp 6624 89
all 6625
imp 6626 89
imp 6627 89
all 6628
imp 6629 89
= 1 69
= 70 17
imp 590 1373
all 6633
all 6634
imp 6635 1227
imp 6636 89
imp 6637 89
imp 586 6638
imp 6639 89
imp 6640 89
all 6641
imp 6642 89
imp 6643 89
all 6644
imp 6645 89
imp 6646 241
spec 1240 127 1617
spec 6647 1 6648
mp 6550 6649 1617
subst 243 1 51 6650 5405
spec 53 5 1617
subst 6632 51 1 6651 6652
refl 59
law 6654
subst 6631 59 5 6653 6655
imp 880 1373
all 6657
all 6658
= 1785 6194
imp 6660 89
all 6661
imp 6662 89
+ 6199 606
= 17 6664
imp 6665 89
all 6666
imp 6667 89
imp 6668 89
imp 6663 6669
imp 6670 89
imp 6671 89
imp 6659 6672
imp 6673 89
imp 6674 89
imp 586 6675
imp 6676 89
imp 6677 89
all 6678
imp 6679 89
imp 6680 89
all 6681
imp 6682 89
= 1 2240
refl 1739
law 6685
subst 6684 1739 17 2244 6686
subst 6683 17 1739 6687 1617
subst 6630 5 59 6656 6688
intro 6689
gen 6690
mp 6592 6593 6691
imp 3345 5542
all 6693
all 6694
imp 6695 3364
imp 6696 89
imp 6697 89
imp 586 6698
imp 6699 89
imp 6700 89
all 6701
imp 6702 89
imp 6703 89
all 6704
imp 6705 89
imp 1438 5622
all 6707
all 6708
imp 6709 5588
imp 6710 89
imp 6711 89
imp 586 6712
imp 6713 89
imp 6714 89
all 6715
imp 6716 89
imp 6717 89
all 6718
imp 6719 89
* 1 881
= 5 6721
imp 6722 89
imp 6720 6723
imp 6724 89
imp 6725 89
all 6726
imp 6727 89
imp 6706 6728
imp 1152 5622
all 6730
all 6731
imp 6732 1254
imp 6733 89
imp 6734 89
imp 586 6735
imp 6736 89
imp 6737 89
all 6738
imp 6739 89
imp 6740 89
all 6741
imp 6742 89
* 1 888
= 5 6744
imp 6745 89
imp 5741 6746
imp 6747 89
imp 6748 89
all 6749
imp 6750 89
imp 6743 6751
all 6752
spec 1326 142 1617
spec 6753 5 6754
spec 6729 1 6755
mp 5926 6756 1617
+ 1086 1786
= 184 6758
imp 6759 89
all 6760
imp 6761 89
imp 6762 5542
all 6763
all 6764
* 881 142
s 6766
+ 6767 1
+ 888 927
s 6769
* 6770 5
s 6771
= 6768 6772
imp 6773 89
all 6774
imp 6775 89
* 1 6772
+ 6777 6766
= 17 6778
imp 6779 89
all 6780
imp 6781 89
imp 6782 89
imp 6776 6783
imp 6784 89
imp 6785 89
imp 6765 6786
imp 6787 89
imp 6788 89
imp 586 6789
imp 6790 89
imp 6791 89
all 6792
imp 6793 89
imp 6794 89
all 6795
imp 6796 89
+ 1859 1869
= 184 6798
imp 6799 89
all 6800
imp 6801 89
imp 6802 5622
all 6803
all 6804
s 6496
* 6806 5
s 6807
= 491 6808
imp 6809 89
all 6810
imp 6811 89
* 1 6808
+ 6813 127
= 17 6814
imp 6815 89
all 6816
imp 6817 89
imp 6818 89
imp 6812 6819
imp 6820 89
imp 6821 89
imp 6805 6822
imp 6823 89
imp 6824 89
imp 586 6825
imp 6826 89
imp 6827 89
all 6828
imp 6829 89
imp 6830 89
all 6831
imp 6832 89
* 364 606
* 5196 881
= 6835 1
* 127 3540
* 142 1196
= 6838 4570
subst 526 5 3540 1617 5392
refl 6837
law 6841
subst 6839 3540 5 6840 6842
* 1 1156
= 1 6838
= 6838 1
* 1316 606
* 5 142
* 6848 1
* 5 4570
= 6849 6850
spec 86 1 1617
spec 85 127 6852
spec 6851 606 6853
= 6835 6721
= 4570 5904
spec 66 127 1617
spec 6856 1 6857
refl 6834
law 6859
subst 6855 364 1316 6858 6860
= 1 6835
* 5196 1
* 142 59
= 6863 6864
* 5126 1
* 606 59
= 6866 6867
all 6868
spec 86 127 1617
spec 6869 1 6870
spec 6865 606 6871
subst 6862 6834 6837 6872 6860
subst 6846 6834 6847 6861 6873
subst 6846 6847 6844 6854 6874
subst 6845 6837 6844 6875 6842
subst 6836 6847 6844 6854 6861
subst 6836 6844 6837 6876 6877
subst 6836 6837 163 6843 6878
imp 880 5622
all 6880
all 6881
* 6059 1086
s 6883
+ 6884 1
= 6885 6194
imp 6886 89
all 6887
imp 6888 89
+ 6199 6883
= 17 6890
imp 6891 89
all 6892
imp 6893 89
imp 6894 89
imp 6889 6895
imp 6896 89
imp 6897 89
imp 6882 6898
imp 6899 89
imp 6900 89
imp 586 6901
imp 6902 89
imp 6903 89
all 6904
imp 6905 89
imp 6906 89
all 6907
imp 6908 89
s 148
+ 142 183
+ 606 127
s 6912
= 6913 1
+ 17 142
+ 51 6915
+ 606 428
= 1 6917
= 6917 1
+ 142 2229
+ 51 127
+ 606 6921
= 6922 1
+ 51 148
+ 51 6912
= 6925 280
+ 1 606
= 2203 6927
spec 15 142 1617
spec 6928 17 6929
refl 6924
law 6931
subst 6926 148 6915 6930 6932
+ 606 280
+ 51 2203
= 6934 6935
+ 5 2272
= 3888 6937
all 6938
spec 34 142 1617
spec 6939 51 6940
spec 6936 17 6941
subst 6923 6924 6916 6933 6942
= 6917 2203
refl 6911
law 6945
subst 6944 183 2229 2252 6946
subst 6919 6920 6916 6943 6947
subst 6918 6911 6916 6948 6946
+ 6915 51
+ 127 606
+ 6951 51
= 6952 1
+ 51 142
+ 17 6954
+ 127 280
+ 51 128
= 6956 6957
+ 142 8
+ 5 143
= 6959 6960
all 6961
spec 34 17 1617
spec 6962 51 6963
spec 6958 142 6964
+ 142 51
+ 17 6966
+ 606 51
+ 127 6968
= 6969 128
spec 6928 51 6929
refl 6967
law 6972
subst 6970 6966 6954 6971 6973
+ 6951 1
+ 127 2203
= 6975 6976
= 4999 6959
all 6978
spec 23 17 1617
spec 6979 142 6980
spec 6977 51 6981
subst 6953 6967 6955 6974 6982
subst 6953 6955 6916 6965 6983
s 6915
= 1 6952
+ 6915 0
s 6987
+ 6951 0
s 6989
= 6990 208
add0 6915
law 6992
refl 6988
law 6994
subst 6991 6987 6915 6993 6995
addS 6915 0
law 6997
subst 6953 6988 6985 6996 6998
refl 6950
law 7000
subst 6986 6950 6985 6999 7001
= 6913 208
refl 6910
law 7004
subst 7003 148 6915 6930 7005
subst 6914 6985 6950 7002 7006
subst 6914 6950 6916 6984 7007
subst 6914 6916 6911 6949 7008
+ 1086 888
= 184 7010
imp 7011 89
all 7012
imp 7013 89
imp 7014 5542
all 7015
all 7016
+ 888 606
s 7018
* 7019 5
s 7020
= 6031 7021
imp 7022 89
all 7023
imp 7024 89
* 1 7021
+ 7026 5171
= 17 7027
imp 7028 89
all 7029
imp 7030 89
imp 7031 89
imp 7025 7032
imp 7033 89
imp 7034 89
imp 7017 7035
imp 7036 89
imp 7037 89
imp 586 7038
imp 7039 89
imp 7040 89
all 7041
imp 7042 89
imp 7043 89
all 7044
imp 7045 89
+ 1859 1053
= 184 7047
imp 7048 89
all 7049
imp 7050 89
imp 7051 5622
all 7052
all 7053
s 1388
* 7055 5
s 7056
= 491 7057
imp 7058 89
all 7059
imp 7060 89
* 1 7057
+ 7062 127
= 17 7063
imp 7064 89
all 7065
imp 7066 89
imp 7067 89
imp 7061 7068
imp 7069 89
imp 7070 89
imp 7054 7071
imp 7072 89
imp 7073 89
imp 586 7074
imp 7075 89
imp 7076 89
all 7077
imp 7078 89
imp 7079 89
all 7080
imp 7081 89
s 7047
= 184 7083
imp 7084 89
all 7085
imp 7086 89
imp 7087 5622
all 7088
all 7089
* 127 1086
s 7091
+ 7092 1
s 7055
* 7094 5
s 7095
= 7093 7096
imp 7097 89
all 7098
imp 7099 89
* 1 7096
+ 7101 7091
= 17 7102
imp 7103 89
all 7104
imp 7105 89
imp 7106 89
imp 7100 7107
imp 7108 89
imp 7109 89
imp 7090 7110
imp 7111 89
imp 7112 89
imp 586 7113
imp 7114 89
imp 7115 89
all 7116
imp 7117 89
imp 7118 89
all 7119
imp 7120 89
imp 7082 7121
imp 1152 5700
all 7123
all 7124
* 127 1859
s 7126
+ 7127 1
= 7128 1161
imp 7129 89
all 7130
imp 7131 89
+ 1166 7126
= 17 7133
imp 7134 89
all 7135
imp 7136 89
imp 7137 89
imp 7132 7138
imp 7139 89
imp 7140 89
imp 7125 7141
imp 7142 89
imp 7143 89
imp 586 7144
imp 7145 89
imp 7146 89
all 7147
imp 7148 89
imp 7149 89
all 7150
imp 7151 89
imp 6005 7152
all 7153
spec 1189 606 1617
spec 7154 148 7155
spec 7122 364 7156
= 6229 7057
imp 7158 89
all 7159
imp 7160 89
+ 7062 5183
= 17 7162
imp 7163 89
all 7164
imp 7165 89
imp 7166 89
imp 7161 7167
imp 7168 89
imp 7169 89
imp 7054 7170
imp 7171 89
imp 7172 89
imp 586 7173
imp 7174 89
imp 7175 89
all 7176
imp 7177 89
imp 7178 89
all 7179
imp 7180 89
imp 6720 7181
spec 7182 1 1617
mp 5940 7183 1617
mp 7046 7157 7184
subst 6909 6910 6911 7009 7185
subst 6833 6834 163 6879 7186
intro 7187
mp 5941 1617 1617
intro 7189
intro 7190
mp 5943 1617 7191
intro 7192
dne 7193
mp 5941 7188 7194
intro 7195
mp 5940 1617 1617
intro 7197
intro 7198
mp 5943 1617 7199
intro 7200
dne 7201
mp 5940 7196 7202
intro 7203
mp 5944 7204 1617
mp 6797 1617 7205
intro 7206
gen 7207
mp 5946 6757 7208
intro 7209
dne 7210
intro 7211
gen 7212
intro 7213
gen 7214
mp 6536 6692 7215
intro 7216
gen 7217
gen 7218
gen 7219
mp 1434 6495 7220
intro 7221
= 313 3350
imp 7223 89
all 7224
imp 7225 89
+ 3355 142
= 17 7227
imp 7228 89
all 7229
imp 7230 89
imp 7231 89
imp 7226 7232
imp 7233 89
imp 7234 89
imp 5881 7235
imp 7236 89
imp 7237 89
imp 586 7238
imp 7239 89
imp 7240 89
all 7241
imp 7242 89
imp 7243 89
all 7244
imp 7245 89
imp 5892 119
imp 7246 7247
all 7248
all 7249
imp 1355 7250
all 7251
= 313 573
imp 7253 89
all 7254
imp 7255 89
+ 578 142
= 17 7257
imp 7258 89
all 7259
imp 7260 89
imp 7261 89
imp 7256 7262
imp 7263 89
imp 7264 89
imp 5857 7265
imp 7266 89
imp 7267 89
imp 586 7268
imp 7269 89
imp 7270 89
all 7271
imp 7272 89
imp 7273 89
all 7274
imp 7275 89
imp 5868 119
imp 7276 7277
all 7278
all 7279
ind 1355
imp 6550 241
spec 1240 17 1617
spec 7282 1 7283
mp 5868 7284 1617
subst 243 1 51 7285 5405
spec 7282 5 7283
mp 7276 7287 1617
subst 5372 51 1 7286 7288
intro 7289
intro 7290
gen 7291
gen 7292
mp 7280 7281 7293
= 17 5904
imp 7295 89
imp 5903 7296
imp 7297 89
imp 7298 89
all 7299
= 184 1869
imp 7301 89
all 7302
imp 7303 89
imp 7304 1373
all 7305
all 7306
* 1854 5
s 7308
= 491 7309
imp 7310 89
all 7311
imp 7312 89
* 1 7309
+ 7314 127
= 17 7315
imp 7316 89
all 7317
imp 7318 89
imp 7319 89
imp 7313 7320
imp 7321 89
imp 7322 89
imp 7307 7323
imp 7324 89
imp 7325 89
imp 586 7326
imp 7327 89
imp 7328 89
all 7329
imp 7330 89
imp 7331 89
all 7332
imp 7333 89
imp 5545 5665
imp 7335 89
imp 7336 89
imp 586 7337
imp 7338 89
imp 7339 89
all 7340
imp 7341 89
imp 7342 89
all 7343
imp 7344 89
imp 7345 5942
imp 7346 89
imp 7347 89
all 7348
imp 7349 89
imp 7334 7350
imp 1152 5542
all 7352
all 7353
imp 7354 1254
imp 7355 89
imp 7356 89
imp 586 7357
imp 7358 89
imp 7359 89
all 7360
imp 7361 89
imp 7362 89
all 7363
imp 7364 89
imp 1269 5622
all 7366
all 7367
imp 7368 1304
imp 7369 89
imp 7370 89
imp 586 7371
imp 7372 89
imp 7373 89
all 7374
imp 7375 89
imp 7376 89
all 7377
imp 7378 89
imp 7379 6723
imp 7380 89
imp 7381 89
all 7382
imp 7383 89
imp 7365 7384
all 7385
spec 1326 127 1617
spec 7386 17 7387
spec 7351 5 7388
mp 7246 7389 1617
= 17 3540
imp 7391 89
imp 7345 7392
imp 7393 89
imp 7394 89
all 7395
= 313 7309
imp 7397 89
all 7398
imp 7399 89
+ 7314 142
= 17 7401
imp 7402 89
all 7403
imp 7404 89
imp 7405 89
imp 7400 7406
imp 7407 89
imp 7408 89
imp 7307 7409
imp 7410 89
imp 7411 89
imp 586 7412
imp 7413 89
imp 7414 89
all 7415
imp 7416 89
imp 7417 89
all 7418
imp 7419 89
= 184 1760
imp 7421 89
all 7422
imp 7423 89
imp 7424 5542
all 7425
all 7426
* 1787 5
s 7428
= 491 7429
imp 7430 89
all 7431
imp 7432 89
* 1 7429
+ 7434 127
= 17 7435
imp 7436 89
all 7437
imp 7438 89
imp 7439 89
imp 7433 7440
imp 7441 89
imp 7442 89
imp 7427 7443
imp 7444 89
imp 7445 89
imp 586 7446
imp 7447 89
imp 7448 89
all 7449
imp 7450 89
imp 7451 89
all 7452
imp 7453 89
imp 5625 6098
imp 7455 89
imp 7456 89
imp 586 7457
imp 7458 89
imp 7459 89
all 7460
imp 7461 89
imp 7462 89
all 7463
imp 7464 89
imp 7465 6723
imp 7466 89
imp 7467 89
all 7468
imp 7469 89
imp 7454 7470
spec 6753 127 6754
spec 7471 5 7472
mp 7420 7473 1617
= 127 17
* 17 881
= 7476 1
mp 7391 1617 1617
intro 7478
intro 7479
mp 7393 1617 7480
intro 7481
dne 7482
subst 4394 17 3540 7483 4982
= 7476 6721
= 313 5547
imp 7486 89
all 7487
imp 7488 89
+ 5552 142
= 17 7490
imp 7491 89
all 7492
imp 7493 89
imp 7494 89
imp 7489 7495
imp 7496 89
imp 7497 89
imp 5545 7498
imp 7499 89
imp 7500 89
imp 586 7501
imp 7502 89
imp 7503 89
all 7504
imp 7505 89
imp 7506 89
all 7507
imp 7508 89
= 1785 2968
imp 7510 89
all 7511
imp 7512 89
+ 2973 606
= 17 7514
imp 7515 89
all 7516
imp 7517 89
imp 7518 89
imp 7513 7519
imp 7520 89
imp 7521 89
imp 5625 7522
imp 7523 89
imp 7524 89
imp 586 7525
imp 7526 89
imp 7527 89
all 7528
imp 7529 89
imp 7530 89
all 7531
imp 7532 89
imp 7465 5372
imp 7533 7534
imp 6350 119
imp 5727 7536
all 7537
spec 7538 5 1617
spec 7535 1 7539
= 127 607
imp 7541 89
imp 7509 7542
mp 7509 1617 1617
intro 7544
intro 7545
mp 7543 1617 7546
intro 7547
dne 7548
mp 7509 7540 7549
mp 7345 1617 1617
intro 7551
intro 7552
mp 7393 1617 7553
intro 7554
dne 7555
mp 7345 7550 7556
refl 607
law 7558
subst 7485 5 1 7557 7559
subst 7477 3540 17 7484 7560
mp 7541 1617 1617
intro 7562
intro 7563
mp 7543 1617 7564
intro 7565
dne 7566
subst 4836 607 17 7561 7567
mp 7475 1617 7568
intro 7569
gen 7570
mp 7396 7474 7571
intro 7572
dne 7573
mp 37 1617 7574
intro 7575
gen 7576
mp 7300 7390 7577
intro 7578
dne 7579
intro 7580
intro 7581
gen 7582
gen 7583
intro 7584
gen 7585
mp 7252 7294 7586
gen 7587
mp 1357 7222 7588
intro 7589
imp 7300 89
= 127 3540
imp 7592 89
imp 7345 7593
imp 7594 89
imp 7595 89
all 7596
imp 7597 89
* 927 17
s 7599
= 7 7600
imp 7601 89
all 7602
imp 7603 89
* 1 7600
+ 7605 5
= 127 7606
imp 7607 89
all 7608
imp 7609 89
imp 7610 89
imp 7604 7611
imp 7612 89
imp 7613 89
all 7614
= 606 598
imp 7616 89
all 7617
imp 7618 89
imp 7619 89
imp 596 7620
imp 7621 89
imp 7622 89
all 7623
imp 7624 89
all 7625
spec 718 5 1617
spec 7626 1 7627
spec 716 127 7628
= 142 6721
imp 7630 89
imp 7465 7631
imp 7632 89
imp 7633 89
all 7634
imp 7635 89
spec 7634 1 1617
= 142 579
imp 7638 89
all 7639
imp 7640 89
imp 7641 89
imp 577 7642
imp 7643 89
= 881 598
imp 7645 89
all 7646
imp 7647 89
imp 7648 89
imp 596 7649
imp 7650 89
= 881 1365
imp 7652 89
all 7653
imp 7654 89
imp 7655 89
imp 1364 7656
imp 7657 89
imp 7651 7658
imp 1438 7659
all 7660
all 7661
= 184 1443
imp 7663 89
all 7664
imp 7665 89
+ 1448 17
= 142 7667
imp 7668 89
all 7669
imp 7670 89
imp 7671 89
imp 7666 7672
imp 7673 89
imp 7674 89
imp 7662 7675
imp 7676 89
imp 7677 89
imp 7644 7678
imp 7679 89
imp 7680 89
all 7681
imp 7682 89
spec 7343 17 1617
* 51 17
s 7685
= 232 7686
imp 7687 89
all 7688
imp 7689 89
* 1 7686
+ 7691 51
= 127 7692
imp 7693 89
all 7694
imp 7695 89
imp 7696 89
imp 7690 7697
imp 7698 89
* 610 142
s 7700
= 1272 7701
imp 7702 89
all 7703
imp 7704 89
* 1 7701
+ 7706 1270
= 606 7707
imp 7708 89
all 7709
imp 7710 89
imp 7711 89
imp 7705 7712
imp 7713 89
imp 1106 7714
imp 1269 7715
all 7716
all 7717
imp 7718 7614
imp 7719 89
imp 7720 89
imp 7699 7721
imp 7722 89
spec 7681 5 1617
mp 7699 1617 1617
= 491 1869
imp 7726 89
all 7727
imp 7728 89
= 7 761
imp 7730 89
all 7731
imp 7732 89
* 1 761
+ 7734 5
= 881 7735
imp 7736 89
all 7737
imp 7738 89
imp 7739 89
imp 7733 7740
imp 7741 89
* 433 606
s 7743
= 1360 7744
imp 7745 89
all 7746
imp 7747 89
* 1 7744
+ 7749 1358
= 881 7750
imp 7751 89
all 7752
imp 7753 89
imp 7754 89
imp 7748 7755
imp 7756 89
imp 7742 7757
imp 7729 7758
* 610 881
s 7760
= 5529 7761
imp 7762 89
all 7763
imp 7764 89
* 1 7761
+ 7766 5527
= 888 7767
imp 7768 89
all 7769
imp 7770 89
imp 7771 89
imp 7765 7772
imp 7773 89
imp 897 7774
imp 7424 7775
all 7776
spec 7777 5 1617
spec 7759 1 7778
= 5214 1786
imp 7780 89
all 7781
imp 7782 89
= 5229 5
imp 7784 89
all 7785
imp 7786 89
= 491 5
imp 7788 89
all 7789
imp 7790 89
imp 7787 7791
imp 4434 7792
= 313 17
imp 7794 89
all 7795
imp 7796 89
imp 123 2211
imp 7797 7798
all 7799
spec 140 6 1617
spec 7800 881 7801
spec 7793 1148 7802
mp 1269 7803 1617
spec 117 881 1617
mp 7783 7804 7805
mp 3345 7779 7806
mp 1106 7807 1617
intro 7808
intro 7809
gen 7810
gen 7811
mp 7718 1617 7812
mp 7613 7813 1617
intro 7814
mp 7720 7725 7815
intro 7816
mp 7723 7724 7817
intro 7818
mp 7683 7684 7819
intro 7820
mp 7345 1617 7821
* 1845 17
s 7823
= 1198 7824
imp 7825 89
all 7826
imp 7827 89
* 1 7824
+ 7829 1196
= 127 7830
imp 7831 89
all 7832
imp 7833 89
imp 7834 89
imp 7828 7835
imp 7836 89
= 313 7824
imp 7838 89
all 7839
imp 7840 89
+ 7829 142
= 127 7842
imp 7843 89
all 7844
imp 7845 89
imp 7846 89
imp 7841 7847
imp 7848 89
* 1854 127
s 7850
= 1785 7851
imp 7852 89
all 7853
imp 7854 89
* 1 7851
+ 7856 606
= 142 7857
imp 7858 89
all 7859
imp 7860 89
imp 7861 89
imp 7855 7862
imp 7863 89
= 7 7851
imp 7865 89
all 7866
imp 7867 89
+ 7856 5
= 142 7869
imp 7870 89
all 7871
imp 7872 89
imp 7873 89
imp 7868 7874
imp 7875 89
imp 7876 4836
imp 7864 7877
* 1787 142
s 7879
= 184 7880
imp 7881 89
all 7882
imp 7883 89
* 1 7880
+ 7885 17
= 606 7886
imp 7887 89
all 7888
imp 7889 89
imp 7890 89
imp 7884 7891
imp 7892 89
= 7 7880
imp 7894 89
all 7895
imp 7896 89
+ 7885 5
= 606 7898
imp 7899 89
all 7900
imp 7901 89
imp 7902 89
imp 7897 7903
imp 7904 89
imp 7905 119
imp 7893 7906
all 7907
= 184 761
imp 7909 89
all 7910
imp 7911 89
+ 7734 17
= 881 7913
imp 7914 89
all 7915
imp 7916 89
imp 7917 89
imp 7912 7918
imp 7919 89
imp 7742 119
imp 7920 7921
all 7922
all 7923
= 888 831
imp 7925 89
all 7926
imp 7927 89
imp 7928 89
imp 829 7929
imp 7930 89
= 888 981
imp 7932 89
all 7933
imp 7934 89
imp 7935 89
imp 980 7936
imp 7937 89
imp 7938 119
imp 7931 7939
all 7940
all 7941
all 7942
spec 994 17 1617
spec 7943 5 7944
spec 7924 312 7945
spec 7908 127 7946
spec 7878 3540 7947
mp 7849 7948 1617
= 1785 927
imp 7950 89
all 7951
imp 7952 89
= 2664 1148
imp 7954 89
all 7955
imp 7956 89
= 7 3199
imp 7958 89
all 7959
imp 7960 89
+ 3204 5
= 142 7962
imp 7963 89
all 7964
imp 7965 89
imp 7966 89
imp 7961 7967
imp 7968 89
= 1119 7851
imp 7970 89
all 7971
imp 7972 89
+ 7856 1117
= 142 7974
imp 7975 89
all 7976
imp 7977 89
imp 7978 89
imp 7973 7979
imp 7980 89
imp 7969 7981
imp 7957 7982
imp 3345 7715
all 7984
spec 7985 142 1617
spec 7983 1 7986
spec 107 312 1617
mp 7953 7987 7988
mp 7613 7989 1617
mp 7837 7949 7990
mp 7592 7822 7991
intro 7992
mp 7595 7637 7993
intro 7994
mp 7636 1617 7995
intro 7996
gen 7997
mp 7615 7629 7998
intro 7999
dne 8000
intro 8001
mp 1253 1617 1617
intro 8003
intro 8004
mp 1255 1617 8005
intro 8006
dne 8007
mp 1253 8002 8008
intro 8009
mp 1155 1617 1617
intro 8011
intro 8012
mp 1255 1617 8013
intro 8014
dne 8015
mp 1155 8010 8016
intro 8017
mp 1256 1617 1617
intro 8019
intro 8020
mp 1258 1617 8021
intro 8022
dne 8023
mp 1256 8018 8024
intro 8025
mp 586 1617 1617
intro 8027
intro 8028
mp 1258 1617 8029
intro 8030
dne 8031
mp 586 8026 8032
intro 8033
mp 1259 8034 1617
mp 7598 1617 8035
intro 8036
gen 8037
mp 1261 1617 8038
intro 8039
dne 8040
mp 7591 1617 8041
intro 8042
gen 8043
mp 1264 1617 8044
intro 8045
dne 8046
intro 8047
gen 8048
gen 8049
gen 8050
mp 1327 7590 8051
intro 8052
= 17 51
= 313 7686
imp 8055 89
all 8056
imp 8057 89
+ 7691 142
= 127 8059
imp 8060 89
all 8061
imp 8062 89
imp 8063 89
imp 8058 8064
imp 8065 89
= 7 7686
imp 8067 89
all 8068
imp 8069 89
+ 7691 5
= 127 8071
imp 8072 89
all 8073
imp 8074 89
imp 8075 89
imp 8070 8076
imp 8077 89
imp 8078 1727
imp 8066 8079
= 184 2293
imp 8081 89
all 8082
imp 8083 89
+ 2298 17
= 142 8085
imp 8086 89
all 8087
imp 8088 89
imp 8089 89
imp 8084 8090
imp 8091 89
= 7 2293
imp 8093 89
all 8094
imp 8095 89
+ 2298 5
= 142 8097
imp 8098 89
all 8099
imp 8100 89
imp 8101 89
imp 8096 8102
imp 8103 89
imp 8104 119
imp 8092 8105
all 8106
= 881 831
imp 8108 89
all 8109
imp 8110 89
imp 8111 89
imp 829 8112
imp 8113 89
= 881 981
imp 8115 89
all 8116
imp 8117 89
imp 8118 89
imp 980 8119
imp 8120 89
imp 8121 119
imp 8114 8122
all 8123
all 8124
all 8125
spec 994 5 1617
spec 8126 1 8127
spec 992 0 8128
spec 8107 17 8129
spec 8080 51 8130
mp 1226 8131 1617
mp 586 8132 1617
intro 8133
mp 1226 1617 1617
intro 8135
intro 8136
mp 1228 1617 8137
intro 8138
dne 8139
mp 1226 8134 8140
intro 8141
mp 1214 1617 1617
intro 8143
intro 8144
mp 1228 1617 8145
intro 8146
dne 8147
mp 1214 8142 8148
intro 8149
mp 1229 1617 1617
intro 8151
intro 8152
mp 1231 1617 8153
intro 8154
dne 8155
mp 1229 8150 8156
intro 8157
mp 1231 1617 8029
intro 8159
dne 8160
mp 586 8158 8161
intro 8162
mp 1232 8163 1617
mp 8054 1617 8164
intro 8165
gen 8166
mp 1234 1617 8167
intro 8168
dne 8169
mp 452 1617 8170
intro 8171
gen 8172
mp 1237 1617 8173
intro 8174
dne 8175
intro 8176
gen 8177
gen 8178
mp 1241 8053 8179
intro 8180
imp 1265 89
all 8182
imp 8183 89
imp 1193 8184
all 8185
imp 1238 89
all 8187
imp 8188 89
ind 1193
spec 8187 51 1617
mp 641 8191 5513
intro 8192
mp 8189 8190 8193
imp 5892 89
all 8195
imp 8196 89
* 1 17
spec 8195 8198 1617
* 127 881
s 8200
+ 8201 1
= 8202 3350
imp 8203 89
all 8204
imp 8205 89
+ 3355 8200
= 17 8207
imp 8208 89
all 8209
imp 8210 89
imp 8211 89
imp 8206 8212
imp 8213 89
imp 8214 89
imp 5881 8215
imp 8216 89
imp 8217 89
imp 586 8218
imp 8219 89
imp 8220 89
all 8221
imp 8222 89
imp 8223 89
all 8224
imp 8225 89
imp 1315 8226
* 127 888
s 8228
+ 8229 1
= 8230 1161
imp 8231 89
all 8232
imp 8233 89
+ 1166 8228
= 17 8235
imp 8236 89
all 8237
imp 8238 89
imp 8239 89
imp 8234 8240
imp 8241 89
imp 8242 89
imp 5915 8243
imp 8244 89
imp 8245 89
imp 586 8246
imp 8247 89
imp 8248 89
all 8249
imp 8250 89
imp 8251 89
all 8252
imp 8253 89
imp 1387 8254
all 8255
spec 1189 17 1617
spec 8256 5 8257
spec 8227 1 8258
mp 1147 8259 1617
mp 1186 8199 8260
intro 8261
mp 8197 1617 8262
intro 8263
gen 8264
mp 1192 1617 8265
intro 8266
dne 8267
intro 8268
gen 8269
mp 8186 8194 8270
gen 8271
mp 1195 8181 8272
intro 8273
* 142 881
s 8275
+ 8276 1
= 8277 3350
imp 8278 89
all 8279
imp 8280 89
+ 3355 8275
= 17 8282
imp 8283 89
all 8284
imp 8285 89
imp 8286 89
imp 8281 8287
imp 8288 89
imp 8289 89
imp 5881 8290
imp 8291 89
imp 8292 89
imp 586 8293
imp 8294 89
imp 8295 89
all 8296
imp 8297 89
imp 8298 89
all 8299
imp 8300 89
* 606 888
s 8302
+ 8303 1
= 8304 7309
imp 8305 89
all 8306
imp 8307 89
+ 7314 8302
= 17 8309
imp 8310 89
all 8311
imp 8312 89
imp 8313 89
imp 8308 8314
imp 8315 89
imp 8316 89
imp 7307 8317
imp 8318 89
imp 8319 89
imp 586 8320
imp 8321 89
imp 8322 89
all 8323
imp 8324 89
imp 8325 89
all 8326
imp 8327 89
= 7 758
imp 8329 89
all 8330
imp 8331 89
* 1 758
+ 8333 5
= 881 8334
imp 8335 89
all 8336
imp 8337 89
imp 8338 89
imp 8332 8339
imp 8340 89
imp 8341 605
imp 7304 8342
all 8343
all 8344
imp 8345 89
imp 8316 8346
imp 8347 89
imp 8348 89
all 8349
imp 8350 89
imp 8351 89
all 8352
imp 897 605
imp 7424 8354
all 8355
all 8356
imp 8357 89
imp 7442 8358
imp 8359 89
imp 8360 89
all 8361
imp 8362 89
imp 8363 89
all 8364
imp 8365 89
* 17 142
= 1086 1055
imp 8368 89
all 8369
imp 8370 89
imp 8371 89
imp 1052 8372
imp 8373 89
imp 8374 605
imp 1046 8375
all 8376
all 8377
imp 8378 89
imp 1042 8379
imp 8380 89
imp 8381 89
all 8382
imp 8383 89
imp 8384 89
all 8385
imp 8386 89
all 8387
all 8388
spec 1078 5 1617
spec 8389 1 8390
spec 1076 428 8391
spec 8366 8367 8392
* 881 1053
s 8394
+ 8395 1
= 8396 7429
imp 8397 89
all 8398
imp 8399 89
+ 7434 8394
= 17 8401
imp 8402 89
all 8403
imp 8404 89
imp 8405 89
imp 8400 8406
imp 8407 89
imp 8408 89
imp 7427 8409
imp 8410 89
imp 8411 89
imp 586 8412
imp 8413 89
imp 8414 89
all 8415
imp 8416 89
imp 8417 89
all 8418
imp 8419 89
imp 3009 5622
all 8421
all 8422
* 888 1086
s 8424
+ 8425 1
= 8426 3017
imp 8427 89
all 8428
imp 8429 89
+ 3022 8424
= 17 8431
imp 8432 89
all 8433
imp 8434 89
imp 8435 89
imp 8430 8436
imp 8437 89
imp 8438 89
imp 8423 8439
imp 8440 89
imp 8441 89
imp 586 8442
imp 8443 89
imp 8444 89
all 8445
imp 8446 89
imp 8447 89
all 8448
imp 8449 89
= 127 579
imp 8451 89
all 8452
imp 8453 89
imp 8454 89
imp 577 8455
imp 8456 89
= 606 5534
imp 8458 89
all 8459
imp 8460 89
imp 8461 89
imp 5533 8462
imp 8463 89
imp 7622 8464
imp 7424 8465
all 8466
all 8467
= 127 8401
imp 8469 89
all 8470
imp 8471 89
imp 8472 89
imp 8400 8473
imp 8474 89
imp 8475 89
imp 8468 8476
imp 8477 89
imp 8478 89
imp 8457 8479
imp 8480 89
imp 8481 89
all 8482
imp 8483 89
spec 8448 5 1617
spec 8482 1 1617
= 280 1786
imp 8487 89
all 8488
imp 8489 89
s 3520
= 7 8491
imp 8492 89
all 8493
imp 8494 89
* 1 8491
+ 8496 5
= 606 8497
imp 8498 89
all 8499
imp 8500 89
imp 8501 89
imp 8495 8502
imp 8503 89
imp 8504 8078
imp 8490 8505
spec 8344 0 1617
spec 8506 51 8507
spec 646 606 1617
mp 4863 8508 8509
mp 2306 8510 1617
mp 586 1617 8511
= 5 888
imp 8513 89
* 610 606
s 8515
= 1360 8516
imp 8517 89
all 8518
imp 8519 89
* 1 8516
+ 8521 1358
= 881 8522
imp 8523 89
all 8524
imp 8525 89
imp 8526 89
imp 8520 8527
imp 8528 89
+ 610 1
= 8530 1869
imp 8531 89
all 8532
imp 8533 89
= 434 1760
imp 8535 89
all 8536
imp 8537 89
* 433 881
s 8539
= 7 8540
imp 8541 89
all 8542
imp 8543 89
* 1 8540
+ 8545 5
= 888 8546
imp 8547 89
all 8548
imp 8549 89
imp 8550 89
imp 8544 8551
imp 8552 89
imp 8553 4097
imp 8538 8554
* 1 1053
imp 1062 8341
imp 3009 8557
all 8558
spec 8559 6 1617
spec 8555 8556 8560
= 434 6
imp 8562 89
all 8563
imp 8564 89
imp 7791 8565
spec 190 6 1617
spec 8566 888 8567
mp 1438 8568 1617
mp 8534 8561 8569
* 428 881
s 8571
= 7 8572
imp 8573 89
all 8574
imp 8575 89
* 1 8572
+ 8577 5
= 888 8578
imp 8579 89
all 8580
imp 8581 89
imp 8582 89
imp 8576 8583
imp 8584 89
= 5529 8540
imp 8586 89
all 8587
imp 8588 89
+ 8545 5527
= 888 8590
imp 8591 89
all 8592
imp 8593 89
imp 8594 89
imp 8589 8595
imp 8596 89
imp 8585 8597
imp 4593 8598
* 610 888
s 8600
= 5609 8601
imp 8602 89
all 8603
imp 8604 89
* 1 8601
+ 8606 5607
= 1053 8607
imp 8608 89
all 8609
imp 8610 89
imp 8611 89
imp 8605 8612
imp 8613 89
imp 1062 8614
imp 2841 8615
all 8616
spec 8617 5 1617
spec 8599 1 8618
mp 1438 8619 1617
all 8559
imp 3046 1096
all 8622
all 8623
= 491 1760
imp 8625 89
all 8626
imp 8627 89
imp 988 8585
imp 8628 8629
imp 8624 8630
* 183 1086
s 8632
= 7 8633
imp 8634 89
all 8635
imp 8636 89
* 1 8633
+ 8638 5
= 1859 8639
imp 8640 89
all 8641
imp 8642 89
imp 8643 89
imp 8637 8644
imp 8645 89
imp 8646 1062
imp 3157 8647
all 8648
all 8649
imp 8341 1062
imp 3009 8651
imp 8650 8652
all 8653
* 183 1859
s 8655
= 7 8656
imp 8657 89
all 8658
imp 8659 89
* 1 8656
+ 8661 5
= 1931 8662
imp 8663 89
all 8664
imp 8665 89
imp 8666 89
imp 8660 8667
imp 8668 89
imp 8669 1095
imp 880 8670
all 8671
all 8672
imp 897 1095
imp 338 8674
imp 8673 8675
all 8676
all 8677
* 183 1931
s 8679
= 7 8680
imp 8681 89
all 8682
imp 8683 89
* 1 8680
+ 8685 5
= 2397 8686
imp 8687 89
all 8688
imp 8689 89
imp 8690 89
imp 8684 8691
imp 8692 89
= 1859 890
imp 8694 89
all 8695
imp 8696 89
imp 8697 89
imp 887 8698
imp 8699 89
imp 8693 8700
imp 880 8701
all 8702
all 8703
= 1053 1007
imp 8705 89
all 8706
imp 8707 89
imp 8708 89
imp 1005 8709
imp 8710 89
imp 8711 8646
imp 338 8712
imp 8704 8713
all 8714
all 8715
all 8716
* 183 2397
s 8718
= 7 8719
imp 8720 89
all 8721
imp 8722 89
* 1 8719
+ 8724 5
= 2502 8725
imp 8726 89
all 8727
imp 8728 89
imp 8729 89
imp 8723 8730
imp 8731 89
imp 8732 897
imp 880 8733
all 8734
all 8735
imp 1106 8669
imp 338 8737
imp 8736 8738
all 8739
all 8740
all 8741
all 8742
= 2832 1088
imp 8744 89
all 8745
imp 8746 89
imp 8747 89
imp 1085 8748
imp 8749 89
imp 8750 897
imp 880 8751
all 8752
all 8753
= 2397 890
imp 8755 89
all 8756
imp 8757 89
imp 8758 89
imp 887 8759
imp 8760 89
imp 1106 8761
imp 338 8762
imp 8754 8763
all 8764
all 8765
all 8766
all 8767
all 8768
spec 1115 606 1617
spec 8769 142 8770
spec 8743 127 8771
spec 8717 17 8772
spec 8678 1786 8773
spec 8654 5 8774
spec 8631 1 8775
mp 8621 8776 1617
mp 7304 8777 1617
mp 605 8778 1617
mp 8341 8620 8779
mp 8529 8570 8780
intro 8781
= 25 1053
imp 8783 89
all 8784
imp 8785 89
imp 5372 89
imp 8787 7791
imp 136 8788
spec 225 5 1617
spec 8789 888 8790
= 491 6
imp 8792 89
all 8793
imp 8794 89
imp 8795 136
spec 362 5 1617
spec 8796 888 8797
mp 7304 8798 1617
mp 8786 8791 8799
mp 8514 8800 1617
mp 1438 8782 8801
mp 1372 1617 8802
intro 8803
* 17 1859
s 8805
+ 8806 1
s 6
* 8808 142
s 8809
= 8807 8810
imp 8811 89
all 8812
imp 8813 89
* 1 8810
+ 8815 8805
= 606 8816
imp 8817 89
all 8818
imp 8819 89
imp 8820 89
imp 8814 8821
imp 8822 89
subst 526 5 888 1617 5392
* 1761 142
s 8825
= 5529 8826
imp 8827 89
all 8828
imp 8829 89
* 1 8826
+ 8831 5527
= 606 8832
imp 8833 89
all 8834
imp 8835 89
imp 8836 89
imp 8830 8837
imp 8838 89
= 7 2953
imp 8840 89
all 8841
imp 8842 89
+ 2958 5
= 142 8844
imp 8845 89
all 8846
imp 8847 89
imp 8848 89
imp 8843 8849
imp 8850 89
= 3591 2953
imp 8852 89
all 8853
imp 8854 89
+ 2958 888
= 142 8856
imp 8857 89
all 8858
imp 8859 89
imp 8860 89
imp 8855 8861
imp 8862 89
+ 1869 1
* 1760 142
s 8865
= 8864 8866
imp 8867 89
all 8868
imp 8869 89
* 1 8866
+ 8871 1053
= 606 8872
imp 8873 89
all 8874
imp 8875 89
imp 8876 89
imp 8870 8877
imp 8878 89
= 7 8866
imp 8880 89
all 8881
imp 8882 89
+ 8871 5
= 606 8884
imp 8885 89
all 8886
imp 8887 89
imp 8888 89
imp 8883 8889
imp 8890 89
= 888 1
imp 8891 8892
imp 8879 8893
* 1860 606
s 8895
= 184 8896
imp 8897 89
all 8898
imp 8899 89
* 1 8896
+ 8901 17
= 881 8902
imp 8903 89
all 8904
imp 8905 89
imp 8906 89
imp 8900 8907
imp 8908 89
= 7 8896
imp 8910 89
all 8911
imp 8912 89
+ 8901 5
= 881 8914
imp 8915 89
all 8916
imp 8917 89
imp 8918 89
imp 8913 8919
imp 8920 89
imp 8921 119
imp 8909 8922
all 8923
= 184 8572
imp 8925 89
all 8926
imp 8927 89
+ 8577 17
= 888 8929
imp 8930 89
all 8931
imp 8932 89
imp 8933 89
imp 8928 8934
imp 8935 89
imp 8585 119
imp 8936 8937
all 8938
all 8939
= 1053 831
imp 8941 89
all 8942
imp 8943 89
imp 8944 89
imp 829 8945
imp 8946 89
= 1053 981
imp 8948 89
all 8949
imp 8950 89
imp 8951 89
imp 980 8952
imp 8953 89
imp 8954 119
imp 8947 8955
all 8956
all 8957
all 8958
spec 994 127 1617
spec 8959 17 8960
spec 8940 888 8961
spec 8924 881 8962
spec 8894 1 8963
* 1869 606
s 8965
= 3591 8966
imp 8967 89
all 8968
imp 8969 89
* 1 8966
+ 8971 888
= 881 8972
imp 8973 89
all 8974
imp 8975 89
imp 8976 89
imp 8970 8977
imp 8978 89
= 8864 1869
imp 8980 89
all 8981
imp 8982 89
+ 1760 1
= 8984 1760
imp 8985 89
all 8986
imp 8987 89
* 1760 881
s 8989
= 7 8990
imp 8991 89
all 8992
imp 8993 89
* 1 8990
+ 8995 5
= 888 8996
imp 8997 89
all 8998
imp 8999 89
imp 9000 89
imp 8994 9001
imp 9002 89
imp 9003 8891
imp 8988 9004
spec 8559 888 1617
spec 9005 881 9006
spec 107 1786 1617
mp 8983 9007 9008
mp 8979 9009 1617
mp 8863 8964 9010
= 184 794
imp 9012 89
all 9013
imp 9014 89
* 1 794
+ 9016 17
= 606 9017
imp 9018 89
all 9019
imp 9020 89
imp 9021 89
imp 9015 9022
imp 9023 89
subst 9024 5 888 1617 1617
mp 8851 9011 9025
subst 8839 881 1 9026 1617
subst 8823 888 5 8824 9027
mp 1372 1617 9028
intro 9029
mp 8514 8804 9030
intro 9031
dne 9032
intro 9033
intro 9034
gen 9035
gen 9036
mp 7307 1617 9037
mp 8316 9038 1617
intro 9039
mp 8319 8512 9040
intro 9041
mp 8322 8486 9042
intro 9043
mp 8484 8485 9044
intro 9045
intro 9046
mp 8345 1617 1617
intro 9048
intro 9049
mp 8347 1617 9050
intro 9051
dne 9052
mp 8345 9047 9053
intro 9054
mp 8316 1617 1617
intro 9056
intro 9057
mp 8347 1617 9058
intro 9059
dne 9060
mp 8316 9055 9061
intro 9062
mp 8348 9063 1617
mp 8450 1617 9064
intro 9065
gen 9066
mp 8350 1617 9067
intro 9068
dne 9069
mp 8420 1617 9070
intro 9071
gen 9072
mp 8353 8393 9073
intro 9074
dne 9075
intro 9076
mp 1042 1617 1617
intro 9078
intro 9079
mp 1137 1617 9080
intro 9081
dne 9082
mp 1042 9077 9083
intro 9084
mp 1135 1617 1617
intro 9086
intro 9087
mp 1137 1617 9088
intro 9089
dne 9090
mp 1135 9085 9091
intro 9092
mp 1138 1617 1617
intro 9094
intro 9095
mp 1140 1617 9096
intro 9097
dne 9098
mp 1138 9093 9099
intro 9100
mp 1140 1617 8029
intro 9102
dne 9103
mp 586 9101 9104
intro 9105
mp 1141 9106 1617
mp 8328 1617 9107
intro 9108
gen 9109
mp 1143 1617 9110
intro 9111
dne 9112
mp 8301 1617 9113
intro 9114
gen 9115
mp 1146 1617 9116
intro 9117
dne 9118
intro 9119
gen 9120
gen 9121
gen 9122
mp 1190 8274 9123
intro 9124
* 428 888
s 9126
= 7 9127
imp 9128 89
all 9129
imp 9130 89
* 1 9127
+ 9132 5
= 1053 9133
imp 9134 89
all 9135
imp 9136 89
imp 9137 89
imp 9131 9138
imp 9139 89
imp 9140 89
all 9141
imp 1095 89
all 9143
imp 9144 89
= 1859 598
imp 9146 89
all 9147
imp 9148 89
imp 9149 89
imp 596 9150
imp 9151 89
imp 9152 89
all 9153
imp 9154 89
all 9155
spec 718 881 1617
spec 9156 606 9157
spec 9145 5 9158
= 184 9127
imp 9160 89
all 9161
imp 9162 89
+ 9132 17
= 1053 9164
imp 9165 89
all 9166
imp 9167 89
imp 9168 89
imp 9163 9169
imp 9170 89
* 312 1053
s 9172
= 7 9173
imp 9174 89
all 9175
imp 9176 89
* 1 9173
+ 9178 5
= 1086 9179
imp 9180 89
all 9181
imp 9182 89
imp 9183 89
imp 9177 9184
imp 9185 89
* 312 881
s 9187
= 184 9188
imp 9189 89
all 9190
imp 9191 89
* 1 9188
+ 9193 17
= 888 9194
imp 9195 89
all 9196
imp 9197 89
imp 9198 89
imp 9192 9199
imp 9200 89
= 7 9188
imp 9202 89
all 9203
imp 9204 89
+ 9193 5
= 888 9206
imp 9207 89
all 9208
imp 9209 89
imp 9210 89
imp 9205 9211
imp 9212 89
imp 9213 119
imp 9201 9214
* 927 888
s 9216
= 184 9217
imp 9218 89
all 9219
imp 9220 89
* 1 9217
+ 9222 17
= 1053 9223
imp 9224 89
all 9225
imp 9226 89
imp 9227 89
imp 9221 9228
imp 9229 89
= 7 9217
imp 9231 89
all 9232
imp 9233 89
+ 9222 5
= 1053 9235
imp 9236 89
all 9237
imp 9238 89
imp 9239 89
imp 9234 9240
imp 9241 89
imp 9242 119
imp 9230 9243
all 9244
* 428 1053
s 9246
= 184 9247
imp 9248 89
all 9249
imp 9250 89
* 1 9247
+ 9252 17
= 1086 9253
imp 9254 89
all 9255
imp 9256 89
imp 9257 89
imp 9251 9258
imp 9259 89
= 7 9247
imp 9261 89
all 9262
imp 9263 89
+ 9252 5
= 1086 9265
imp 9266 89
all 9267
imp 9268 89
imp 9269 89
imp 9264 9270
imp 9271 89
imp 9272 119
imp 9260 9273
all 9274
all 9275
= 1859 831
imp 9277 89
all 9278
imp 9279 89
imp 9280 89
imp 829 9281
imp 9282 89
= 1859 981
imp 9284 89
all 9285
imp 9286 89
imp 9287 89
imp 980 9288
imp 9289 89
imp 9290 119
imp 9283 9291
all 9292
all 9293
all 9294
spec 994 606 1617
spec 9295 142 9296
spec 9276 17 9297
spec 9245 1 9298
spec 9215 5 9299
imp 9186 9213
imp 2202 9301
imp 1046 8647
all 9303
spec 9304 17 1617
spec 9302 1 9305
mp 2198 9306 1617
mp 9140 9307 1617
mp 7742 9300 9308
mp 7920 9309 1617
subst 9186 1 5 9310 1617
mp 9171 1617 9311
intro 9312
gen 9313
mp 9142 9159 9314
intro 9315
dne 9316
intro 9317
intro 9318
intro 9319
gen 9320
gen 9321
gen 9322
gen 9323
gen 9324
gen 9325
gen 9326
mp 1116 9125 9327
intro 9328
imp 745 240
imp 284 9330
all 9331
+ 606 17
+ 9333 1
= 9334 5
imp 9335 89
all 9336
imp 9337 89
imp 9338 89
imp 9332 9339
imp 9340 89
imp 9341 89
imp 284 9342
imp 9343 89
imp 9344 89
all 9345
+ 881 127
+ 9347 1
= 9348 5
imp 9349 89
all 9350
imp 9351 89
imp 9352 89
imp 670 9353
imp 9354 89
imp 9355 89
imp 284 9356
imp 9357 89
imp 9358 89
all 9359
imp 9360 89
spec 680 128 1617
spec 9361 5 9362
imp 1095 605
imp 1269 9364
all 9365
all 9366
imp 9367 89
imp 1339 9368
imp 9369 89
imp 9370 89
all 9371
imp 9372 89
imp 9373 89
all 9374
imp 9375 89
imp 1062 1014
imp 1046 9377
all 9378
all 9379
imp 9380 89
all 9381
= 8 606
imp 9383 89
all 9384
imp 9385 89
imp 9386 240
imp 284 9387
all 9388
imp 1095 1014
imp 1269 9390
all 9391
all 9392
imp 9393 89
all 9394
imp 9395 89
imp 2280 9396
imp 9389 9397
imp 284 9398
= 5214 5
imp 9400 89
all 9401
imp 9402 89
imp 8646 1014
imp 880 9404
all 9405
all 9406
imp 9407 89
all 9408
imp 9409 89
imp 9403 9410
imp 670 9411
imp 284 9412
all 9413
= 1931 890
imp 9415 89
all 9416
imp 9417 89
imp 9418 89
imp 887 9419
imp 9420 89
imp 9421 1014
imp 880 9422
all 9423
all 9424
imp 9425 89
all 9426
imp 9427 89
imp 7787 9428
imp 670 9429
imp 284 9430
all 9431
all 9432
spec 1027 142 1617
spec 9433 127 9434
spec 9414 17 9435
spec 9399 1 9436
mp 284 9437 1617
mp 9332 9438 1617
= 2203 9333
imp 9440 89
all 9441
imp 9442 89
= 2272 9347
imp 9444 89
all 9445
imp 9446 89
imp 9352 2280
imp 9447 9448
= 5214 17
imp 9450 89
all 9451
imp 9452 89
imp 123 9403
imp 9453 9454
all 9455
spec 140 142 1617
spec 9456 2635 9457
spec 9449 1 9458
= 2635 2635
spec 9441 5 1617
refl 2635
law 9462
mp 9460 9461 9463
intro 9464
mp 9443 9459 9465
mp 9338 9466 1617
mp 2207 9439 9467
= 1785 1443
imp 9469 89
all 9470
imp 9471 89
+ 1448 606
= 17 9473
imp 9474 89
all 9475
imp 9476 89
imp 9477 89
imp 9472 9478
imp 9479 89
imp 8646 605
imp 1438 9481
all 9482
all 9483
imp 9484 89
imp 9480 9485
imp 9486 89
imp 9487 89
all 9488
imp 9489 89
imp 9490 89
all 9491
imp 9492 89
= 313 2437
imp 9494 89
all 9495
imp 9496 89
+ 2442 142
= 5 9498
imp 9499 89
all 9500
imp 9501 89
imp 9502 89
imp 9497 9503
imp 9504 89
= 142 8334
imp 9506 89
all 9507
imp 9508 89
imp 9509 89
imp 8332 9510
imp 9511 89
= 127 8334
imp 9513 89
all 9514
imp 9515 89
imp 9516 89
imp 8332 9517
imp 9518 89
imp 9512 9519
imp 1269 9520
all 9521
all 9522
imp 9523 89
imp 9505 9524
imp 9525 89
imp 9526 89
all 9527
imp 9386 521
imp 284 9529
all 9530
= 8 881
imp 9532 89
all 9533
imp 9534 89
imp 9535 866
imp 284 9536
all 9537
* 1148 142
s 9539
= 184 9540
imp 9541 89
all 9542
imp 9543 89
* 1 9540
+ 9545 17
= 5 9546
imp 9547 89
all 9548
imp 9549 89
imp 9550 89
imp 9544 9551
imp 9552 89
= 606 890
imp 9554 89
all 9555
imp 9556 89
imp 9557 89
imp 887 9558
imp 9559 89
imp 9560 904
imp 1438 9561
all 9562
all 9563
imp 9564 89
imp 9553 9565
imp 9566 89
imp 9567 89
all 9568
imp 9569 89
imp 667 9570
imp 9538 9571
imp 862 9572
imp 667 749
imp 284 9574
all 9575
= 5 7913
imp 9577 89
all 9578
imp 9579 89
imp 9580 89
imp 7912 9581
imp 9582 89
= 881 1055
imp 9584 89
all 9585
imp 9586 89
imp 9587 89
imp 1052 9588
imp 9589 89
= 127 1055
imp 9591 89
all 9592
imp 9593 89
imp 9594 89
imp 1052 9595
imp 9596 89
imp 9590 9597
imp 880 9598
all 9599
all 9600
imp 9601 89
imp 9583 9602
imp 9603 89
imp 9604 89
all 9605
imp 9606 89
imp 745 9607
imp 9576 9608
imp 741 9609
all 9610
spec 920 1 1617
spec 919 5 9612
spec 9611 127 9613
spec 9573 17 9614
mp 321 9615 1617
mp 9531 9616 1617
= 9348 17
imp 9618 89
all 9619
imp 9620 89
= 128 9347
imp 9622 89
all 9623
imp 9624 89
+ 888 142
= 143 9626
imp 9627 89
all 9628
imp 9629 89
+ 9626 1
= 9631 5
imp 9632 89
all 9633
imp 9634 89
imp 9635 999
imp 9630 9636
imp 123 2207
imp 5018 9638
all 9639
spec 140 17 1617
spec 9640 9333 9641
spec 9637 5 9642
+ 17 606
= 9644 9333
spec 9623 606 1617
spec 2233 606 2234
mp 9645 9646 9647
intro 9648
mp 9625 9643 9649
mp 9621 9650 1617
mp 132 9617 9651
= 2664 5547
imp 9653 89
all 9654
imp 9655 89
+ 5552 881
= 17 9657
imp 9658 89
all 9659
imp 9660 89
imp 9661 89
imp 9656 9662
imp 9663 89
imp 8669 605
imp 5526 9665
all 9666
all 9667
imp 9668 89
imp 9664 9669
imp 9670 89
imp 9671 89
all 9672
imp 9673 89
imp 9674 89
all 9675
imp 9676 89
spec 9675 1 1617
imp 1095 9519
imp 1269 9679
all 9680
all 9681
imp 9682 89
imp 9505 9683
imp 9684 89
spec 9488 17 1617
mp 9505 1617 1617
= 606 8578
imp 9688 89
all 9689
imp 9690 89
imp 9691 89
imp 8576 9692
imp 9693 89
= 142 8578
imp 9695 89
all 9696
imp 9697 89
imp 9698 89
imp 8576 9699
imp 9700 89
imp 9694 9701
imp 4434 9702
= 606 1055
imp 9704 89
all 9705
imp 9706 89
imp 9707 89
imp 1052 9708
imp 9709 89
imp 9590 9710
imp 5526 9711
all 9712
spec 9713 5 1617
spec 9703 1 9714
mp 1269 9715 1617
* 428 1086
s 9717
= 7 9718
imp 9719 89
all 9720
imp 9721 89
* 1 9718
+ 9723 5
= 1859 9724
imp 9725 89
all 9726
imp 9727 89
imp 9728 89
imp 9722 9729
imp 9730 89
imp 9731 9694
imp 4434 9732
imp 8669 9590
imp 5526 9734
all 9735
spec 9736 5 1617
spec 9733 1 9737
mp 1269 9738 1617
mp 1095 9739 1617
mp 9512 9716 9740
intro 9741
intro 9742
gen 9743
gen 9744
mp 9682 9687 9745
intro 9746
mp 9685 9686 9747
intro 9748
mp 9490 9678 9749
intro 9750
intro 9751
mp 9523 1617 1617
intro 9753
intro 9754
mp 9525 1617 9755
intro 9756
dne 9757
mp 9523 9752 9758
intro 9759
intro 9687
intro 9761
mp 9525 1617 9762
intro 9763
dne 9764
mp 9505 9760 9765
intro 9766
mp 9526 9767 1617
mp 9677 1617 9768
intro 9769
gen 9770
mp 9528 9652 9771
intro 9772
dne 9773
mp 9493 1617 9774
intro 9775
gen 9776
mp 9382 9468 9777
intro 9778
dne 9779
intro 9780
mp 9338 1617 1617
intro 9782
intro 9783
mp 9340 1617 9784
intro 9785
dne 9786
mp 9338 9781 9787
intro 9788
mp 9332 1617 1617
intro 9790
intro 9791
mp 9340 1617 9792
intro 9793
dne 9794
mp 9332 9789 9795
intro 9796
mp 9341 1617 1617
intro 9798
intro 9799
mp 9343 1617 9800
intro 9801
dne 9802
mp 9341 9797 9803
intro 9804
mp 284 1617 1617
intro 9806
intro 9807
mp 9343 1617 9808
intro 9809
dne 9810
mp 284 9805 9811
intro 9812
mp 9344 9813 1617
mp 9376 1617 9814
intro 9815
gen 9816
mp 9346 9363 9817
intro 9818
dne 9819
gen 9820
gen 9821
gen 9822
gen 9823
mp 1079 9329 9824
intro 9825
= 184 142
imp 9827 89
all 9828
imp 9829 89
imp 1062 9519
imp 9830 9831
all 9832
all 9833
imp 9834 89
all 9835
imp 9836 89
imp 667 9837
all 9838
= 25 17
imp 9840 89
all 9841
imp 9842 89
spec 9838 5 1617
spec 107 5 1617
mp 9843 9844 9845
intro 9846
= 184 312
imp 9848 89
all 9849
imp 9850 89
imp 9851 9831
all 9852
all 9853
imp 9854 89
all 9855
imp 9856 89
imp 342 9857
imp 9838 9858
all 9859
= 2 17
imp 9861 89
all 9862
imp 9863 89
imp 590 1015
all 9865
all 9866
imp 9867 89
all 9868
imp 9869 89
imp 9864 9870
ind 9838
= 0 598
imp 9873 89
all 9874
imp 9875 89
imp 9876 89
imp 596 9877
imp 9878 89
imp 8341 9879
imp 590 9880
all 9881
all 9882
spec 9868 0 1617
= 184 17
imp 9885 89
all 9886
imp 9887 89
spec 196 5 1617
= 491 0
imp 9890 89
all 9891
imp 9892 89
imp 112 7791
imp 9893 9894
spec 7800 0 7801
spec 9895 5 9896
mp 590 9897 1617
spec 112 5 1617
mp 9864 9898 9899
mp 9888 9889 9900
intro 9901
dne 9902
intro 9903
intro 9904
gen 9905
gen 9906
mp 9883 9884 9907
intro 9908
intro 9909
mp 9871 9872 9910
mp 667 1617 1617
= 184 927
imp 9913 89
all 9914
imp 9915 89
imp 1095 904
imp 9916 9917
all 9918
all 9919
imp 9920 89
all 9921
imp 9922 89
imp 8585 89
all 9924
imp 1062 89
all 9926
imp 9927 89
= 1086 598
imp 9929 89
all 9930
imp 9931 89
imp 9932 89
imp 596 9933
imp 9934 89
imp 9935 89
all 9936
imp 9937 89
all 9938
spec 718 606 1617
spec 9939 142 9940
spec 9928 5 9941
imp 8646 9597
imp 1152 9943
all 9944
all 9945
imp 9946 89
all 9947
imp 9948 89
* 312 606
s 9950
= 184 9951
imp 9952 89
all 9953
imp 9954 89
* 1 9951
+ 9956 17
= 5 9957
imp 9958 89
all 9959
imp 9960 89
imp 9961 89
imp 9955 9962
imp 9963 89
imp 9710 9597
imp 1046 9965
all 9966
all 9967
imp 9968 89
imp 9964 9969
imp 9970 89
imp 9971 89
all 9972
imp 9386 4718
imp 284 9974
all 9975
= 184 2339
imp 9977 89
all 9978
imp 9979 89
+ 2344 17
= 5 9981
imp 9982 89
all 9983
imp 9984 89
imp 9985 89
imp 9980 9986
imp 9987 89
= 881 1088
imp 9989 89
all 9990
imp 9991 89
imp 9992 89
imp 1085 9993
imp 9994 89
= 127 1088
imp 9996 89
all 9997
imp 9998 89
imp 9999 89
imp 1085 10000
imp 10001 89
imp 9995 10002
imp 1269 10003
all 10004
all 10005
imp 10006 89
imp 9988 10007
imp 10008 89
imp 10009 89
all 10010
imp 10011 89
imp 9386 10012
imp 9976 10013
imp 1499 10014
= 59 888
imp 10016 89
all 10017
imp 10018 89
imp 667 10019
imp 284 10020
all 10021
= 5 9164
imp 10023 89
all 10024
imp 10025 89
imp 10026 89
imp 9163 10027
imp 10028 89
= 888 8639
imp 10030 89
all 10031
imp 10032 89
imp 10033 89
imp 8637 10034
imp 10035 89
= 127 8639
imp 10037 89
all 10038
imp 10039 89
imp 10040 89
imp 8637 10041
imp 10042 89
imp 10036 10043
imp 880 10044
all 10045
all 10046
imp 10047 89
imp 10029 10048
imp 10049 89
imp 10050 89
all 10051
imp 10052 89
imp 9535 10053
imp 10022 10054
imp 4040 10055
all 10056
= 1053 890
imp 10058 89
all 10059
imp 10060 89
imp 10061 89
imp 887 10062
imp 10063 89
imp 10064 904
imp 880 10065
all 10066
all 10067
imp 10068 89
imp 876 10069
imp 10070 89
imp 10071 89
all 10072
imp 10073 89
imp 667 10074
imp 869 10075
imp 862 10076
all 10077
all 10078
spec 920 5 1617
spec 10079 127 10080
spec 10057 17 10081
spec 10015 1 10082
mp 741 10083 1617
= 8 888
imp 10085 89
all 10086
imp 10087 89
imp 10088 4718
imp 284 10089
spec 10090 1 1617
mp 284 10091 1617
= 143 881
imp 10093 89
all 10094
imp 10095 89
= 25 606
imp 10097 89
all 10098
imp 10099 89
imp 2207 123
imp 10100 10101
spec 140 1 1617
spec 139 127 10103
spec 10102 606 10104
mp 745 10105 1617
mp 10096 10106 1617
mp 9535 10092 10107
intro 10108
intro 10109
gen 10110
mp 752 10084 10111
= 5214 142
imp 10113 89
all 10114
imp 10115 89
imp 7787 123
imp 8786 10117
spec 139 881 10103
spec 10118 127 10119
* 312 888
s 10121
= 7 10122
imp 10123 89
all 10124
imp 10125 89
* 1 10122
+ 10127 5
= 1053 10128
imp 10129 89
all 10130
imp 10131 89
imp 10132 89
imp 10126 10133
imp 10134 89
= 8 1053
imp 10136 89
all 10137
imp 10138 89
imp 10135 10139
= 8 1086
imp 10141 89
all 10142
imp 10143 89
imp 1095 10144
all 10145
= 8 1859
imp 10147 89
all 10148
imp 10149 89
imp 9152 10150
all 10151
all 10152
spec 925 881 1617
spec 10153 606 10154
spec 10146 17 10155
spec 10140 1 10156
mp 8585 10157 1617
mp 10088 10120 10158
mp 10116 10159 1617
mp 745 10112 10160
imp 8669 10002
imp 3345 10162
all 10163
all 10164
imp 10165 89
all 10166
imp 10167 89
spec 10166 1 1617
= 5 606
imp 10170 89
= 881 9265
imp 10172 89
all 10173
imp 10174 89
imp 10175 89
imp 9264 10176
imp 10177 89
= 142 9265
imp 10179 89
all 10180
imp 10181 89
imp 10182 89
imp 9264 10183
imp 10184 89
imp 10178 10185
imp 4174 10186
= 606 8639
imp 10188 89
all 10189
imp 10190 89
imp 10191 89
imp 8637 10192
imp 10193 89
imp 10036 10194
imp 1438 10195
all 10196
spec 10197 5 1617
spec 10187 1 10198
mp 1046 10199 1617
* 428 1859
s 10201
= 7 10202
imp 10203 89
all 10204
imp 10205 89
* 1 10202
+ 10207 5
= 1931 10208
imp 10209 89
all 10210
imp 10211 89
imp 10212 89
imp 10206 10213
imp 10214 89
imp 10215 10178
imp 4174 10216
imp 8693 10036
imp 1438 10218
all 10219
spec 10220 5 1617
spec 10217 1 10221
mp 1046 10222 1617
mp 8646 10223 1617
mp 9710 10200 10224
intro 10225
= 25 881
imp 10227 89
all 10228
imp 10229 89
spec 8789 606 8790
spec 8796 606 8797
mp 1152 10232 1617
mp 10230 10231 10233
mp 10171 10234 1617
mp 1046 10226 10235
mp 9597 1617 10236
intro 10237
* 6 1053
s 10239
= 184 10240
imp 10241 89
all 10242
imp 10243 89
* 1 10240
+ 10245 17
= 142 10246
imp 10247 89
all 10248
imp 10249 89
imp 10250 89
imp 10244 10251
imp 10252 89
subst 526 5 606 1617 5392
* 1148 1086
s 10255
= 7 10256
imp 10257 89
all 10258
imp 10259 89
* 1 10256
+ 10261 5
= 1859 10262
imp 10263 89
all 10264
imp 10265 89
imp 10266 89
imp 10260 10267
imp 10268 89
* 1786 1053
s 10270
= 7 10271
imp 10272 89
all 10273
imp 10274 89
* 1 10271
+ 10276 5
= 142 10277
imp 10278 89
all 10279
imp 10280 89
imp 10281 89
imp 10275 10282
imp 10283 89
= 313 10256
imp 10285 89
all 10286
imp 10287 89
+ 10261 142
= 1859 10289
imp 10290 89
all 10291
imp 10292 89
imp 10293 89
imp 10288 10294
imp 10295 89
* 1786 1859
s 10297
= 1785 10298
imp 10299 89
all 10300
imp 10301 89
* 1 10298
+ 10303 606
= 1931 10304
imp 10305 89
all 10306
imp 10307 89
imp 10308 89
imp 10302 10309
imp 10310 89
= 7 10298
imp 10312 89
all 10313
imp 10314 89
+ 10303 5
= 1931 10316
imp 10317 89
all 10318
imp 10319 89
imp 10320 89
imp 10315 10321
imp 10322 89
imp 10323 4836
imp 10311 10324
* 1869 1931
s 10326
= 184 10327
imp 10328 89
all 10329
imp 10330 89
* 1 10327
+ 10332 17
= 2397 10333
imp 10334 89
all 10335
imp 10336 89
imp 10337 89
imp 10331 10338
imp 10339 89
= 7 10327
imp 10341 89
all 10342
imp 10343 89
+ 10332 5
= 2397 10345
imp 10346 89
all 10347
imp 10348 89
imp 10349 89
imp 10344 10350
imp 10351 89
imp 10352 119
imp 10340 10353
all 10354
* 428 2397
s 10356
= 184 10357
imp 10358 89
all 10359
imp 10360 89
* 1 10357
+ 10362 17
= 2502 10363
imp 10364 89
all 10365
imp 10366 89
imp 10367 89
imp 10361 10368
imp 10369 89
= 7 10357
imp 10371 89
all 10372
imp 10373 89
+ 10362 5
= 2502 10375
imp 10376 89
all 10377
imp 10378 89
imp 10379 89
imp 10374 10380
imp 10381 89
imp 10382 119
imp 10370 10383
all 10384
all 10385
= 2832 831
imp 10387 89
all 10388
imp 10389 89
imp 10390 89
imp 829 10391
imp 10392 89
= 2832 981
imp 10394 89
all 10395
imp 10396 89
imp 10397 89
imp 980 10398
imp 10399 89
imp 10400 119
imp 10393 10401
all 10402
all 10403
all 10404
spec 994 1086 1617
spec 10405 1053 10406
spec 10386 606 10407
spec 10355 127 10408
spec 10325 1 10409
mp 10296 10410 1617
mp 10269 10411 1617
subst 10284 127 1 10412 1617
intro 10413
* 6 1859
s 10415
= 184 10416
imp 10417 89
all 10418
imp 10419 89
* 1 10416
+ 10421 17
= 1931 10422
imp 10423 89
all 10424
imp 10425 89
imp 10426 89
imp 10420 10427
imp 10428 89
= 1 881
refl 606
law 10431
subst 10430 606 5 10254 10432
subst 10429 5 606 10433 1617
mp 10269 10414 10434
subst 10253 606 5 10254 10435
mp 9597 1617 10436
intro 10437
mp 10171 10238 10438
intro 10439
dne 10440
intro 10441
intro 10442
gen 10443
gen 10444
mp 9946 10169 10445
intro 10446
intro 10447
mp 9968 1617 1617
intro 10449
intro 10450
mp 9970 1617 10451
intro 10452
dne 10453
mp 9968 10448 10454
intro 10455
mp 9964 1617 1617
intro 10457
intro 10458
mp 9970 1617 10459
intro 10460
dne 10461
mp 9964 10456 10462
intro 10463
mp 9971 10464 1617
mp 10168 1617 10465
intro 10466
gen 10467
mp 9973 10161 10468
intro 10469
dne 10470
mp 9949 1617 10471
intro 10472
gen 10473
mp 9925 9942 10474
intro 10475
dne 10476
mp 9923 1617 10477
intro 10478
gen 10479
mp 9836 9912 10480
intro 10481
dne 10482
intro 10483
= 25 183
imp 10485 89
all 10486
imp 10487 89
imp 201 123
imp 10488 10489
spec 139 208 10103
spec 10490 17 10491
spec 117 1 1617
mp 117 10492 10493
mp 342 10494 1617
mp 667 10484 10495
intro 10496
intro 10497
gen 10498
mp 9860 9911 10499
mp 9839 9847 10500
intro 10501
intro 10502
intro 10503
gen 10504
gen 10505
gen 10506
gen 10507
mp 1028 9826 10508
intro 10509
+ 839 5
= 10511 606
imp 10512 89
all 10513
imp 10514 89
imp 10515 89
imp 980 10516
imp 10517 89
+ 839 17
= 10519 606
imp 10520 89
all 10521
imp 10522 89
imp 10523 89
imp 829 10524
imp 10525 89
= 491 9951
imp 10527 89
all 10528
imp 10529 89
* 9951 1
+ 10531 127
= 10532 881
imp 10533 89
all 10534
imp 10535 89
imp 10536 89
imp 10530 10537
imp 10538 89
= 7 9951
imp 10540 89
all 10541
imp 10542 89
+ 10531 5
= 10544 881
imp 10545 89
all 10546
imp 10547 89
imp 10548 89
imp 10543 10549
imp 10550 89
imp 10551 5372
imp 10539 10552
* 2339 1
+ 10554 17
= 10555 888
imp 10556 89
all 10557
imp 10558 89
imp 10559 89
imp 9980 10560
imp 10561 89
= 7 2339
imp 10563 89
all 10564
imp 10565 89
+ 10554 5
= 10567 888
imp 10568 89
all 10569
imp 10570 89
imp 10571 89
imp 10566 10572
imp 10573 89
imp 10574 119
imp 10562 10575
all 10576
= 951 1053
imp 10578 89
all 10579
imp 10580 89
imp 10581 89
imp 950 10582
imp 10583 89
= 687 1053
imp 10585 89
all 10586
imp 10587 89
imp 10588 89
imp 685 10589
imp 10590 89
imp 10591 119
imp 10584 10592
all 10593
all 10594
spec 970 142 1617
spec 10595 591 10596
spec 10577 5 10597
spec 10553 1 10598
+ 9956 5
= 881 10600
imp 10601 89
all 10602
imp 10603 89
imp 10604 89
imp 10543 10605
imp 10606 89
imp 10607 10551
* 883 1
+ 10609 5
= 10610 888
imp 10611 89
all 10612
imp 10613 89
imp 10614 89
imp 887 10615
imp 10616 89
imp 897 10617
all 10618
= 1053 598
imp 10620 89
all 10621
imp 10622 89
imp 10623 89
imp 596 10624
imp 10625 89
= 701 1053
imp 10627 89
all 10628
imp 10629 89
imp 10630 89
imp 596 10631
imp 10632 89
imp 10626 10633
all 10634
all 10635
spec 975 142 1617
spec 10636 127 10637
spec 10619 17 10638
spec 10608 5 10639
mp 838 10640 1617
mp 10526 10599 10641
spec 10608 1 10639
mp 988 10643 1617
mp 10518 10642 10644
intro 10645
intro 10646
gen 10647
gen 10648
gen 10649
gen 10650
gen 10651
mp 995 10510 10652
intro 10653
mp 596 1617 1617
intro 10655
intro 10656
mp 604 1617 10657
intro 10658
dne 10659
mp 596 1617 10660
mp 602 1617 1617
intro 10662
intro 10663
mp 604 1617 10664
intro 10665
dne 10666
spec 10521 1 1617
* 797 5
+ 10669 17
= 10670 1
refl 142
law 10672
subst 4719 142 598 1617 10673
= 10670 42
= 839 830
spec 66 592 1617
spec 10676 1 10677
refl 701
law 10679
subst 10675 700 597 10678 10680
subst 10671 598 142 10674 10681
mp 702 10668 10682
intro 10683
mp 10523 1617 10684
intro 10685
gen 10686
mp 601 10667 10687
intro 10688
dne 10689
mp 705 10661 10690
intro 10691
intro 10692
gen 10693
gen 10694
gen 10695
gen 10696
mp 976 10654 10697
intro 10698
imp 937 89
all 10700
+ 932 17
= 933 10702
= 5074 2232
= 142 127
imp 10704 10705
= 6927 13
= 606 5
imp 10707 10708
all 10709
spec 46 127 1617
spec 10710 17 10711
spec 10706 932 10712
+ 7599 142
= 10714 1
= 881 1
* 927 1
+ 10717 127
+ 7599 127
= 10718 10719
= 491 927
imp 10721 89
all 10722
imp 10723 89
= 313 1148
imp 10725 89
all 10726
imp 10727 89
+ 1289 127
= 10729 881
+ 10717 142
= 10731 881
imp 10732 219
imp 10730 10733
imp 10728 10734
= 1785 1786
imp 10736 89
all 10737
imp 10738 89
+ 1442 142
= 10740 888
* 1148 1
+ 10742 606
= 10743 888
imp 10744 219
imp 10741 10745
imp 10739 10746
all 10747
= 2664 1869
imp 10749 89
all 10750
imp 10751 89
+ 5546 606
= 10753 1053
* 1786 1
+ 10755 17
= 10756 1053
imp 10757 219
imp 10754 10758
imp 10752 10759
all 10760
all 10761
= 313 1760
imp 10763 89
all 10764
imp 10765 89
+ 2967 127
= 10767 1086
* 1869 1
+ 10769 17
= 10770 1086
imp 10771 219
imp 10768 10772
imp 10766 10773
all 10774
all 10775
all 10776
= 933 1859
= 936 1859
imp 10779 219
imp 10778 10780
imp 931 10781
all 10782
all 10783
all 10784
all 10785
spec 945 606 1617
spec 10786 142 10787
spec 10777 17 10788
spec 10762 127 10789
spec 10748 1 10790
spec 10735 5 10791
mp 10724 10792 1617
mp 937 10793 1617
mp 934 10794 1617
mp 123 5376 10795
= 1785 1148
imp 10797 89
all 10798
imp 10799 89
= 10714 881
= 10718 881
imp 10802 667
imp 10801 10803
imp 10800 10804
= 2664 1786
imp 10806 89
all 10807
imp 10808 89
+ 1442 606
= 10810 888
+ 10742 142
= 10812 888
imp 10813 219
imp 10811 10814
imp 10809 10815
all 10816
= 3591 1869
imp 10818 89
all 10819
imp 10820 89
+ 5546 881
= 10822 1053
imp 10823 10758
imp 10821 10824
all 10825
all 10826
spec 10777 127 10788
spec 10827 17 10828
spec 10817 5 10829
spec 10805 1 10830
mp 931 10831 1617
mp 934 10832 1617
mp 937 10833 1617
mp 219 10796 10834
subst 526 5 1 10835 5392
subst 243 1 5 10836 5405
refl 10702
law 10838
subst 10720 5 1 10837 10839
= 1 10729
refl 936
law 10842
subst 10841 936 606 1617 10843
subst 10716 936 10702 10840 10844
subst 10715 606 10702 10845 1617
mp 10703 10713 10846
mp 7475 1617 10847
intro 10848
gen 10849
mp 10701 1617 10850
intro 10851
dne 10852
mp 37 1617 10853
intro 10854
gen 10855
mp 954 1617 10856
intro 10857
dne 10858
intro 10859
mp 962 1617 1617
intro 10861
intro 10862
mp 964 1617 10863
intro 10864
dne 10865
mp 962 10860 10866
intro 10867
mp 685 1617 1617
intro 10869
intro 10870
mp 964 1617 10871
intro 10872
dne 10873
mp 685 10868 10874
intro 10875
mp 965 10876 1617
intro 10877
mp 955 1617 1617
intro 10879
intro 10880
mp 957 1617 10881
intro 10882
dne 10883
mp 955 10878 10884
intro 10885
mp 950 1617 1617
intro 10887
intro 10888
mp 957 1617 10889
intro 10890
dne 10891
mp 950 10886 10892
intro 10893
mp 958 10894 1617
intro 10895
intro 10896
gen 10897
gen 10898
gen 10899
gen 10900
mp 971 10699 10901
intro 10902
s 10714
+ 10904 1
= 10905 10714
imp 10906 89
all 10907
imp 10908 89
spec 196 933 1617
+ 10729 1
= 10911 10714
imp 10912 89
all 10913
imp 10914 89
= 10905 10729
imp 10916 89
all 10917
imp 10918 89
+ 3198 606
s 10920
+ 10921 1
* 1148 17
+ 10923 142
= 10922 10924
imp 10925 89
all 10926
imp 10927 89
+ 10924 1
= 10929 5
imp 10930 89
all 10931
imp 10932 89
= 10922 5
imp 10934 89
all 10935
imp 10936 89
imp 10933 10937
imp 10928 10938
* 1786 142
+ 10940 881
s 10941
+ 10942 1
= 10943 17
imp 10944 89
all 10945
imp 10946 89
= 10943 5
imp 10948 89
all 10949
imp 10950 89
imp 123 10951
imp 10947 10952
all 10953
s 933
spec 140 10955 1617
spec 10954 936 10956
spec 10939 933 10957
+ 7599 927
+ 10959 1
= 10960 10729
imp 10961 89
all 10962
imp 10963 89
= 10905 10959
imp 10965 89
all 10966
imp 10967 89
+ 3198 1148
= 10922 10969
imp 10970 89
all 10971
imp 10972 89
+ 10969 1
= 10974 5
imp 10975 89
all 10976
imp 10977 89
imp 10978 10937
imp 10973 10979
+ 932 312
spec 10954 10981 10956
spec 10980 936 10982
+ 7599 312
+ 10984 1
= 10985 10959
imp 10986 89
all 10987
imp 10988 89
= 10905 10984
imp 10990 89
all 10991
imp 10992 89
+ 3198 927
= 10922 10994
imp 10995 89
all 10996
imp 10997 89
+ 10994 1
= 10999 5
imp 11000 89
all 11001
imp 11002 89
imp 11003 10937
imp 10998 11004
+ 932 428
spec 10954 11006 10956
spec 11005 10981 11007
= 10955 11006
= 10904 1
imp 11010 10937
spec 125 10955 1617
spec 11011 11006 11012
= 1 10984
addS 932 127
law 11015
refl 11006
law 11017
subst 11014 11006 10955 11016 11018
mp 11009 11013 11019
mp 10993 11008 11020
+ 7599 1
= 11022 7599
imp 11023 89
all 11024
imp 11025 89
+ 3198 1
= 11027 3198
imp 11028 89
all 11029
imp 11030 89
+ 3198 5
= 10999 11032
imp 11033 89
all 11034
imp 11035 89
imp 2221 11036
imp 11031 11037
+ 10940 1
= 11039 10940
imp 11040 89
all 11041
imp 11042 89
+ 10940 17
+ 11044 1
+ 10940 5
= 11045 11046
imp 11047 89
all 11048
imp 11049 89
imp 123 11050
imp 11043 11051
all 11052
+ 8965 1
= 11054 127
imp 11055 89
all 11056
imp 11057 89
+ 8965 17
+ 11059 1
= 11060 150
imp 11061 89
all 11062
imp 11063 89
imp 123 11064
imp 11058 11065
all 11066
all 11067
spec 159 932 1617
spec 11068 932 11069
spec 11053 428 11070
spec 11038 312 11071
spec 107 932 1617
mp 11026 11072 11073
mp 931 11074 1617
mp 10989 11021 11075
mp 10968 10983 11076
+ 1289 1
= 11078 10729
imp 11079 89
all 11080
imp 11081 89
= 10960 1289
imp 11083 89
all 11084
imp 11085 89
= 10974 10923
imp 11087 89
all 11088
imp 11089 89
+ 10923 1
= 11091 5
imp 11092 89
all 11093
imp 11094 89
imp 11095 10978
imp 11090 11096
+ 10940 1786
+ 11098 1
= 11099 17
imp 11100 89
all 11101
imp 11102 89
= 11099 5
imp 11104 89
all 11105
imp 11106 89
imp 123 11107
imp 11103 11108
all 11109
spec 140 10981 1617
spec 11110 935 11111
spec 11097 936 11112
* 927 183
+ 11114 1
= 11115 1289
imp 11116 89
all 11117
imp 11118 89
= 10960 11114
imp 11120 89
all 11121
imp 11122 89
* 1148 428
= 10974 11124
imp 11125 89
all 11126
imp 11127 89
+ 11124 1
= 11129 5
imp 11130 89
all 11131
imp 11132 89
imp 11133 10978
imp 11128 11134
* 312 6
spec 11110 11136 11111
spec 11135 935 11137
= 10981 11136
= 10959 1
imp 11140 10978
spec 125 10981 1617
spec 11141 11136 11142
= 1 11114
mulS 312 5
law 11145
refl 11136
law 11147
subst 11144 11136 10981 11146 11148
mp 11139 11143 11149
mp 11123 11138 11150
= 11129 1442
imp 11152 89
all 11153
imp 11154 89
imp 7791 11155
imp 7957 11156
= 3591 1786
imp 11158 89
all 11159
imp 11160 89
* 1786 17
+ 11162 1
= 11163 5546
imp 11164 89
all 11165
imp 11166 89
imp 123 11167
imp 11161 11168
all 11169
= 8864 127
imp 11171 89
all 11172
imp 11173 89
* 1869 17
+ 11175 1
= 11176 163
imp 11177 89
all 11178
imp 11179 89
imp 123 11180
imp 11174 11181
all 11182
all 11183
spec 172 312 1617
spec 11184 312 11185
spec 11170 6 11186
spec 11157 1 11187
mp 7953 11188 7988
mp 201 11189 1617
mp 11119 11151 11190
mp 11086 11113 11191
= 936 936
spec 11080 17 1617
mp 11193 11194 10843
intro 11195
mp 11082 11192 11196
mp 10964 11077 11197
mp 10919 10958 11198
= 936 933
= 10729 1
imp 11201 10933
spec 125 936 1617
spec 11202 933 11203
= 1 10714
refl 933
law 11206
subst 11205 933 606 1617 11207
subst 11201 606 933 11208 1617
mp 11200 11204 11209
mp 10915 11199 11210
mp 10909 10910 11211
intro 11212
imp 219 89
spec 393 1 1617
spec 392 5 11215
mp 11214 11216 1617
mp 201 11213 11217
intro 11218
dne 11219
intro 11220
intro 11221
intro 11222
gen 11223
gen 11224
gen 11225
gen 11226
gen 11227
gen 11228
mp 946 10903 11229
intro 11230
+ 5 597
= 11232 142
spec 10098 597 1617
* 5 797
+ 17 11235
= 11236 1
spec 1733 597 1734
subst 11237 598 142 10674 11238
mp 11233 11234 11239
intro 11240
mp 10100 1617 11241
intro 11242
gen 11243
mp 601 10667 11244
intro 11245
dne 11246
intro 11247
gen 11248
gen 11249
gen 11250
gen 11251
mp 926 11231 11252
intro 11253
= 7 142
imp 11255 89
all 11256
imp 11257 89
* 6 606
s 11259
* 11260 1
* 9951 17
s 11262
= 11261 11263
imp 11264 89
all 11265
imp 11266 89
imp 11258 11267
all 11268
imp 11269 89
all 11270
imp 219 749
imp 284 11272
all 11273
* 6 881
s 11275
* 11276 1
* 8572 17
s 11278
= 11277 11279
imp 11280 89
all 11281
imp 11282 89
imp 342 11283
all 11284
imp 11285 89
all 11286
imp 11287 89
imp 11274 11288
imp 741 11289
spec 811 17 1617
spec 11290 5 11291
mp 862 11292 1617
mp 869 11293 1617
+ 9956 127
= 5 11295
imp 11296 89
all 11297
imp 11298 89
imp 11299 89
imp 10530 11300
imp 11301 89
imp 1062 9597
imp 1046 11303
all 11304
all 11305
imp 11306 89
imp 11302 11307
imp 11308 89
imp 11309 89
all 11310
imp 11311 89
s 10669
* 796 606
+ 11314 17
* 11313 11315
+ 606 11316
= 11317 831
imp 11318 89
all 11319
imp 11320 89
imp 11321 89
imp 829 11322
imp 11323 89
* 2339 127
s 11325
* 2338 888
+ 11327 142
* 11326 11328
+ 888 11329
= 11330 890
imp 11331 89
all 11332
imp 11333 89
imp 11334 89
imp 887 11335
imp 11336 89
imp 897 11337
imp 880 11338
all 11339
all 11340
imp 11341 89
imp 11324 11342
imp 11343 89
s 700
* 591 142
+ 11346 5
* 11345 11347
+ 142 11348
spec 11310 11349 1617
= 25 796
imp 11351 89
all 11352
imp 11353 89
imp 136 8795
spec 190 5 1617
spec 11355 591 11356
= 143 796
imp 11358 89
all 11359
imp 11360 89
= 25 142
imp 11362 89
all 11363
imp 11364 89
= 128 606
imp 11366 89
all 11367
imp 11368 89
imp 2207 136
imp 11369 11370
= 143 17
imp 11372 89
all 11373
imp 11374 89
imp 123 999
imp 11375 11376
all 11377
spec 140 5 1617
spec 11378 127 11379
spec 11371 591 11380
mp 11365 11381 1617
+ 3520 1
= 11383 796
imp 11384 89
all 11385
imp 11386 89
= 143 3520
imp 11388 89
all 11389
imp 11390 89
= 2203 3522
imp 11392 89
all 11393
imp 11394 89
+ 3522 1
= 11396 5
imp 11397 89
all 11398
imp 11399 89
imp 11400 2207
imp 11395 11401
spec 2283 2292 2285
spec 11402 591 11403
= 127 2292
spec 5111 2292 5112
= 1 3520
spec 56 127 1617
refl 2292
law 11409
subst 11407 2292 127 11408 11410
mp 11405 11406 11411
mp 11391 11404 11412
= 143 142
imp 11414 89
all 11415
imp 11416 89
= 280 428
imp 11418 89
all 11419
imp 11420 89
= 280 312
imp 11422 89
all 11423
imp 11424 89
= 11396 932
imp 11426 89
all 11427
imp 11428 89
imp 2207 11429
imp 11425 11430
+ 7685 1
= 11432 1289
imp 11433 89
all 11434
imp 11435 89
imp 123 11436
imp 2028 11437
all 11438
= 11432 163
imp 11440 89
all 11441
imp 11442 89
imp 123 11443
imp 862 11444
all 11445
all 11446
spec 172 51 1617
spec 11447 183 11448
spec 11439 127 11449
spec 11431 127 11450
spec 646 17 1617
mp 11421 11451 11452
spec 107 127 1617
mp 11417 11453 11454
mp 11387 11413 11455
mp 11361 11382 11456
mp 11354 11357 11457
mp 829 1617 11458
* 1 11347
+ 11460 142
* 11461 592
+ 11462 5
= 11349 11463
spec 11319 11461 1617
s 839
* 11466 11315
+ 606 11467
* 1 11315
+ 11469 606
* 11470 797
+ 11471 17
= 11468 11472
s 10531
* 9950 881
+ 11475 5
* 11474 11476
+ 881 11477
* 1 11476
+ 11479 881
* 11480 9951
+ 11481 5
= 11478 11482
all 11483
s 10554
* 2338 17
+ 11486 5
* 11485 11487
+ 17 11488
* 1 11487
+ 11490 17
* 11491 2339
+ 11492 5
= 11489 11493
all 11494
all 11495
spec 824 591 1617
spec 11496 142 11497
spec 11484 5 11498
spec 11473 1 11499
mp 11464 11465 11500
intro 11501
mp 11321 11459 11502
intro 11503
mp 11324 1617 11504
= 10609 11329
imp 11506 89
all 11507
imp 11508 89
* 9127 1
= 11510 5
imp 11511 89
all 11512
imp 11513 89
+ 1053 5
= 11515 9164
imp 11516 89
all 11517
imp 11518 89
imp 11519 89
imp 9163 11520
imp 11521 89
imp 11514 11522
imp 9171 11523
+ 11475 127
* 11263 11525
= 184 9173
imp 11527 89
all 11528
imp 11529 89
+ 9178 17
= 1086 11531
imp 11532 89
all 11533
imp 11534 89
imp 11535 89
imp 11530 11536
imp 11537 89
* 9173 1
= 11539 5
imp 11540 89
all 11541
imp 11542 89
+ 1086 5
= 11544 11531
imp 11545 89
all 11546
imp 11547 89
imp 11548 89
imp 11530 11549
imp 11550 89
imp 11543 11551
imp 11538 11552
all 11553
= 184 9718
imp 11555 89
all 11556
imp 11557 89
+ 9723 17
= 1859 11559
imp 11560 89
all 11561
imp 11562 89
imp 11563 89
imp 11558 11564
imp 11565 89
* 9718 1
= 11567 5
imp 11568 89
all 11569
imp 11570 89
+ 1859 5
= 11572 11559
imp 11573 89
all 11574
imp 11575 89
imp 11576 89
imp 11558 11577
imp 11578 89
imp 11571 11579
imp 11566 11580
all 11581
all 11582
= 1931 831
imp 11584 89
all 11585
imp 11586 89
imp 11587 89
imp 829 11588
imp 11589 89
+ 1931 5
= 11591 831
imp 11592 89
all 11593
imp 11594 89
imp 11595 89
imp 829 11596
imp 11597 89
imp 843 11598
imp 11590 11599
all 11600
all 11601
all 11602
spec 857 881 1617
spec 11603 606 11604
spec 11583 5 11605
spec 11554 1 11606
spec 11524 11526 11607
mp 897 11608 1617
= 10609 11326
imp 11610 89
all 11611
imp 11612 89
* 1148 888
s 11614
* 11615 142
s 11616
= 11510 11617
imp 11618 89
all 11619
imp 11620 89
* 11617 5
= 11510 11622
imp 11623 89
all 11624
imp 11625 89
imp 11621 11626
= 11539 17
imp 11628 89
all 11629
imp 11630 89
= 11539 69
imp 11632 89
all 11633
imp 11634 89
imp 11631 11635
all 11636
spec 662 11260 1617
spec 11637 11263 11638
spec 11627 11525 11639
= 7 881
imp 11641 89
all 11642
imp 11643 89
* 6 888
s 11645
* 11646 1
= 11647 11617
imp 11648 89
all 11649
imp 11650 89
imp 11644 11651
spec 11652 5 1617
mp 880 11653 1617
mp 11613 11640 11654
mp 11509 11609 11655
intro 11656
intro 11657
gen 11658
gen 11659
mp 11341 11505 11660
intro 11661
mp 11344 11350 11662
intro 11663
mp 11312 1617 11664
intro 11665
gen 11666
mp 11271 11294 11667
intro 11668
dne 11669
intro 11670
intro 11671
intro 11672
gen 11673
gen 11674
gen 11675
gen 11676
mp 921 11254 11677
intro 11678
mp 829 1617 1617
intro 11680
intro 11681
mp 837 1617 11682
intro 11683
dne 11684
mp 829 1617 11685
mp 835 1617 1617
intro 11687
intro 11688
mp 837 1617 11689
intro 11690
dne 11691
+ 881 17
= 11693 11295
imp 11694 89
all 11695
imp 11696 89
= 10531 17
imp 11698 89
all 11699
+ 888 127
+ 2344 142
= 11701 11702
imp 11703 89
all 11704
imp 11705 89
* 8 9951
+ 11707 127
= 11693 11708
spec 11704 8 1617
* 18 2339
+ 11711 142
= 2232 11712
* 5 9951
+ 11714 127
= 1 888
refl 881
law 11717
subst 11716 881 11715 1617 11718
* 17 2339
+ 11720 142
+ 11721 1
= 11722 11712
* 2339 5
= 1 11724
refl 10531
law 11726
subst 11725 10531 17 1617 11727
subst 4394 17 10531 11728 4982
+ 11721 11724
= 11730 1
* 142 606
* 1 11732
* 5 11732
+ 607 127
+ 11734 11735
+ 5 11736
+ 3540 11737
+ 11733 11738
+ 1 11739
= 1 11712
= 11712 1
+ 11734 607
+ 5 11743
+ 3540 11744
+ 11733 11745
+ 1 11746
+ 11747 127
* 606 881
* 5 11749
* 17 11749
+ 11751 7476
+ 17 11752
+ 1196 11753
+ 11750 11754
+ 5 11755
+ 11756 142
= 11757 1
+ 11746 127
+ 1 11759
+ 11755 142
+ 5 11761
= 11762 8
= 11761 1
+ 11745 127
+ 11733 11765
+ 11754 142
+ 11750 11767
+ 11750 1
= 11768 11769
= 11767 1
+ 11744 127
+ 3540 11772
+ 11753 142
+ 1196 11774
+ 1196 1
= 11775 11776
= 11774 1
+ 11743 127
+ 5 11779
+ 11752 142
+ 17 11781
= 11782 25
+ 11752 1
+ 7476 1
+ 11751 11785
= 11784 11786
* 881 888
* 127 11788
+ 11789 5
+ 11790 1
+ 11789 8
= 11791 11792
all 11793
spec 23 11734 1617
spec 11794 607 11795
spec 11787 127 11796
refl 11780
law 11798
subst 11783 11779 11736 11797 11799
+ 11753 1
+ 17 11784
= 11801 11802
+ 127 8
= 174 11804
all 11805
spec 23 5 1617
spec 11806 11743 11807
spec 11803 127 11808
subst 11778 11780 11737 11800 11809
refl 11773
law 11811
subst 11777 11772 11737 11810 11812
+ 11754 1
+ 1196 11801
= 11814 11815
* 17 888
+ 11817 5
+ 11818 1
+ 11817 8
= 11819 11820
all 11821
spec 23 3540 1617
spec 11822 11744 11823
spec 11816 127 11824
subst 11771 11773 11738 11813 11825
refl 11766
law 11827
subst 11770 11765 11738 11826 11828
+ 11755 1
+ 11750 11814
= 11830 11831
* 17 11788
+ 11833 5
+ 11834 1
+ 11833 8
= 11835 11836
all 11837
spec 23 11733 1617
spec 11838 11745 11839
spec 11832 127 11840
subst 11764 11766 11739 11829 11841
refl 11760
law 11843
subst 11763 11759 11739 11842 11844
+ 11756 1
+ 5 11830
= 11846 11847
spec 23 1 1617
spec 22 11746 11849
spec 11848 127 11850
subst 11758 11760 11740 11845 11851
= 11712 5074
= 11711 1
+ 11732 606
+ 51 11855
* 13 11856
+ 5 17
+ 11749 881
+ 51 11859
* 11858 11860
= 11861 1
+ 11733 3540
+ 1 11863
+ 11864 11744
+ 11750 1196
+ 5 11866
+ 11867 11753
= 11868 1
+ 11863 11744
+ 1 11870
+ 11866 11753
+ 5 11872
= 11873 8
+ 11866 1
+ 11750 11776
= 11875 11876
spec 11838 3540 11839
spec 11877 11744 11878
refl 11871
law 11880
subst 11874 11870 11746 11879 11881
+ 11867 1
+ 5 11875
= 11883 11884
spec 22 11863 11849
spec 11885 11744 11886
subst 11869 11871 11747 11882 11887
* 1 11856
* 5 11856
+ 11889 11890
* 5 11860
* 17 11860
+ 11892 11893
= 11894 1
+ 11864 11890
+ 11867 11893
= 11897 11883
= 11893 1
* 5 51
* 5 11855
+ 11900 11901
* 17 51
* 17 11859
+ 11903 11904
= 11905 1
+ 5 11901
+ 17 11904
= 11908 25
+ 11749 1
* 17 11910
+ 11751 70
= 11911 11912
* 127 8
+ 163 364
= 11914 11915
all 11916
spec 74 5 1617
spec 11917 11732 11918
spec 11913 606 11919
refl 11907
law 11921
subst 11909 11901 11743 11920 11922
+ 1 11904
= 11905 11924
refl 11902
law 11926
subst 11925 11900 5 6652 11927
subst 11906 11907 11744 11923 11928
* 17 280
+ 11903 70
= 11930 11931
spec 11917 51 11918
spec 11932 11855 11933
subst 11899 11902 11744 11929 11934
refl 11896
law 11936
subst 11898 11890 11744 11935 11937
+ 1 11893
= 11894 11939
= 11892 1
* 1 11855
+ 52 11942
* 5 11859
+ 11900 11944
= 11945 1
+ 1 11942
+ 5 11944
= 11948 8
* 5 11910
+ 11750 59
= 11950 11951
spec 74 1 1617
spec 73 11732 11953
spec 11952 606 11954
refl 11947
law 11956
subst 11949 11942 11863 11955 11957
+ 1 11944
= 11945 11959
spec 53 1 1617
refl 11943
law 11962
subst 11960 52 1 11961 11963
subst 11946 11947 11864 11958 11964
* 5 280
+ 11900 59
= 11966 11967
spec 73 51 11953
spec 11968 11855 11969
subst 11941 11943 11864 11965 11970
refl 11891
law 11972
subst 11940 11889 11864 11971 11973
subst 11895 11896 11865 11938 11974
* 11858 1
+ 59 70
= 11976 11977
spec 80 1 1617
spec 79 5 11979
spec 11978 11856 11980
subst 11862 11891 11865 11975 11981
subst 11862 11865 11747 11888 11982
* 13 9951
* 11858 2339
= 11985 11976
= 2339 1
+ 11855 51
+ 11859 51
= 11989 1
+ 51 606
+ 11732 11991
+ 11749 280
+ 51 11910
= 11993 11994
+ 11788 8
+ 11788 1
+ 5 11997
= 11996 11998
all 11999
spec 34 11732 1617
spec 12000 51 12001
spec 11995 606 12002
+ 11732 6968
+ 881 51
+ 11749 12005
= 12006 11910
+ 1 881
= 2272 12008
spec 15 606 1617
spec 12009 51 12010
refl 12004
law 12012
subst 12007 6968 11991 12011 12013
+ 11859 1
+ 11749 2272
= 12015 12016
+ 11788 5
+ 12018 1
= 12019 11996
all 12020
spec 23 11732 1617
spec 12021 606 12022
spec 12017 51 12023
subst 11990 12004 11992 12014 12024
subst 11990 11992 11856 12003 12025
s 11855
= 1 11989
+ 11855 0
s 12029
+ 11859 0
s 12031
= 12032 208
add0 11855
law 12034
refl 12030
law 12036
subst 12033 12029 11855 12035 12037
addS 11855 0
law 12039
subst 11990 12030 12027 12038 12040
refl 11988
law 12042
subst 12028 11988 12027 12041 12043
= 2339 208
= 2338 1
* 6954 606
* 11991 881
= 12048 1
+ 606 11732
spec 12009 11732 12010
+ 3522 11732
* 51 881
+ 12053 11749
+ 1 11749
= 12054 12055
spec 56 606 1617
refl 12052
law 12058
subst 12056 3522 606 12057 12059
* 11991 1
+ 55 3569
= 12061 12062
spec 2162 142 2163
spec 12063 606 12064
subst 12049 12052 12050 12060 12065
subst 12049 12050 11855 12051 12066
= 2338 6721
= 927 1
= 1 6968
= 6968 1
+ 142 0
s 12072
= 6563 208
add0 142
law 12075
refl 12073
law 12077
subst 12074 12072 142 12076 12078
addS 142 0
law 12080
subst 12071 12073 312 12079 12081
refl 6966
law 12083
subst 12070 6966 312 12082 12084
subst 12069 6966 6954 6971 12085
refl 9950
law 12087
subst 12068 312 6954 12086 12088
subst 12046 12047 11855 12067 12089
refl 9951
law 12091
subst 12045 9950 11855 12090 12092
subst 11987 12027 11988 12044 12093
subst 11987 11988 11856 12026 12094
refl 11984
law 12096
subst 11986 9951 11856 12095 12097
= 11711 2344
spec 1733 1 1734
refl 11707
law 12101
subst 12099 8 13 12100 12102
subst 11854 11984 11857 12098 12103
subst 11854 11857 11747 11983 12104
refl 11708
law 12106
subst 11853 11707 11747 12105 12107
subst 11742 11748 11740 11852 12108
subst 11741 11708 11740 12109 12107
+ 11737 11864
+ 7476 142
+ 11751 12112
+ 17 12113
+ 12114 11867
= 12115 1
+ 3540 11736
+ 11733 12117
+ 1 12118
+ 5 12119
+ 1196 12113
+ 11750 12121
+ 5 12122
+ 17 12123
= 12124 1
+ 5 12118
+ 1 12126
+ 17 12122
+ 5 12128
= 12129 8
= 12128 1
+ 5 12117
+ 11733 12132
+ 17 12121
+ 11750 12134
= 12135 11769
+ 17 11776
+ 1196 25
= 12137 12138
+ 5 128
= 11804 12140
all 12141
spec 34 5 1617
spec 12142 3540 12143
spec 12139 11736 12144
refl 12133
law 12146
subst 12136 12132 11738 12145 12147
+ 17 11769
+ 11750 25
= 12149 12150
spec 12142 11733 12143
spec 12151 12117 12152
subst 12131 12133 11739 12148 12153
refl 12127
law 12155
subst 12130 12126 11739 12154 12156
spec 12142 1 12143
spec 32 12118 12158
subst 12125 12127 11740 12157 12159
+ 11736 11864
+ 5 12161
+ 12113 11867
+ 17 12163
= 12164 25
= 12163 1
+ 3540 11735
+ 11733 12167
+ 1 12168
+ 11734 12169
+ 1196 12112
+ 11750 12171
+ 5 12172
+ 11751 12173
= 12174 1
+ 11734 12168
+ 1 12176
+ 11751 12172
+ 5 12178
= 12179 8
= 12178 1
+ 11734 12167
+ 11733 12182
+ 11751 12171
+ 11750 12184
= 12185 11769
+ 11751 11776
+ 11751 1
+ 1196 12188
= 12187 12189
+ 11789 1
+ 5 12191
= 11792 12192
all 12193
spec 34 11734 1617
spec 12194 3540 12195
spec 12190 11735 12196
refl 12183
law 12198
subst 12186 12182 12117 12197 12199
+ 11751 11769
+ 11750 12188
= 12201 12202
spec 12194 11733 12195
spec 12203 12167 12204
subst 12181 12183 12118 12200 12205
refl 12177
law 12207
subst 12180 12176 12118 12206 12208
+ 11751 8
+ 5 12188
= 12210 12211
spec 12194 1 12195
spec 12212 12168 12213
subst 12175 12177 12119 12209 12214
+ 11735 11864
+ 11734 12216
+ 12112 11867
+ 11751 12218
= 12219 12188
= 12218 1
+ 3540 127
+ 11733 12222
+ 1 12223
+ 607 12224
+ 1196 142
+ 11750 12226
+ 5 12227
+ 7476 12228
= 12229 1
+ 607 12223
+ 1 12231
+ 7476 12227
+ 5 12233
= 12234 8
= 12233 1
+ 607 12222
+ 11733 12237
+ 7476 12226
+ 11750 12239
= 12240 11769
+ 7476 11776
+ 1196 11785
= 12242 12243
+ 8228 8
+ 8228 1
+ 5 12246
= 12245 12247
all 12248
spec 34 607 1617
spec 12249 3540 12250
spec 12244 127 12251
refl 12238
law 12253
subst 12241 12237 12167 12252 12254
+ 7476 11769
+ 11750 11785
= 12256 12257
spec 12249 11733 12250
spec 12258 12222 12259
subst 12236 12238 12168 12255 12260
refl 12232
law 12262
subst 12235 12231 12168 12261 12263
+ 7476 8
+ 5 11785
= 12265 12266
spec 12249 1 12250
spec 12267 12223 12268
subst 12230 12232 12169 12264 12269
+ 127 11864
+ 607 12271
+ 142 11867
+ 7476 12273
= 12274 11785
= 12273 1
+ 127 11863
+ 1 12277
+ 142 11866
+ 5 12279
= 12280 8
= 12279 1
+ 127 3540
+ 11733 12283
+ 142 1196
+ 11750 12285
= 12286 11769
spec 5075 3540 5076
refl 12284
law 12289
subst 12287 12283 12222 12288 12290
+ 142 11769
+ 11750 143
= 12292 12293
+ 606 8
+ 5 2203
= 12295 12296
all 12297
spec 34 127 1617
spec 12298 11733 12299
spec 12294 3540 12300
subst 12282 12284 12223 12291 12301
refl 12278
law 12303
subst 12281 12277 12223 12302 12304
spec 12298 1 12299
spec 6961 11863 12306
subst 12276 12278 12224 12305 12307
refl 12272
law 12309
subst 12275 12271 12224 12308 12310
+ 12112 1
+ 7476 143
= 12312 12313
+ 8228 5
+ 12315 1
= 12316 12245
all 12317
spec 23 607 1617
spec 12318 127 12319
spec 12314 11864 12320
subst 12221 12272 12225 12311 12321
subst 12221 12225 12169 12270 12322
refl 12217
law 12324
subst 12220 12216 12169 12323 12325
+ 12113 1
+ 11751 12312
= 12327 12328
spec 11794 11735 11795
spec 12329 11864 12330
subst 12166 12217 12170 12326 12331
subst 12166 12170 12119 12215 12332
refl 12162
law 12334
subst 12165 12161 12119 12333 12335
+ 12114 1
+ 17 12327
= 12337 12338
spec 11806 11736 11807
spec 12339 11864 12340
subst 12116 12162 12120 12336 12341
subst 12116 12120 11740 12160 12342
+ 11737 10531
+ 12114 11724
= 12345 12337
= 11724 1
* 11856 1
* 11860 5
= 12349 1
* 11855 1
+ 55 12351
* 11859 5
+ 572 12353
= 12354 1
+ 1 12351
+ 5 12353
= 12357 8
= 12353 1
* 11732 1
+ 12360 3569
* 11749 5
+ 12362 3573
= 12363 1
+ 11733 3569
+ 11750 3573
= 12366 11769
= 3574 6721
spec 66 606 1617
spec 12368 1 12369
refl 12365
law 12371
subst 12367 3569 3540 12370 12372
= 12363 5274
= 12362 1
* 142 3540
* 606 1196
= 12377 1
* 5904 606
* 607 1
* 5 3569
= 12380 12381
spec 85 142 6852
spec 12382 606 12383
* 4570 606
* 5126 881
= 12386 6721
= 3569 3540
spec 66 142 1617
spec 12388 1 12389
refl 12385
law 12391
subst 12387 4570 5904 12390 12392
= 1 12386
* 3573 1
* 881 59
= 12395 12396
all 12397
spec 86 142 1617
spec 12398 1 12399
spec 6868 606 12400
subst 12394 12385 12376 12401 12392
subst 12378 12385 12379 12393 12402
subst 12378 12379 11733 12384 12403
* 142 3569
* 606 3573
= 12406 3569
refl 12405
law 12408
subst 12407 3569 3540 12370 12409
* 11749 1
* 606 3574
= 12411 12412
spec 12398 606 12399
spec 12413 1 12414
subst 12375 12405 12376 12410 12415
subst 12375 12376 11733 12404 12416
refl 12361
law 12418
subst 12374 12360 11733 12417 12419
subst 12364 12365 11863 12373 12420
* 11859 1
+ 12411 3574
= 12422 12423
* 12018 1
* 11788 1
+ 12426 59
= 12425 12427
all 12428
spec 80 11732 1617
spec 12429 606 12430
spec 12424 1 12431
subst 12359 12361 11863 12421 12432
refl 12356
law 12434
subst 12358 12351 11863 12433 12435
+ 1 12353
= 12354 12437
refl 12352
law 12439
subst 12438 55 1 5485 12440
subst 12355 12356 11864 12436 12441
* 11860 1
+ 55 12422
= 12443 12444
spec 2162 11855 2163
spec 12445 1 12446
subst 12350 12352 11864 12442 12447
= 11724 64
subst 12449 9951 11856 12095 11727
subst 12347 12348 11864 12448 12450
refl 12344
law 12452
subst 12346 10531 11864 12451 12453
+ 1 11724
= 11730 12455
= 11721 1
= 11721 5074
= 11720 1
= 11720 70
refl 11714
law 12461
subst 12460 9951 11856 12095 12462
subst 12459 11890 11744 11935 12463
refl 11715
law 12465
subst 12458 11714 11744 12464 12466
subst 12457 11772 11737 11810 12467
+ 11715 10531
refl 12469
law 12470
subst 12456 11715 11737 12468 12471
subst 11731 12344 12111 12454 12472
subst 11731 12111 11740 12343 12473
subst 11731 11740 11708 12110 12474
subst 11723 10531 17 11729 12475
subst 11713 11715 881 11719 12476
mp 11709 11710 12477
intro 12478
mp 11706 1617 12479
intro 12480
gen 12481
mp 11700 1617 12482
intro 12483
dne 12484
mp 11697 1617 12485
intro 12486
gen 12487
mp 834 11692 12488
intro 12489
dne 12490
mp 848 11686 12491
intro 12492
intro 12493
intro 12494
gen 12495
gen 12496
gen 12497
gen 12498
gen 12499
mp 858 11679 12500
intro 12501
+ 6559 17
* 1029 12503
+ 127 12504
= 12505 1
* 5 127
* 1 12507
* 17 127
* 1 12509
* 17 1551
* 1 12511
+ 17 12509
+ 5 12513
+ 12512 12514
+ 12510 12515
+ 12508 12516
+ 64 12517
* 5 12503
+ 12519 127
* 12520 312
+ 12521 17
= 1 12522
= 12522 1
+ 12512 12513
+ 12510 12525
+ 12508 12526
+ 64 12527
+ 12528 5
* 5 17
* 5 8367
* 5 5449
* 142 142
* 127 12533
* 5 12534
+ 127 5449
+ 12535 12536
+ 12532 12537
+ 12531 12538
+ 12530 12539
+ 12540 17
= 12541 1
+ 12527 5
+ 64 12543
+ 12539 17
+ 12530 12545
+ 12530 1
= 12546 12547
= 12545 1
+ 12526 5
+ 12508 12550
+ 12538 17
+ 12531 12552
+ 12531 1
= 12553 12554
= 12552 1
+ 12525 5
+ 12510 12557
+ 12537 17
+ 12532 12559
+ 12532 1
= 12560 12561
= 12559 1
+ 12513 5
+ 12512 12564
+ 12536 17
+ 12535 12566
+ 12535 1
= 12567 12568
= 12566 1
+ 5 12509
+ 17 12571
+ 127 25
+ 17 128
= 12573 12574
spec 6962 5 6963
spec 12575 12509 12576
+ 12509 5
+ 17 12578
+ 5449 17
+ 127 12580
= 12581 128
+ 5449 1
+ 1 5449
= 12583 12584
spec 15 12509 1617
spec 12585 5 12586
refl 12579
law 12588
subst 12582 12578 12571 12587 12589
+ 12536 1
+ 127 12583
= 12591 12592
spec 6979 12509 6980
spec 12593 5 12594
subst 12570 12579 12572 12590 12595
subst 12570 12572 12514 12577 12596
refl 12565
law 12598
subst 12569 12564 12514 12597 12599
+ 12537 1
+ 12535 12591
= 12601 12602
* 606 606
* 142 12604
* 17 12605
+ 12606 5
+ 12607 1
+ 12606 8
= 12608 12609
all 12610
spec 23 12512 1617
spec 12611 12513 12612
spec 12603 5 12613
subst 12563 12565 12515 12600 12614
refl 12558
law 12616
subst 12562 12557 12515 12615 12617
+ 12538 1
+ 12532 12601
= 12619 12620
* 17 11732
+ 12622 5
+ 12623 1
+ 12622 8
= 12624 12625
all 12626
spec 23 12510 1617
spec 12627 12525 12628
spec 12621 5 12629
subst 12556 12558 12516 12618 12630
refl 12551
law 12632
subst 12555 12550 12516 12631 12633
+ 12539 1
+ 12531 12619
= 12635 12636
* 17 1156
+ 12638 5
+ 12639 1
+ 12638 8
= 12640 12641
all 12642
spec 23 12508 1617
spec 12643 12526 12644
spec 12637 5 12645
subst 12549 12551 12517 12634 12646
refl 12544
law 12648
subst 12548 12543 12517 12647 12649
+ 12540 1
+ 12530 12635
= 12651 12652
+ 12578 1
+ 12509 8
= 12654 12655
all 12656
spec 23 64 1617
spec 12657 12527 12658
spec 12653 5 12659
subst 12542 12544 12518 12650 12660
= 12522 42
= 12521 1
+ 12510 17
+ 64 12664
* 12665 6921
+ 12532 127
+ 12530 12667
* 12668 6954
= 12669 1
+ 64 12508
+ 12671 12526
+ 12530 12531
+ 12673 1
+ 12530 12554
= 12674 12675
spec 12657 12508 12658
spec 12676 12526 12677
* 64 6921
* 12664 6921
+ 12679 12680
* 12530 6954
* 12667 6954
+ 12682 12683
= 12684 1
+ 12671 12680
+ 12673 12683
= 12687 12674
= 12683 1
+ 12510 12512
+ 12690 12513
+ 12532 12535
+ 12692 1
+ 12532 12568
= 12693 12694
spec 12627 12512 12628
spec 12695 12513 12696
* 12510 6921
* 17 6921
+ 12698 12699
* 12532 6954
* 127 6954
+ 12701 12702
= 12703 1
+ 12690 12699
+ 12692 12702
= 12706 12693
= 12702 1
+ 11903 12509
* 127 51
+ 12710 5449
= 12711 12584
spec 53 17 1617
refl 12709
law 12714
subst 12712 11903 17 12713 12715
* 127 280
+ 12710 364
= 12717 12718
* 142 8
+ 5196 4570
= 12720 12721
all 12722
spec 74 17 1617
spec 12723 51 12724
spec 12719 127 12725
subst 12708 12709 12513 12716 12726
refl 12705
law 12728
subst 12707 12699 12513 12727 12729
+ 1 12702
= 12703 12731
= 12701 1
* 12510 51
* 12510 127
+ 12734 12735
* 12532 51
* 12532 142
+ 12737 12738
= 12739 1
+ 12510 12735
+ 12532 12738
= 12742 12561
= 12738 1
* 12509 127
* 1 12745
* 5449 142
* 5 12747
= 12748 59
* 5449 1
* 127 4570
= 12750 12751
all 6865
spec 86 17 1617
spec 12753 127 12754
spec 12752 127 12755
refl 12746
law 12757
subst 12749 12745 12511 12756 12758
* 12532 1
* 5 12750
= 12760 12761
spec 85 12509 6852
spec 12762 127 12763
subst 12744 12746 12512 12759 12764
refl 12741
law 12766
subst 12743 12735 12512 12765 12767
+ 1 12738
= 12739 12769
spec 53 12510 1617
refl 12736
law 12772
subst 12770 12734 12510 12771 12773
subst 12740 12741 12690 12768 12774
* 12532 280
+ 12737 12760
= 12776 12777
* 12622 8
* 12622 5
* 12622 1
+ 12780 12781
= 12779 12782
all 12783
spec 74 12510 1617
spec 12784 51 12785
spec 12778 127 12786
subst 12733 12736 12690 12775 12787
refl 12700
law 12789
subst 12732 12698 12690 12788 12790
subst 12704 12705 12691 12730 12791
* 12667 1
+ 12760 364
= 12793 12794
* 12623 1
+ 12781 59
= 12796 12797
all 12798
spec 80 12510 1617
spec 12799 17 12800
spec 12795 6921 12801
subst 12689 12700 12691 12792 12802
subst 12689 12691 12526 12697 12803
refl 12686
law 12805
subst 12688 12680 12526 12804 12806
+ 1 12683
= 12684 12808
= 12682 1
* 64 51
* 64 127
+ 12811 12812
* 12530 51
* 12530 142
+ 12814 12815
= 12816 1
+ 64 12812
+ 12530 12815
= 12819 12547
* 12530 1
* 5 70
= 12821 12822
spec 85 5 6852
spec 12823 127 12824
refl 12818
law 12826
subst 12820 12812 12508 12825 12827
+ 1 12815
= 12816 12829
spec 53 64 1617
refl 12813
law 12832
subst 12830 12811 64 12831 12833
subst 12817 12818 12671 12828 12834
* 12530 280
+ 12814 12821
= 12836 12837
* 12509 8
* 12509 5
* 12509 1
+ 12840 12841
= 12839 12842
all 12843
spec 74 64 1617
spec 12844 51 12845
spec 12838 127 12846
subst 12810 12813 12671 12835 12847
refl 12681
law 12849
subst 12809 12679 12671 12848 12850
subst 12685 12686 12672 12807 12851
* 12668 1
+ 12821 12793
= 12853 12854
* 12578 1
+ 12841 59
= 12856 12857
all 12858
spec 80 64 1617
spec 12859 12664 12860
spec 12855 6921 12861
subst 12670 12681 12672 12852 12862
subst 12670 12672 12528 12678 12863
* 12665 428
* 12668 312
= 12866 12853
= 312 1
spec 5075 51 5076
= 1 6966
= 6966 1
= 12073 208
add0 127
law 12873
refl 2241
law 12875
subst 12872 2240 127 12874 12876
addS 127 0
law 12878
subst 12871 2241 428 12877 12879
refl 2230
law 12881
subst 12870 2230 428 12880 12882
subst 12868 2230 6921 12869 12883
refl 12865
law 12885
subst 12867 428 6921 12884 12886
* 1 312
= 12521 12888
= 12520 1
+ 64 12510
+ 12891 17
+ 12530 12532
+ 12893 1
+ 12530 12561
= 12894 12895
spec 12657 12510 12658
spec 12896 17 12897
= 12520 2232
= 12519 1
* 1 12571
* 5 25
+ 12530 59
= 12902 12903
spec 73 5 11953
spec 12904 12509 12905
= 12519 59
= 12503 1
= 12503 42
spec 6856 17 6857
refl 814
law 12911
subst 12909 730 12509 12910 12912
subst 12908 12578 12571 12587 12913
refl 817
law 12915
subst 12907 814 12571 12914 12916
subst 12900 12901 12891 12906 12917
refl 818
law 12919
subst 12899 817 12891 12918 12920
subst 12890 12892 12665 12898 12921
refl 819
law 12923
subst 12889 818 12665 12922 12924
subst 12663 12865 12666 12887 12925
subst 12663 12666 12528 12864 12926
refl 820
law 12928
subst 12662 819 12528 12927 12929
subst 12524 12529 12518 12661 12930
subst 12523 820 12518 12931 12929
+ 12512 12571
+ 12510 12933
+ 12508 12934
+ 64 12935
+ 17 12936
+ 17 5449
+ 12535 12938
+ 12532 12939
+ 12531 12940
+ 12530 12941
+ 127 12942
= 12943 1
+ 17 12935
+ 64 12945
+ 127 12941
+ 12530 12947
= 12948 12547
= 12947 1
+ 17 12934
+ 12508 12951
+ 127 12940
+ 12531 12953
= 12954 12554
= 12953 1
+ 17 12933
+ 12510 12957
+ 127 12939
+ 12532 12959
= 12960 12561
= 12959 1
+ 12512 12572
+ 127 12938
+ 12535 12964
= 12965 12568
refl 12963
law 12967
subst 12966 12572 12514 12577 12968
+ 127 12568
+ 12535 128
= 12970 12971
spec 6962 12512 6963
spec 12972 12571 12973
subst 12962 12963 12515 12969 12974
refl 12958
law 12976
subst 12961 12957 12515 12975 12977
+ 127 12561
+ 12532 128
= 12979 12980
spec 6962 12510 6963
spec 12981 12933 12982
subst 12956 12958 12516 12978 12983
refl 12952
law 12985
subst 12955 12951 12516 12984 12986
+ 127 12554
+ 12531 128
= 12988 12989
spec 6962 12508 6963
spec 12990 12934 12991
subst 12950 12952 12517 12987 12992
refl 12946
law 12994
subst 12949 12945 12517 12993 12995
+ 127 12547
+ 12530 128
= 12997 12998
spec 6962 64 6963
spec 12999 12935 13000
subst 12944 12946 12518 12996 13001
= 12505 128
= 12504 1
+ 1 1316
+ 51 13005
* 13006 12571
+ 5 6848
+ 51 13008
* 13009 12938
= 13010 1
+ 12508 12690
+ 64 13012
+ 12571 13013
+ 12531 12692
+ 12530 13015
+ 12938 13016
= 13017 1
+ 12512 12509
+ 12510 13019
+ 12508 13020
+ 64 13021
+ 5 13022
+ 12535 5449
+ 12532 13024
+ 12531 13025
+ 12530 13026
+ 17 13027
= 13028 1
+ 5 13021
+ 64 13030
+ 17 13026
+ 12530 13032
= 13033 12547
= 13032 1
+ 5 13020
+ 12508 13036
+ 17 13025
+ 12531 13038
= 13039 12554
= 13038 1
+ 5 13019
+ 12510 13042
+ 17 13024
+ 12532 13044
= 13045 12561
+ 17 12568
+ 12535 25
= 13047 13048
spec 12142 12512 12143
spec 13049 12509 13050
refl 13043
law 13052
subst 13046 13042 12933 13051 13053
+ 17 12561
+ 12532 25
= 13055 13056
spec 12142 12510 12143
spec 13057 13019 13058
subst 13041 13043 12934 13054 13059
refl 13037
law 13061
subst 13040 13036 12934 13060 13062
+ 17 12554
+ 12531 25
= 13064 13065
spec 12142 12508 12143
spec 13066 13020 13067
subst 13035 13037 12935 13063 13068
refl 13031
law 13070
subst 13034 13030 12935 13069 13071
+ 17 12547
+ 12530 25
= 13073 13074
spec 12142 64 12143
spec 13075 13021 13076
subst 13029 13031 12936 13072 13077
+ 12509 13013
+ 5 13079
+ 5449 13016
+ 17 13081
= 13082 25
= 13081 1
+ 12509 13012
+ 64 13085
+ 5449 13015
+ 12530 13087
= 13088 12547
= 13087 1
+ 12509 12690
+ 12508 13091
+ 5449 12692
+ 12531 13093
= 13094 12554
= 13093 1
+ 12509 12512
+ 12510 13097
+ 5449 12535
+ 12532 13099
= 13100 12561
spec 12585 12512 12586
refl 13098
law 13103
subst 13101 13097 13019 13102 13104
+ 5449 12561
+ 12532 12583
= 13106 13107
+ 11732 8
+ 11732 1
+ 5 13110
= 13109 13111
all 13112
spec 34 12509 1617
spec 13113 12510 13114
spec 13108 12512 13115
subst 13096 13098 13020 13105 13116
refl 13092
law 13118
subst 13095 13091 13020 13117 13119
+ 5449 12554
+ 12531 12583
= 13121 13122
spec 13113 12508 13114
spec 13123 12690 13124
subst 13090 13092 13021 13120 13125
refl 13086
law 13127
subst 13089 13085 13021 13126 13128
+ 5449 12547
+ 12530 12583
= 13130 13131
spec 13113 64 13114
spec 13132 13012 13133
subst 13084 13086 13022 13129 13134
refl 13080
law 13136
subst 13083 13079 13022 13135 13137
+ 12938 1
+ 17 12583
= 13139 13140
spec 11806 12509 11807
spec 13141 13013 13142
subst 13018 13080 13023 13138 13143
subst 13018 13023 12936 13078 13144
* 51 12571
* 13005 12571
+ 13146 13147
* 51 12938
* 13008 12938
+ 13149 13150
= 13151 1
+ 12571 13147
+ 12938 13150
= 13154 13139
= 13150 1
+ 12508 12512
+ 12891 13157
+ 12531 12535
+ 12893 13159
= 13160 1
+ 12510 13157
+ 64 13162
+ 12532 13159
+ 12530 13164
= 13165 12547
+ 12532 12554
+ 12531 12561
= 13167 13168
+ 12622 1
+ 5 13170
= 12625 13171
all 13172
spec 34 12510 1617
spec 13173 12508 13174
spec 13169 12512 13175
refl 13163
law 13177
subst 13166 13162 13012 13176 13178
spec 12896 13157 12897
subst 13161 13163 13013 13179 13180
* 1316 12571
+ 12901 13182
* 5 12938
* 6848 12938
+ 13184 13185
= 13186 1
+ 12891 13182
+ 12893 13185
= 13189 12894
= 13185 1
* 1316 5
* 1316 12509
+ 13192 13193
* 6848 17
* 6848 5449
+ 13195 13196
= 13197 1
+ 12508 13193
+ 12531 13196
= 13200 12554
= 13196 1
* 127 12509
* 1 13203
* 142 5449
* 5 13205
= 13206 59
= 13205 1
* 730 127
* 6559 142
= 13210 5904
refl 13209
law 13212
subst 13211 730 12509 12910 13213
= 1 13210
* 6559 1
* 142 364
= 13216 13217
spec 6869 17 6870
spec 13218 127 13219
subst 13215 13209 13203 13220 13213
subst 13208 13209 12745 13214 13221
subst 13208 12745 12511 12756 13222
refl 13204
law 13224
subst 13207 13203 12511 13223 13225
spec 6851 12509 6853
subst 13202 13204 12512 13226 13227
refl 13199
law 13229
subst 13201 13193 12512 13228 13230
+ 1 13196
= 13197 13232
= 13195 1
* 1 163
* 5 161
= 13236 59
spec 6856 5 6857
refl 13235
law 13239
subst 13237 163 12507 13238 13240
spec 6851 5 6853
subst 13234 13235 12508 13241 13242
refl 13194
law 13244
subst 13233 13192 12508 13243 13245
subst 13198 13199 13157 13231 13246
* 6848 25
+ 13195 6849
= 13248 13249
* 17 606
* 13251 8
* 13251 5
* 13251 1
+ 13253 13254
= 13252 13255
all 13256
spec 74 1316 1617
spec 13257 5 13258
spec 13250 12509 13259
subst 13191 13194 13157 13247 13260
refl 13188
law 13262
subst 13190 13182 13157 13261 13263
+ 1 13185
= 13186 13265
refl 13183
law 13267
subst 13266 12901 12891 12906 13268
subst 13187 13188 13158 13264 13269
* 13008 1
+ 59 6849
= 13271 13272
spec 79 1316 11979
spec 13273 12571 13274
subst 13156 13183 13158 13270 13275
subst 13156 13158 13013 13181 13276
refl 13153
law 13278
subst 13155 13147 13013 13277 13279
+ 1 13150
= 13151 13281
= 13149 1
* 51 12509
+ 572 13284
* 51 5449
+ 7685 13286
= 13287 1
+ 5 13284
+ 17 13286
= 13290 25
spec 56 12509 1617
refl 13289
law 13293
subst 13291 13284 12509 13292 13294
+ 1 13286
= 13287 13296
spec 56 5 1617
refl 13285
law 13299
subst 13297 572 5 13298 13300
subst 13288 13289 12571 13295 13301
* 51 25
+ 7685 55
= 13303 13304
spec 2142 5 2143
spec 13305 12509 13306
subst 13283 13285 12571 13302 13307
refl 13148
law 13309
subst 13282 13146 12571 13308 13310
subst 13152 13153 13014 13280 13311
* 13009 1
+ 55 13271
= 13313 13314
spec 2162 13005 2163
spec 13315 12571 13316
subst 13011 13148 13014 13312 13317
subst 13011 13014 12936 13145 13318
* 13006 814
* 13009 12503
= 13321 13313
refl 13320
law 13323
subst 13322 814 12571 12914 13324
* 1 12503
= 12504 13326
= 1029 1
+ 13005 51
+ 13008 51
= 13330 1
+ 51 1316
+ 1 13332
+ 5 280
= 13334 1654
spec 34 1 1617
spec 33 51 13336
spec 13335 1316 13337
+ 1316 51
+ 1 13339
+ 6848 51
+ 5 13341
= 13342 8
+ 6848 1
+ 1 6848
= 13344 13345
spec 15 1316 1617
spec 13346 51 13347
refl 13340
law 13349
subst 13343 13339 13332 13348 13350
+ 13008 1
+ 5 13344
= 13352 13353
spec 22 1316 11849
spec 13354 51 13355
subst 13331 13340 13333 13351 13356
subst 13331 13333 13006 13338 13357
s 13005
= 1 13330
+ 13005 0
s 13361
+ 13008 0
s 13363
= 13364 208
add0 13005
law 13366
refl 13362
law 13368
subst 13365 13361 13005 13367 13369
addS 13005 0
law 13371
subst 13331 13362 13359 13370 13372
refl 13329
law 13374
subst 13360 13329 13359 13373 13375
= 1029 208
= 932 1
* 6921 1
* 6954 5
= 13380 1
+ 55 364
+ 572 5196
= 13383 1
+ 1 364
+ 5 5196
= 13386 8
refl 13385
law 13388
subst 13387 364 1316 6858 13389
+ 1 5196
= 13383 13391
refl 13382
law 13393
subst 13392 55 1 5485 13394
subst 13384 13385 13005 13390 13395
* 6954 1
+ 55 4570
= 13397 13398
spec 2162 127 2163
spec 13399 1 13400
subst 13381 13382 13005 13396 13401
= 932 64
refl 686
law 13404
subst 13403 428 6921 12884 13405
subst 13378 13379 13005 13402 13406
refl 813
law 13408
subst 13377 686 13005 13407 13409
subst 13328 13359 13329 13376 13410
subst 13328 13329 13006 13358 13411
refl 815
law 13413
subst 13327 813 13006 13412 13414
subst 13004 13320 13007 13325 13415
subst 13004 13007 12936 13319 13416
refl 816
law 13418
subst 13003 815 12936 13417 13419
subst 12506 12937 12518 13002 13420
subst 12506 12518 820 12932 13421
gen 13422
gen 13423
gen 13424
gen 13425
mp 825 12502 13426
intro 13427
imp 342 11267
all 13429
imp 13430 89
all 13431
imp 13432 89
imp 219 13433
all 13434
spec 13434 1 1617
spec 107 1 1617
mp 107 13436 13437
intro 13438
imp 685 11267
all 13440
imp 13441 89
all 13442
imp 13443 89
imp 299 13444
imp 13434 13445
all 13446
= 7 0
imp 13448 89
all 13449
imp 13450 89
imp 13451 803
all 13452
imp 13453 89
all 13454
imp 13455 89
imp 112 13456
ind 13434
* 6 127
s 13459
* 13460 1
* 592 0
s 13462
= 13461 13463
imp 13464 89
all 13465
imp 13466 89
imp 13451 13467
all 13468
spec 13454 0 1617
spec 196 1 1617
imp 112 201
imp 590 13472
= 491 17
imp 13474 89
all 13475
imp 13476 89
imp 123 7791
imp 13477 13478
all 13479
spec 140 208 1617
spec 13480 0 13481
spec 13473 1 13482
mp 13451 13483 1617
mp 112 13484 5357
mp 195 13471 13485
intro 13486
dne 13487
intro 13488
gen 13489
mp 13469 13470 13490
intro 13491
intro 13492
mp 13457 13458 13493
spec 10490 5 10491
mp 117 13495 10493
mp 299 13496 1617
mp 219 1617 13497
= 7 312
imp 13499 89
all 13500
imp 13501 89
* 2339 17
s 13503
= 11277 13504
imp 13505 89
all 13506
imp 13507 89
imp 13502 13508
all 13509
imp 13510 89
all 13511
imp 13512 89
* 761 5
= 13514 11474
imp 13515 89
all 13516
imp 13517 89
imp 13518 89
all 13519
= 128 127
imp 13521 89
all 13522
imp 13523 89
* 883 5
= 13525 11485
imp 13526 89
all 13527
imp 13528 89
imp 13529 89
all 13530
imp 13531 89
imp 11258 13532
imp 11417 13533
imp 9976 13534
imp 1499 13535
imp 9535 10019
imp 284 13537
all 13538
* 1048 5
s 11510
= 13540 13541
imp 13542 89
all 13543
imp 13544 89
imp 13545 89
all 13546
imp 13547 89
imp 299 13548
imp 10100 13549
imp 13539 13550
imp 4040 13551
all 13552
= 59 1053
imp 13554 89
all 13555
imp 13556 89
imp 745 13557
imp 284 13558
all 13559
* 1081 5
* 9247 1
s 13562
= 13561 13563
imp 13564 89
all 13565
imp 13566 89
imp 13567 89
all 13568
imp 13569 89
imp 299 13570
imp 756 13571
imp 13560 13572
imp 4170 13573
all 13574
all 13575
spec 777 127 1617
spec 13576 17 13577
spec 13553 17 13578
spec 13536 5 13579
mp 741 13580 1617
mp 752 13581 1617
spec 107 17 1617
mp 13524 13582 13583
mp 338 13584 1617
= 7 927
imp 13586 89
all 13587
imp 13588 89
* 11615 17
s 13590
= 11647 13591
imp 13592 89
all 13593
imp 13594 89
imp 13589 13595
all 13596
imp 13597 89
all 13598
imp 13599 89
= 7 1148
imp 13601 89
all 13602
imp 13603 89
* 10240 1
* 10271 17
s 13606
= 13605 13607
imp 13608 89
all 13609
imp 13610 89
imp 13604 13611
all 13612
imp 13613 89
all 13614
imp 13615 89
* 142 13591
+ 13617 17
* 11615 13618
s 13619
= 11647 13620
imp 13621 89
all 13622
imp 13623 89
imp 13589 13624
all 13625
* 17 11474
+ 13627 1
spec 13614 13628 1617
* 1081 1
= 13630 5
imp 13631 89
all 13632
imp 13633 89
s 11724
* 11326 13635
* 127 13635
+ 13637 5
* 2339 13638
s 13639
= 1 13620
* 11615 1
s 13642
* 142 13643
+ 13644 1
* 11615 13645
s 13646
* 11617 13643
= 13647 13648
* 10271 1
s 13650
* 5 13651
+ 13652 1
* 10271 13653
s 13654
* 10271 5
s 13656
* 13657 13651
= 13655 13658
all 13659
spec 788 2339 1617
spec 13660 127 13661
spec 13649 5 13662
refl 13640
law 13664
subst 13641 13640 13636 13663 13665
imp 4559 89
* 11617 13591
= 11647 13668
imp 13669 89
all 13670
imp 13671 89
* 10271 606
s 13673
= 13630 13674
imp 13675 89
all 13676
imp 13677 89
* 13674 5
= 13630 13679
imp 13680 89
all 13681
imp 13682 89
imp 13678 13683
= 11567 17
imp 13685 89
all 13686
imp 13687 89
= 11567 69
imp 13689 89
all 13690
imp 13691 89
imp 13688 13692
all 13693
* 208 881
s 13695
spec 662 13696 1617
spec 13694 11326 13697
spec 13684 13635 13698
= 13605 13674
imp 13700 89
all 13701
imp 13702 89
imp 11644 13703
spec 13704 1 1617
spec 225 1 1617
spec 224 142 13706
spec 362 1 1617
spec 361 142 13708
mp 13589 13709 1617
mp 9386 13707 13710
mp 13667 13711 1617
mp 2291 13705 13712
mp 11651 13699 13713
mp 13672 1617 13714
intro 13715
* 10271 127
s 13717
* 13674 13718
= 13605 13719
imp 13720 89
all 13721
imp 13722 89
subst 243 1 142 1617 5405
* 1148 1053
s 13725
* 13726 1
= 13727 5
imp 13728 89
all 13729
imp 13730 89
* 13635 11326
= 1 13668
* 11617 1
* 1 11617
= 13734 13735
spec 66 11326 1617
spec 13736 13635 13737
refl 13636
law 13739
subst 13733 13636 13732 13738 13740
* 9217 1
= 13742 13591
imp 13743 89
all 13744
imp 13745 89
= 13727 13718
imp 13747 89
all 13748
imp 13749 89
* 13718 5
= 13727 13751
imp 13752 89
all 13753
imp 13754 89
imp 13750 13755
* 1786 1086
s 13757
* 13758 1
= 13759 17
imp 13760 89
all 13761
imp 13762 89
= 13759 69
imp 13764 89
all 13765
imp 13766 89
imp 13763 13767
all 13768
spec 662 9188 1617
spec 13769 13635 13770
spec 13756 11326 13771
* 9188 17
= 13773 13635
spec 13744 17 1617
mp 13774 13775 1617
intro 13776
mp 13746 13772 13777
subst 13731 13732 13636 13741 13778
subst 13723 142 1 13724 13779
mp 13672 1617 13780
intro 13781
mp 13667 13716 13782
intro 13783
dne 13784
subst 13634 13636 13640 13666 13785
intro 13786
gen 13787
mp 13626 13629 13788
intro 13789
mp 13616 1617 13790
intro 13791
gen 13792
mp 13517 1617 13793
intro 13794
dne 13795
mp 13600 1617 13796
intro 13797
gen 13798
mp 13520 13585 13799
intro 13800
dne 13801
mp 13513 1617 13802
intro 13803
gen 13804
mp 13432 13498 13805
intro 13806
dne 13807
intro 13808
intro 13809
gen 13810
mp 13447 13494 13811
mp 13435 13439 13812
intro 13813
intro 13814
gen 13815
gen 13816
mp 812 13428 13817
intro 13818
s 163
* 17 13820
+ 13821 5
* 127 13822
s 13823
= 13824 1
* 5 481
* 1 13826
+ 8198 12530
+ 13827 13828
+ 51 13829
s 730
* 13831 13820
= 1 13832
= 13832 1
+ 51 12530
+ 51 8198
* 13835 13836
+ 51 12509
+ 51 12507
* 13838 13839
= 13840 1
+ 13827 12530
+ 13836 13842
* 5 12511
+ 13844 12509
+ 13839 13845
= 13846 1
+ 8198 13842
+ 51 13848
+ 12507 13845
+ 51 13850
= 13851 280
+ 13844 1
+ 12507 13853
+ 12507 1
+ 13844 13855
= 13854 13856
+ 8367 8
+ 8367 1
+ 5 13859
= 13858 13860
all 13861
spec 34 8198 1617
spec 13862 13827 13863
spec 13857 12530 13864
refl 13849
law 13866
subst 13852 13848 13829 13865 13867
+ 13839 1
+ 51 13855
= 13869 13870
spec 1656 8198 1657
spec 13871 13842 13872
subst 13847 13849 13830 13868 13873
* 51 13836
* 12530 13836
+ 13875 13876
* 51 13839
* 12509 13839
+ 13878 13879
= 13880 1
+ 13836 13876
+ 13839 13879
= 13883 13869
= 13879 1
+ 12530 13827
+ 12509 1
+ 1 12509
= 13887 13888
spec 15 12530 1617
spec 13889 13827 13890
* 12530 8198
+ 12814 13892
* 12509 51
* 12509 12507
+ 13894 13895
= 13896 1
+ 12530 13892
+ 12509 13895
= 13899 13887
= 13895 1
* 1 481
* 5 13902
* 5 1551
* 17 13904
= 13905 1
* 64 481
spec 12823 481 12824
* 59 481
* 69 1551
* 1 1551
= 13910 13911
= 70 8198
spec 66 5 1617
spec 13913 1 13914
refl 13909
law 13916
subst 13912 59 64 13915 13917
= 1 13910
* 163 1
* 127 59
= 13920 13921
all 13922
spec 86 5 1617
spec 13923 1 13924
spec 84 481 13925
subst 13919 13909 13903 13926 13917
subst 13906 13909 13907 13918 13927
subst 13906 13907 13827 13908 13928
* 17 8198
* 5 13930
* 127 12507
* 17 13932
= 13933 70
= 13932 1
* 8198 17
* 12507 1
* 5 364
= 13937 13938
spec 85 17 6852
spec 13939 17 13940
* 70 17
* 163 127
= 13943 1316
= 364 1316
spec 66 17 1617
spec 13945 1 13946
refl 13942
law 13948
subst 13944 70 8198 13947 13949
= 1 13943
spec 12753 1 12754
spec 13922 17 13952
subst 13951 13942 13930 13953 13949
subst 13935 13942 13936 13950 13954
subst 13935 13936 13902 13941 13955
refl 13931
law 13957
subst 13934 13930 13902 13956 13958
* 17 364
= 12841 13960
spec 13923 17 13924
spec 13961 8198 13962
subst 13901 13931 13903 13959 13963
subst 13901 13903 13827 13929 13964
refl 13898
law 13966
subst 13900 13892 13827 13965 13967
+ 1 13895
= 13896 13969
spec 53 12530 1617
refl 13893
law 13972
subst 13970 12814 12530 13971 13973
subst 13897 13898 13886 13968 13974
* 12509 280
+ 13894 12841
= 13976 13977
* 5449 8
* 5449 5
+ 13980 12750
= 13979 13981
all 13982
spec 74 12530 1617
spec 13983 51 13984
spec 13978 8198 13985
subst 13885 13893 13886 13975 13986
subst 13885 13886 13842 13891 13987
refl 13882
law 13989
subst 13884 13876 13842 13988 13990
+ 1 13879
= 13880 13992
= 13878 1
* 51 8198
+ 384 13995
* 51 12507
+ 384 13997
= 13998 1
+ 51 13995
+ 51 13997
= 14001 280
spec 56 8198 1617
refl 14000
law 14004
subst 14002 13995 8198 14003 14005
+ 1 13997
= 13998 14007
refl 13996
law 14009
subst 14008 384 51 2126 14010
subst 13999 14000 13836 14006 14011
spec 2138 8198 2144
subst 13994 13996 13836 14012 14013
refl 13877
law 14015
subst 13993 13875 13836 14014 14016
subst 13881 13882 13843 13991 14017
* 13838 1
+ 55 12841
= 14019 14020
spec 2162 12530 2163
spec 14021 13836 14022
subst 13841 13877 13843 14018 14023
subst 13841 13843 13830 13874 14024
* 13835 779
* 13838 13820
= 14027 14019
= 13820 1
+ 8198 51
+ 1 12507
= 13855 14031
spec 15 8198 1617
spec 14032 51 14033
s 8198
+ 12507 51
= 1 14036
= 14036 1
+ 8198 0
s 14039
+ 12507 0
s 14041
= 14042 208
add0 8198
law 14044
refl 14040
law 14046
subst 14043 14039 8198 14045 14047
addS 8198 0
law 14049
subst 14038 14040 14035 14048 14050
refl 14030
law 14052
subst 14037 14030 14035 14051 14053
= 13820 208
refl 779
law 14056
subst 14055 70 8198 13947 14057
subst 14029 14035 14030 14054 14058
subst 14029 14030 13836 14034 14059
refl 14026
law 14061
subst 14028 779 13836 14060 14062
* 1 13820
= 13832 14064
= 13831 1
+ 12530 51
spec 13889 51 13890
s 12530
+ 12509 51
= 1 14070
= 14070 1
+ 12530 0
s 14073
+ 12509 0
s 14075
= 14076 208
add0 12530
law 14078
refl 14074
law 14080
subst 14077 14073 12530 14079 14081
addS 12530 0
law 14083
subst 14072 14074 14069 14082 14084
refl 14067
law 14086
subst 14071 14067 14069 14085 14087
= 13831 208
spec 13945 5 13946
refl 784
law 14091
subst 14089 69 12530 14090 14092
subst 14066 14069 14067 14088 14093
subst 14066 14067 13835 14068 14094
refl 785
law 14096
subst 14065 784 13835 14095 14097
subst 13834 14026 13837 14063 14098
subst 13834 13837 13830 14025 14099
subst 13833 785 13830 14100 14097
+ 13829 51
+ 12507 12509
+ 13844 14103
+ 14104 51
= 14105 1
+ 51 13828
+ 13827 14107
+ 13844 280
+ 51 13853
= 14109 14110
* 17 12534
+ 14112 8
+ 14112 1
+ 5 14114
= 14113 14115
all 14116
spec 34 13827 1617
spec 14117 51 14118
spec 14111 13828 14119
+ 13828 51
+ 13827 14121
+ 14103 51
+ 13844 14123
= 14124 13853
= 14123 1
+ 8198 13835
+ 12507 280
= 14128 13870
spec 13862 51 13863
spec 14129 12530 14130
+ 8198 14067
+ 12507 14070
= 14133 13855
refl 14132
law 14135
subst 14134 14067 13835 14068 14136
+ 14103 1
+ 12507 13887
= 14138 14139
+ 8367 5
+ 14141 1
= 14142 13858
all 14143
spec 23 8198 1617
spec 14144 12530 14145
spec 14140 51 14146
subst 14126 14132 14127 14137 14147
subst 14126 14127 14107 14131 14148
refl 14122
law 14150
subst 14125 14121 14107 14149 14151
+ 14104 1
+ 13844 14138
= 14153 14154
+ 14112 5
+ 14156 1
= 14157 14113
all 14158
spec 23 13827 1617
spec 14159 13828 14160
spec 14155 51 14161
subst 14106 14122 14108 14152 14162
subst 14106 14108 13830 14120 14163
s 13829
= 1 14105
+ 13829 0
s 14167
+ 14104 0
s 14169
= 14170 208
add0 13829
law 14172
refl 14168
law 14174
subst 14171 14167 13829 14173 14175
addS 13829 0
law 14177
subst 14106 14168 14165 14176 14178
refl 14102
law 14180
subst 14166 14102 14165 14179 14181
= 13824 208
= 13823 1
* 1 12530
+ 14185 5
+ 1 14186
* 17 14187
* 5 12509
+ 14189 17
+ 5 14190
* 127 14191
= 14192 1
* 17 14186
+ 70 14194
* 127 14190
+ 163 14196
= 14197 1
+ 8198 14194
+ 12507 14196
= 14200 13855
= 14196 1
* 17 14185
+ 14203 69
* 127 14189
+ 14205 730
= 14206 1
+ 13827 69
+ 13844 730
= 14209 13853
refl 14208
law 14211
subst 14210 69 12530 14090 14212
+ 1 730
= 14206 14214
= 14205 1
* 17 12530
* 1 14217
* 5 13203
= 14219 59
= 13203 1
* 12530 17
spec 13961 17 13962
* 69 17
= 13209 1316
refl 14224
law 14226
subst 14225 69 12530 14090 14227
= 1 13209
* 730 1
* 127 70
= 14230 14231
spec 12753 5 12754
spec 14232 17 14233
subst 14229 14224 14217 14234 14227
subst 14221 14224 14222 14228 14235
subst 14221 14222 13826 14223 14236
refl 14218
law 14238
subst 14220 14217 13826 14237 14239
* 8198 12530
spec 13939 12530 13940
* 70 12530
* 163 12509
= 14244 12510
refl 14243
law 14246
subst 14245 70 8198 13947 14247
= 1 14244
spec 13922 12530 13952
subst 14249 14243 14203 14250 14247
subst 14216 14243 14241 14248 14251
subst 14216 14241 14218 14242 14252
subst 14216 14218 13827 14240 14253
refl 14204
law 14255
subst 14215 14203 13827 14254 14256
subst 14207 14208 13842 14213 14257
+ 14189 1
* 127 14259
+ 14205 364
= 14260 14261
spec 12723 14185 12724
spec 14262 5 14263
subst 14202 14204 13842 14258 14264
refl 14199
law 14266
subst 14201 14194 13842 14265 14267
+ 1 14196
= 14197 14269
refl 14195
law 14271
subst 14270 70 8198 13947 14272
subst 14198 14199 13848 14268 14273
spec 12723 1 12724
spec 11916 14186 14275
subst 14193 14195 13848 14274 14276
subst 14193 13848 13829 13865 14277
= 13823 364
= 13822 1
+ 14186 1
+ 14190 5
= 14282 1
+ 14185 13
+ 14189 8
+ 5 14259
= 14285 14286
* 17 5449
+ 14288 8
+ 14288 1
+ 5 14290
= 14289 14291
all 14292
spec 34 14185 1617
spec 14293 1 14294
spec 14287 5 14295
+ 14185 8
+ 14189 18
= 14298 14259
refl 14297
law 14300
subst 14299 8 13 12100 14301
+ 14190 1
+ 14189 25
= 14303 14304
+ 14288 5
+ 14306 1
= 14307 14289
all 14308
spec 23 14185 1617
spec 14309 5 14310
spec 14305 1 14311
subst 14283 14297 14284 14302 14312
subst 14283 14284 14187 14296 14313
= 13822 13
= 13821 1
* 5 13836
* 17 13839
= 14318 1
+ 5 14185
spec 1733 14185 1734
* 5 8198
+ 11900 14322
* 17 12507
+ 11903 14324
= 14325 1
+ 5 14322
+ 17 14324
= 14328 25
= 14324 1
* 64 17
spec 12823 17 12824
* 59 17
* 69 127
= 14334 1316
refl 14333
law 14336
subst 14335 59 64 13915 14337
= 1 14334
spec 84 17 13925
subst 14339 14333 14322 14340 14337
subst 14330 14333 14331 14338 14341
subst 14330 14331 14185 14332 14342
refl 14327
law 14344
subst 14329 14322 14185 14343 14345
+ 1 14324
= 14325 14347
refl 14323
law 14349
subst 14348 11900 5 6652 14350
subst 14326 14327 14320 14346 14351
spec 11932 8198 11933
subst 14319 14323 14320 14352 14353
subst 14319 14320 14186 14321 14354
= 13821 70
refl 780
law 14357
subst 14356 779 13836 14060 14358
subst 14316 14317 14186 14355 14359
refl 781
law 14361
subst 14315 780 14186 14360 14362
subst 14280 14281 14187 14314 14363
refl 782
law 14365
subst 14279 781 14187 14364 14366
subst 14184 14188 13829 14278 14367
refl 783
law 14369
subst 14183 782 13829 14368 14370
subst 13825 14165 14102 14182 14371
subst 13825 14102 13830 14164 14372
subst 13825 13830 785 14101 14373
gen 14374
gen 14375
gen 14376
mp 789 13819 14377
intro 14378
* 8572 5
* 9188 1
s 14381
= 14380 14382
imp 14383 89
all 14384
imp 14385 89
imp 14386 89
all 14387
imp 14388 89
= 58 606
imp 14390 89
all 14391
spec 9975 208 1617
spec 646 1 1617
mp 646 14393 14394
= 128 142
imp 14396 89
all 14397
imp 14398 89
imp 999 201
imp 9830 14400
spec 13480 17 13481
spec 14401 127 14402
+ 208 5
= 14404 17
spec 340 5 1617
+ 6 17
= 14407 1
+ 51 13
+ 183 5
= 1 14410
= 14410 1
+ 2229 5
= 14413 1
+ 51 18
= 14415 280
refl 1654
law 14417
subst 14416 8 13 12100 14418
+ 2229 1
+ 51 25
= 14420 14421
spec 1656 5 1657
spec 14422 1 14423
subst 14414 1654 14409 14419 14424
= 14410 13
refl 7
law 14427
subst 14426 6 1652 1753 14428
subst 14412 1653 14409 14425 14429
subst 14411 7 14409 14430 14428
+ 280 5
spec 1656 1 1657
spec 1655 5 14433
= 14407 42
= 6 1
spec 15 1 1617
spec 14 51 14437
= 1 1728
= 1728 1
s 2607
= 1738 208
add0 1
law 14443
refl 14441
law 14445
subst 14442 2607 1 14444 14446
addS 1 0
law 14448
subst 14440 14441 208 14447 14449
refl 1700
law 14451
subst 14439 1700 208 14450 14452
subst 14436 1700 280 14438 14453
refl 14404
law 14455
subst 14435 208 280 14454 14456
subst 14408 14432 14409 14434 14457
subst 14408 14409 7 14431 14458
subst 14408 7 17 1617 14459
mp 14405 14406 14460
intro 14461
mp 342 14403 14462
mp 14399 14463 1617
mp 11258 14395 14464
* 10122 5
s 13742
= 14466 14467
imp 14468 89
all 14469
imp 14470 89
imp 14471 89
all 14472
imp 14473 89
* 8572 1
* 8571 8571
* 8571 14476
s 14477
= 14475 14478
imp 14479 89
all 14480
= 280 8571
imp 14482 89
all 14483
imp 14484 89
spec 728 757 1617
= 280 932
imp 14487 89
all 14488
imp 14489 89
imp 284 14490
imp 11425 14491
spec 654 183 1617
spec 14492 606 14493
mp 11421 14494 11452
mp 4040 14495 1617
mp 14485 14486 14496
* 2324 5
s 13727
= 14498 14499
imp 14500 89
all 14501
imp 14502 89
imp 14503 89
all 14504
imp 14505 89
* 312 17
* 312 10121
* 14507 14508
+ 14509 5
* 10122 14510
= 14511 14467
imp 14512 89
all 14513
imp 14514 89
* 428 8571
* 6193 14516
+ 14517 1
spec 14504 14518 1617
* 8572 14518
* 9188 14517
s 14521
= 14520 14522
spec 14513 14517 1617
= 14511 1
* 8572 14517
+ 14526 14475
* 10122 14509
+ 14528 14466
= 14529 1
+ 14526 14478
* 10121 10121
* 10121 14532
s 14533
+ 14528 14534
= 14535 1
* 882 14517
s 14537
+ 14526 14538
* 9126 14509
s 14540
+ 14528 14541
= 14542 1
+ 8572 882
* 14544 14517
s 14545
+ 10122 9126
* 14547 14509
s 14548
* 1 14509
s 14550
= 14549 14551
= 1 9217
= 9217 1
+ 428 183
* 14555 881
s 14556
+ 312 428
* 14558 888
s 14559
= 14560 1
+ 8571 882
s 14562
= 1 14547
+ 10122 1
+ 10121 1
s 14566
= 14565 14567
spec 11 8571 1617
spec 14568 882 14569
refl 14544
law 14571
subst 14564 14544 14563 14570 14572
= 14560 208
* 14558 1
+ 935 686
= 14575 14576
+ 927 5
* 14578 1
+ 10717 59
= 14579 14580
all 14581
spec 80 428 1617
spec 14582 183 14583
spec 14577 881 14584
refl 14557
law 14586
subst 14574 14556 14562 14585 14587
subst 14561 14563 14544 14573 14588
s 6744
= 9217 14590
+ 428 17
s 14592
= 1 14558
addS 428 17
law 14595
refl 14555
law 14597
subst 14594 14555 14593 14596 14598
= 927 208
+ 312 127
= 1 14601
refl 14592
law 14603
subst 14602 14592 142 1617 14604
refl 312
law 14606
subst 14600 142 14592 14605 14607
subst 12069 14593 14555 14599 14608
refl 9188
law 14610
subst 14591 312 14555 14609 14611
subst 14554 14557 14544 14589 14612
subst 14553 9188 14544 14613 14611
refl 14546
law 14615
subst 14552 14544 9188 14614 14616
+ 14526 14537
s 14618
+ 14528 14540
s 14620
= 14621 208
= 1 14548
* 14547 1
* 10122 1
* 9126 1
+ 14625 14626
= 14624 14627
+ 2324 5
* 14629 1
* 2324 1
+ 14631 59
= 14630 14632
all 14633
spec 80 8572 1617
spec 14634 882 14635
spec 14628 14517 14636
refl 14545
law 14638
subst 14623 14545 14618 14637 14639
refl 14619
law 14641
subst 14622 14618 14545 14640 14642
addS 14526 14537
law 14644
subst 14543 14619 14546 14643 14645
subst 14543 14546 14522 14617 14646
+ 14528 208
= 14535 14648
= 1 14540
= 14540 1
* 183 6193
* 881 14516
* 14652 14653
* 888 14508
* 1 14655
= 14656 14533
* 428 14507
= 1 14658
= 14658 1
* 183 5
* 428 14661
* 428 17
* 312 14663
= 14664 935
refl 14662
law 14666
subst 14665 14661 881 1617 14667
+ 14189 12507
+ 12530 14669
+ 5 14670
= 1 14664
= 14664 1
+ 5 12530
* 6921 14674
* 6954 12513
= 14676 1
+ 14674 14669
+ 12513 1
+ 17 13887
= 14679 14680
spec 11806 12530 11807
spec 14681 14669 14682
* 51 14674
* 127 14674
+ 14684 14685
* 51 12513
* 142 12513
+ 14687 14688
= 14689 1
+ 14674 14685
+ 12513 14688
= 14692 14679
= 14688 1
+ 12507 14189
+ 1 8367
= 13859 14696
spec 15 12507 1617
spec 14697 14189 14698
* 127 12530
+ 163 14700
* 142 12509
+ 161 14702
= 14703 1
+ 12507 14700
+ 8367 14702
= 14706 13859
= 14702 1
* 5 730
* 17 6559
= 14710 70
refl 14709
law 14712
subst 14711 730 12509 12910 14713
* 12507 17
* 8367 1
* 17 4570
= 14716 14717
spec 13923 127 13924
spec 14718 17 14719
* 163 17
* 161 127
= 14722 1316
refl 14721
law 14724
subst 14723 163 12507 13238 14725
= 1 14722
* 161 1
* 142 70
= 14728 14729
spec 6869 5 6870
spec 14730 17 14731
subst 14727 14721 14700 14732 14725
subst 14708 14721 14715 14726 14733
subst 14708 14715 14709 14720 14734
subst 14708 14709 14189 14714 14735
refl 14705
law 14737
subst 14707 14700 14189 14736 14738
+ 1 14702
= 14703 14740
refl 14701
law 14742
subst 14741 163 12507 13238 14743
subst 14704 14705 14695 14739 14744
* 142 25
+ 161 4570
= 14746 14747
* 606 8
+ 5126 3569
= 14749 14750
all 14751
spec 74 127 1617
spec 14752 5 14753
spec 14748 12530 14754
subst 14694 14701 14695 14745 14755
subst 14694 14695 14669 14699 14756
refl 14691
law 14758
subst 14693 14685 14669 14757 14759
+ 1 14688
= 14689 14761
= 14687 1
* 51 12530
+ 572 14764
+ 7685 13284
= 14766 1
+ 5 14764
+ 17 13284
= 14769 25
spec 56 12530 1617
refl 14768
law 14772
subst 14770 14764 12530 14771 14773
+ 1 13284
= 14766 14775
refl 14765
law 14777
subst 14776 572 5 13298 14778
subst 14767 14768 14674 14774 14779
spec 13305 12530 13306
subst 14763 14765 14674 14780 14781
refl 14686
law 14783
subst 14762 14684 14674 14782 14784
subst 14690 14691 14678 14760 14785
spec 13399 14674 13400
subst 14677 14686 14678 14786 14787
subst 14677 14678 14671 14683 14788
* 6921 14661
* 6954 14663
= 14791 13397
= 14663 1
* 2229 5
* 6921 17
= 14795 1
+ 572 69
+ 7685 730
= 14798 1
+ 5 69
+ 17 730
= 14801 25
refl 14800
law 14803
subst 14802 69 12530 14090 14804
= 14798 14214
refl 14797
law 14807
subst 14806 572 5 13298 14808
subst 14799 14800 14674 14805 14809
= 13379 13382
spec 2162 17 2163
spec 14811 5 14812
subst 14796 14797 14674 14810 14813
= 14663 8198
refl 14661
law 14816
subst 14815 183 2229 2252 14817
subst 14793 14794 14674 14814 14818
refl 14790
law 14820
subst 14792 14661 14674 14819 14821
* 1 14663
= 14664 14823
subst 14824 428 6921 12884 14667
subst 14673 14790 14675 14822 14825
subst 14673 14675 14671 14789 14826
subst 14672 14662 14671 14827 14667
+ 5 12507
* 2229 14829
+ 17 8367
* 6921 14831
= 14832 1
+ 12530 14189
+ 14829 14834
+ 12509 14288
+ 14831 14836
= 14837 1
+ 12507 14834
+ 5 14839
+ 8367 14836
+ 17 14841
= 14842 25
= 14841 1
+ 12530 14695
+ 8367 14288
+ 12509 14846
= 14847 13887
refl 14845
law 14849
subst 14848 14695 14669 14699 14850
+ 8367 13887
+ 12509 13859
= 14852 14853
+ 1156 8
+ 1156 1
+ 5 14856
= 14855 14857
all 14858
spec 34 12507 1617
spec 14859 12530 14860
spec 14854 14189 14861
subst 14844 14845 14670 14851 14862
refl 14840
law 14864
subst 14843 14839 14670 14863 14865
+ 14831 1
+ 17 13859
= 14867 14868
spec 11806 12507 11807
spec 14869 14834 14870
subst 14838 14840 14671 14866 14871
* 51 14829
* 17 14829
+ 14873 14874
* 51 14831
* 127 14831
+ 14876 14877
= 14878 1
+ 14829 14874
+ 14831 14877
= 14881 14867
= 14877 1
+ 69 14324
* 127 8367
+ 730 14885
= 14886 1
+ 12530 14324
+ 12509 14885
= 14889 13887
= 14885 1
* 12530 127
spec 13961 127 13962
* 730 142
= 14894 5904
refl 14334
law 14896
subst 14895 69 12530 14090 14897
= 1 14894
spec 14232 127 14233
subst 14899 14334 14324 14900 14897
subst 14891 14334 14892 14898 14901
subst 14891 14892 14189 14893 14902
refl 14888
law 14904
subst 14890 14324 14189 14903 14905
+ 1 14885
= 14886 14907
refl 14884
law 14909
subst 14908 69 12530 14090 14910
subst 14887 14888 14834 14906 14911
* 127 25
+ 730 364
= 14913 14914
spec 12723 5 12724
spec 14915 12507 14916
subst 14883 14884 14834 14912 14917
refl 14880
law 14919
subst 14882 14874 14834 14918 14920
+ 1 14877
= 14878 14922
= 14876 1
+ 572 13997
* 51 8367
+ 7685 14926
= 14927 1
+ 5 13997
+ 17 14926
= 14930 25
spec 56 12507 1617
refl 14929
law 14933
subst 14931 13997 12507 14932 14934
+ 1 14926
= 14927 14936
refl 14925
law 14938
subst 14937 572 5 13298 14939
subst 14928 14929 14829 14935 14940
spec 13305 12507 13306
subst 14924 14925 14829 14941 14942
refl 14875
law 14944
subst 14923 14873 14829 14943 14945
subst 14879 14880 14835 14921 14946
spec 14811 14829 14812
subst 14833 14875 14835 14947 14948
subst 14833 14835 14671 14872 14949
* 2229 6193
* 6921 14507
= 14952 13379
= 14507 1
* 6921 5
* 6954 17
= 14956 1
+ 572 163
+ 7685 161
= 14959 1
+ 5 163
+ 17 161
= 14962 25
refl 14961
law 14964
subst 14963 163 12507 13238 14965
+ 1 161
= 14959 14967
refl 14958
law 14969
subst 14968 572 5 13298 14970
subst 14960 14961 14829 14966 14971
spec 13399 5 13400
subst 14957 14958 14829 14972 14973
= 14507 8198
refl 6193
law 14976
subst 14975 428 6921 12884 14977
subst 14954 14955 14829 14974 14978
refl 14951
law 14980
subst 14953 6193 14829 14979 14981
* 1 14507
= 14658 14983
refl 14652
law 14985
subst 14984 183 2229 2252 14986
subst 14660 14951 14830 14982 14987
subst 14660 14830 14671 14950 14988
subst 14660 14671 14662 14828 14989
subst 14660 14662 8571 14668 14990
subst 14659 14652 8571 14991 14986
* 10121 1
= 14993 14533
= 1 14655
= 14655 1
* 881 428
* 14997 8571
* 888 312
* 14999 10121
* 1 10121
= 15000 15001
= 4175 6744
spec 66 881 1617
spec 15003 428 15004
refl 14998
law 15006
subst 15002 14997 8571 15005 15007
= 1 15000
* 14999 1
* 888 935
= 15010 15011
* 1053 5
* 15013 1
* 1053 59
= 15014 15015
all 15016
spec 86 881 1617
spec 15017 428 15018
spec 15012 8571 15019
subst 15009 14998 14653 15020 15007
subst 14996 14998 14476 15008 15021
refl 14653
law 15023
subst 14995 14653 14476 15022 15024
refl 14477
law 15026
subst 14994 14476 14653 15025 15027
subst 14657 8571 14652 14992 15028
* 14507 1
* 9126 15030
* 14658 4175
= 15031 15032
* 9172 59
* 932 4435
= 15034 15035
all 15036
* 7599 59
* 1289 70
= 15038 15039
all 15040
all 15041
spec 736 183 1617
spec 15042 881 15043
spec 15037 6193 15044
spec 15033 14516 15045
subst 14651 14654 14477 15029 15046
refl 14537
law 15048
subst 14650 14537 14477 15047 15049
refl 14531
law 15051
subst 14649 14477 14537 15050 15052
subst 14536 14539 14522 14647 15053
+ 14528 1
= 14529 15055
refl 14527
law 15057
subst 15056 14475 14478 1617 15058
subst 14530 14531 14522 15054 15059
+ 14509 1
* 10122 15061
+ 14528 14625
= 15062 15063
* 2324 8
+ 14498 14631
= 15065 15066
all 15067
spec 74 8572 1617
spec 15068 14517 15069
spec 15064 1 15070
subst 14525 14527 14522 15060 15071
mp 14523 14524 15072
intro 15073
mp 14515 14519 15074
intro 15075
mp 14506 1617 15076
intro 15077
gen 15078
mp 14481 14497 15079
intro 15080
dne 15081
mp 14474 1617 15082
intro 15083
gen 15084
mp 14392 14465 15085
intro 15086
dne 15087
mp 14389 1617 15088
intro 15089
gen 15090
mp 298 1617 15091
intro 15092
dne 15093
intro 15094
intro 15095
intro 15096
intro 15097
gen 15098
gen 15099
gen 15100
gen 15101
mp 778 14379 15102
intro 15103
* 6559 69
= 15105 1
* 127 83
* 127 69
* 142 15108
= 15109 1
* 127 12822
* 161 163
= 1 15112
spec 14730 70 14731
refl 732
law 15115
subst 15113 732 15111 15114 15116
= 15109 4570
= 15108 1
* 17 163
= 1 15120
= 15120 1
= 15120 70
refl 12822
law 15124
subst 15123 70 8198 13947 15125
subst 15122 14322 14185 14343 15126
subst 15121 12822 14185 15127 15125
* 17 64
= 14700 1
* 1 69
= 14709 59
refl 15131
law 15133
subst 15132 69 12530 14090 15134
* 8198 5
spec 13939 5 13940
* 70 5
= 14721 8198
refl 15138
law 15140
subst 15139 70 8198 13947 15141
= 1 14721
spec 13922 5 13952
subst 15143 15138 15129 15144 15141
subst 15130 15138 15136 15142 15145
subst 15130 15136 15131 15137 15146
subst 15130 15131 14185 15135 15147
= 15108 364
refl 83
law 15150
subst 15149 59 64 13915 15151
subst 15119 15129 14185 15148 15152
subst 15119 14185 12822 15128 15153
refl 15107
law 15155
subst 15118 83 12822 15154 15156
subst 15110 15111 732 15117 15157
spec 13218 59 13219
subst 15106 15107 732 15158 15159
gen 15160
gen 15161
gen 15162
gen 15163
mp 737 15104 15164
intro 15165
spec 720 1 1617
mp 284 15167 1617
* 183 1
* 17 481
s 15170
= 15169 15171
imp 15172 89
all 15173
imp 15174 89
s 59
* 6 15176
= 15177 723
spec 15173 15176 1617
s 64
* 208 15180
* 1 2284
s 15182
= 15181 15183
subst 526 5 208 1617 5392
* 6 5
s 15186
* 8808 15187
= 15188 1
+ 2284 15182
+ 2284 15190
+ 2284 15191
+ 1 15192
+ 1 15193
+ 1 15194
+ 51 15195
+ 51 15196
* 208 208
* 208 15198
s 15199
* 6 402
s 15201
= 1 15202
= 15202 1
+ 15196 51
+ 399 722
+ 399 15206
+ 399 15207
+ 5 15208
+ 5 15209
+ 5 15210
+ 51 15211
+ 15212 51
= 15213 1
+ 15195 51
+ 51 15215
+ 15211 51
+ 51 15217
= 15218 280
= 15217 1
+ 51 15194
+ 1 15221
spec 13335 15194 13337
+ 15194 51
+ 1 15224
+ 15210 51
+ 5 15226
= 15227 8
= 15226 1
+ 51 15193
+ 1 15230
spec 13335 15193 13337
+ 15193 51
+ 1 15233
+ 15209 51
+ 5 15235
= 15236 8
= 15235 1
+ 51 15192
+ 1 15239
spec 13335 15192 13337
+ 15192 51
+ 1 15242
+ 15208 51
+ 5 15244
= 15245 8
= 15244 1
+ 51 15191
+ 2284 15248
+ 399 280
+ 51 408
= 15250 15251
+ 481 8
+ 5 482
= 15253 15254
all 15255
spec 34 2284 1617
spec 15256 51 15257
spec 15252 15191 15258
+ 15191 51
+ 2284 15260
+ 15207 51
+ 399 15262
= 15263 408
= 15262 1
+ 51 15190
+ 2284 15266
spec 15252 15190 15258
+ 15190 51
+ 2284 15269
+ 15206 51
+ 399 15271
= 15272 408
= 15271 1
+ 51 15182
+ 2284 15275
spec 15252 15182 15258
+ 15182 51
+ 2284 15278
+ 722 51
+ 399 15280
= 15281 408
+ 722 1
+ 1 722
= 15283 15284
spec 15 15182 1617
spec 15285 51 15286
refl 15279
law 15288
subst 15282 15278 15275 15287 15289
+ 15206 1
+ 399 15283
= 15291 15292
+ 481 5
+ 15294 1
= 15295 15253
all 15296
spec 23 2284 1617
spec 15297 15182 15298
spec 15293 51 15299
subst 15274 15279 15276 15290 15300
subst 15274 15276 15266 15277 15301
refl 15270
law 15303
subst 15273 15269 15266 15302 15304
+ 15207 1
+ 399 15291
= 15306 15307
spec 15297 15190 15298
spec 15308 51 15309
subst 15265 15270 15267 15305 15310
subst 15265 15267 15248 15268 15311
refl 15261
law 15313
subst 15264 15260 15248 15312 15314
+ 15208 1
+ 399 15306
= 15316 15317
spec 15297 15191 15298
spec 15318 51 15319
subst 15247 15261 15249 15315 15320
subst 15247 15249 15239 15259 15321
refl 15243
law 15323
subst 15246 15242 15239 15322 15324
+ 15209 1
+ 5 15316
= 15326 15327
spec 22 15192 11849
spec 15328 51 15329
subst 15238 15243 15240 15325 15330
subst 15238 15240 15230 15241 15331
refl 15234
law 15333
subst 15237 15233 15230 15332 15334
+ 15210 1
+ 5 15326
= 15336 15337
spec 22 15193 11849
spec 15338 51 15339
subst 15229 15234 15231 15335 15340
subst 15229 15231 15221 15232 15341
refl 15225
law 15343
subst 15228 15224 15221 15342 15344
+ 15211 1
+ 5 15336
= 15346 15347
spec 22 15194 11849
spec 15348 51 15349
subst 15220 15225 15222 15345 15350
subst 15220 15222 15196 15223 15351
refl 15216
law 15353
subst 15219 15215 15196 15352 15354
+ 15212 1
+ 51 15346
= 15356 15357
spec 1656 15195 1657
spec 15358 51 15359
subst 15214 15216 15197 15355 15360
s 15196
= 1 15213
+ 15196 0
s 15364
+ 15212 0
s 15366
= 15367 208
add0 15196
law 15369
refl 15365
law 15371
subst 15368 15364 15196 15370 15372
addS 15196 0
law 15374
subst 15214 15365 15362 15373 15375
refl 15205
law 15377
subst 15363 15205 15362 15376 15378
= 15202 208
= 15201 1
+ 1 2284
+ 1 15382
+ 51 15383
* 280 15384
+ 5 399
+ 5 15386
+ 51 15387
* 1652 15388
= 15389 1
+ 1 15191
+ 15384 15391
+ 5 15207
+ 15388 15393
= 15394 1
+ 15383 15391
+ 51 15396
+ 15387 15393
+ 51 15398
= 15399 280
= 15398 1
+ 15382 15391
+ 1 15402
+ 15386 15393
+ 5 15404
= 15405 8
= 15404 1
+ 2284 15391
+ 1 15408
+ 399 15393
+ 5 15410
= 15411 8
+ 399 8
+ 5 408
= 15413 15414
spec 15256 1 15257
spec 15415 15191 15416
refl 15409
law 15418
subst 15412 15408 15193 15417 15419
+ 15386 1
= 15421 15414
spec 22 2284 11849
spec 15422 15391 15423
subst 15407 15409 15194 15420 15424
refl 15403
law 15426
subst 15406 15402 15194 15425 15427
+ 15387 1
+ 5 15421
= 15429 15430
spec 22 15382 11849
spec 15431 15391 15432
subst 15401 15403 15195 15428 15433
refl 15397
law 15435
subst 15400 15396 15195 15434 15436
+ 15388 1
+ 51 15429
= 15438 15439
spec 1656 15383 1657
spec 15440 15391 15441
subst 15395 15397 15196 15437 15442
* 51 15384
* 1 15384
+ 15444 15445
* 51 15388
* 5 15388
+ 15447 15448
= 15449 1
+ 15384 15445
+ 15388 15448
= 15452 15438
= 15448 1
* 1 15383
+ 52 15455
* 5 15387
+ 11900 15457
= 15458 1
+ 1 15455
+ 5 15457
= 15461 8
= 15457 1
* 1 15382
+ 2284 15464
* 5 15386
+ 399 15466
= 15467 408
* 5 8
+ 399 59
= 15469 15470
spec 73 1 11953
spec 15471 2284 15472
refl 15465
law 15474
subst 15468 15464 15190 15473 15475
spec 15471 15382 15472
subst 15463 15465 15191 15476 15477
refl 15460
law 15479
subst 15462 15455 15191 15478 15480
+ 1 15457
= 15458 15482
refl 15456
law 15484
subst 15483 52 1 11961 15485
subst 15459 15460 15391 15481 15486
spec 11968 15383 11969
subst 15454 15456 15391 15487 15488
refl 15451
law 15490
subst 15453 15445 15391 15489 15491
+ 1 15448
= 15449 15493
= 15447 1
* 51 15383
+ 384 15496
* 51 15387
+ 384 15498
= 15499 1
+ 51 15496
+ 51 15498
= 15502 280
= 15498 1
* 51 15382
+ 55 15505
* 51 15386
+ 572 15507
= 15508 1
+ 1 15505
+ 5 15507
= 15511 8
= 15507 1
* 51 2284
+ 55 15514
* 51 399
+ 572 15516
= 15517 1
+ 1 15514
+ 5 15516
= 15520 8
spec 56 2284 1617
refl 15519
law 15523
subst 15521 15514 2284 15522 15524
+ 1 15516
= 15517 15526
refl 15515
law 15528
subst 15527 55 1 5485 15529
subst 15518 15519 15382 15525 15530
spec 2142 1 2143
spec 2141 2284 15532
subst 15513 15515 15382 15531 15533
refl 15510
law 15535
subst 15512 15505 15382 15534 15536
+ 1 15507
= 15508 15538
refl 15506
law 15540
subst 15539 55 1 5485 15541
subst 15509 15510 15383 15537 15542
spec 2141 15382 15532
subst 15504 15506 15383 15543 15544
refl 15501
law 15546
subst 15503 15496 15383 15545 15547
+ 1 15498
= 15499 15549
refl 15497
law 15551
subst 15550 384 51 2126 15552
subst 15500 15501 15384 15548 15553
spec 2138 15383 2144
subst 15495 15497 15384 15554 15555
refl 15446
law 15557
subst 15494 15444 15384 15556 15558
subst 15450 15451 15392 15492 15559
spec 2162 1 2163
spec 2161 15384 15561
subst 15390 15446 15392 15560 15562
subst 15390 15392 15196 15443 15563
* 280 15198
* 1652 402
= 15566 2159
= 402 1
* 280 280
* 1652 1652
= 15570 1
+ 280 15382
spec 1655 15382 14433
* 1 280
+ 2136 15574
* 51 1652
* 5 1652
+ 15576 15577
= 15578 1
+ 280 15574
+ 1652 15577
= 15581 1653
= 15577 1
+ 52 2284
+ 11900 399
+ 1 399
= 15585 15586
refl 15584
law 15588
subst 15587 52 1 11961 15589
spec 11968 1 11969
subst 15583 15584 15382 15590 15591
refl 15580
law 15593
subst 15582 15574 15382 15592 15594
+ 1 15577
= 15578 15596
= 15576 1
+ 384 572
= 15599 1
+ 51 55
+ 51 572
= 15602 280
refl 15601
law 15604
subst 15603 55 1 5485 15605
+ 1 572
= 15599 15607
refl 2137
law 15609
subst 15608 384 51 2126 15610
subst 15600 15601 280 15606 15611
spec 2138 1 2144
subst 15598 2137 280 15612 15613
refl 15575
law 15615
subst 15597 2136 280 15614 15616
subst 15579 15580 15572 15595 15617
spec 2161 280 15561
subst 15571 15575 15572 15618 15619
subst 15571 15572 15384 15573 15620
* 280 208
* 1652 6
= 15623 2159
refl 15622
law 15625
subst 15624 208 280 14454 15626
* 1 6
= 402 15628
refl 15198
law 15630
subst 15629 208 280 14454 15631
subst 15568 15622 15569 15627 15632
subst 15568 15569 15384 15621 15633
refl 15565
law 15635
subst 15567 15198 15384 15634 15636
* 1 402
= 15201 15638
refl 15199
law 15640
subst 15639 208 280 14454 15641
subst 15381 15565 15385 15637 15642
subst 15381 15385 15196 15564 15643
refl 15200
law 15645
subst 15380 15199 15196 15644 15646
subst 15204 15362 15205 15379 15647
subst 15204 15205 15197 15361 15648
subst 15203 15200 15197 15649 15646
+ 51 15382
* 1650 15651
+ 51 1652
+ 51 15386
* 15653 15654
= 15655 1
+ 1 15391
+ 51 15657
+ 15651 15658
+ 5 15393
+ 51 15660
+ 15654 15661
= 15662 1
+ 15382 15658
+ 51 15664
+ 15386 15661
+ 51 15666
= 15667 280
= 15666 1
+ 2284 15658
+ 1 15670
+ 399 15661
+ 5 15672
= 15673 8
= 15672 1
+ 2284 15657
+ 51 15676
+ 399 15660
+ 51 15678
= 15679 280
= 15678 1
spec 15415 15391 15416
subst 15681 15409 15194 15420 15682
refl 15677
law 15684
subst 15680 15676 15194 15683 15685
spec 15252 15657 15258
subst 15675 15677 15221 15686 15687
refl 15671
law 15689
subst 15674 15670 15221 15688 15690
spec 15422 15658 15423
subst 15669 15671 15222 15691 15692
subst 15669 15222 15196 15223 15693
refl 15665
law 15695
subst 15668 15664 15196 15694 15696
+ 15654 1
+ 51 15421
= 15698 15699
spec 1656 15382 1657
spec 15700 15658 15701
subst 15663 15665 15197 15697 15702
* 51 15651
* 280 15651
+ 15704 15705
* 51 15654
* 1652 15654
+ 15707 15708
= 15709 1
+ 15651 15705
+ 15654 15708
= 15712 15698
= 15708 1
+ 1 15190
+ 15651 15715
+ 5 15206
+ 15654 15717
= 15718 1
+ 15382 15715
+ 51 15720
+ 15386 15717
+ 51 15722
= 15723 280
= 15722 1
+ 2284 15715
+ 1 15726
+ 399 15717
+ 5 15728
= 15729 8
spec 15415 15190 15416
refl 15727
law 15732
subst 15730 15726 15391 15731 15733
spec 15422 15715 15423
subst 15725 15727 15657 15734 15735
refl 15721
law 15737
subst 15724 15720 15657 15736 15738
spec 15700 15715 15701
subst 15719 15721 15658 15739 15740
* 1 15651
+ 15704 15742
* 5 15654
+ 15707 15744
= 15745 1
+ 15651 15742
+ 15654 15744
= 15748 15698
= 15744 1
+ 52 15464
+ 11900 15466
= 15752 1
+ 1 15464
+ 5 15466
= 15755 8
refl 15754
law 15757
subst 15756 15464 15190 15473 15758
+ 1 15466
= 15752 15760
refl 15751
law 15762
subst 15761 52 1 11961 15763
subst 15753 15754 15715 15759 15764
spec 11968 15382 11969
subst 15750 15751 15715 15765 15766
refl 15747
law 15768
subst 15749 15742 15715 15767 15769
+ 1 15744
= 15745 15771
= 15707 1
+ 384 15505
+ 384 15507
= 15775 1
+ 51 15505
+ 51 15507
= 15778 280
refl 15777
law 15780
subst 15779 15505 15382 15534 15781
= 15775 15538
refl 15774
law 15784
subst 15783 384 51 2126 15785
subst 15776 15777 15651 15782 15786
spec 2138 15382 2144
subst 15773 15774 15651 15787 15788
refl 15743
law 15790
subst 15772 15704 15651 15789 15791
subst 15746 15747 15716 15770 15792
spec 2161 15651 15561
subst 15714 15743 15716 15793 15794
subst 15714 15716 15658 15741 15795
refl 15711
law 15797
subst 15713 15705 15658 15796 15798
+ 1 15708
= 15709 15800
refl 15706
law 15802
subst 15801 15704 15651 15789 15803
subst 15710 15711 15659 15799 15804
* 15653 1
+ 55 2159
= 15806 15807
spec 2162 280 2163
spec 15808 15651 15809
subst 15656 15706 15659 15805 15810
subst 15656 15659 15197 15703 15811
* 208 1
s 15813
* 1650 15814
* 15653 15187
= 15816 15806
= 15187 1
+ 15382 51
+ 15386 51
= 15820 1
+ 51 2284
+ 1 15822
spec 13335 2284 13337
+ 2284 51
+ 1 15825
+ 399 51
+ 5 15827
= 15828 8
= 408 15586
spec 15 2284 1617
spec 15830 51 15831
refl 15826
law 15833
subst 15829 15825 15822 15832 15834
spec 15422 51 15423
subst 15821 15826 15823 15835 15836
subst 15821 15823 15651 15824 15837
s 15382
= 1 15820
+ 15382 0
s 15841
+ 15386 0
s 15843
= 15844 208
add0 15382
law 15846
refl 15842
law 15848
subst 15845 15841 15382 15847 15849
addS 15382 0
law 15851
subst 15821 15842 15839 15850 15852
refl 15819
law 15854
subst 15840 15819 15839 15853 15855
= 15187 208
= 15186 1
* 280 1
* 1652 5
= 15860 1
+ 55 2284
+ 572 399
= 15863 15586
refl 15862
law 15865
subst 15864 55 1 5485 15866
spec 2161 1 15561
subst 15861 15862 15382 15867 15868
= 15186 64
refl 15813
law 15871
subst 15870 208 280 14454 15872
subst 15858 15859 15382 15869 15873
refl 15814
law 15875
subst 15857 15813 15382 15874 15876
subst 15818 15839 15819 15856 15877
subst 15818 15819 15651 15838 15878
refl 15815
law 15880
subst 15817 15814 15651 15879 15881
* 1 15187
= 15188 15883
s 208
= 8808 1
+ 280 51
+ 1652 51
= 15888 1
+ 51 1700
+ 51 1728
= 15891 280
refl 15890
law 15893
subst 15892 1700 280 14438 15894
spec 1655 51 14433
subst 15889 15890 1650 15895 15896
s 280
= 1 15888
+ 280 0
s 15900
+ 1652 0
s 15902
= 15903 208
add0 280
law 15905
refl 15901
law 15907
subst 15904 15900 280 15906 15908
addS 280 0
law 15910
subst 15889 15901 15898 15909 15911
refl 15887
law 15913
subst 15899 15887 15898 15912 15914
= 8808 208
refl 15885
law 15917
subst 15916 208 280 14454 15918
subst 15886 15898 15887 15915 15919
subst 15886 15887 1650 15897 15920
* 15885 15814
refl 15922
law 15923
subst 15884 15885 1650 15921 15924
subst 15189 15815 15652 15882 15925
subst 15189 15652 15197 15812 15926
subst 15189 15197 15200 15650 15927
subst 15184 208 5 15185 15928
mp 15178 15179 15929
intro 15930
mp 15175 1617 15931
intro 15932
gen 15933
mp 211 15168 15934
intro 15935
dne 15936
intro 15937
gen 15938
mp 729 15166 15939
intro 15940
spec 213 1 1617
mp 284 5810 1617
mp 5806 15943 5414
intro 15944
mp 207 15942 15945
intro 15946
gen 15947
mp 721 15941 15948
intro 15949
imp 708 89
all 15951
= 10511 17
imp 15953 89
all 15954
imp 15955 89
imp 15956 89
imp 980 15957
imp 15958 89
imp 15959 89
all 15960
imp 15961 89
* 208 5
spec 698 15963 1617
spec 15962 17 15964
imp 988 89
all 15966
imp 15967 89
spec 15966 1 1617
imp 10518 988
* 758 1
+ 15971 5
= 15972 881
imp 15973 89
all 15974
imp 15975 89
imp 15976 89
imp 8332 15977
imp 15978 89
imp 15979 8341
all 15980
= 701 888
imp 15982 89
all 15983
imp 15984 89
imp 15985 89
imp 596 15986
imp 15987 89
= 888 598
imp 15989 89
all 15990
imp 15991 89
imp 15992 89
imp 596 15993
imp 15994 89
imp 15988 15995
all 15996
all 15997
spec 712 127 1617
spec 15998 17 15999
spec 15981 5 16000
spec 15970 1 16001
mp 708 16002 1617
mp 605 15969 16003
intro 16004
mp 15968 1617 16005
intro 16006
gen 16007
mp 15952 15965 16008
intro 16009
dne 16010
gen 16011
gen 16012
gen 16013
mp 719 15950 16014
intro 16015
mp 707 1617 10657
intro 16017
dne 16018
mp 596 1617 16019
mp 705 1617 1617
intro 16021
intro 16022
mp 707 1617 16023
intro 16024
dne 16025
spec 833 1 1617
= 606 1
= 1 10670
subst 16029 701 142 1617 10680
subst 16028 701 598 10681 16030
mp 599 16027 16031
intro 16032
mp 835 1617 16033
intro 16034
gen 16035
mp 704 16026 16036
intro 16037
dne 16038
mp 602 16020 16039
intro 16040
intro 16041
gen 16042
gen 16043
gen 16044
gen 16045
mp 713 16016 16046
intro 16047
= 687 183
imp 16049 89
all 16050
imp 16051 89
imp 16052 89
imp 685 16053
imp 16054 89
imp 16055 89
all 16056
imp 16057 89
imp 697 16058
all 16059
= 7 183
imp 16061 89
all 16062
imp 16063 89
+ 15169 5
= 16065 0
imp 16066 89
all 16067
imp 16068 89
imp 16069 89
imp 16064 16070
imp 16071 89
imp 16072 89
all 16073
imp 16074 89
ind 697
+ 58 0
= 16077 0
imp 16078 89
all 16079
imp 16080 89
imp 16081 89
imp 646 16082
imp 16083 89
spec 16073 0 1617
mp 646 1617 14394
* 208 0
+ 16087 0
= 16088 0
spec 16079 0 1617
* 6 0
+ 16091 0
= 16092 1
mul0 208
law 16094
add0 16087
law 16096
subst 16093 16087 0 16095 16097
mp 16089 16090 16098
intro 16099
mp 16081 16086 16100
intro 16101
mp 16084 16085 16102
intro 16103
mp 16075 16076 16104
+ 935 5
= 16106 428
imp 16107 89
all 16108
imp 16109 89
imp 16110 89
imp 13502 16111
imp 16112 89
imp 16113 89
all 16114
imp 16115 89
mp 691 1617 1617
intro 16117
intro 16118
mp 693 1617 16119
intro 16120
dne 16121
+ 10717 5
= 16123 312
imp 16124 89
all 16125
imp 16126 89
imp 16127 89
imp 13589 16128
imp 16129 89
imp 16130 89
all 16131
imp 16132 89
= 6 428
imp 16134 89
= 8530 312
imp 16136 89
all 16137
imp 16138 89
+ 935 183
= 16140 428
imp 16141 89
all 16142
imp 16143 89
imp 16144 89
imp 16139 16145
imp 16146 89
spec 16131 6 1617
imp 1732 89
= 434 5
imp 16150 89
all 16151
imp 16152 89
imp 16149 16153
imp 7791 16154
spec 225 6 1617
spec 16155 428 16156
mp 9851 16157 1617
mp 16135 16158 1617
mp 16139 1617 16159
+ 686 6
= 16161 183
spec 16142 1 1617
+ 932 183
= 16164 1
s 687
s 10702
= 16167 208
refl 16166
law 16169
subst 16168 687 17 1617 16170
addS 686 5
law 16172
subst 16165 16166 183 16171 16173
mp 16162 16163 16174
intro 16175
mp 16144 16160 16176
intro 16177
mp 16147 16148 16178
intro 16179
mp 16133 1617 16180
intro 16181
+ 935 0
= 16183 428
imp 16184 89
all 16185
imp 16186 89
imp 16187 89
imp 11425 16188
imp 16189 89
spec 16131 0 1617
spec 646 127 1617
mp 11425 1617 16192
* 428 208
+ 16194 0
= 16195 183
spec 16185 208 1617
+ 11136 0
= 16198 1
+ 686 428
= 10981 1
+ 64 1
+ 64 183
= 16202 16203
= 1 312
subst 1731 6 428 1617 1755
refl 428
law 16207
subst 16205 428 6 16206 16208
+ 58 6
refl 16210
law 16211
subst 16204 6 428 16209 16212
subst 16201 16161 183 16174 16213
mulS 428 1
law 16215
add0 16194
law 16217
subst 16199 16194 16200 16216 16218
subst 16199 16200 183 16214 16219
mp 16196 16197 16220
intro 16221
mp 16187 16193 16222
intro 16223
mp 16190 16191 16224
intro 16225
mp 16133 1617 16226
intro 16227
mp 16135 16182 16228
intro 16229
dne 16230
mp 16133 1617 16231
intro 16232
gen 16233
mp 690 16122 16234
intro 16235
dne 16236
intro 16237
mp 693 1617 10871
intro 16239
dne 16240
mp 685 16238 16241
mp 16116 1617 16242
intro 16243
gen 16244
mp 696 1617 16245
intro 16246
dne 16247
intro 16248
gen 16249
mp 16060 16105 16250
gen 16251
mp 699 16048 16252
intro 16253
= 8 428
imp 16255 89
all 16256
imp 16257 89
imp 16258 240
imp 284 16259
all 16260
imp 16261 671
imp 16262 89
imp 16263 89
imp 284 16264
imp 16265 89
imp 16266 89
all 16267
imp 16268 89
imp 679 16269
all 16270
imp 1596 240
imp 284 16272
all 16273
imp 16274 215
imp 16275 89
imp 16276 89
imp 284 16277
imp 16278 89
imp 16279 89
all 16280
imp 16281 89
ind 679
= 59 183
imp 16284 89
all 16285
imp 16286 89
imp 1596 16287
imp 284 16288
all 16289
imp 117 89
imp 16290 16291
imp 16292 89
imp 16293 89
imp 646 16294
imp 16295 89
spec 16280 208 1617
= 280 0
imp 16298 89
all 16299
imp 16300 89
spec 196 0 1617
imp 123 284
imp 321 16303
all 16304
spec 140 51 1617
spec 16305 1 16306
spec 16304 0 16307
mp 284 16308 1617
mp 1596 16309 1617
mp 16301 16302 16310
intro 16311
dne 16312
intro 16313
intro 16314
gen 16315
mp 16290 1617 16316
mp 117 16317 10493
intro 16318
mp 16293 16086 16319
intro 16320
mp 16296 16297 16321
intro 16322
mp 16282 16283 16323
= 8 312
imp 16325 89
all 16326
imp 16327 89
imp 16328 240
imp 284 16329
all 16330
imp 999 89
imp 16331 16332
imp 16333 89
imp 16334 89
imp 284 16335
imp 16336 89
imp 16337 89
all 16338
imp 16339 89
* 5 183
= 280 16341
imp 16342 89
all 16343
imp 16344 89
* 17 428
= 59 16346
imp 16347 89
all 16348
imp 16349 89
imp 16258 16350
imp 284 16351
all 16352
= 128 16341
imp 16354 89
all 16355
imp 16356 89
imp 16357 89
imp 16353 16358
imp 16359 89
imp 16360 89
imp 16345 16361
imp 16362 89
spec 16338 15628 1617
= 280 183
imp 16365 89
all 16366
imp 16367 89
spec 653 6 5961
mp 284 16369 1617
spec 646 5 1617
mp 16368 16370 16371
mp 16345 1617 16372
imp 1731 89
= 70 127
imp 16375 89
all 16376
imp 16377 89
= 70 163
imp 16379 89
all 16380
imp 16381 89
imp 16378 16382
spec 662 1 1617
spec 661 5 16384
spec 16383 183 16385
imp 745 521
imp 284 16387
spec 16388 1 1617
mp 284 16389 1617
spec 361 17 13708
spec 224 183 13706
mp 16258 16392 1617
mp 16374 16393 1617
mp 685 16391 16394
mp 667 16390 16395
mp 240 16386 16396
mp 16350 1617 16397
intro 16398
= 64 16341
spec 16348 5 1617
= 8198 16346
subst 243 1 183 1617 5405
* 1 428
= 686 16404
spec 66 183 1617
spec 16405 5 16406
subst 16402 183 1 16403 16407
mp 16400 16401 16408
intro 16409
mp 16350 1617 16410
intro 16411
mp 16374 16399 16412
intro 16413
dne 16414
intro 16415
intro 16416
gen 16417
mp 16353 1617 16418
= 8 16341
imp 16420 89
all 16421
imp 16422 89
spec 9640 1 9641
spec 11377 15628 16424
mp 136 16425 1617
spec 290 1 1617
spec 289 6 16427
mp 16368 16428 16371
mp 16423 16426 16429
mp 16357 16419 16430
intro 16431
mp 16360 16373 16432
intro 16433
mp 16363 16364 16434
intro 16435
intro 16436
mp 136 1617 1617
intro 16438
intro 16439
mp 672 1617 16440
intro 16441
dne 16442
mp 136 16437 16443
intro 16444
mp 670 1617 1617
intro 16446
intro 16447
mp 672 1617 16448
intro 16449
dne 16450
mp 670 16445 16451
intro 16452
mp 673 1617 1617
intro 16454
intro 16455
mp 675 1617 16456
intro 16457
dne 16458
mp 673 16453 16459
intro 16460
mp 675 1617 9808
intro 16462
dne 16463
mp 284 16461 16464
intro 16465
mp 676 16466 1617
mp 16340 1617 16467
intro 16468
gen 16469
mp 678 1617 16470
intro 16471
dne 16472
intro 16473
gen 16474
mp 16271 16324 16475
gen 16476
mp 681 16254 16477
intro 16478
= 4570 730
imp 16480 89
all 16481
imp 16482 89
* 127 64
= 16484 69
spec 16481 64 1617
* 142 12530
= 16487 1
* 364 5
* 5196 17
= 16490 8198
refl 16489
law 16492
subst 16491 364 17 1617 16493
= 1 16490
spec 6865 5 6871
subst 16495 16489 16484 16496 16493
subst 16488 16489 69 16494 16497
mp 16485 16486 16498
intro 16499
mp 16483 1617 16500
intro 16501
gen 16502
mp 367 1617 16503
intro 16504
dne 16505
intro 16506
gen 16507
gen 16508
gen 16509
mp 663 16479 16510
intro 16511
+ 384 1
= 16513 69
imp 16514 89
all 16515
imp 16516 89
= 16513 5
imp 16518 89
all 16519
imp 16520 89
imp 16521 284
imp 388 16522
spec 16305 384 16306
spec 16523 59 16524
= 51 384
imp 2595 284
spec 125 51 1617
spec 16527 384 16528
= 1 384
refl 384
law 16531
subst 16530 384 51 2126 16532
mp 16526 16529 16533
mp 388 16525 16534
= 16513 163
imp 16536 89
all 16537
imp 16538 89
imp 284 16539
imp 862 16540
= 11432 5196
imp 16542 89
all 16543
imp 16544 89
imp 123 16545
imp 741 16546
all 16547
spec 11447 5 11448
spec 16548 51 16549
spec 16541 1 16550
mp 321 16551 1617
mp 284 16552 1617
mp 16517 16535 16553
intro 16554
intro 16555
gen 16556
gen 16557
mp 655 16512 16558
intro 16559
spec 2040 1 2041
mp 112 16561 5357
gen 16562
mp 647 16560 16563
intro 16564
= 51 579
imp 16566 89
all 16567
imp 16568 89
imp 16569 89
imp 577 16570
imp 16571 89
= 51 598
imp 16573 89
all 16574
imp 16575 89
imp 16576 89
imp 596 16577
imp 16578 89
s 6848
+ 16580 1
= 16581 612
imp 16582 89
all 16583
imp 16584 89
+ 617 6848
= 51 16586
imp 16587 89
all 16588
imp 16589 89
imp 16590 89
imp 16585 16591
imp 16592 89
imp 16579 16593
imp 590 16594
all 16595
all 16596
imp 16572 89
imp 16597 16598
imp 16599 89
imp 16600 89
imp 16572 16601
imp 16602 89
imp 16603 89
all 16604
imp 16605 89
spec 639 51 1617
s 384
= 232 16608
imp 16609 89
all 16610
imp 16611 89
* 1 16608
+ 16613 51
= 51 16614
imp 16615 89
all 16616
imp 16617 89
imp 16618 89
imp 16612 16619
imp 16620 89
* 183 51
s 16622
= 7 16623
imp 16624 89
all 16625
imp 16626 89
* 1 16623
+ 16628 5
= 51 16629
imp 16630 89
all 16631
imp 16632 89
imp 16633 89
imp 16627 16634
imp 16635 89
s 12507
+ 16637 1
* 610 51
s 16639
= 16638 16640
imp 16641 89
all 16642
imp 16643 89
* 1 16640
+ 16645 12507
= 51 16646
imp 16647 89
all 16648
imp 16649 89
imp 16650 89
imp 16644 16651
imp 16652 89
imp 16636 16653
imp 590 16654
all 16655
all 16656
imp 16621 89
imp 16657 16658
imp 16659 89
imp 16660 89
imp 16621 16661
imp 16662 89
spec 16604 51 1617
= 2600 16608
spec 16610 0 1617
= 1 16608
= 16608 1
= 16608 208
refl 16608
law 16670
subst 16669 384 51 2126 16671
subst 16668 231 1644 1693 16672
subst 16667 16608 1644 16673 16671
subst 2603 1644 16608 16674 2612
mp 16665 16666 16675
intro 16676
mp 16612 1617 16677
* 0 16608
+ 16679 51
= 51 16680
spec 16616 0 1617
= 1 16680
= 16680 1
+ 0 51
spec 3 51 1617
= 16680 1700
= 16679 1
* 0 1644
spec 49 1644 1617
= 16679 48
refl 16679
law 16692
subst 16691 16608 1644 16673 16693
subst 16688 16689 0 16690 16694
refl 16680
law 16696
subst 16687 16679 0 16695 16697
subst 16684 16685 51 16686 16698
subst 16683 16680 51 16699 16697
mp 16681 16682 16700
intro 16701
mp 16618 16678 16702
intro 16703
mp 16621 1617 16704
mp 16657 1617 9907
mp 16621 16706 16704
intro 16707
mp 16660 16705 16708
intro 16709
mp 16663 16664 16710
intro 16711
mp 16606 16607 16712
intro 16713
gen 16714
mp 642 16565 16715
intro 16716
spec 359 1 1617
mp 236 16718 1617
mp 354 1617 1617
intro 16720
intro 16721
mp 357 16719 16722
intro 16723
dne 16724
mp 250 16725 1617
imp 1615 89
= 408 142
imp 16728 89
all 16729
imp 16730 89
imp 16731 89
imp 866 16732
imp 16733 89
imp 16734 89
imp 249 16735
imp 16736 89
imp 16737 89
all 16738
imp 16739 89
spec 558 1 1617
= 5 17
imp 7791 8787
spec 204 5 1617
spec 16743 17 16744
mp 338 16745 1617
= 12530 1
subst 6631 59 64 13915 6655
subst 16747 59 17 1617 16748
= 17 8198
subst 243 1 51 1617 5405
= 1 7685
refl 572
law 16753
subst 16752 572 5 13298 16754
subst 16750 51 1 16751 16755
subst 5372 64 17 16749 16756
mp 16742 16746 16757
intro 16758
mp 242 16741 16759
= 408 606
imp 16761 89
all 16762
imp 16763 89
imp 16764 89
imp 749 16765
imp 16766 89
imp 16767 89
imp 249 16768
imp 16769 89
imp 16770 89
all 16771
imp 16772 89
spec 16771 1 1617
imp 372 273
imp 16378 16775
spec 376 1 1617
spec 375 5 16777
spec 16776 127 16778
mp 240 16779 1617
= 12530 127
spec 4150 17 1617
= 12509 1
= 1 730
refl 69
law 16785
subst 16784 69 12530 14090 16786
subst 16783 69 127 1617 16787
mp 16781 16782 16788
intro 16789
mp 4152 16780 16790
mp 866 1617 16791
= 482 142
imp 16793 89
all 16794
imp 16795 89
= 408 481
imp 16797 89
all 16798
imp 16799 89
= 482 1551
imp 16801 89
all 16802
imp 16803 89
+ 1551 1
= 16805 5
imp 16806 89
all 16807
imp 16808 89
imp 16809 2269
imp 16804 16810
= 16805 17
imp 16812 89
all 16813
imp 16814 89
imp 123 16809
imp 16815 16816
all 16817
spec 140 2284 1617
spec 16818 399 16819
spec 16811 127 16820
= 482 163
imp 16822 89
all 16823
imp 16824 89
imp 123 16825
imp 756 16826
+ 730 1
= 16828 5196
imp 16829 89
all 16830
imp 16831 89
imp 123 16832
imp 14399 16833
all 16834
spec 172 1 1617
spec 171 5 16836
spec 16835 1 16837
spec 16827 5 16838
= 0 127
spec 5808 127 5809
imp 236 284
imp 1853 16842
spec 16305 231 16306
spec 16843 127 16844
spec 117 51 1617
mp 1853 16845 16846
mp 3330 16847 1617
mp 741 16841 16848
refl 127
law 16850
subst 4559 127 0 1617 16851
mp 16840 16849 16852
intro 16853
= 1316 0
spec 49 17 1617
subst 16855 0 5 5393 16856
= 1 12509
refl 12530
law 16859
subst 16858 12530 127 16788 16860
subst 4836 12530 0 16857 16861
mp 4420 16854 16862
intro 16863
mp 275 5386 16864
mp 219 16839 16865
mp 219 16866 16865
mp 16800 16821 16867
= 13887 142
imp 16869 89
all 16870
imp 16871 89
= 482 12509
imp 16873 89
all 16874
imp 16875 89
= 16805 5449
imp 16877 89
all 16878
imp 16879 89
= 12583 5
imp 16881 89
all 16882
imp 16883 89
imp 16884 16809
imp 16880 16885
+ 12533 1
= 16887 17
imp 16888 89
all 16889
imp 16890 89
= 16887 5
imp 16892 89
all 16893
imp 16894 89
imp 123 16895
imp 16891 16896
all 16897
spec 140 399 1617
spec 16898 12530 16899
spec 16886 127 16900
= 16805 163
imp 16902 89
all 16903
imp 16904 89
imp 136 16905
imp 13524 16906
= 162 5196
imp 16908 89
all 16909
imp 16910 89
imp 123 16911
imp 11417 16912
all 16913
= 2203 127
imp 16915 89
all 16916
imp 16917 89
= 5162 163
imp 16919 89
all 16920
imp 16921 89
imp 123 16922
imp 16918 16923
all 16924
all 16925
spec 172 5 1617
spec 16926 5 16927
spec 16914 5 16928
spec 16907 17 16929
mp 9843 16930 9845
= 128 428
imp 16932 89
all 16933
imp 16934 89
imp 7791 136
imp 16935 16936
spec 11378 6 11379
spec 16937 17 16938
spec 117 5 1617
mp 10488 16939 16940
imp 132 89
imp 16332 11258
spec 393 17 1617
spec 16943 5 16944
mp 16942 16945 1617
mp 338 16941 16946
mp 756 16931 16947
mp 16876 16901 16948
imp 16783 16884
spec 125 12530 1617
spec 16950 127 16951
mp 16781 16952 16788
mp 16872 16949 16953
mp 16796 16868 16954
mp 16731 16792 16955
intro 16956
mp 16734 4928 16957
intro 16958
mp 16737 16774 16959
intro 16960
intro 16961
mp 240 1617 1617
intro 16963
intro 16964
mp 553 1617 16965
intro 16966
dne 16967
mp 240 16962 16968
intro 16969
mp 553 1617 4930
intro 16971
dne 16972
mp 249 16970 16973
intro 16974
mp 554 16975 1617
mp 16773 1617 16976
intro 16977
gen 16978
mp 556 16760 16979
intro 16980
dne 16981
mp 16740 1617 16982
intro 16983
imp 249 522
imp 16985 89
imp 16986 89
all 16987
spec 558 5 1617
spec 204 1 1617
spec 203 17 16990
mp 342 16991 1617
= 5 64
subst 526 5 51 1617 5392
= 1 572
refl 55
law 16996
subst 16995 55 1 5485 16997
subst 16993 51 5 16994 16998
subst 119 59 17 1617 16999
mp 526 16992 17000
intro 17001
mp 453 16989 17002
= 364 142
imp 17004 89
all 17005
imp 17006 89
= 4570 5
imp 17008 89
all 17009
imp 17010 89
imp 17011 273
imp 4152 17012
spec 375 17 16777
spec 17013 127 17014
mp 521 17015 1617
= 69 127
spec 17005 5 1617
mp 17017 17018 1617
intro 17019
mp 17007 17016 17020
mp 866 1617 17021
= 16805 142
imp 17023 89
all 17024
imp 17025 89
= 408 1551
imp 17027 89
all 17028
imp 17029 89
= 482 12533
imp 17031 89
all 17032
imp 17033 89
imp 16895 2269
imp 17034 17035
spec 16818 481 16819
spec 17036 127 17037
= 482 5196
imp 17039 89
all 17040
imp 17041 89
imp 123 17042
imp 11365 17043
= 16828 5126
imp 17045 89
all 17046
imp 17047 89
imp 123 17048
imp 11369 17049
all 17050
spec 171 17 16836
spec 17051 1 17052
spec 17044 17 17053
imp 4160 89
spec 293 17 5384
mp 521 17056 1617
= 8198 0
spec 49 5 1617
subst 17058 0 17 4983 17059
subst 16784 69 127 1617 16786
subst 4836 69 0 17060 17061
mp 4420 16854 17062
intro 17063
mp 17055 17057 17064
mp 667 17054 17065
mp 667 17066 17065
mp 17030 17038 17067
= 16828 142
imp 17069 89
all 17070
imp 17071 89
= 16805 730
imp 17073 89
all 17074
imp 17075 89
= 16887 6559
imp 17077 89
all 17078
imp 17079 89
+ 6559 1
= 17081 5
imp 17082 89
all 17083
imp 17084 89
imp 17085 16895
imp 17080 17086
+ 12604 1
= 17088 17
imp 17089 89
all 17090
imp 17091 89
= 17088 5
imp 17093 89
all 17094
imp 17095 89
imp 123 17096
imp 17092 17097
all 17098
spec 140 481 1617
spec 17099 69 17100
spec 17087 127 17101
= 16887 5196
imp 17103 89
all 17104
imp 17105 89
imp 999 17106
imp 11417 17107
= 5162 5126
imp 17109 89
all 17110
imp 17111 89
imp 123 17112
imp 5203 17113
all 17114
= 2272 127
imp 17116 89
all 17117
imp 17118 89
= 5141 163
imp 17120 89
all 17121
imp 17122 89
imp 123 17123
imp 17119 17124
all 17125
all 17126
spec 172 17 1617
spec 17127 17 17128
spec 17115 17 17129
spec 17108 5 17130
mp 13524 17131 13583
mp 132 17132 1617
mp 17076 17102 17133
= 730 1
imp 17135 17085
spec 125 69 1617
spec 17136 127 17137
mp 17017 17138 1617
mp 17072 17134 17139
mp 17026 17068 17140
mp 16731 17022 17141
intro 17142
mp 16734 4928 17143
intro 17144
mp 16737 16774 17145
intro 17146
intro 17147
mp 16985 1617 4914
intro 17149
dne 17150
mp 521 17148 17151
intro 17152
mp 16985 1617 4930
intro 17154
dne 17155
mp 249 17153 17156
intro 17157
mp 16986 17158 1617
mp 16773 1617 17159
intro 17160
gen 17161
mp 16988 17003 17162
intro 17163
dne 17164
mp 16740 1617 17165
intro 17166
mp 215 16984 17167
intro 17168
dne 17169
intro 17170
mp 237 1617 1617
intro 17172
intro 17173
mp 343 1617 17174
intro 17175
dne 17176
mp 237 17171 17177
intro 17178
mp 342 1617 1617
intro 17180
intro 17181
mp 343 1617 17182
intro 17183
dne 17184
mp 342 17179 17185
intro 17186
mp 344 1617 1617
intro 17188
intro 17189
mp 346 1617 17190
intro 17191
dne 17192
mp 344 17187 17193
intro 17194
mp 338 1617 1617
intro 17196
intro 17197
mp 346 1617 17198
intro 17199
dne 17200
mp 338 17195 17201
intro 17202
mp 347 17203 1617
mp 16740 1617 17204
intro 17205
gen 17206
mp 349 1617 17207
intro 17208
dne 17209
mp 16727 1617 17210
intro 17211
gen 17212
mp 352 16726 17213
intro 17214
dne 17215
intro 17216
intro 17217
gen 17218
mp 571 16717 17219
intro 17220
imp 299 558
all 17222
all 17223
= 7 6
imp 17225 89
all 17226
imp 17227 89
imp 16064 558
spec 17223 208 1617
spec 17229 1 17230
spec 107 208 1617
mp 17228 17231 17232
gen 17233
intro 17234
all 17229
imp 17223 17236
all 17237
imp 13451 558
all 17239
ind 17223
mp 17240 17241 13490
spec 310 1 1617
imp 2596 236
imp 284 17244
spec 225 51 1617
spec 17245 1 17246
imp 5807 284
imp 112 17248
spec 225 0 1617
spec 17249 1 17250
mp 112 17251 5357
refl 0
law 17253
subst 206 0 1 1617 17254
mp 206 1617 17255
intro 17256
mp 5807 17252 17257
mp 284 17247 17258
refl 51
law 17260
subst 241 51 1 1617 17261
mp 241 1617 17262
intro 17263
mp 2596 17259 17264
mp 236 17243 17265
mp 250 17266 1617
imp 16988 89
imp 342 558
spec 17269 1 1617
mp 299 17270 1617
spec 2597 1 2598
mp 236 17272 1617
mp 2595 17273 16751
intro 17274
mp 242 17271 17275
imp 866 89
imp 249 17277
imp 17278 89
imp 17279 89
all 17280
imp 17281 89
spec 17280 1 1617
spec 16776 17 16778
mp 240 17284 1617
mp 16378 17285 1617
mp 521 4928 17286
intro 17287
mp 16986 17283 17288
intro 17289
intro 17290
mp 240 17291 16968
intro 17292
mp 249 17293 16973
intro 17294
mp 554 17295 1617
mp 17282 1617 17296
intro 17297
gen 17298
mp 556 17276 17299
intro 17300
dne 17301
intro 17302
mp 299 1617 1617
intro 17304
intro 17305
mp 301 1617 17306
intro 17307
dne 17308
mp 299 17303 17309
intro 17310
mp 301 1617 2589
intro 17312
dne 17313
mp 236 17311 17314
intro 17315
mp 302 1617 1617
intro 17317
intro 17318
mp 304 1617 17319
intro 17320
dne 17321
mp 302 17316 17322
intro 17323
mp 304 1617 16965
intro 17325
dne 17326
mp 240 17324 17327
intro 17328
mp 305 17329 1617
mp 17268 1617 17330
intro 17331
gen 17332
mp 307 17267 17333
intro 17334
dne 17335
mp 557 1617 17336
intro 17337
imp 92 89
imp 249 17339
imp 17340 89
spec 555 1 1617
spec 92 1 1617
mp 92 4928 17343
intro 17344
mp 17341 17342 17345
intro 17346
mp 557 1617 17347
intro 17348
mp 250 17338 17349
intro 17350
dne 17351
mp 557 1617 17352
intro 17353
imp 2643 89
imp 552 17355
imp 17356 89
spec 555 231 1617
mp 552 1617 1617
spec 102 231 1617
subst 2643 0 1 5414 17360
mp 2643 17359 17361
intro 17362
mp 17357 17358 17363
intro 17364
mp 557 1617 17365
intro 17366
mp 207 17354 17367
intro 17368
dne 17369
intro 17370
intro 17371
imp 11258 558
spec 17373 1 1617
imp 136 201
imp 338 17375
spec 13480 5 13481
spec 17376 17 17377
mp 299 17378 1617
spec 8796 17 8797
mp 950 17380 1617
mp 756 17379 17381
mp 342 17374 17382
intro 17383
gen 17384
mp 17223 17372 17385
intro 17386
gen 17387
intro 17388
gen 17389
mp 17238 17242 17390
mp 17224 17235 17391
mp 559 17221 17392
intro 17393
= 8 51
imp 17395 89
all 17396
imp 17397 89
imp 545 89
imp 17398 17399
imp 236 17400
all 17401
= 1619 2071
imp 17403 89
all 17404
imp 17405 89
= 1619 402
imp 17407 89
all 17408
imp 17409 89
imp 219 17399
imp 236 17411
all 17412
imp 17413 552
imp 17410 17414
imp 541 17415
spec 536 231 1617
spec 17416 51 17417
mp 541 17418 2615
+ 1554 51
= 17420 2071
spec 17404 51 1617
= 17420 1
= 1 2071
subst 17424 2071 2073 2179 2176
= 17420 1700
refl 17420
law 17427
subst 17426 1554 1645 1698 17428
subst 17423 2076 2073 2088 17429
subst 17423 2073 2071 17425 17430
mp 17421 17422 17431
intro 17432
mp 17406 17419 17433
= 232 51
imp 17435 89
all 17436
imp 17437 89
spec 196 51 1617
spec 1636 1 1637
spec 1635 51 17440
mp 236 17441 1617
mp 17398 17442 1617
mp 17438 17439 17443
intro 17444
intro 17445
intro 17446
gen 17447
mp 17402 17434 17448
mp 552 17394 17449
intro 17450
= 313 402
imp 17452 89
all 17453
imp 17454 89
imp 17455 89
imp 16731 17456
imp 17457 89
imp 17458 123
all 17459
imp 17460 522
imp 236 17461
all 17462
imp 17463 89
imp 462 17464
imp 17465 89
imp 532 17466
imp 17466 532
imp 17468 89
imp 17467 17469
spec 516 5 1617
mp 17468 1617 1617
intro 17472
intro 17473
mp 17470 17471 17474
intro 17475
dne 17476
mp 462 1617 1617
imp 667 17277
imp 236 17479
spec 17480 1 1617
mp 236 17481 1617
imp 7791 89
imp 17483 667
spec 397 5 1617
spec 17484 1 17485
imp 17458 89
all 17487
spec 450 17 1617
= 313 142
imp 17490 89
all 17491
imp 17492 89
spec 196 127 1617
* 428 428
+ 17495 1
= 17496 142
imp 17497 89
all 17498
imp 17499 89
= 313 17495
imp 17501 89
all 17502
imp 17503 89
* 312 312
= 1785 17505
imp 17506 89
all 17507
imp 17508 89
+ 17505 1
= 17510 5
imp 17511 89
all 17512
imp 17513 89
imp 17514 2221
imp 17509 17515
= 2664 17
imp 17517 89
all 17518
imp 17519 89
= 2664 5
imp 17521 89
all 17522
imp 17523 89
imp 123 17524
imp 17520 17525
all 17526
* 183 183
spec 140 428 1617
spec 17527 17528 17529
spec 17516 127 17530
mp 17504 17531 1617
= 17496 399
imp 17533 89
all 17534
imp 17535 89
= 17510 481
imp 17537 89
all 17538
imp 17539 89
imp 2269 17514
imp 17540 17541
* 927 927
+ 17543 1
= 17544 17
imp 17545 89
all 17546
imp 17547 89
= 17544 5
imp 17549 89
all 17550
imp 17551 89
imp 123 17552
imp 17548 17553
all 17554
spec 140 17528 1617
spec 17555 2284 17556
spec 17542 127 17557
= 17510 69
imp 17559 89
all 17560
imp 17561 89
imp 2211 17562
imp 7797 17563
= 1785 127
imp 17565 89
all 17566
imp 17567 89
= 11022 163
imp 17569 89
all 17570
imp 17571 89
imp 123 17572
imp 17568 17573
all 17574
= 2664 127
imp 17576 89
all 17577
imp 17578 89
= 11091 163
imp 17580 89
all 17581
imp 17582 89
imp 123 17583
imp 17579 17584
all 17585
all 17586
spec 172 183 1617
spec 17587 1 17588
spec 17575 183 17589
spec 17564 1 17590
imp 136 2211
imp 317 17592
spec 2224 5 2225
spec 17593 1 17594
mp 13477 17595 1617
= 1785 402
imp 17597 89
all 17598
imp 17599 89
imp 17600 89
imp 16764 17601
imp 17602 89
imp 17603 136
spec 17604 1 1617
mp 17458 17605 1617
mp 123 17596 17606
mp 7791 17591 17607
mp 7791 17608 17607
mp 17536 17558 17609
mp 16731 1617 1617
intro 17611
intro 17612
mp 17457 1617 17613
intro 17614
dne 17615
mp 16731 17610 17616
mp 17500 17532 17617
mp 17493 17494 17618
mp 89 1617 17619
intro 17620
gen 17621
mp 17488 17489 17622
intro 17623
dne 17624
intro 17625
mp 395 17486 17626
mp 219 17482 17627
mp 521 17628 1617
intro 17629
intro 17630
intro 17631
gen 17632
mp 17463 17478 17633
intro 17634
mp 17466 17477 17635
intro 17636
intro 17637
intro 17638
gen 17639
gen 17640
mp 537 17451 17641
intro 17642
mp 236 1617 2592
imp 498 89
all 17645
spec 450 5 1617
imp 7791 250
imp 1977 17648
imp 372 17649
spec 466 5 1617
spec 17650 17 17651
mp 16378 17652 1617
mp 462 17653 1617
= 491 183
imp 17655 89
all 17656
imp 17657 89
imp 201 7791
imp 17658 17659
spec 7800 208 7801
spec 17660 17 17661
spec 11355 1 11356
imp 17458 136
spec 17664 1 1617
mp 498 17665 1617
mp 123 17663 17666
mp 188 17662 17667
imp 17458 11258
spec 479 17 1617
mp 1977 1617 1617
intro 17671
intro 17672
mp 4399 1617 17673
intro 17674
dne 17675
mp 1977 17670 17676
spec 17669 1 17677
mp 498 17678 1617
mp 342 17668 17679
mp 338 17654 17680
mp 4400 17681 1617
mp 89 1617 17682
intro 17683
gen 17684
mp 17646 17647 17685
intro 17686
dne 17687
intro 17688
intro 17689
intro 17690
gen 17691
mp 508 17644 17692
intro 17693
intro 17694
mp 512 1617 17695
mp 236 17243 1617
mp 250 17697 1617
imp 17603 123
all 17699
imp 17700 17277
imp 236 17701
spec 17702 1 1617
spec 278 1 1617
spec 277 17 17704
= 64 17
spec 519 5 1617
mp 17706 17707 16749
intro 17708
mp 521 17705 17709
= 0 17
spec 5808 17 5809
spec 16843 17 16844
mp 1853 17713 16846
mp 1977 17714 1617
mp 862 17712 17715
mp 17711 17716 4983
intro 17717
mp 17055 17710 17718
mp 206 17719 17255
intro 17720
mp 5807 17252 17721
mp 284 17247 17722
subst 6632 51 1 16751 6652
subst 6631 59 5 17724 6655
subst 5372 59 17 1617 17725
mp 16742 16746 17726
intro 17727
mp 241 17728 17262
intro 17729
mp 2596 17723 17730
mp 236 17703 17731
= 16805 606
imp 17733 89
all 17734
imp 17735 89
imp 17736 17604
= 482 881
imp 17738 89
all 17739
imp 17740 89
= 408 881
imp 17742 89
all 17743
imp 17744 89
= 2664 402
imp 17746 89
all 17747
imp 17748 89
imp 17749 89
imp 17745 17750
imp 17751 89
imp 17752 123
imp 17741 17753
all 17754
spec 502 127 1617
spec 17755 5 17756
spec 17737 1 17757
= 482 730
imp 17759 89
all 17760
imp 17761 89
= 16805 6559
imp 17763 89
all 17764
imp 17765 89
imp 17085 16809
imp 17766 17767
spec 16898 69 16899
spec 17768 127 17769
= 16805 5196
imp 17771 89
all 17772
imp 17773 89
imp 136 17774
imp 14399 17775
= 143 606
imp 17777 89
all 17778
imp 17779 89
= 162 5126
imp 17781 89
all 17782
imp 17783 89
imp 123 17784
imp 17780 17785
all 17786
spec 16926 17 16927
spec 17787 5 17788
spec 17776 5 17789
imp 16332 745
spec 221 17 1617
spec 17791 5 17792
mp 16942 17793 1617
mp 756 17790 17794
mp 9843 17795 9845
mp 17762 17770 17796
mp 17072 17797 17139
mp 16796 17758 17798
mp 17458 17799 1617
intro 17800
gen 17801
mp 17460 17732 17802
mp 521 17803 17709
mp 89 1617 17804
intro 17805
all 17664
spec 17702 5 1617
mp 462 17808 1617
= 16887 606
imp 17810 89
all 17811
imp 17812 89
imp 17603 999
imp 17813 17814
spec 17755 17 17756
spec 17815 1 17816
mp 17026 17817 17140
mp 17458 17818 1617
intro 17819
gen 17820
mp 17807 17809 17821
mp 16378 17822 1617
mp 89 1617 17823
intro 17824
mp 215 17806 17825
intro 17826
dne 17827
mp 89 1617 17828
intro 17829
gen 17830
mp 239 1617 17831
intro 17832
dne 17833
intro 17834
mp 299 17835 17309
intro 17836
mp 236 17837 17314
intro 17838
mp 302 17839 17322
intro 17840
mp 240 17841 17327
intro 17842
mp 305 17843 1617
mp 89 1617 17844
intro 17845
gen 17846
mp 307 17698 17847
intro 17848
dne 17849
intro 17850
dne 17851
intro 17852
mp 508 1617 1617
intro 17854
intro 17855
mp 510 1617 17856
intro 17857
dne 17858
mp 508 17853 17859
intro 17860
mp 510 1617 2589
intro 17862
dne 17863
mp 236 17861 17864
intro 17865
mp 511 17866 1617
intro 17867
mp 513 17696 17868
intro 17869
gen 17870
mp 517 17643 17871
intro 17872
spec 397 1 1617
spec 396 5 17874
+ 402 1
= 17876 127
imp 17877 89
all 17878
imp 17879 89
= 313 17528
imp 17881 89
all 17882
imp 17883 89
+ 17528 1
= 17885 5
imp 17886 89
all 17887
imp 17888 89
imp 17889 2211
imp 17884 17890
spec 2224 15198 2225
spec 17891 17 17892
mp 495 1617 1617
intro 17894
intro 17895
mp 497 1617 17896
intro 17897
dne 17898
mp 495 17893 17899
= 17876 481
imp 17901 89
all 17902
imp 17903 89
= 17885 1551
imp 17905 89
all 17906
imp 17907 89
imp 16809 17889
imp 17908 17909
= 17496 17
imp 17911 89
all 17912
imp 17913 89
= 17496 5
imp 17915 89
all 17916
imp 17917 89
imp 123 17918
imp 17914 17919
all 17920
spec 140 15198 1617
spec 17921 399 17922
spec 17910 17 17923
= 17885 163
imp 17925 89
all 17926
imp 17927 89
imp 201 17928
imp 338 17929
+ 14663 1
= 17931 5196
imp 17932 89
all 17933
imp 17934 89
imp 123 17935
imp 2198 17936
all 17937
+ 14507 1
= 17939 163
imp 17940 89
all 17941
imp 17942 89
imp 123 17943
imp 317 17944
all 17945
all 17946
spec 172 208 1617
spec 17947 5 17948
spec 17938 208 17949
spec 17930 5 17950
mp 299 17951 1617
mp 299 17952 1617
mp 17904 17924 17953
mp 486 17954 1617
mp 17880 17900 17955
mp 2193 2194 17956
intro 17957
mp 300 17875 17958
intro 17959
intro 17960
gen 17961
gen 17962
gen 17963
mp 503 17873 17964
intro 17965
imp 498 342
imp 1977 17967
spec 476 5 1617
spec 17968 1 17969
mp 462 17970 1617
mp 427 17971 1617
intro 17972
gen 17973
intro 17974
gen 17975
mp 480 17966 17976
intro 17977
imp 671 342
spec 393 5 1617
spec 17979 1 17980
= 482 17
imp 17982 89
all 17983
imp 17984 89
= 184 481
imp 17986 89
all 17987
imp 17988 89
= 491 1551
imp 17990 89
all 17991
imp 17992 89
imp 16809 7791
imp 17993 17994
spec 7800 399 7801
spec 17995 5 17996
spec 472 5 1617
mp 462 17998 1617
mp 17989 17997 17999
= 482 399
imp 18001 89
all 18002
imp 18003 89
= 16805 481
imp 18005 89
all 18006
imp 18007 89
imp 2269 16809
imp 18008 18009
spec 16898 2284 16899
spec 18010 5 18011
= 16805 69
imp 18013 89
all 18014
imp 18015 89
imp 136 18016
imp 132 18017
spec 16926 1 16927
spec 170 5 18019
spec 18018 1 18020
mp 123 18021 1617
mp 123 18022 1617
mp 18004 18012 18023
mp 420 1617 1617
intro 18025
intro 18026
mp 426 1617 18027
intro 18028
dne 18029
mp 420 18024 18030
mp 17985 18000 18031
mp 9888 9889 18032
intro 18033
mp 215 17981 18034
intro 18035
intro 18036
gen 18037
gen 18038
mp 477 17978 18039
intro 18040
+ 573 1
= 18042 399
imp 18043 89
all 18044
imp 18045 89
= 7 573
imp 18047 89
all 18048
imp 18049 89
= 184 7686
imp 18051 89
all 18052
imp 18053 89
+ 7686 1
= 18055 5
imp 18056 89
all 18057
imp 18058 89
imp 18059 201
imp 18054 18060
s 55
spec 13480 18062 13481
spec 18061 2284 18063
= 208 18062
imp 14436 201
spec 125 208 1617
spec 18066 18062 18067
= 1 573
= 573 1
= 573 208
refl 18062
law 18072
subst 18071 55 1 5485 18073
subst 18070 208 1700 14453 18074
subst 18070 1700 280 14438 18075
subst 18069 18062 280 18076 18073
subst 14436 280 18062 18077 14454
mp 18065 18068 18078
mp 18050 18064 18079
= 18055 481
imp 18081 89
all 18082
imp 18083 89
imp 2269 18059
imp 18084 18085
+ 2293 1
= 18087 17
imp 18088 89
all 18089
imp 18090 89
= 18087 5
imp 18092 89
all 18093
imp 18094 89
imp 123 18095
imp 18091 18096
all 18097
spec 140 18062 1617
spec 18098 2284 18099
spec 18086 2284 18100
= 18055 69
imp 18102 89
all 18103
imp 18104 89
imp 123 18105
imp 321 18106
imp 462 18107
= 18055 163
imp 18109 89
all 18110
imp 18111 89
imp 123 18112
imp 321 18113
imp 1977 18114
all 18115
all 18116
spec 333 51 1617
spec 18117 1 18118
spec 18116 1 18119
spec 18108 1 18120
mp 236 18121 1617
spec 16843 1 16844
mp 1853 18123 16846
mp 236 18124 1617
mp 284 18122 18125
mp 107 18126 13437
mp 18046 18101 18127
= 2284 2284
= 399 1
imp 18130 2269
spec 125 2284 1617
spec 18131 2284 18132
refl 2284
law 18134
mp 18129 18133 18135
mp 412 18128 18136
mp 18046 18080 18137
intro 18138
gen 18139
mp 473 18041 18140
intro 18141
imp 8054 89
imp 8787 250
imp 18143 18144
imp 372 18145
spec 457 5 1617
spec 18146 1 18147
mp 273 18148 1617
= 51 5
spec 2597 5 2598
mp 462 18151 1617
mp 18150 18152 16994
intro 18153
mp 453 18149 18154
spec 16743 1 16744
mp 201 18156 1617
mp 202 18155 18157
intro 18158
intro 18159
intro 18160
gen 18161
gen 18162
mp 467 18142 18163
intro 18164
mp 246 1617 1617
intro 18166
intro 18167
mp 248 1617 18168
intro 18169
dne 18170
spec 245 5 18171
mp 273 18172 1617
mp 453 18173 1617
mp 119 1617 18174
intro 18175
intro 18176
intro 18177
intro 18178
gen 18179
gen 18180
mp 458 18165 18181
intro 18182
= 408 183
imp 18184 89
all 18185
imp 18186 89
= 8530 402
imp 18188 89
all 18189
imp 18190 89
imp 18191 89
imp 18187 18192
imp 18193 89
imp 18194 89
all 18195
imp 18196 89
imp 450 18197
all 18198
= 408 0
imp 18200 89
all 18201
imp 18202 89
= 280 402
imp 18204 89
all 18205
imp 18206 89
imp 18207 89
imp 18203 18208
imp 18209 89
imp 18210 89
all 18211
imp 18212 89
ind 450
spec 18211 0 1617
mp 391 18215 1617
intro 18216
mp 18213 18214 18217
= 408 312
imp 18219 89
all 18220
imp 18221 89
+ 1159 1
= 18223 402
imp 18224 89
all 18225
imp 18226 89
imp 18227 89
imp 18222 18228
imp 18229 89
imp 18230 89
all 18231
imp 18232 89
imp 498 18233
spec 446 5 1617
spec 18234 1 18235
mp 427 18236 1617
mp 444 1617 18237
intro 18238
gen 18239
mp 449 1617 18240
intro 18241
dne 18242
intro 18243
gen 18244
mp 18199 18218 18245
mp 451 18183 18246
intro 18247
= 17876 183
imp 18249 89
all 18250
imp 18251 89
* 8808 8808
= 8530 18253
imp 18254 89
all 18255
imp 18256 89
imp 18257 89
imp 18252 18258
imp 18259 89
spec 442 208 1617
* 610 610
= 7 18262
imp 18263 89
all 18264
imp 18265 89
imp 18266 89
imp 17889 18267
imp 18268 89
= 8 17528
imp 18270 89
all 18271
imp 18272 89
imp 18273 15568
imp 17889 18274
spec 229 15198 1617
spec 18275 6 18276
imp 16153 89
imp 18278 16258
spec 397 6 1617
spec 18279 15198 18280
mp 18192 18281 1617
mp 18252 18277 18282
mp 424 1617 1617
intro 18284
intro 18285
mp 426 1617 18286
intro 18287
dne 18288
mp 424 18283 18289
spec 415 208 1617
subst 18269 15198 6 18290 18291
mp 18260 18261 18292
intro 18293
mp 444 1617 18294
intro 18295
spec 442 1 1617
imp 136 2269
imp 486 18298
spec 16818 5 16819
spec 18299 6 18300
mp 420 18301 18030
mp 10488 18302 16940
mp 18187 1617 18303
mp 18191 18304 1617
intro 18305
mp 18194 18297 18306
intro 18307
mp 444 1617 18308
intro 18309
mp 18192 18296 18310
intro 18311
dne 18312
intro 18313
gen 18314
gen 18315
mp 447 18248 18316
intro 18317
spec 107 2284 1617
mp 412 1617 18319
spec 406 1 1617
mp 406 18320 18321
intro 18322
gen 18323
mp 416 18318 18324
intro 18325
s 2284
+ 1 1
+ 18327 18328
= 18329 15198
spec 404 18328 1617
+ 5 5
+ 400 18332
= 18333 1
= 1 402
subst 18335 15198 15384 15634 15631
+ 15822 18328
+ 51 399
+ 18338 18332
= 18339 1
+ 2284 18328
+ 51 18341
+ 399 18332
+ 51 18343
= 18344 280
= 18343 1
+ 2284 1
+ 1 18347
+ 399 5
+ 5 18349
= 18350 8
spec 15830 1 15831
refl 18348
law 18353
subst 18351 18347 15382 18352 18354
spec 15415 1 15416
subst 18346 18348 15383 18355 18356
refl 18342
law 18358
subst 18345 18341 15383 18357 18359
+ 18338 1
= 18361 15251
spec 1656 2284 1657
spec 18362 18328 18363
subst 18340 18342 15384 18360 18364
+ 1 18332
= 18333 18366
= 400 1
= 1 15827
= 15827 1
+ 2284 0
s 18371
+ 399 0
s 18373
= 18374 208
add0 2284
law 18376
refl 18372
law 18378
subst 18375 18371 2284 18377 18379
addS 2284 0
law 18381
subst 18370 18372 18327 18380 18382
refl 15825
law 18384
subst 18369 15825 18327 18383 18385
subst 18368 15825 15822 15832 18386
refl 18329
law 18388
subst 18367 18327 15822 18387 18389
subst 18334 18337 15384 18365 18390
subst 18334 15384 15198 18336 18391
mp 18330 18331 18392
intro 18393
gen 18394
mp 407 18326 18395
intro 18396
mp 201 1617 11217
intro 18398
dne 18399
intro 18400
gen 18401
gen 18402
mp 398 18397 18403
intro 18404
spec 224 5 13706
mp 219 18406 5253
imp 5372 136
spec 125 5 1617
spec 18408 1 18409
subst 243 1 5 1617 5405
mp 119 18410 18411
mp 123 1617 18412
intro 18413
mp 251 18407 18414
intro 18415
gen 18416
gen 18417
mp 394 18405 18418
intro 18419
+ 378 0
= 18421 0
spec 381 0 1617
= 18421 1
+ 0 0
add0 0
law 18426
= 18421 2607
mul0 0
law 18429
refl 18421
law 18431
subst 18428 378 0 18430 18432
subst 18424 18425 0 18427 18433
mp 18422 18423 18434
intro 18435
mp 383 1617 18436
= 1680 384
spec 386 0 1617
= 1680 1
subst 18440 51 384 16533 1684
mp 18438 18439 18441
intro 18442
mp 388 18437 18443
intro 18444
mp 391 18420 18445
intro 18446
= 6864 17
spec 4968 59 1617
* 606 69
= 18450 1
* 5161 5
= 18452 1
= 18452 64
refl 6863
law 18455
subst 18454 5196 127 1617 18456
subst 18453 364 17 1617 18457
= 1 18452
* 5161 1
* 606 70
= 18460 18461
spec 12398 5 12399
spec 18462 1 18463
subst 18459 6863 6864 18464 18456
subst 18451 6863 17 18458 18465
mp 18448 18449 18466
intro 18467
mp 4970 1617 18468
intro 18469
gen 18470
mp 367 1617 18471
intro 18472
dne 18473
mp 4962 1617 18474
intro 18475
gen 18476
mp 367 1617 18477
intro 18478
dne 18479
intro 18480
intro 18481
gen 18482
gen 18483
gen 18484
mp 377 18447 18485
intro 18486
+ 1729 1
= 18488 1728
imp 18489 89
all 18490
imp 18491 89
= 4999 18
imp 18493 89
all 18494
imp 18495 89
imp 18496 11375
all 18497
spec 181 5 1617
spec 18498 1 18499
spec 179 51 18500
= 184 1728
imp 18502 89
all 18503
imp 18504 89
= 18488 183
imp 18506 89
all 18507
imp 18508 89
+ 2230 1
= 18510 428
imp 18511 89
all 18512
imp 18513 89
= 18510 5
imp 18515 89
all 18516
imp 18517 89
imp 7791 18518
imp 18514 18519
+ 6966 1
= 18521 17
imp 18522 89
all 18523
imp 18524 89
= 18521 5
imp 18526 89
all 18527
imp 18528 89
imp 123 18529
imp 18525 18530
all 18531
spec 140 1728 1617
spec 18532 6 18533
spec 18520 1700 18534
= 1728 6
imp 1730 18518
spec 125 1728 1617
spec 18537 6 18538
mp 18536 18539 1757
mp 18509 18535 18540
= 7 1728
imp 18542 89
all 18543
imp 18544 89
spec 17660 1700 17661
mp 188 18546 1617
= 208 1700
spec 18066 1700 18067
subst 14439 1700 280 14438 14452
subst 14436 280 1700 18550 14454
mp 18548 18549 18551
mp 18545 18547 18552
mp 18505 18541 18553
mp 18492 18501 18554
intro 18555
gen 18556
gen 18557
mp 363 18487 18558
intro 18559
imp 11258 519
imp 18561 89
imp 18562 89
imp 9830 18563
imp 18564 89
imp 18565 89
all 18566
imp 18567 89
imp 18568 89
all 18569
imp 18570 89
imp 2291 864
imp 18572 89
imp 18573 89
imp 880 18574
imp 18575 89
imp 18576 89
all 18577
imp 18578 89
imp 18579 89
all 18580
imp 18581 89
imp 11258 16376
imp 18583 89
imp 18584 89
imp 2198 18585
imp 18586 89
imp 18587 89
all 18588
imp 18589 89
spec 18580 5 1617
spec 18588 1 1617
= 18042 127
imp 18593 89
all 18594
imp 18595 89
spec 18061 17 18063
mp 18050 18597 18079
+ 69 1
= 18599 127
imp 18600 89
all 18601
imp 18602 89
= 18042 69
imp 18604 89
all 18605
imp 18606 89
= 18055 730
imp 18608 89
all 18609
imp 18610 89
= 16828 5
imp 18612 89
all 18613
imp 18614 89
imp 18615 18059
imp 18611 18616
spec 18098 59 18099
spec 18617 17 18618
= 18055 5196
imp 18620 89
all 18621
imp 18622 89
imp 123 18623
imp 321 18624
imp 3330 18625
all 18626
spec 18117 5 18118
spec 18627 1 18628
spec 18115 1 18629
mp 462 18630 1617
mp 284 18631 17722
mp 107 18632 13437
mp 18607 18619 18633
= 69 1
imp 18635 18615
spec 125 59 1617
spec 18636 17 18637
mp 237 18638 1617
mp 18603 18634 18639
mp 18596 18598 18640
mp 342 1617 18641
mp 237 18642 1617
intro 18643
mp 344 17196 18644
intro 18645
mp 347 18592 18646
intro 18647
mp 18590 18591 18648
intro 18649
mp 18582 1617 18650
intro 18651
gen 18652
mp 239 1617 18653
intro 18654
dne 18655
intro 18656
mp 299 18657 17309
intro 18658
mp 236 18659 17314
intro 18660
mp 302 18661 17322
intro 18662
mp 240 18663 17327
intro 18664
mp 305 18665 1617
mp 18571 1617 18666
intro 18667
gen 18668
mp 307 17698 18669
intro 18670
dne 18671
intro 18672
mp 354 1617 18673
imp 4400 89
= 64 5
mp 4397 1617 1617
intro 18677
intro 18678
mp 4399 1617 18679
intro 18680
dne 18681
spec 4396 5 18682
spec 16376 1 1617
mp 237 18684 1617
intro 18685
mp 16378 18683 18686
mp 453 18687 1617
mp 16742 16746 18688
intro 18689
dne 18690
subst 526 5 51 18691 5392
subst 18676 51 5 18692 5485
subst 6631 59 1 18693 6655
subst 119 59 17 1617 18694
mp 526 16992 18695
intro 18696
intro 18697
mp 237 18698 17177
intro 18699
mp 342 18700 17185
intro 18701
mp 344 18702 17193
intro 18703
mp 338 18704 17201
intro 18705
mp 347 18706 1617
mp 18675 1617 18707
intro 18708
gen 18709
mp 349 1617 18710
intro 18711
dne 18712
mp 1616 1617 18713
intro 18714
gen 18715
mp 352 1617 18716
intro 18717
dne 18718
intro 18719
mp 355 18674 18720
intro 18721
intro 18722
gen 18723
mp 360 18560 18724
intro 18725
= 323 14507
imp 18727 89
all 18728
imp 18729 89
= 1398 2436
imp 18731 89
all 18732
imp 18733 89
+ 2436 1
= 18735 5
imp 18736 89
all 18737
imp 18738 89
= 1398 5
imp 18740 89
all 18741
imp 18742 89
imp 18739 18743
imp 18734 18744
= 6768 17
imp 18746 89
all 18747
imp 18748 89
= 6768 5
imp 18750 89
all 18751
imp 18752 89
imp 123 18753
imp 18749 18754
all 18755
spec 140 13820 1617
spec 18756 6193 18757
spec 18745 70 18758
+ 161 51
+ 18760 1
= 18761 14507
imp 18762 89
all 18763
imp 18764 89
= 323 18760
imp 18766 89
all 18767
imp 18768 89
+ 1396 51
= 1398 18770
imp 18771 89
all 18772
imp 18773 89
+ 18770 1
= 18775 5
imp 18776 89
all 18777
imp 18778 89
imp 18779 18743
imp 18774 18780
+ 163 51
spec 18756 18782 18757
spec 18781 6193 18783
= 13820 18782
= 322 1
imp 18786 18743
spec 125 13820 1617
spec 18787 18782 18788
= 1 18760
= 18760 1
spec 14697 51 14698
= 18760 1700
refl 18782
law 18794
subst 18793 163 12507 13238 18795
subst 18791 14036 13839 18792 18796
subst 18790 18782 13839 18797 18795
+ 8367 51
= 1 18799
= 18799 1
+ 8367 0
s 18802
= 18803 208
add0 12507
law 18805
refl 14042
law 18807
subst 18804 14041 12507 18806 18808
addS 12507 0
law 18810
subst 18801 14042 16637 18809 18811
refl 14036
law 18813
subst 18800 14036 16637 18812 18814
= 322 208
refl 13820
law 18817
subst 18816 163 12507 13238 18818
subst 18786 16637 14036 18815 18819
subst 18786 14036 13839 18792 18820
subst 18786 13839 18782 18798 18821
mp 18785 18789 18822
mp 18769 18784 18823
+ 161 17
+ 18825 1
= 18826 14507
imp 18827 89
all 18828
imp 18829 89
= 18761 18825
imp 18831 89
all 18832
imp 18833 89
+ 1396 127
= 18775 18835
imp 18836 89
all 18837
imp 18838 89
+ 18835 1
= 18840 5
imp 18841 89
all 18842
imp 18843 89
imp 18844 18779
imp 18839 18845
+ 6766 51
+ 18847 1
= 18848 17
imp 18849 89
all 18850
imp 18851 89
= 18848 5
imp 18853 89
all 18854
imp 18855 89
imp 123 18856
imp 18852 18857
all 18858
+ 163 5
spec 140 18782 1617
spec 18859 18860 18861
spec 18846 6193 18862
= 162 161
imp 18864 89
all 18865
imp 18866 89
+ 1396 1
= 18868 1396
imp 18869 89
all 18870
imp 18871 89
+ 1396 5
= 18775 18873
imp 18874 89
all 18875
imp 18876 89
imp 284 18877
imp 18872 18878
+ 6766 1
= 18880 6766
imp 18881 89
all 18882
imp 18883 89
+ 6766 17
+ 18885 1
+ 6766 5
= 18886 18887
imp 18888 89
all 18889
imp 18890 89
imp 123 18891
imp 18884 18892
all 18893
* 888 606
+ 18895 1
= 18896 127
imp 18897 89
all 18898
imp 18899 89
+ 18895 17
+ 18901 1
= 18902 150
imp 18903 89
all 18904
imp 18905 89
imp 123 18906
imp 18900 18907
all 18908
all 18909
spec 159 163 1617
spec 18910 163 18911
spec 18894 51 18912
spec 18879 5 18913
spec 107 163 1617
mp 18867 18914 18915
mp 321 18916 1617
mp 18834 18863 18917
= 18860 6193
= 18825 1
imp 18920 18844
spec 125 18860 1617
spec 18921 6193 18922
= 1 14507
subst 18924 6193 14829 14979 14977
+ 12507 5
spec 14697 5 14698
= 18825 42
refl 18860
law 18929
subst 18928 163 12507 13238 18930
subst 18920 18926 14829 18927 18931
subst 18920 14829 6193 18925 18932
mp 18919 18923 18933
mp 18830 18918 18934
mp 18765 18824 18935
mp 18730 18759 18936
= 1785 142
imp 18938 89
all 18939
imp 18940 89
= 18735 5196
imp 18942 89
all 18943
imp 18944 89
imp 136 18945
imp 18941 18946
= 2664 606
imp 18948 89
all 18949
imp 18950 89
= 11091 5126
imp 18952 89
all 18953
imp 18954 89
imp 123 18955
imp 18951 18956
all 18957
= 3591 127
imp 18959 89
all 18960
imp 18961 89
= 11163 163
imp 18963 89
all 18964
imp 18965 89
imp 123 18966
imp 18962 18967
all 18968
all 18969
spec 172 428 1617
spec 18970 17 18971
spec 18958 5 18972
spec 18947 1 18973
mp 317 18974 1617
mp 123 18975 1617
mp 17943 18937 18976
intro 18977
intro 18978
intro 18979
gen 18980
gen 18981
gen 18982
gen 18983
mp 334 18726 18984
intro 18985
spec 262 1 1617
mp 236 18987 1617
mp 250 18988 1617
imp 342 89
imp 236 18990
imp 18991 89
imp 18992 89
imp 521 18993
imp 18994 89
imp 18995 89
all 18996
imp 18997 89
spec 18996 1 1617
spec 277 5 17704
mp 240 19000 1617
= 0 5
spec 5808 5 5809
spec 16843 5 16844
mp 1853 19004 16846
mp 462 19005 1617
mp 321 19003 19006
mp 19002 19007 5393
intro 19008
mp 275 19001 19009
mp 206 19010 17255
intro 19011
mp 5807 17252 19012
mp 284 17247 19013
mp 2596 19014 17264
mp 236 1617 19015
mp 275 5386 19009
mp 219 18406 19017
mp 251 19018 1617
mp 299 19016 19019
intro 19020
mp 302 16963 19021
intro 19022
mp 305 18999 19023
intro 19024
intro 19025
mp 251 1617 1617
intro 19027
intro 19028
mp 253 1617 19029
intro 19030
dne 19031
mp 251 19026 19032
intro 19033
mp 242 1617 1617
intro 19035
intro 19036
mp 253 1617 19037
intro 19038
dne 19039
mp 242 19034 19040
intro 19041
mp 254 1617 1617
intro 19043
intro 19044
mp 256 1617 19045
intro 19046
dne 19047
mp 254 19042 19048
intro 19049
mp 256 1617 16965
intro 19051
dne 19052
mp 240 19050 19053
intro 19054
mp 257 19055 1617
mp 18998 1617 19056
intro 19057
gen 19058
mp 259 18989 19059
intro 19060
dne 19061
intro 19062
intro 19063
gen 19064
mp 311 18986 19065
intro 19066
+ 163 1
= 19068 17
imp 19069 89
all 19070
imp 19071 89
= 128 163
imp 19073 89
all 19074
imp 19075 89
= 143 161
imp 19077 89
all 19078
imp 19079 89
= 162 5
imp 19081 89
all 19082
imp 19083 89
imp 19084 999
imp 19080 19085
spec 9640 70 9641
spec 19086 5 19087
= 143 5196
imp 19089 89
all 19090
imp 19091 89
imp 284 19092
spec 290 17 1617
spec 19093 1 19094
mp 284 19095 17258
mp 19076 19088 19096
= 163 1
imp 19098 19084
spec 125 70 1617
spec 19099 5 19100
mp 270 19101 1617
mp 19072 19097 19102
intro 19103
* 17 0
mul0 17
law 19106
= 163 364
refl 70
law 19109
subst 19108 1 0 1617 19110
subst 19098 19105 0 19107 19111
= 1 163
subst 19113 70 5 1617 19110
subst 5372 70 0 19112 19114
mp 274 1617 19115
intro 19116
mp 207 19104 19117
mp 132 1617 19118
intro 19119
gen 19120
mp 272 1617 19121
intro 19122
dne 19123
intro 19124
intro 19125
gen 19126
gen 19127
mp 295 19067 19128
intro 19129
+ 11903 1
= 19131 69
imp 19132 89
all 19133
imp 19134 89
= 25 11903
imp 19136 89
all 19137
imp 19138 89
= 128 12710
imp 19140 89
all 19141
imp 19142 89
+ 12710 1
= 19144 5
imp 19145 89
all 19146
imp 19147 89
imp 19148 136
imp 19143 19149
spec 11378 11900 11379
spec 19150 59 19151
= 5 11900
spec 18408 11900 18409
= 1 11903
refl 11900
law 19156
subst 19155 11900 5 6652 19157
mp 19153 19154 19158
mp 19139 19152 19159
= 19144 163
imp 19161 89
all 19162
imp 19163 89
imp 284 19164
imp 13524 19165
spec 16914 51 16928
spec 19166 1 19167
mp 9843 19168 9845
mp 284 19169 1617
mp 19135 19160 19170
intro 19171
gen 19172
gen 19173
mp 291 19130 19174
intro 19175
mp 206 1617 5419
intro 19177
intro 19178
intro 19179
gen 19180
gen 19181
mp 279 19176 19182
intro 19183
spec 49 1 1617
* 0 5
= 1 19186
refl 48
law 19188
subst 19187 48 5 1617 19189
subst 5372 48 0 19185 19190
mp 274 1617 19191
intro 19192
gen 19193
mp 266 1617 19194
intro 19195
dne 19196
intro 19197
gen 19198
mp 269 19184 19199
intro 19200
imp 526 89
imp 19202 89
imp 242 19203
imp 19204 89
imp 19205 89
imp 521 19206
imp 19207 89
imp 19208 89
all 19209
imp 19210 89
spec 19209 1 1617
mp 251 19035 1617
intro 19213
mp 254 16963 19214
intro 19215
mp 257 19212 19216
intro 19217
mp 19211 1617 19218
intro 19219
dne 19220
intro 19221
intro 19222
gen 19223
mp 246 2587 19224
intro 19225
mp 249 1617 19226
intro 19227
dne 19228
intro 19229
intro 19230
gen 19231
mp 263 19201 19232
intro 19233
spec 7800 1 7801
spec 13479 5 19235
spec 8789 1 8790
mp 123 19237 1617
mp 202 19238 1617
mp 201 19236 19239
mp 219 19240 1617
mp 9888 9889 19241
intro 19242
dne 19243
intro 19244
intro 19245
gen 19246
gen 19247
mp 230 19234 19248
intro 19249
mp 207 15942 1617
spec 315 1 1617
+ 312 5
= 19253 1
= 1 148
refl 150
law 19256
subst 19255 150 17 1617 19257
subst 4394 17 150 19258 4982
= 19253 143
+ 51 2232
+ 127 208
+ 142 6
= 1 19263
= 19263 1
+ 142 1652
= 19266 1
+ 51 2635
= 19268 280
spec 5075 1 5076
refl 6957
law 19271
subst 19269 128 2232 19270 19272
+ 142 280
+ 51 143
= 19274 19275
spec 12298 51 12299
spec 19276 1 19277
subst 19267 6957 19261 19273 19278
= 19263 143
refl 19262
law 19281
subst 19280 208 280 14454 19282
subst 19265 6956 19261 19279 19283
subst 19264 19262 19261 19284 19282
+ 6921 1
+ 6954 5
= 19287 1
+ 6954 1
= 19289 19275
spec 1656 127 1657
spec 19290 1 19291
subst 19288 6957 19261 19273 19292
= 19253 13
refl 491
law 19295
subst 19294 428 6921 12884 19296
subst 19254 19286 19261 19293 19297
subst 19254 19261 19262 19285 19298
subst 19260 208 5 15185 19299
subst 19254 150 17 19259 19300
mp 13474 19252 19301
intro 19302
mp 317 1617 19303
intro 19304
gen 19305
mp 211 19251 19306
intro 19307
dne 19308
mp 13477 1617 19309
intro 19310
= 127 128
subst 19312 0 1 5414 6687
subst 1727 25 5 1617 19313
mp 37 1617 19314
intro 19315
dne 19316
mp 13477 1617 19317
intro 19318
mp 207 19311 19319
intro 19320
dne 19321
mp 13477 1617 19322
intro 19323
gen 19324
mp 122 1617 19325
intro 19326
dne 19327
intro 19328
intro 19329
gen 19330
gen 19331
mp 226 19250 19332
intro 19333
= 8 183
imp 19335 89
all 19336
imp 19337 89
imp 395 19338
all 19339
imp 221 19340
all 19341
imp 112 89
imp 19343 1596
all 19344
ind 221
mp 112 1617 5357
intro 19347
dne 19348
intro 19349
gen 19350
mp 19345 19346 19351
= 25 428
imp 19353 89
all 19354
imp 19355 89
spec 190 1 1617
spec 189 17 19357
spec 17791 1 1617
= 313 6
imp 19360 89
all 19361
imp 19362 89
imp 999 19363
spec 190 17 1617
spec 19364 1 19365
mp 136 19366 1617
subst 2211 208 5 15185 19367
mp 13477 1617 19368
intro 19369
mp 671 19359 19370
mp 667 19358 19371
subst 16328 208 5 15185 19372
mp 19356 1617 19373
intro 19374
gen 19375
mp 211 19251 19376
intro 19377
dne 19378
mp 19338 1617 19379
intro 19380
spec 112 6 1617
subst 16258 0 1 5414 19382
mp 19338 1617 19383
intro 19384
mp 207 19381 19385
intro 19386
dne 19387
intro 19388
gen 19389
intro 19390
gen 19391
mp 19342 19352 19392
mp 222 19334 19393
intro 19394
= 208 0
imp 19396 89
= 6 208
imp 19398 89
all 19399
imp 19400 89
imp 19397 19401
imp 213 19402
all 19403
= 0 0
imp 19405 89
= 0 208
imp 19407 89
all 19408
imp 19409 89
imp 19406 19410
ind 213
mp 19405 1617 17254
intro 19413
dne 19414
intro 19415
mp 19411 19412 19416
= 208 208
spec 19399 1 1617
refl 208
law 19420
mp 19418 19419 19421
intro 19422
intro 19423
intro 19424
gen 19425
mp 19404 19417 19426
mp 214 19395 19427
intro 19428
mp 201 19236 1617
spec 125 1 1617
spec 124 5 19431
subst 526 5 1 1617 5392
mp 243 19432 19433
mp 219 19430 19434
mp 9888 9889 19435
intro 19436
intro 19437
gen 19438
gen 19439
mp 205 19429 19440
intro 19441
nz 1
law 19443
+ 5 208
= 19445 1737
+ 1 6
= 19447 2607
= 6 0
imp 19448 19449
+ 1 183
= 19451 13
= 183 5
imp 19452 19453
all 19454
spec 46 208 1617
spec 19455 0 19456
spec 19450 5 19457
+ 17 6
= 19459 1
= 1 1739
refl 1737
law 19462
subst 19461 1737 5 1743 19463
subst 14412 5 1737 19464 1617
+ 17 1652
= 19466 1
+ 17 280
= 19468 14421
spec 12142 51 12143
spec 19469 1 19470
subst 19467 1654 14409 14419 19471
= 19459 25
refl 19445
law 19474
subst 19473 208 280 14454 19475
subst 19460 13334 14409 19472 19476
subst 19460 14409 7 14431 19477
subst 19460 7 1737 19465 19478
mp 19446 19458 19479
mp 19396 19444 19480
mp 89 1617 19481
intro 19482
gen 19483
mp 194 1617 19484
intro 19485
dne 19486
intro 19487
gen 19488
mp 197 19442 19489
intro 19490
spec 17656 1 1617
+ 428 5
= 19493 208
= 1 150
refl 25
law 19496
subst 19495 25 5 1617 19497
subst 526 5 25 19498 5392
= 19493 1
+ 51 42
s 25
s 150
= 1 19503
= 19503 1
+ 42 51
+ 5 127
+ 19507 51
= 19508 1
+ 1 2229
spec 13335 17 13337
+ 1 1729
+ 5 2230
= 19513 8
refl 19512
law 19515
subst 19514 1729 2229 2235 19516
+ 19507 1
= 19518 12140
spec 22 17 11849
spec 19519 51 19520
subst 19509 19512 19510 19517 19521
subst 19509 19510 19501 19511 19522
s 42
= 1 19508
+ 42 0
s 19526
+ 19507 0
s 19528
= 19529 208
add0 42
law 19531
refl 19527
law 19533
subst 19530 19526 42 19532 19534
addS 42 0
law 19536
subst 19509 19527 19524 19535 19537
refl 19506
law 19539
subst 19525 19506 19524 19538 19540
= 19503 208
spec 2233 1 2234
refl 19502
law 19544
subst 19542 25 42 19543 19545
subst 19505 19524 19506 19541 19546
subst 19505 19506 19501 19523 19547
subst 19504 19502 19501 19548 19545
+ 6921 5
= 19550 1
+ 51 150
= 19552 280
refl 14421
law 19554
subst 19553 25 42 19543 19555
= 19286 6957
spec 1656 17 1657
spec 19557 1 19558
subst 19551 14421 19501 19556 19559
= 19493 13
refl 184
law 19562
subst 19561 183 2229 2252 19563
subst 19500 14420 19501 19560 19564
subst 19500 19501 19502 19549 19565
subst 19494 25 5 19499 19566
mp 185 19492 19567
intro 19568
mp 17658 1617 19569
intro 19570
gen 19571
mp 122 1617 19572
intro 19573
dne 19574
intro 19575
gen 19576
gen 19577
mp 191 19491 19578
intro 19579
spec 145 1 1617
+ 128 5
= 19582 18
= 4999 128
= 2635 127
imp 19584 19585
= 9334 8
= 9333 5
imp 19587 19588
all 19589
spec 40 128 1617
spec 19590 17 19591
spec 19586 5 19592
+ 2635 17
= 19594 1
+ 1 19507
+ 148 5
= 1 19597
= 19597 1
+ 6915 5
= 19600 1
+ 5 2232
spec 32 127 12158
+ 17 2635
= 19604 25
refl 12140
law 19606
subst 19605 128 2232 19270 19607
+ 6915 1
+ 17 143
= 19609 19610
spec 11806 127 11807
spec 19611 1 19612
subst 19601 12140 19602 19608 19613
subst 19601 19602 19596 19603 19614
= 19597 13
spec 5075 5 5076
refl 174
law 19618
subst 19616 150 19507 19617 19619
subst 19599 19518 19596 19615 19620
subst 19598 174 19596 19621 19619
+ 2232 5
+ 5 142
+ 19624 17
= 19625 1
+ 1 150
+ 5 148
= 19628 8
refl 19627
law 19630
subst 19629 150 19507 19617 19631
+ 19624 1
= 19633 6960
spec 22 127 11849
spec 19634 5 19635
subst 19626 19627 19596 19632 19636
= 19594 42
refl 19582
law 19639
subst 19638 128 2232 19270 19640
subst 19595 19623 19596 19637 19641
subst 19595 19596 174 19622 19642
subst 19595 174 18 1617 19643
mp 19583 19593 19644
mp 129 19581 19645
intro 19646
mp 147 1617 19647
intro 19648
gen 19649
mp 177 1617 19650
intro 19651
dne 19652
intro 19653
gen 19654
gen 19655
gen 19656
mp 182 19580 19657
intro 19658
= 18868 161
imp 19660 89
all 19661
imp 19662 89
= 18880 1396
imp 19664 89
all 19665
imp 19666 89
+ 12507 4570
+ 1396 19668
= 19669 161
spec 19665 19668 1617
+ 8367 64
+ 6766 19672
= 19673 1316
= 1 11693
refl 844
law 19676
subst 19675 844 142 1617 19677
subst 4719 142 844 19678 10673
* 11693 5
+ 8367 19680
+ 6766 19681
* 11693 1
= 19682 19683
= 1 2635
refl 128
law 19686
subst 19685 128 17 1617 19687
subst 4394 17 128 19688 4982
= 19682 1
+ 12507 1156
+ 3540 19691
+ 64 19692
* 844 128
* 11693 2635
= 1 19695
= 19695 1
+ 5 606
* 19698 2232
+ 17 881
* 19700 19624
= 19701 1
+ 64 12507
+ 3540 1156
+ 19703 19704
+ 12530 8367
+ 1196 8275
+ 19706 19707
= 19708 1
+ 12507 19704
+ 64 19710
+ 8367 19707
+ 12530 19712
= 19713 12547
+ 8367 11776
+ 1196 13859
= 19715 19716
spec 14859 3540 14860
spec 19717 1156 19718
refl 19711
law 19720
subst 19714 19710 19692 19719 19721
+ 19706 1
+ 12530 13859
= 19723 19724
spec 12657 12507 12658
spec 19725 19704 19726
subst 19709 19711 19693 19722 19727
* 5 2232
* 606 2232
+ 19729 19730
* 17 19624
* 881 19624
+ 19732 19733
= 19734 1
+ 19703 19730
+ 19706 19733
= 19737 19723
= 19733 1
+ 3569 1396
+ 3573 6766
= 19741 1
+ 3540 1396
+ 1196 6766
= 19744 11776
spec 12368 127 12369
refl 19743
law 19747
subst 19745 1396 1156 19746 19748
+ 1 6766
= 19741 19750
refl 19740
law 19752
subst 19751 3569 3540 12370 19753
subst 19742 19743 19704 19749 19754
spec 5306 1 5307
spec 3576 127 19756
subst 19739 19740 19704 19755 19757
refl 19736
law 19759
subst 19738 19730 19704 19758 19760
+ 1 19733
= 19734 19762
= 19732 1
+ 59 12507
+ 69 8367
= 19766 14696
refl 19765
law 19768
subst 19767 59 64 13915 19769
spec 11917 1 11918
spec 72 127 19771
subst 19764 19765 19703 19770 19772
refl 19731
law 19774
subst 19763 19729 19703 19773 19775
subst 19735 19736 19705 19761 19776
* 19700 1
+ 70 3574
= 19778 19779
* 150 1
+ 364 59
= 19781 19782
all 19783
spec 80 5 1617
spec 19784 606 19785
spec 19780 2232 19786
subst 19702 19731 19705 19777 19787
subst 19702 19705 19693 19728 19788
* 19698 128
* 19700 2635
= 19791 19778
refl 19790
law 19793
subst 19792 128 2232 19270 19794
* 1 2635
= 19695 19796
spec 12009 5 12010
refl 19694
law 19799
subst 19797 844 19698 19798 19800
subst 19697 19790 19699 19795 19801
subst 19697 19699 19693 19789 19802
subst 19696 19694 19693 19803 19800
+ 3540 12507
+ 64 19805
+ 1156 19806
+ 1196 8367
+ 12530 19808
+ 8275 19809
= 19810 1
+ 1156 19805
+ 64 19812
+ 8275 19808
+ 12530 19814
= 19815 12547
= 19814 1
+ 1156 12507
+ 3540 19818
+ 8275 8367
+ 1196 19820
= 19821 11776
+ 8275 1
+ 1 8275
= 19823 19824
spec 15 1156 1617
spec 19825 12507 19826
refl 19819
law 19828
subst 19822 19818 19691 19827 19829
+ 8275 11776
+ 1196 19823
= 19831 19832
+ 8302 8
+ 8302 1
+ 5 19835
= 19834 19836
all 19837
spec 34 1156 1617
spec 19838 3540 19839
spec 19833 12507 19840
subst 19817 19819 19692 19830 19841
refl 19813
law 19843
subst 19816 19812 19692 19842 19844
+ 8275 12547
+ 12530 19823
= 19846 19847
spec 19838 64 19839
spec 19848 19805 19849
subst 19811 19813 19693 19845 19850
* 844 1
+ 12507 19852
+ 1156 19853
+ 8275 19681
= 19855 19823
= 19681 1
+ 64 3540
+ 12507 19858
+ 12530 1196
+ 8367 19860
= 19861 1
+ 12507 3540
+ 64 19863
+ 8367 1196
+ 12530 19865
= 19866 12547
spec 14697 3540 14698
refl 19864
law 19869
subst 19867 19863 19805 19868 19870
+ 8367 12547
= 19872 19724
spec 14859 64 14860
spec 19873 3540 19874
subst 19862 19864 19806 19871 19875
= 19681 13859
= 19680 1
* 19698 1
* 19700 5
= 19880 1
+ 59 3569
+ 69 3573
= 19883 1
+ 64 3569
+ 12530 3573
= 19886 12547
refl 19885
law 19888
subst 19887 3569 3540 12370 19889
= 19883 5274
refl 19882
law 19892
subst 19891 59 64 13915 19893
subst 19884 19885 19858 19890 19894
spec 19780 1 19786
subst 19881 19882 19858 19895 19896
= 19680 64
refl 19852
law 19899
subst 19898 844 19698 19798 19900
subst 19878 19879 19858 19897 19901
refl 19853
law 19903
subst 19877 19852 19858 19902 19904
subst 19857 19859 19806 19876 19905
refl 19854
law 19907
subst 19856 19853 19806 19906 19908
+ 1 19681
= 19682 19910
+ 1396 19853
refl 19912
law 19913
subst 19911 1396 1156 19746 19914
subst 19690 19854 19807 19909 19915
subst 19690 19807 19693 19851 19916
subst 19690 19693 19694 19804 19917
subst 19684 128 17 19689 19918
subst 19674 844 142 19679 19919
mp 19670 19671 19920
intro 19921
mp 19667 1617 19922
intro 19923
gen 19924
mp 131 1617 19925
intro 19926
dne 19927
mp 19663 1617 19928
intro 19929
gen 19930
mp 146 1617 19931
intro 19932
dne 19933
intro 19934
intro 19935
gen 19936
gen 19937
gen 19938
gen 19939
mp 173 19659 19940
intro 19941
+ 6912 1
= 19943 148
imp 19944 89
all 19945
imp 19946 89
+ 1399 1
= 19948 6912
imp 19949 89
all 19950
imp 19951 89
+ 6912 8
= 19953 148
spec 19950 8 1617
+ 1399 18
= 19956 2232
+ 11693 1
= 19956 19958
= 19956 1
+ 5 6951
+ 1 19961
+ 844 128
+ 11693 2635
= 1 19964
= 19964 1
+ 19698 2232
+ 19700 19624
= 19968 1
+ 1 6951
+ 5 19970
spec 32 6951 12158
+ 606 2232
+ 5 19973
+ 881 19624
+ 17 19975
= 19976 25
= 19975 1
+ 1 6912
+ 5 1399
= 19980 8
spec 12009 127 12010
refl 19979
law 19983
subst 19981 6912 6951 19982 19984
+ 888 8
+ 5 5214
= 19986 19987
all 19988
spec 34 606 1617
spec 19989 1 19990
spec 6938 127 19991
subst 19978 19979 19970 19985 19992
refl 19974
law 19994
subst 19977 19973 19970 19993 19995
+ 19700 1
+ 17 2272
= 19997 19998
spec 11806 606 11807
spec 19999 2232 20000
subst 19969 19974 19971 19996 20001
subst 19969 19971 19962 19972 20002
+ 19698 128
+ 19700 2635
= 20005 19997
refl 20004
law 20007
subst 20006 128 2232 19270 20008
+ 1 2635
= 19964 20010
refl 19963
law 20012
subst 20011 844 19698 19798 20013
subst 19966 20004 19967 20009 20014
subst 19966 19967 19962 20003 20015
subst 19965 19963 19962 20016 20013
+ 6951 13
+ 142 881
+ 20019 11858
= 20020 1
+ 1 19698
+ 127 20022
+ 5 19700
+ 142 20024
= 20025 1
+ 127 19698
+ 1 20027
+ 142 19700
+ 5 20029
= 20030 8
+ 142 25
= 20032 19610
spec 12298 5 12299
spec 20033 606 20034
refl 20028
law 20036
subst 20031 20027 19961 20035 20037
spec 6961 19698 12306
subst 20026 20028 19962 20038 20039
+ 606 13
+ 127 20041
+ 881 11858
+ 142 20043
= 20044 143
= 20043 1
+ 1 844
+ 5 11693
= 20048 8
refl 20047
law 20050
subst 20049 844 19698 19798 20051
spec 6938 5 19991
subst 20046 20047 20022 20052 20053
refl 20042
law 20055
subst 20045 20041 20022 20054 20056
+ 20019 1
+ 142 2272
= 20058 20059
= 5010 12295
all 20061
spec 23 127 1617
spec 20062 606 20063
spec 20060 13 20064
subst 20021 20042 20023 20057 20065
subst 20021 20023 19962 20040 20066
+ 6951 8
+ 20019 18
= 20069 20058
refl 20068
law 20071
subst 20070 8 13 12100 20072
+ 1 18
= 19956 20074
refl 19953
law 20076
subst 20075 6912 6951 19982 20077
subst 19960 20068 20018 20073 20078
subst 19960 20018 19962 20067 20079
subst 19960 19962 19963 20017 20080
subst 19959 128 17 19689 20081
subst 19957 844 142 19679 20082
mp 19954 19955 20083
intro 20084
mp 19952 1617 20085
intro 20086
gen 20087
mp 131 1617 20088
intro 20089
dne 20090
mp 19947 1617 20091
intro 20092
gen 20093
mp 146 1617 20094
intro 20095
dne 20096
intro 20097
intro 20098
gen 20099
gen 20100
gen 20101
gen 20102
mp 160 19942 20103
intro 20104
= 6959 17
spec 16916 8 1617
+ 606 18
= 20108 1
= 20108 13
= 1 9333
subst 20111 2635 127 1617 9463
subst 4559 127 2635 20112 16851
+ 1 19624
+ 9333 5
= 1 20115
= 20115 1
+ 9644 5
= 20118 1
+ 5 5074
spec 32 142 12158
+ 17 844
= 20122 25
spec 6928 1 6929
refl 6960
law 20125
subst 20123 143 5074 20124 20126
+ 9644 1
+ 17 2203
= 20128 20129
spec 11806 142 11807
spec 20130 1 20131
subst 20119 6960 20120 20127 20132
subst 20119 20120 20114 20121 20133
= 20115 13
spec 6928 5 6929
refl 4999
law 20137
subst 20135 2635 19624 20136 20138
subst 20117 19633 20114 20134 20139
subst 20116 4999 20114 20140 20138
+ 142 13
+ 606 11858
= 20143 1
+ 5 9333
= 20145 8
refl 20010
law 20147
subst 20146 2635 19624 20136 20148
spec 6939 1 6940
spec 12297 5 20150
subst 20144 20010 20114 20149 20151
= 20108 2203
refl 6959
law 20154
subst 20153 8 13 12100 20155
subst 20109 20142 20114 20152 20156
subst 20109 20114 4999 20141 20157
subst 20110 2635 127 20113 20158
subst 20109 128 17 19689 20159
mp 20106 20107 20160
intro 20161
mp 16918 1617 20162
intro 20163
gen 20164
mp 131 1617 20165
intro 20166
dne 20167
mp 11375 1617 20168
intro 20169
gen 20170
mp 131 1617 20171
intro 20172
dne 20173
intro 20174
intro 20175
gen 20176
gen 20177
gen 20178
mp 141 20105 20179
intro 20180
= 1737 1
spec 121 0 1617
= 1739 1
subst 20184 5 1 1617 1743
mp 20182 20183 20185
intro 20186
intro 20187
gen 20188
gen 20189
mp 126 20181 20190
intro 20191
= 1700 208
spec 115 51 1617
= 1 6
subst 20195 208 280 14454 19421
subst 14440 280 208 20196 14438
mp 20193 20194 20197
intro 20198
gen 20199
mp 118 20192 20200
intro 20201
spec 110 1 1617
spec 3 1 1617
mp 3 20203 20204
intro 20205
gen 20206
mp 113 20202 20207
intro 20208
= 2607 1
spec 105 0 1617
mp 20210 20211 14444
intro 20212
gen 20213
mp 108 20209 20214
intro 20215
* 1 0
= 20217 0
spec 100 0 1617
mul0 1
law 20220
mp 20218 20219 20221
intro 20222
gen 20223
mp 103 20216 20224
intro 20225
spec 95 1 1617
mp 56 20227 5485
intro 20228
gen 20229
mp 98 20226 20230
intro 20231
spec 90 51 1617
mp 53 20233 11961
intro 20234
gen 20235
mp 93 20232 20236
intro 20237
* 69 208
* 5 208
* 17 20240
= 20239 20241
imp 84 20242
all 20243
* 59 0
* 5 20217
= 20245 20246
ind 84
* 69 0
= 20249 1
* 5 0
= 19105 70
= 1 20251
refl 20217
law 20254
subst 20253 20217 0 20221 20255
refl 20251
law 20257
subst 20252 0 20217 20256 20258
= 1 19105
mul0 5
law 20261
subst 20260 20251 0 20262 20258
subst 5806 20251 20246 20259 20263
mul0 59
law 20265
subst 20250 0 20246 20264 20266
mp 20247 20248 20267
* 730 6
= 20269 1
+ 82 69
* 730 5
+ 20272 730
= 20273 1
+ 83 69
+ 15108 730
= 20276 1
+ 59 5
* 17 20278
+ 69 17
* 127 20280
= 20281 364
* 17 6
= 1 20283
mulS 5 1
law 20285
refl 20240
law 20287
subst 20284 20240 20278 20286 20288
refl 20279
law 20290
subst 20282 20278 20240 20289 20291
= 1 20281
* 127 18599
+ 15108 364
= 20294 20295
spec 12723 59 12724
spec 20296 5 20297
subst 20293 20279 20275 20298 20291
subst 20277 20279 20241 20292 20299
= 20273 14214
refl 20271
law 20302
subst 20301 82 83 1617 20303
subst 20274 20275 20241 20300 20304
mulS 69 1
law 20306
subst 20270 20271 20241 20305 20307
intro 20308
gen 20309
mp 20244 20268 20310
gen 20311
gen 20312
mp 87 20238 20313
intro 20314
* 4963 5
= 20316 1
* 1 18
* 5 4963
= 20319 1
+ 8198 64
+ 12507 12530
= 20322 1
+ 70 64
+ 163 12530
= 20325 19068
spec 66 1 1617
spec 65 5 20327
refl 20324
law 20329
subst 20326 64 59 20328 20330
+ 1 12530
= 20322 20332
spec 65 17 20327
refl 20321
law 20335
subst 20333 8198 70 20334 20336
subst 20323 20324 77 20331 20337
* 5 128
+ 12507 59
= 20339 20340
spec 73 17 11953
spec 20341 5 20342
subst 20320 20321 77 20338 20343
* 4963 1
* 1 4963
= 20345 20346
spec 66 18 1617
spec 20347 1 20348
subst 20317 20318 77 20344 20349
gen 20350
gen 20351
gen 20352
mp 81 20315 20353
intro 20354
* 17 19445
* 17 208
+ 69 20357
= 20356 20358
imp 72 20359
all 20360
* 5 2607
+ 59 20251
= 20362 20363
ind 72
* 17 1737
= 20366 1
+ 59 0
+ 69 0
= 20369 18599
refl 20368
law 20371
subst 20370 0 20251 20263 20372
= 1 20369
add0 59
law 20375
subst 20374 20368 59 20376 20372
subst 18635 20368 20363 20373 20377
= 20366 70
refl 20362
law 20380
subst 20379 2607 1 14444 20381
subst 20367 59 20363 20378 20382
mp 20364 20365 20383
* 127 19459
= 20385 1
* 17 9
s 18
* 127 20388
= 20389 1
+ 68 17
* 127 18
+ 20392 127
= 20393 1
+ 71 17
+ 730 163
+ 20396 127
= 20397 1
+ 70 17
+ 69 20399
+ 163 127
+ 730 20401
= 20402 16828
* 127 6
= 1 20404
mulS 17 1
law 20406
refl 20357
law 20408
subst 20405 20357 20399 20407 20409
refl 20400
law 20411
subst 20403 20399 20357 20410 20412
+ 20396 1
+ 730 19068
= 20414 20415
+ 6559 5
+ 20417 1
+ 6559 8
= 20418 20419
all 20420
spec 23 69 1617
spec 20421 70 20422
spec 20416 17 20423
subst 20398 20400 20358 20413 20424
= 20393 2232
refl 20391
law 20427
subst 20426 68 71 1617 20428
subst 20394 20395 20358 20425 20429
mulS 17 8
law 20431
subst 20390 20391 20358 20430 20432
= 20385 364
addS 5 1
law 20435
refl 20356
law 20437
subst 20434 19445 9 20436 20438
subst 20386 20387 20358 20433 20439
intro 20440
gen 20441
mp 20361 20384 20442
gen 20443
gen 20444
mp 75 20355 20445
intro 20446
= 20240 15963
imp 65 20448
all 20449
= 20217 48
ind 65
= 20251 1
subst 19187 48 0 19185 19189
subst 20453 0 48 20454 20221
mp 20451 20452 20455
= 20283 1
= 20280 1
+ 64 5
* 6 17
= 1 20460
spec 62 1 1617
spec 61 5 20462
refl 15963
law 20464
subst 20461 15963 20459 20463 20465
= 20280 42
refl 20278
law 20468
subst 20467 59 64 1617 20469
subst 20458 20459 15963 20466 20470
subst 20457 20278 15963 20471 20286
intro 20472
gen 20473
mp 20450 20456 20474
gen 20475
mp 67 20447 20476
intro 20477
* 6 208
+ 20240 208
= 20479 20480
imp 61 20481
all 20482
+ 20217 0
= 16087 20484
ind 61
= 16091 1
+ 20251 0
= 1 20488
add0 20217
law 20490
refl 20484
law 20492
subst 20489 20484 20217 20491 20493
subst 5806 20217 20484 20494 20256
subst 20487 0 20484 20495 16095
mp 20485 20486 20496
* 183 6
= 20498 1
+ 14661 183
= 20500 1
+ 60 6
+ 69 5
+ 20503 183
= 20504 1
+ 60 5
s 20506
+ 20503 17
s 20508
= 20509 1
+ 20278 1
s 20511
+ 20280 5
s 20513
= 20514 1
+ 20278 208
+ 20280 6
= 20517 19447
refl 20516
law 20519
subst 20518 20278 20240 20289 20520
= 1 20517
addS 20278 1
law 20523
subst 20522 20516 20512 20524 20520
subst 20515 20516 20480 20521 20525
= 20509 208
+ 20503 1
+ 18599 5
= 20528 20529
+ 814 1
+ 16828 5
= 20531 20532
all 20533
spec 29 59 1617
spec 20534 1 20535
spec 20530 5 20536
refl 20507
law 20538
subst 20527 20506 20511 20537 20539
subst 20510 20512 20480 20526 20540
addS 60 5
law 20542
subst 20505 20507 20480 20541 20543
= 20500 19451
subst 20545 58 60 1617 16212
subst 20501 20502 20480 20544 20546
mulS 6 1
law 20548
subst 20499 16210 20480 20547 20549
intro 20550
gen 20551
mp 20483 20497 20552
gen 20553
mp 63 20478 20554
intro 20555
* 51 208
= 20557 208
imp 56 20558
all 20559
* 51 0
= 20561 0
ind 56
mul0 51
law 20564
mp 20562 20563 20565
* 51 6
= 20567 1
+ 55 51
+ 572 51
= 20570 1
+ 55 0
s 20572
+ 572 0
s 20574
= 20575 1
subst 18071 55 1 1617 18073
= 20575 208
add0 55
law 20579
refl 20573
law 20581
subst 20578 20572 55 20580 20582
subst 20576 18062 208 20577 20583
addS 55 0
law 20585
subst 20571 20573 208 20584 20586
mulS 51 1
law 20588
subst 20568 20569 208 20587 20589
intro 20590
gen 20591
mp 20560 20566 20592
mp 57 20556 20593
intro 20594
= 11900 1
+ 20217 1
+ 20251 5
= 20598 1
= 20598 13
refl 20597
law 20601
subst 20600 20217 0 20221 20602
subst 20599 2 1 20204 20603
mulS 1 0
law 20605
subst 20596 20597 1 20604 20606
gen 20607
mp 54 20595 20608
intro 20609
* 0 208
= 20611 0
imp 49 20612
all 20613
= 378 0
ind 49
mp 20615 20616 18430
* 0 6
= 20618 1
+ 48 0
+ 19186 0
= 20621 1
add0 48
law 20623
subst 20622 48 0 1617 20624
mulS 0 1
law 20626
subst 20619 20620 0 20625 20627
intro 20628
gen 20629
mp 20614 20617 20630
mp 50 20610 20631
intro 20632
= 128 25
imp 20634 7475
= 143 8
= 142 5
imp 20636 20637
all 20638
spec 40 17 1617
spec 20639 5 20640
spec 20635 1 20641
= 150 1
= 19507 1
spec 14 5 14437
subst 20644 13 8 20645 1617
subst 20643 42 8 20646 19543
mp 36 20642 20647
intro 20648
gen 20649
gen 20650
gen 20651
mp 47 20633 20652
intro 20653
+ 17 208
= 20655 19445
imp 20656 37
imp 38 20657
all 20658
= 1737 2607
imp 20660 119
ind 38
subst 20184 2607 1 14444 1617
subst 5372 1737 1 20663 19464
intro 20664
mp 20661 20662 20665
= 19502 9
inj 25 8
law 20668
+ 127 6
= 20670 1
subst 20671 19445 9 20436 1617
= 1 20670
addS 17 1
law 20674
refl 20655
law 20676
subst 20673 20655 19502 20675 20677
subst 19505 20655 9 20672 20678
mp 20667 20669 20679
mp 36 1617 20680
intro 20681
intro 20682
gen 20683
mp 20659 20666 20684
gen 20685
gen 20686
mp 41 20654 20687
intro 20688
+ 127 18
= 20690 1
+ 4963 5
= 20692 1
+ 11858 1
+ 5064 1
= 20695 12574
spec 11806 17 11807
spec 20696 1 20697
= 20692 13
spec 2233 5 2234
refl 19
law 20701
subst 20699 18 11858 20700 20702
subst 20693 20694 31 20698 20703
= 1 20692
+ 4963 1
= 20706 12573
spec 6979 5 6980
spec 20707 1 20708
subst 20705 19 20 20709 20702
subst 20691 19 31 20704 20710
gen 20711
gen 20712
gen 20713
mp 35 20689 20714
intro 20715
+ 17 13
+ 150 17
= 1 20718
spec 6979 1 6980
spec 11805 5 20720
refl 26
law 20722
subst 20719 26 20717 20721 20723
= 20690 128
refl 20
law 20726
subst 20725 8 13 12100 20727
subst 20691 20717 26 20724 20728
subst 20693 20 26 20729 20709
gen 20730
gen 20731
gen 20732
mp 30 20716 20733
intro 20734
+ 18 208
+ 17 19445
= 20736 20737
imp 21 20738
all 20739
+ 8 0
+ 5 2607
= 20741 20742
ind 21
+ 18 0
= 20745 1
= 18 25
= 1 1737
refl 2607
law 20749
subst 20748 2607 1 14444 20750
refl 8
law 20752
subst 20747 1 2607 20751 20753
add0 8
law 20755
subst 20746 8 20742 20754 20756
mp 20743 20744 20757
+ 4963 6
= 20759 1
s 19
s 20692
= 20762 1
s 20
s 20690
= 20765 1
+ 17 9
+ 127 20388
= 20768 128
= 1 19459
subst 20770 19445 9 20436 19475
refl 20767
law 20772
subst 20769 9 19445 20771 20773
= 1 20768
addS 17 8
law 20776
subst 20775 20767 20764 20777 20773
subst 20766 20767 20737 20774 20778
= 20762 208
refl 20761
law 20781
subst 20780 19 20 1617 20782
subst 20763 20764 20737 20779 20783
addS 18 1
law 20785
subst 20760 20761 20737 20784 20786
intro 20787
gen 20788
mp 20740 20758 20789
gen 20790
gen 20791
mp 24 20735 20792
intro 20793
= 19445 14404
imp 14 20795
all 20796
= 2607 2
ind 14
= 1 5000
refl 2
law 20801
subst 20800 2 1 20204 20802
subst 20182 1 2 20803 14444
mp 20798 20799 20804
= 20388 1
s 13
= 1 14407
spec 11 1 1617
spec 10 5 20809
subst 20808 14404 20807 20810 14456
= 20388 208
refl 9
law 20813
subst 20812 8 13 1617 20814
subst 20806 20807 14404 20811 20815
subst 19460 9 14404 20816 20436
intro 20817
gen 20818
mp 20797 20805 20819
gen 20820
mp 16 20794 20821
intro 20822
+ 6 208
s 19445
= 20824 20825
imp 10 20826
all 20827
+ 208 0
= 20829 14441
ind 10
+ 6 0
= 20832 1
subst 19398 1 2607 20751 19421
add0 208
law 20835
subst 20833 208 14441 20834 20836
mp 20830 20831 20837
+ 183 6
= 20839 1
s 7
s 14410
= 20842 1
s 9
s 20388
= 20845 208
refl 20844
law 20847
subst 20846 9 19445 20771 20848
= 20842 208
refl 20841
law 20851
subst 20850 7 9 1617 20852
subst 20843 20844 20825 20849 20853
addS 6 1
law 20855
subst 20840 20841 20825 20854 20856
intro 20857
gen 20858
mp 20828 20838 20859
gen 20860
mp 12 20823 20861
intro 20862
+ 0 208
= 20864 208
imp 3 20865
all 20866
= 18425 0
ind 3
mp 20868 20869 18427
+ 0 6
= 20871 1
s 2
s 5000
= 20874 208
refl 20873
law 20876
subst 20875 2 1 1617 20877
addS 0 1
law 20879
subst 20872 20873 208 20878 20880
intro 20881
gen 20882
mp 20867 20870 20883
mp 4 20863 20884"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0)))) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n0 * n5) = n1) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((((∀ n5 : Nat, (((n1 + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (n2 = 0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((n1 = 0) → (n5 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → ((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n1) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n1) → False)) → False) → (((∀ n8 : Nat, ((((n1 * n8) + n5) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + n5)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((((((n1 = 0) → (n10 = ((n9 * n9) + n2))) → ((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = n1) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n1) → False)) → False) → (((∀ n11 : Nat, ((((n1 * n11) + n10) = ((n9 * n9) + n2)) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n9) + n14) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n9) * n6))) → False)) → False) → (((∀ n14 : Nat, ((n5 = ((n14 * (Nat.succ ((Nat.succ n9) * n6))) + n10)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n14 : Nat, ((n7 = ((n14 * (Nat.succ ((Nat.succ n9) * n8))) + n11)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) → False)) → False) → (((∀ n14 : Nat, ((n5 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n14 : Nat, ((n7 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n13)) → False)) → False) → False)) → False) → ((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n0) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n0) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, ((((((Nat.succ (Nat.succ 0)) * n10) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11)) + (n0 * n14)) = (n12 + (n0 * n15))) → False)) → False) → False)) → False) → (((∀ n14 : Nat, (((∀ n15 : Nat, ((((n10 + ((Nat.succ (Nat.succ 0)) * n11)) + (n0 * n14)) = (n13 + (n0 * n15))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) * n8))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n9) + n14) = ((Nat.succ (Nat.succ 0)) * n4)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n9) * n6))) → False)) → False) → (((∀ n14 : Nat, ((n5 = ((n14 * (Nat.succ ((Nat.succ n9) * n6))) + n10)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n14 : Nat, ((n7 = ((n14 * (Nat.succ ((Nat.succ n9) * n8))) + n11)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) → False)) → False) → (((∀ n14 : Nat, ((n5 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n14 : Nat, ((n7 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n13)) → False)) → False) → False)) → False) → ((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n0) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n0) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, ((((((Nat.succ (Nat.succ 0)) * n10) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11)) + (n0 * n14)) = (n12 + (n0 * n15))) → False)) → False) → False)) → False) → (((∀ n14 : Nat, (((∀ n15 : Nat, ((((n10 + ((Nat.succ (Nat.succ 0)) * n11)) + (n0 * n14)) = (n13 + (n0 * n15))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n8))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False) → False)) → False))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ n1)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n8) + n13) = n3) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ n8) * n5))) + n9)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ n8) * n7))) + n10)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n12)) → False)) → False) → False)) → False) → ((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n0) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, ((((((Nat.succ (Nat.succ 0)) * n9) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10)) + (n0 * n13)) = (n11 + (n0 * n14))) → False)) → False) → False)) → False) → (((∀ n13 : Nat, (((∀ n14 : Nat, ((((n9 + ((Nat.succ (Nat.succ 0)) * n10)) + (n0 * n13)) = (n12 + (n0 * n14))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n3) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n3) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n8) + n13) = n2) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ n8) * n5))) + n9)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ n8) * n7))) + n10)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n12)) → False)) → False) → False)) → False) → ((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n0) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, ((((((Nat.succ (Nat.succ 0)) * n9) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10)) + (n0 * n13)) = (n11 + (n0 * n14))) → False)) → False) → False)) → False) → (((∀ n13 : Nat, (((∀ n14 : Nat, ((((n9 + ((Nat.succ (Nat.succ 0)) * n10)) + (n0 * n13)) = (n12 + (n0 * n14))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n2) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False) → (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n4) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n3) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n9) + n14) = n4) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n9) * n6))) → False)) → False) → (((∀ n14 : Nat, ((n5 = ((n14 * (Nat.succ ((Nat.succ n9) * n6))) + n10)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n14 : Nat, ((n7 = ((n14 * (Nat.succ ((Nat.succ n9) * n8))) + n11)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) → False)) → False) → (((∀ n14 : Nat, ((n5 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n14 : Nat, ((n7 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n13)) → False)) → False) → False)) → False) → ((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n0) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n0) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, ((((((Nat.succ (Nat.succ 0)) * n10) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11)) + (n0 * n14)) = (n12 + (n0 * n15))) → False)) → False) → False)) → False) → (((∀ n14 : Nat, (((∀ n15 : Nat, ((((n10 + ((Nat.succ (Nat.succ 0)) * n11)) + (n0 * n14)) = (n13 + (n0 * n15))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ n4) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n4) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ n4) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n7) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n7) * n4))) → False)) → False) → (((∀ n12 : Nat, ((n3 = ((n12 * (Nat.succ ((Nat.succ n7) * n4))) + n8)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ n7) * n6))) + n9)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n4))) → False)) → False) → (((∀ n12 : Nat, ((n3 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n4))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n0) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, ((((((Nat.succ (Nat.succ 0)) * n8) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n9)) + (n0 * n12)) = (n10 + (n0 * n13))) → False)) → False) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, ((((n8 + ((Nat.succ (Nat.succ 0)) * n9)) + (n0 * n12)) = (n11 + (n0 * n13))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ n2) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n2) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)))) → ((∀ n2 : Nat, (((n1 + n2) = (n0 * n0)) → False)) → False))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n0) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n1) + n7) = (Nat.succ ((Nat.succ n0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ (Nat.succ n0))) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n6))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n3 + (Nat.succ 0)) = n2) → ((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n3) → False)) → False) → (((Nat.succ (Nat.succ 0)) + n4) = n3)) → ((((∀ n5 : Nat, (((n3 + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (n4 = 0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((n3 = 0) → (n5 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → ((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n3) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n3) → False)) → False) → (((∀ n8 : Nat, ((((n3 * n8) + n5) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + n5)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((((((n3 = 0) → (n10 = ((n9 * n9) + n4))) → ((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = n3) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n3) → False)) → False) → (((∀ n11 : Nat, ((((n3 * n11) + n10) = ((n9 * n9) + n4)) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ n0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n3) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n3)))) → False)) → False)))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0))))) → ((∃ n5 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n5) = n0)) → ((∃ n5 : Nat, ((n0 * n5) = n1)) → ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) → ((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) → (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ ((∃ n5 : Nat, ((n1 + n5) = (Nat.succ (Nat.succ 0)))) → (n2 = 0))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, ((((n1 = 0) → (n5 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) ∧ ((∃ n8 : Nat, (((Nat.succ 0) + n8) = n1)) → ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n1)) ∧ (∃ n8 : Nat, (((n1 * n8) + n5) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) ∧ (((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + n5)))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → (∃ n10 : Nat, ((((n1 = 0) → (n10 = ((n9 * n9) + n2))) ∧ ((∃ n11 : Nat, (((Nat.succ 0) + n11) = n1)) → ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n1)) ∧ (∃ n11 : Nat, (((n1 * n11) + n10) = ((n9 * n9) + n2)))))) ∧ ((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + 0)))))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n9) + n14) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4))) → (((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n9) * n6)))) ∧ (∃ n14 : Nat, (n5 = ((n14 * (Nat.succ ((Nat.succ n9) * n6))) + n10)))) → (((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n14 : Nat, (n7 = ((n14 * (Nat.succ ((Nat.succ n9) * n8))) + n11)))) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6)))) ∧ (∃ n14 : Nat, (n5 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n14 : Nat, (n7 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n13)))) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = n0)) ∧ (∃ n14 : Nat, (((Nat.succ n13) + n14) = n0))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n10) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11)) + (n0 * n14)) = (n12 + (n0 * n15))))) ∧ (∃ n14 : Nat, (∃ n15 : Nat, (((n10 + ((Nat.succ (Nat.succ 0)) * n11)) + (n0 * n14)) = (n13 + (n0 * n15))))))))))))))))) ∧ (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) * n6))) + (Nat.succ 0))))) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) * n8))) + 0)))))))))))) ∧ ((∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n9) + n14) = ((Nat.succ (Nat.succ 0)) * n4))) → (((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n9) * n6)))) ∧ (∃ n14 : Nat, (n5 = ((n14 * (Nat.succ ((Nat.succ n9) * n6))) + n10)))) → (((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n14 : Nat, (n7 = ((n14 * (Nat.succ ((Nat.succ n9) * n8))) + n11)))) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6)))) ∧ (∃ n14 : Nat, (n5 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n14 : Nat, (n7 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n13)))) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = n0)) ∧ (∃ n14 : Nat, (((Nat.succ n13) + n14) = n0))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n10) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11)) + (n0 * n14)) = (n12 + (n0 * n15))))) ∧ (∃ n14 : Nat, (∃ n15 : Nat, (((n10 + ((Nat.succ (Nat.succ 0)) * n11)) + (n0 * n14)) = (n13 + (n0 * n15))))))))))))))))) ∧ (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n6))) + (Nat.succ 0))))) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n8))) + 0)))))))))))) → False)))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ n1))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) + n3)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n8) + n13) = n3)) → (((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ n8) * n5))) + n9)))) → (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ n8) * n7))) + n10)))) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n12)))) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) ∧ (∃ n13 : Nat, (((Nat.succ n12) + n13) = n0))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((((Nat.succ (Nat.succ 0)) * n9) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10)) + (n0 * n13)) = (n11 + (n0 * n14))))) ∧ (∃ n13 : Nat, (∃ n14 : Nat, (((n9 + ((Nat.succ (Nat.succ 0)) * n10)) + (n0 * n13)) = (n12 + (n0 * n14))))))))))))))))) ∧ (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n3) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n3) * n5))) + (Nat.succ 0))))) ∧ ((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + 0)))))))))))) → (((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n8) + n13) = n2)) → (((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ n8) * n5))) + n9)))) → (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ n8) * n7))) + n10)))) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n12)))) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) ∧ (∃ n13 : Nat, (((Nat.succ n12) + n13) = n0))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((((Nat.succ (Nat.succ 0)) * n9) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10)) + (n0 * n13)) = (n11 + (n0 * n14))))) ∧ (∃ n13 : Nat, (∃ n14 : Nat, (((n9 + ((Nat.succ (Nat.succ 0)) * n10)) + (n0 * n13)) = (n12 + (n0 * n14))))))))))))))))) ∧ (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n2) * n5))) + (Nat.succ 0))))) ∧ ((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + 0)))))))))))) → False) → (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n4)) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n3)) → ((∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n9) + n14) = n4)) → (((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n9) * n6)))) ∧ (∃ n14 : Nat, (n5 = ((n14 * (Nat.succ ((Nat.succ n9) * n6))) + n10)))) → (((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n14 : Nat, (n7 = ((n14 * (Nat.succ ((Nat.succ n9) * n8))) + n11)))) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6)))) ∧ (∃ n14 : Nat, (n5 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n14 : Nat, (n7 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n13)))) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = n0)) ∧ (∃ n14 : Nat, (((Nat.succ n13) + n14) = n0))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n10) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11)) + (n0 * n14)) = (n12 + (n0 * n15))))) ∧ (∃ n14 : Nat, (∃ n15 : Nat, (((n10 + ((Nat.succ (Nat.succ 0)) * n11)) + (n0 * n14)) = (n13 + (n0 * n15))))))))))))))))) ∧ (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ n4) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n4) * n6))) + (Nat.succ 0))))) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ n4) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + 0)))))))))))) → False))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n7) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n7) * n4)))) ∧ (∃ n12 : Nat, (n3 = ((n12 * (Nat.succ ((Nat.succ n7) * n4))) + n8)))) → (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ n7) * n6))) + n9)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n4)))) ∧ (∃ n12 : Nat, (n3 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n4))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) ∧ (∃ n12 : Nat, (((Nat.succ n11) + n12) = n0))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((((Nat.succ (Nat.succ 0)) * n8) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n9)) + (n0 * n12)) = (n10 + (n0 * n13))))) ∧ (∃ n12 : Nat, (∃ n13 : Nat, (((n8 + ((Nat.succ (Nat.succ 0)) * n9)) + (n0 * n12)) = (n11 + (n0 * n13))))))))))))))))) ∧ (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ n2) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n2) * n4))) + (Nat.succ 0))))) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + 0)))))))))))) → False)))) → (∃ n2 : Nat, ((n1 + n2) = (n0 * n0))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n0)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n1) + n7) = (Nat.succ ((Nat.succ n0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n1)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ (Nat.succ n0)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n6))) + n2)))))))) → (((n3 + (Nat.succ 0)) = n2) → ((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n3)) → (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ ((∃ n5 : Nat, ((n3 + n5) = (Nat.succ (Nat.succ 0)))) → (n4 = 0))) → ((∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, ((((n3 = 0) → (n5 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) ∧ ((∃ n8 : Nat, (((Nat.succ 0) + n8) = n3)) → ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n3)) ∧ (∃ n8 : Nat, (((n3 * n8) + n5) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) ∧ (((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + n5)))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → (∃ n10 : Nat, ((((n3 = 0) → (n10 = ((n9 * n9) + n4))) ∧ ((∃ n11 : Nat, (((Nat.succ 0) + n11) = n3)) → ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n3)) ∧ (∃ n11 : Nat, (((n3 * n11) + n10) = ((n9 * n9) + n4)))))) ∧ ((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ n0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + 0)))))))))) → ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n3)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n3)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n3)))))))))))))))))) :=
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
